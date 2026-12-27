import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 630857) (lf 1612345848116068390) (lf 14362542166)) (node (lf 14429905047) (lf 14832738507) (lf 68727329415253) (lf 126455514972206)) (node (lf 1368103) (lf 7852499029) (lf 3309867) (lf 15369764960)) (node (lf 1369121227842879504) (lf 68725987057693) (lf 3342691) (lf 1369121227842879504))) (node (node (lf 5033385995) (lf 12027664488512367419458) (lf 59930565173291) (lf 113260167282716)) (node (lf 120407194837147) (lf 12322848423038629232654) (lf 1711436585663037500) (lf 16241836146)) (node (lf 1400875) (lf 119311441748119) (lf 3473723) (lf 128658296356966)) (node (lf 133602945179827) (lf 9298167940976811344076) (lf 3359091) (lf 133602945179827))) (node (node (lf 13892722831) (lf 14027399367) (lf 13429720636300764741676) (lf 113260301500446)) (node (lf 1288081172555055118) (lf 132505178595533) (lf 3350935) (lf 14630469699)) (node (lf 128655344107691) (lf 119311441764505) (lf 3162439) (lf 128655344107691)) (node (lf 1531963) (lf 12986944728738600517712) (lf 3383707) (lf 1531963))) (node (node (lf 3422773267) (lf 129206509478091) (lf 1990771) (lf 14630469667)) (node (lf 123155906789528) (lf 102157552558725185994768402) (lf 3408159) (lf 119861129461846)) (node (lf 12684992653) (lf 120960977617098) (lf 3359063) (lf 12684992653)) (node (lf 4094124061) (lf 128658297356515) (lf 119856431841296) (lf 4094124061)))) (node (node (node (lf 1237135) (lf 1679561) (lf 127558852821158) (lf 1876120)) (node (lf 32437673631771) (lf 15906513101) (lf 139104664576181) (lf 138550143057966)) (node (lf 11745435815) (lf 16443416787) (lf 3440943) (lf 133055940280416)) (node (lf 132503030849705) (lf 123709890978005) (lf 3457383) (lf 132503030849705))) (node (node (lf 112161730035853) (lf 13893181639) (lf 1630362445917274154) (lf 10469810204)) (node (lf 119857371906203) (lf 936862535504150670) (lf 3129438) (lf 117660227125306)) (node (lf 32438747488267) (lf 118761685926038) (lf 3375425) (lf 133056611369066)) (node (lf 133053122248883) (lf 6510338139) (lf 3252619) (lf 133053122248883))) (node (node (lf 13892837519) (lf 15638077641) (lf 132507057873069) (lf 10604027934)) (node (lf 10671546511) (lf 123709085573265) (lf 3514795) (lf 1966147)) (node (lf 4094009387) (lf 123709622395033) (lf 3342667) (lf 4094009387)) (node (lf 1414163272302936090) (lf 1585320401323098192) (lf 3506559) (lf 1414163272302936090))) (node (node (lf 1237015) (lf 128656686547147) (lf 1666395641519816754) (lf 1966115)) (node (lf 319523) (lf 133605092925651) (lf 3522847) (lf 126458199326806)) (node (lf 1360113478899417126) (lf 990912328639266970) (lf 3391835) (lf 1360113478899417126)) (node (lf 4094009373) (lf 860261) (lf 126453501706256) (lf 4094009373)))) (node (node (node (lf 1630359) (lf 1876173) (lf 7047274569) (lf 16241590386)) (node (lf 50029859659795) (lf 44535523139599) (lf 7852597337) (lf 14362787926)) (node (lf 15503532199) (lf 1761367) (lf 3244337) (lf 15704342629)) (node (lf 1080961229026328744) (lf 139103053766869) (lf 3391851) (lf 1080961229026328744))) (node (node (lf 43432789811215) (lf 127008023109831) (lf 129207851638955) (lf 16107405340)) (node (lf 10478164998020038606868) (lf 1712209) (lf 16913400032) (lf 15369453626)) (node (lf 90068884478223274941366282) (lf 1777753) (lf 3522881) (lf 138554706460786)) (node (lf 16443220149) (lf 6376087639) (lf 3506553) (lf 16443220149))) (node (node (lf 26939175854093) (lf 50033081294923) (lf 9298240007367613317292) (lf 16107421726)) (node (lf 15100797085) (lf 1728595) (lf 3178773) (lf 119860592590926)) (node (lf 7315267629) (lf 1008925627771322520) (lf 3539279) (lf 7315267629)) (node (lf 103916399583387) (lf 1843417) (lf 86871082516496) (lf 103916399583387))) (node (node (lf 100615985504407) (lf 6241755211) (lf 133605898215603) (lf 102266258800686)) (node (lf 160535408902178) (lf 133055269994707) (lf 3309861) (lf 138552827412566)) (node (lf 96768768688294) (lf 53332555817037) (lf 3375457) (lf 96768768688294)) (node (lf 103916399599773) (lf 1908965) (lf 138548129792016) (lf 103916399599773)))) (node (node (node (lf 1812062219) (lf 47834058006599) (lf 1080992019110461640) (lf 95667980976156)) (node (lf 50031738707987) (lf 52232104501263) (lf 2072701) (lf 1876150)) (node (lf 15503646887) (lf 12617996333166656897046) (lf 3326259) (lf 16241279077)) (node (lf 63225878437907) (lf 139103053766813) (lf 3309933) (lf 63225878437907))) (node (node (lf 43433863667727) (lf 5436416071) (lf 129207784521898) (lf 95668115193886)) (node (lf 14832607389) (lf 53331750395921) (lf 3227907) (lf 133053390143546)) (node (lf 129205167038635) (lf 6510288983) (lf 3227973) (lf 129205167038635)) (node (lf 12282380438) (lf 6376054815) (lf 3391869) (lf 12282380438))) (node (node (lf 5570207763) (lf 99739700883462732043010058) (lf 16175145169) (lf 1490979)) (node (lf 10537345169) (lf 63228026216531) (lf 3391773) (lf 128656685744206)) (node (lf 12684992683) (lf 12765570287955624935450) (lf 3162451) (lf 12684992683)) (node (lf 103366643761306) (lf 106993846205060452603936802) (lf 102264245534736) (lf 103366643761306))) (node (node (lf 118209782161559) (lf 5436448781) (lf 133605831098546) (lf 119858445107246)) (node (lf 1482925) (lf 5973385299) (lf 3260711) (lf 16107913306)) (node (lf 1450033) (lf 68725987057749) (lf 3514795) (lf 1450033)) (node (lf 581699) (lf 57731273482279) (lf 1491096) (lf 581699))))) (node (node (node (node (lf 1237129) (lf 696397) (lf 1612345298024710182) (lf 14630977626)) (node (lf 14563877013) (lf 15906480331) (lf 8389566549) (lf 128654538260526)) (node (lf 161631296610338) (lf 7852433429) (lf 3326251) (lf 126458870415456)) (node (lf 97318524526737) (lf 68725718491165) (lf 3359079) (lf 97318524526737))) (node (node (lf 1155085) (lf 12027736546106405347394) (lf 58830516477995) (lf 117658213859356)) (node (lf 120409073885339) (lf 114912858300615) (lf 1711436585662906428) (lf 16912924796)) (node (lf 32438747504683) (lf 119311441649815) (lf 3506491) (lf 16108011622)) (node (lf 133603213615283) (lf 8265136760400524181660) (lf 3391859) (lf 133603213615283))) (node (node (lf 96217938927759) (lf 14564270279) (lf 13429788191944442740780) (lf 117658348077086)) (node (lf 1288081172555022350) (lf 123709085573321) (lf 3416479) (lf 15033172035)) (node (lf 128655344124075) (lf 123709622509769) (lf 3342663) (lf 128655344124075)) (node (lf 33539064422427) (lf 1585320401457348696) (lf 3408255) (lf 33539064422427))) (node (node (lf 5570256915) (lf 129207314784459) (lf 64329148555315) (lf 15033172003)) (node (lf 123155906789520) (lf 102158438002440724053245970) (lf 3440927) (lf 123159664394326)) (node (lf 1433647) (lf 990912328639266970) (lf 3424599) (lf 1433647)) (node (lf 8389107771) (lf 133056343867619) (lf 123154966773776) (lf 8389107771)))) (node (node (node (lf 1368207) (lf 1745097) (lf 127558852591782) (lf 15436284006)) (node (lf 50029859676187) (lf 15906611405) (lf 134706483601589) (lf 12483739706)) (node (lf 127005338443943) (lf 14832836821) (lf 3457327) (lf 138553498501216)) (node (lf 132503030849681) (lf 123709890977997) (lf 3506535) (lf 132503030849681))) (node (node (lf 1171471) (lf 127008023060679) (lf 1630361895557480490) (lf 15369207836)) (node (lf 119859250954395) (lf 114363102478478) (lf 2072817) (lf 119859250413626)) (node (lf 58827831894059) (lf 972895731106496662) (lf 3408193) (lf 138554169589866)) (node (lf 133053390684339) (lf 6510338135) (lf 3375481) (lf 133053390684339))) (node (node (lf 13892968591) (lf 15638143177) (lf 139104127639757) (lf 15369224222)) (node (lf 87421510402190) (lf 132505178595473) (lf 3547567) (lf 16241279043)) (node (lf 7315234859) (lf 1008925627905638600) (lf 3359055) (lf 7315234859)) (node (lf 11584825526706189451290) (lf 15101305049) (lf 3539327) (lf 11584825526706189451290))) (node (node (lf 47830836371475) (lf 128657491853515) (lf 1666395641519685682) (lf 16241279011)) (node (lf 352291) (lf 133605361361107) (lf 3178789) (lf 128657222615126)) (node (lf 1360113478899417102) (lf 120410617757850) (lf 3490139) (lf 1360113478899417102)) (node (lf 8389107757) (lf 893029) (lf 128652524994576) (lf 8389107757)))) (node (node (node (lf 1630375) (lf 1876181) (lf 1621353597059760200) (lf 16912679036)) (node (lf 32437673615371) (lf 44535523106831) (lf 958553) (lf 14631223386)) (node (lf 12282355879) (lf 48934106587159) (lf 3162419) (lf 15705350250)) (node (lf 1080961229026328720) (lf 121510733455517) (lf 3457387) (lf 1080961229026328720))) (node (node (lf 43433863553039) (lf 14430101703) (lf 129758144512202) (lf 133051376877596)) (node (lf 10478164998020038606860) (lf 53331750412365) (lf 3162371) (lf 126456320278586)) (node (lf 90068884532266470469812234) (lf 53332287348821) (lf 3547567) (lf 90068884532266470469812234)) (node (lf 1098981675319574676) (lf 6376087631) (lf 3187075) (lf 1098981675319574676))) (node (node (lf 7674638247921714299016) (lf 58829174317131) (lf 132507057856689) (lf 133051511095326)) (node (lf 10671562897) (lf 50033618231379) (lf 3211543) (lf 123159127523406)) (node (lf 7315365933) (lf 1794139) (lf 3244369) (lf 7315365933)) (node (lf 102816351084699) (lf 1843409) (lf 9663963152) (lf 102816351084699))) (node (node (lf 118208171548823) (lf 7315497035) (lf 134156727894226) (lf 11677491246)) (node (lf 1417385) (lf 133055538430163) (lf 3326245) (lf 123159932829786)) (node (lf 96768768688270) (lf 68725987057755) (lf 3408225) (lf 96768768688270)) (node (lf 139100906021021) (lf 1941733) (lf 10470227996) (lf 139100906021021)))) (node (node (node (lf 2885804043) (lf 56630151028807) (lf 1049465172316979368) (lf 12215091228)) (node (lf 85231410240267290920763402) (lf 12322848423588720623686) (lf 68727329366109) (lf 15436529766)) (node (lf 15637749927) (lf 12617996333166656798742) (lf 3359035) (lf 16242221170)) (node (lf 1378133375235407890) (lf 123709890928797) (lf 3342701) (lf 1378133375235407890))) (node (node (lf 9961593105863934074890) (lf 5973286983) (lf 1941613) (lf 12215107614)) (node (lf 1302559) (lf 53331750363153) (lf 3260675) (lf 138550948364346)) (node (lf 129205167055019) (lf 6510288981) (lf 3260741) (lf 129205167055019)) (node (lf 100617260679318) (lf 6375989279) (lf 3416479) (lf 100617260679318))) (node (node (lf 1812127763) (lf 99740291179273090748661770) (lf 16175145137) (lf 12482723875)) (node (lf 15100780697) (lf 50033618214931) (lf 3490077) (lf 16107814990)) (node (lf 11611234445) (lf 12765570287405265141786) (lf 3277139) (lf 11611234445)) (node (lf 102816283967642) (lf 106994141352965631956762658) (lf 9664225296) (lf 102816283967642))) (node (node (lf 12282224791) (lf 7315628109) (lf 2007157) (lf 123156980039726)) (node (lf 1876141) (lf 6241820755) (lf 3309863) (lf 133055537627226)) (node (lf 3288719405) (lf 53332555767837) (lf 3539297) (lf 3288719405)) (node (lf 614467) (lf 56631493189671) (lf 12483493946) (lf 614467))))) (node (node (node (node (lf 1368201) (lf 827477) (lf 128108608413863) (lf 15033630816)) (node (lf 1269787) (lf 13758980237) (lf 13724936101522781798484) (lf 16107552814)) (node (lf 161635054706722) (lf 14564368595) (lf 3359023) (lf 128657893703776)) (node (lf 132503030849709) (lf 105180088500219139439820828) (lf 3408231) (lf 132503030849709))) (node (node (lf 15944059559947) (lf 118211393167559) (lf 1630362445917470794) (lf 119857237147676)) (node (lf 120409073901723) (lf 113813078204559) (lf 1711436585126035516) (lf 12482797626)) (node (lf 58827026571307) (lf 118211661586583) (lf 3522875) (lf 138553901154406)) (node (lf 133603213631667) (lf 9298167940976811344028) (lf 3424627) (lf 133603213631667))) (node (node (lf 113811198713999) (lf 15638012103) (lf 139104396091627) (lf 119857371365406)) (node (lf 10671579287) (lf 132505178595529) (lf 3449251) (lf 15435874371)) (node (lf 1417261) (lf 119311441666201) (lf 3162443) (lf 1417261)) (node (lf 1414163272303001642) (lf 1585320401457348688) (lf 3441023) (lf 1414163272303001642))) (node (node (lf 5570453523) (lf 129207314800843) (lf 64329148424243) (lf 15435874339)) (node (lf 123155906756752) (lf 102158438020455122562727954) (lf 3473695) (lf 14362124374)) (node (lf 26941189349415) (lf 120960977617050) (lf 3490135) (lf 26941189349415)) (node (lf 68723570860077) (lf 133056612303075) (lf 9664503824) (lf 68723570860077)))) (node (node (node (lf 1630351) (lf 1876169) (lf 127008761233574) (lf 15704719466)) (node (lf 50031738724379) (lf 1695823) (lf 1103514964915290292) (lf 1491011)) (node (lf 12282306727) (lf 16443449557) (lf 3522863) (lf 15435874405)) (node (lf 132503030833297) (lf 139103322218715) (lf 3211625) (lf 132503030833297))) (node (node (lf 17043571204107) (lf 14430052551) (lf 130307900334283) (lf 126454307012636)) (node (lf 119859250970779) (lf 114363102445710) (lf 2072801) (lf 123157785346106)) (node (lf 58827026554891) (lf 118761685827734) (lf 3440961) (lf 16242311282)) (node (lf 12685058227) (lf 6510338127) (lf 3424633) (lf 12685058227))) (node (node (lf 113811198828687) (lf 8560262142083443769480) (lf 139104127639725) (lf 126454441230366)) (node (lf 10671595673) (lf 132506252353741) (lf 3383707) (lf 16912449603)) (node (lf 4094042157) (lf 1008925627905638552) (lf 3457359) (lf 4094042157)) (node (lf 1414162721943142426) (lf 15101305049) (lf 10201726992) (lf 1414162721943142426))) (node (node (lf 152837887811602) (lf 1679437) (lf 1666395090623021106) (lf 16912449571)) (node (lf 417827) (lf 133605361377491) (lf 3195173) (lf 16107880534)) (node (lf 1360113478899384334) (lf 1810525) (lf 3244381) (lf 1360113478899384334)) (node (lf 8389107741) (lf 958565) (lf 16107307024) (lf 8389107741)))) (node (node (node (lf 891803995751956616) (lf 125358554317000) (lf 132506789404873) (lf 86871887822876)) (node (lf 50029859659787) (lf 52232104534087) (lf 860249) (lf 15033876576)) (node (lf 127005875364007) (lf 47834326425623) (lf 3277107) (lf 1966181)) (node (lf 1080961229026295952) (lf 139103053766861) (lf 3178861) (lf 1080961229026295952))) (node (node (lf 25840603750411) (lf 15503843527) (lf 129758144512170) (lf 138548935098396)) (node (lf 12684861595) (lf 53331750412361) (lf 3187075) (lf 128655343566906)) (node (lf 102816082665643) (lf 5973401685) (lf 3178821) (lf 102816082665643)) (node (lf 100617260679318) (lf 6376087583) (lf 3219847) (lf 100617260679318))) (node (node (lf 1543675923) (lf 58829979639883) (lf 16175177937) (lf 138549069316126)) (node (lf 15100797081) (lf 63227757764691) (lf 3244315) (lf 13825253454)) (node (lf 7315234829) (lf 12765570287955625001034) (lf 3260753) (lf 7315234829)) (node (lf 103366643826858) (lf 1859683) (lf 95667175669776) (lf 103366643826858))) (node (node (lf 12282175639) (lf 6241787981) (lf 134156727894194) (lf 113261375242286)) (node (lf 1482921) (lf 133055538446547) (lf 3162407) (lf 14630559834)) (node (lf 96768768655502) (lf 53332555816989) (lf 3440993) (lf 96768768655502)) (node (lf 499761) (lf 2007269) (lf 10604445726) (lf 499761)))) (node (node (node (lf 5033287691) (lf 56630687899719) (lf 1080992018976014504) (lf 102265050841116)) (node (lf 85232590957988797898440714) (lf 12322848423588720623630) (lf 68727329235005) (lf 15704965226)) (node (lf 15637815465) (lf 12617996332616565440534) (lf 3391803) (lf 16912449637)) (node (lf 1378164161560985618) (lf 123709890863261) (lf 3285391) (lf 1378164161560985618))) (node (node (lf 10671497359) (lf 5973352521) (lf 68726792478797) (lf 102265185058846)) (node (lf 17044242358287) (lf 12396576851988690042896) (lf 3293443) (lf 13825065027)) (node (lf 102266259734699) (lf 6510288969) (lf 3293509) (lf 102266259734699)) (node (lf 12282282134) (lf 1843297) (lf 3506557) (lf 12282282134))) (node (node (lf 3422740499) (lf 99740291233316286277107722) (lf 16174948529) (lf 13825064995)) (node (lf 15100780689) (lf 63227757748243) (lf 3522845) (lf 133054732320846)) (node (lf 15906218155) (lf 121510733439179) (lf 3293523) (lf 15906218155)) (node (lf 1548349) (lf 106994141370980030466244642) (lf 113259361976336) (lf 1548349))) (node (node (lf 14429708439) (lf 7315496973) (lf 8389566579) (lf 11677769774)) (node (lf 1876149) (lf 5704933397) (lf 3162411) (lf 138553095848026)) (node (lf 3288719377) (lf 68725987057741) (lf 3162467) (lf 3288719377)) (node (lf 680003) (lf 1612345848116297798) (lf 1245251) (lf 680003))))) (node (node (node (node (lf 1630345) (lf 11953940565911115726914) (lf 127558852821190) (lf 1245285)) (node (lf 17044376608779) (lf 14832771277) (lf 139104664576213) (lf 133052584837166)) (node (lf 100617059377319) (lf 14832804051) (lf 3408175) (lf 16107962464)) (node (lf 97318524493969) (lf 105181121517887267174711324) (lf 3424615) (lf 97318524493969))) (node (node (lf 42333143965709) (lf 127007486189767) (lf 1630362445917470762) (lf 123155772080156)) (node (lf 102265185861787) (lf 114363102478534) (lf 1139544861982818492) (lf 113262180548666)) (node (lf 58827831877675) (lf 118761685926086) (lf 3350935) (lf 16108044394)) (node (lf 102266796671155) (lf 9298167940976811278492) (lf 3309941) (lf 102266796671155))) (node (node (lf 11745353871) (lf 14564335817) (lf 132507057873101) (lf 123155906297886)) (node (lf 10671579279) (lf 132506252353743) (lf 3482023) (lf 15704342595)) (node (lf 3288703019) (lf 123709622493337) (lf 3244363) (lf 3288703019)) (node (lf 1414163272303001626) (lf 1585320401457315920) (lf 3473791) (lf 1414163272303001626))) (node (node (lf 151738241949714) (lf 119860593524939) (lf 1666395641519816786) (lf 15704342563)) (node (lf 123155772539024) (lf 120410953392339) (lf 3490079) (lf 15369683030)) (node (lf 26941189349391) (lf 120960977551514) (lf 3359067) (lf 26941189349391)) (node (lf 68723570860061) (lf 827491) (lf 15369109520) (lf 68723570860061)))) (node (node (node (lf 1368215) (lf 1745101) (lf 1908841) (lf 1966232)) (node (lf 32437673615379) (lf 44535523139655) (lf 1135041811574325428) (lf 13825917006)) (node (lf 127005875314855) (lf 16443482325) (lf 3211569) (lf 15436914790)) (node (lf 132503030800529) (lf 123709890977949) (lf 3309929) (lf 132503030800529))) (node (node (lf 25840603766799) (lf 15503794375) (lf 130307900137643) (lf 128653330300956)) (node (lf 1286173) (lf 113813011087502) (lf 1974497) (lf 12483076154)) (node (lf 90067113590792198824411146) (lf 118211594469526) (lf 3506497) (lf 16913399932)) (node (lf 16443154611) (lf 6510338079) (lf 3449251) (lf 16443154611))) (node (node (lf 1187857) (lf 1663051) (lf 139104396091597) (lf 128653464518686)) (node (lf 10671595665) (lf 8855446076609772716176) (lf 3244303) (lf 117661569302606)) (node (lf 3288702989) (lf 1008925627905540248) (lf 3490127) (lf 3288702989)) (node (lf 103916399648939) (lf 1843421) (lf 85771570872336) (lf 103916399648939))) (node (node (lf 10671562903) (lf 5436448843) (lf 134706483585203) (lf 12215238702)) (node (lf 811043) (lf 119861130461395) (lf 3227941) (lf 133055269191766)) (node (lf 1360112928808026126) (lf 53332555817045) (lf 3318163) (lf 1360112928808026126)) (node (lf 103916399665309) (lf 1876195) (lf 133050571571216) (lf 103916399665309)))) (node (node (node (lf 10268844169) (lf 1630279) (lf 132506789404841) (lf 10469269532)) (node (lf 50031738740763) (lf 52232104534031) (lf 206715971502168) (lf 1491045)) (node (lf 15503581351) (lf 12617996333166656897094) (lf 3309875) (lf 1966309)) (node (lf 1466419) (lf 121510733389981) (lf 3244397) (lf 1466419))) (node (node (lf 43432789794827) (lf 15503909063) (lf 129758144315562) (lf 10603487262)) (node (lf 14832345243) (lf 53331750412305) (lf 3195139) (lf 16107651130)) (node (lf 129204361732267) (lf 53332287348809) (lf 3195205) (lf 129204361732267)) (node (lf 12282380454) (lf 6376054863) (lf 3375485) (lf 12282380454))) (node (node (lf 3422724115) (lf 50033081278475) (lf 16175177905) (lf 11677319203)) (node (lf 15100797073) (lf 63228026200147) (lf 3375389) (lf 126457662455886)) (node (lf 11879686315) (lf 12765570287955625000986) (lf 3342673) (lf 11879686315)) (node (lf 103366643826842) (lf 63229100089443) (lf 12214992912) (lf 103366643826842))) (node (node (lf 14429659287) (lf 7315529805) (lf 134156727763122) (lf 117659421818926)) (node (lf 1876137) (lf 1744981) (lf 3211559) (lf 15369715802)) (node (lf 96218677297294) (lf 68725718605853) (lf 3490145) (lf 96218677297294)) (node (lf 21475328048) (lf 1892455) (lf 11678187566) (lf 21475328048)))) (node (node (node (lf 2885902347) (lf 56630687948871) (lf 1925227) (lf 10469531676)) (node (lf 102815008792731) (lf 12322848423588720590862) (lf 1711436585663037532) (lf 1966262)) (node (lf 1044931881915957384) (lf 119311441748167) (lf 3440955) (lf 16913309820)) (node (lf 102816619602099) (lf 139103322218653) (lf 3482023) (lf 102816619602099))) (node (node (lf 11745239183) (lf 7047094345) (lf 68726792478765) (lf 10603749406)) (node (lf 1288081172555055126) (lf 123709085573325) (lf 3326211) (lf 14362001475)) (node (lf 128654538801323) (lf 123709622509781) (lf 3342661) (lf 128654538801323)) (node (lf 100617260679318) (lf 53332555800657) (lf 3359103) (lf 100617260679318))) (node (node (lf 5570224147) (lf 120410416455883) (lf 1085497268139327664) (lf 14362001443)) (node (lf 15100747921) (lf 63228026183699) (lf 3359007) (lf 138552290541646)) (node (lf 15906250925) (lf 120410684874907) (lf 3342675) (lf 15906250925)) (node (lf 4094124077) (lf 133606435250403) (lf 117657408552976) (lf 4094124077))) (node (node (lf 118209782210711) (lf 14027432139) (lf 7852679253) (lf 15369355310)) (node (lf 125356406571176) (lf 5973385237) (lf 3244331) (lf 15033213024)) (node (lf 3288702993) (lf 53332555702301) (lf 3309923) (lf 3288702993)) (node (lf 811075) (lf 1612345848116297766) (lf 13825671246) (lf 811075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x852399c2ed064d 0x9041554735848e 0x1dc1964737855e 0x160e2e085828e73) (w 0x14a426fc5c109bd 0x1cf62e085288e77 0x2fa39dc73b03ed 0x132c298473f812e)) (q (w 0x1d062d785ac8a63 0x101a3a1c0970d59 0x12b4383474587be 0x1d26004832c8e8f) (w 0x12ac383474b855a 0x1d3e1a282148e9b 0x1d462d685af0ae9 0xebc1e34753878e))) (q (q (w 0x1d5e26f85708eab 0x13243acc5c90951 0x1d76061875b89ce 0x1d7e26685bf0951) (w 0x16fa3b0c7570ea9 0x1d8e25485710b82 0x170428d4765878e 0x13c23b3c5710a37)) (q (w 0x81c078853d0ade 0x162626385888ed3 0x14123b0c761017d 0x9941b045058e7a) (w 0x1dae08d841c8e7b 0x1cd23b6c2ed06c1 0x1dc6156876f84fe 0x5da274c4cb09d1)))) (q (q (q (w 0x12c08987738276 0x1dde0d281d48eeb 0x1de637c83750c61 0x1dee285859f09c9) (w 0x18c23bec217055d 0x12ac35b477f83c2 0x100c08081be8f03 0xea41d586e08f07)) (q (w 0x1b8c1d886f28f0b 0x25c06047858f0a 0x1dc63b882ae8f0f 0x19123c4c10f036d) (w 0x191a3c5c3a9075e 0x1e2e3c586f3076a 0x18f43c6c12b02d5 0x45c205478f8c72))) (q (q (w 0x1e4e16482ac8f23 0x13ac289c5b30a25 0x32a3cac0f1033a 0x101420d479780fe) (w 0xb0410a4799848a 0x1e763bd80c08f37 0x14e23cfc51b0a51 0xe14103856d0b52)) (q (w 0x1e8608a8408870b 0x15ca3d1c4ab0e15 0x15da3d2c5b90b76 0x1ea629787a78af2) (w 0x153a3d5c59f0a99 0x1d5c1e2454f8af2 0x16e42dd852a8f5b 0x1ec62e085668f5f))))) (q (q (q (q (w 0x132429147b38ae2 0x1ede2dd851c8f6b 0x8523dac7b50ad5 0x8c415347b98586) (w 0x1ee61c587b88f77 0x1d3a3dec5c50951 0x131c285474f8682 0xeb41db86e2898f)) (q (w 0x19dc1d5867a8f7f 0x1f0e15f82148f83 0x1f1638083a90ded 0x10923e3c197038d) (w 0x158a3e4c3e707d6 0x138e27187cb8b5e 0x14a23e6c5c10ac1 0x171a3e7c1f70ebe))) (q (q (w 0x142e254850b0b3e 0x6fa286c4cb0a19 0xe5410a47d1822a 0x1a5419c86908fa7) (w 0x1f5e3e685708fab 0x139a3ecc5bb0b71 0x1b9c07f44c98992 0x1f6e29a820689cf)) (q (w 0x13ca3eec71f01fd 0xa7a260c0f10982 0xeac32344f38a96 0xfd423a47df8772) (w 0x1d8c1e247e187de 0x1ea63d481f68fc7 0x1f9635683ab0d51 0x13362b884cd09e5)))) (q (q (q (w 0xf12279c3df0869 0x17042a547e78756 0x15a23f4c5710a97 0x89415647eb8b76) (w 0x42c20b840a8fdb 0x1fc608a81768fdf 0x1fce0f181e10c69 0x1a223fac1ed0f9d)) (q (w 0x190a3fbc61903da 0x1f7e3ef86e3075e 0x1c023fcc3d70e09 0x11ca3fdc64b075e) (w 0x17223fec3ef07ea 0xce433b45c98af2 0x1c2c1bb86f28fff 0x105412648018c4e))) (q (q (w 0x200e11a82ac849b 0x20160f3812b0391 0x16822d2c5af0b49 0x8cc15745a18b82) (w 0x76c0ac813e900f 0xecc379415983ae 0x16cc25948098da6 0x3c400084eb1017)) (q (w 0x496092812d101b 0x5ba096c5bb0b45 0x65c0da45a38256 0x12d42598000901f) (w 0x12d600882ac8967 0x502408c47d08d5 0x1e7c0e4414182ae 0x1c241d686dc8f3f)))))) (q (q (q (q (q (w 0x1a541d6868e9027 0x1b7c1d6870a902b 0x20660528364902f 0x20241d483ad0da1) (w 0x206e16282149013 0x128a265c4cb0a49 0xfbc1f1452588fa 0x207628d85b687c7)) (q (w 0x75a40fc265055d 0xeac36748218172 0x1e1413288238da6 0xebc32048258f7e) (w 0xeec3234827875a 0x1812413c8270da6 0x18ea414c5f5075e 0x1f4a415c695075e))) (q (q (w 0x20b61b087d38722 0x164a3dfc7bf1045 0x16ec2c845938b3e 0x20be16282ac9047) (w 0x5f430080d30bbd 0x20ce26581c49063 0x1b5a41ac0491029 0x156241bc703075a)) (q (w 0x20e629a85598b66 0x1b7a2a2c5b30a89 0xe243dc483b88fa 0x20f6132836a8f73) (w 0x1a1441fc17d0bd9 0x210e1e982ac9083 0x161c21582950805 0x142426184c50b22)))) (q (q (q (w 0xf5c095816f0a0e 0x130e176836a852b 0xaba262c5af0b0d 0xe2c1b345078462) (w 0x16461c582148a13 0x3c422c013065d 0x21261858214908f 0x212e00580130551)) (q (w 0xcb2426c225054d 0xa041b2484f8026 0xcfc1a1821490a3 0x2156119832e90a7) (w 0x64a42bc3890b21 0xc9a0c9c19501e6 0xb0c3e141958546 0x1f0e02682ae8547))) (q (q (w 0x81c000880b0a69 0x17fc1d986029017 0x216e0d281be90b3 0x19da42ec1a503b5) (w 0x1b6a42fc675076e 0x19e2430c6ed076e 0x1be2431c6770762 0xf82432c6ed0762)) (q (w 0xeb438243e187de 0xeb433d48678db2 0x1ea41e148698cea 0xe9410783a68f53) (w 0xe9e1768328874b 0xe561ca826306cd 0x11ca435c74f0e71 0xbac1b2886d861e))))) (q (q (q (q (w 0x21c613282a690df 0x21ce0bc81731081 0xc0c13e81550ed1 0x2c405984a3094a) (w 0xdaa0aac4d70b6e 0x16ec270427d90a2 0x135e3b183c28607 0xd543b1c7eb0b85)) (q (w 0xea41b988518952 0x94412b880a90eb 0x7b4045815484a3 0x95e1ef847282ab) (w 0x123243bc26906c1 0x125a237c1af08de 0x101c239840f08f6 0xc0e1818568891b))) (q (q (w 0xd1e1a483470429 0xadc0608757078d 0x8c419743498062 0x21e61b983588ad3) (w 0xd5c3d9c7b30785 0x12fc293854890f7 0x10ca12dc00104b6 0x69423a45498896)) (q (w 0x3fc224841c90fb 0x1fa414d487f8916 0x1d6c05f4881878e 0x1a1422286888eb7) (w 0x221620b84089107 0x220a443c2b5078d 0xdb426b488986e6 0x223604b875a9117)))) (q (q (q (w 0x172625485c90ac9 0x16e42dd85730785 0x22462e184a8911f 0x6f2449c38109ad) (w 0xdcc26b4895821a 0x16e42dd85c2912f 0x170e24f85b98952 0xf0a29fc53f040d)) (q (w 0x22262e085711112 0x6f4224810d01fd 0x158c18d868500d2 0x122c25485c50b5e) (w 0x44444248998cfe 0x1022088c0ff08a2 0x226e20388858026 0x121c08880f310fe))) (q (q (w 0x83c1ef84730916 0x2276257868490ff 0x171c254489f8cf6 0x228e0f186709143) (w 0x16fc2e085710789 0x15962bc85648b7f 0x12a40e684cb0b95 0x229e44b867a914b)) (q (w 0x22a619380110651 0x22ae45483410bed 0x22ac33c8863114d 0x3415348a7913a) (w 0x22ac3ff48ad8556 0xaba453c8a7113e 0x215411988af8012 0x220e45388829163))))))) (q (q (q (q (q (q (w 0x15dc2bc85bd0949 0x1a2421d87f70786 0x19dc3ff867b0756 0xe44185867b1152) (w 0xd841b683930712 0x226433743919106 0x1a0433b821f0ffe 0xc34454885f113e)) (q (w 0x10b413284730cea 0x22b21c8c8830722 0x21fc1c845bd858e 0x440de43918cfe) (w 0x1a1243fc0130fef 0xe44441c215088e 0x3c0dc43918cfe 0x22242b04899836e))) (q (q (w 0x22b433a821f062e 0xba433b87ff08aa 0x19fc3428447042a 0xea4340839105a2) (w 0x1ffc1e148898cf6 0xd542b385c10ae2 0x1a14222868906e6 0x93c141821505d2)) (q (w 0xb4433f83a91112 0x220a2b3c67b0722 0x19fc2b3867905d6 0x16cc29a45678722) (w 0x159a29ac2070afa 0x4f421c4567913a 0x14e629c82069107 0x10323d9c7b306a9)))) (q (q (q (w 0x1dac2064889846a 0x16ec448476b880e 0x227e0e4851d8a3a 0xab2453c1b103ad) (w 0x8d420688b38016 0x220a45bc3df116b 0x105c07f81a304ce 0x22da441c3df1136)) (q (w 0xc2423a888308aa 0x1124223821505d6 0xf7c1c8867f0d0a 0xea444b43918ace) (w 0x73604b81cc8acf 0x135a195c2170655 0x98445648838662 0x22e610a82a3116f))) (q (q (w 0x81a45dc09706b1 0x98c1b0453d8a7a 0x22fe1da84a8917b 0x11cc23c81af091d) (w 0x230e131882c9183 0x22a23a8c751092d 0x135a441c67b1106 0xdcc44187ff0752)) (q (w 0x1a14257867b0752 0x231e2558688918b 0xf12462c685118a 0xadc018829d0fd2) (w 0xe2c1b688828fd3 0x231433c826306c2 0x22c4434867f042a 0x85413183610716))))) (q (q (q (q (w 0x220e46286790cfe 0xb9441cc839040d 0x104402a82fd1193 0xff405883170636) (w 0x17042c584dd0ac2 0x15ec2b885790a66 0x19d41e1821f0aee 0x19dc456885f0ffe)) (q (w 0x186433d81ed1106 0xe5c143838b0d12 0xd84461808506da 0x118433e867304fa) (w 0x98c21983d504da 0x19fc10a88c50cf2 0xf1a02ac6810722 0x15e42b542fd899a))) (q (q (w 0x74c45286708717 0xdac0908085099b 0x71a2b0c197086e 0xcfc454451d8a3a) (w 0x225a19fc86910be 0x15ae44e867b0ffe 0x1a122bbc4d70cf5 0x1706344858b8956)) (q (w 0x99c219456b8ad6 0xdcc2ba83c290bf 0x22a419888969107 0x17042b5889d0cf6) (w 0x104415988c88ad7 0xc5c1fe829b00be 0x158c2c3854d0636 0x17142e385af0b3e)))) (q (q (q (w 0x93c2a6c4a9043e 0x118433e86730ac2 0x15822b1c67905ee 0x1ffc2b1867504ca) (w 0x11dc1ea889d0cf6 0x1a0402a839108e6 0x158633b856b0cf2 0x118433e86730a99)) (q (w 0x1a04127805505ee 0x484266454d8ad6 0xf5423c8435032e 0x227433d87ff0a9a) (w 0xd9439e80850cea 0xe442b0830f06c2 0x19dc2b5867900aa 0x19ea266c0551156))) (q (q (w 0x218c1d5873d0712 0x99445843898cee 0x227433d83a90cf2 0x154266833f0712) (w 0xdcc2df88be80ab 0x12a43b18356867f 0x3cc20e889a8713 0x99c1b281d3027a)) (q (w 0x83c187876b046a 0x19fc257847908e6 0x133425688c0899b 0x13cc1ef84330cfe) (w 0x125a266c39100aa 0x226c3ff854d881e 0x147c0f181ca8ac3 0x22a42b085ad0b5e)))))) (q (q (q (q (q (w 0x21bc04281d30ce2 0x11e40cb847b0242 0x11cc2438689061a 0x147e33d820f04ce) (w 0x16bc2d682350919 0x12361d487ff1106 0x1234193c231064d 0x1a2428f82650cf2)) (q (w 0x11cc279830d090e 0x1541c883df0866 0x128a246c4cd0cf6 0x12ac46044cd903a) (w 0xf7c33f848d0d0a 0xc4060405580aa 0x147e1f88798891b 0x1062247c3f5091d))) (q (q (w 0xfc420e441987e2 0x11461f98450883b 0x11ba20dc3f10835 0x3ac098446f87ea) (w 0x104e1f484128263 0x972242c3ed0909 0x7ec12c425d83f6 0x4ce075813284b3)) (q (w 0x66a0cec0ed0339 0x3a4081419b81da 0x110e1f584428207 0xb92220c3eb0881) (w 0x7f417042e583fa 0xb8e0fe82e285c3 0x412097c0eb025d 0x7e4111410581d2)))) (q (q (q (w 0x8860fc82208447 0xf621edc0ef07b5 0x3bc1ee43d981de 0x158641a882a87bb) (w 0x22522b1c3b50e7d 0xea443c456b80ea 0x167e07687948b0f 0x49212dc1fb04b5)) (q (w 0x7ec128412581d6 0x16b61d6888084a3 0x1d821a4c3bb0691 0xea443d45af875e) (w 0xcfe1d7833e8b7f 0x225ec4bd0001 0x12dc00044bf897e 0x12e625c8000896f))) (q (q (w 0x3c2000c4bb0001 0x13b407844bb89d6 0x13b627780f089d7 0x81a078c4f101e1) (w 0x14ec10344ef8a6e 0x12a62e584a8840f 0x136a26cc5bb09b1 0x14cc26e44db8af2)) (q (w 0x13c62d9857c89bb 0x13d2299c5b30a81 0x16cc27e44f58b66 0x12de2da84b689fb) (w 0x13ba275c5b509d5 0x16a425c44ef8b6a 0x13b62d484ec8973 0x13e229bc5a90a71))))) (q (q (q (q (w 0x16742aa44f98b3a 0x62ce80008a73 0x1572103c59d040d 0x15bc25e453b8ade) (w 0x14f62b7853c897b 0x1462281c5270a05 0x149c25f45198a4e 0xf6e0ff83da897f)) (q (w 0xf721ecc1ff07b1 0xf9c1ed43dd83fe 0xf661f383d887b7 0xf921eec3e707b9) (w 0x46c28f43e587de 0x11be184846e8a3f 0x69a088c3f30221 0x8dc17745278232))) (q (q (w 0x155612a88508a83 0x22b22aec4110ed1 0xc1c436456f84be 0x11d418484788af3) (w 0x167606086388afb 0x30c2d4c06b097d 0x16d60f584c08b67 0x11da2ddc4bf0abd)) (q (w 0x65c0dc45c585a2 0x172e05086388b8f 0x94239fc237065d 0xd5c1ac82df85be) (w 0x1d6c31c47618766 0x1e56034875a8ec7 0x1e6621c815d08a1 0x1a4196481d8866)))) (q (q (q (w 0x110429e8598906b 0x1d8a428c1530b33 0x19bc0dc806900e2 0xd7c4564763810a) (w 0x12fc2a1822290c7 0x21b604283668a87 0xca240ec2651039 0x78c3e7487985a2)) (q (w 0x2206006832e90f7 0xb8a441c67f01fd 0x104c24b48959072 0x22ae0398328912f) (w 0xb44219824f06a9 0x166a458c05507be 0x11f42e148bf8982 0x18e404587609187))) (q (q (w 0x175406c80d30c32 0x195c33e83c5056e 0x165e2cb84408ec3 0x23161158415080d) (w 0xcf419d87610bed 0x135c3ac87a70716 0x1d841b988c68ec3 0x156c17147618d0a)) (q (w 0xd6410386390122 0xb443f582b31156 0x9542aa88910fc6 0x2312455c6730cfa) (w 0x18c17148c587be 0xa3c43a858705c7 0x156c2bf83dd07fa 0xf1415982070a7a)))))))) (q (q (q (q (q (q (q (w 0x1f643d3849f0922 0x22443ac84c50fd6 0x1cc19644918f7a 0x23260f580f080e7) (w 0xd52465c8c50721 0x1a02171c58705c6 0x19f421d88cb0922 0x22ac34186870ce6)) (q (w 0xcf419c833b0bee 0x12541fe44918662 0xf143408495851e 0x13143f587a71162) (w 0x1ef4448875910ea 0x1ce2458c05505a2 0xf7445848cb846e 0x854136853d0afe))) (q (q (w 0x19f433f805505d2 0x22ac34186870ce6 0xcf419c833b0bee 0xb8a02ac4910662) (w 0xacc103855b092a 0x13143f587a7078a 0xf543de88910eb2 0x824462885f0d02)) (q (w 0x22ac341849100aa 0xd4c14686730cfa 0xce419e83310d0e 0x12ac34485f70676) (w 0x135c3b087ff0d0a 0xb8e1ef88c080ab 0x11ca248c3df0865 0x125a24ac48705d2)))) (q (q (q (w 0x3642fb4485890a 0x1541b985c08ec3 0x1114227887680ab 0x40c200444f851a) (w 0x19f427c82070822 0x2322081c4c50ce6 0x125c25084110a7a 0x40c2ad82e508fa)) (q (w 0x10ec227868906fa 0x19e432b86730cfa 0x22443ec874106da 0xc6c02f82fb05a2) (w 0x87c3de87cb062e 0x9d4138829a8803 0xa6c00e84be889f 0x23240fb44f9853e))) (q (q (w 0x13e4158845f02f2 0x103c208853d0a7e 0x12ac344847d092e 0x113c081855b05ca) (w 0xc6c17d805f0802 0x1f2c3a0854f062e 0x12a43de87590a62 0x195c339867d043e)) (q (w 0x40e3ff867700aa 0x16342d384130909 0x1ef43a084ef0a7a 0xc6c02f82e48803) (w 0x13e42af4413862e 0xc5c18d805f05ca 0xe4420a8744890b 0xe4421286828723))))) (q (q (q (q (w 0xf6c2098217051e 0x14f43ed857f0ab2 0x1a04339867d056a 0x9a2147c6870876) (w 0xa3c1e343918506 0x3c415a853c851f 0x11f425081eb078e 0x1a241be8379051e)) (q (w 0x19cc33e843b0956 0x1ffc33b80550cae 0x208c3de87cb0206 0x1d643d388910fb2) (w 0xad410c8484851f 0xd943ae85ca8433 0x225a242c2d1062a 0x220a27cc7bd0e82))) (q (q (w 0x6e420b81450342 0x5e4337845f01e2 0x1a427c849d03ee 0xac414984850632) (w 0x14c41b686570cfa 0x1a043de87cb0952 0x104c1e383810c32 0x1f6c200858d0ab2)) (q (w 0x1e9c33e84ef0a7a 0x153c10c86790d0e 0x195c3de87cb0eb2 0x9d41e342198ce6) (w 0x8663ac87a70432 0x1006277858d09f1 0x1a241be847d110e 0x19cc33e82190956)))) (q (q (q (w 0x40c3ff867700aa 0x40e14787590f4e 0x40e0818379118d 0x866277858d112d) (w 0xa3e29b856d070d 0xb82081c1030d09 0xe1e234846700ca 0x121622382630865)) (q (w 0x7ac250815103ed 0x13be32b867d01e2 0xa7c14d801d04b9 0x104429e84ee8537) (w 0x19cc33e847d092e 0x1ef43a084a90a62 0xde41be88910fb2 0xe043b0861889df))) (q (q (w 0x28431c83490baa 0xdb41768365010a 0x100227cc3810c32 0x19cc33e82b509de) (w 0xf1c23e837906fa 0x15433c84f90d0e 0x231c3ac87a70206 0x20439f44018d0a)) (q (w 0x17dc465868089df 0x85c39c44f98662 0xefc27c83d70536 0x19cc33e85370a8e) (w 0xcc42fb833d0676 0x16942a7838706fa 0x1f6c2ac87bd0eb2 0x19cc33e837d08fa)))))) (q (q (q (q (q (w 0x170419d833d0622 0xa6e02a81030802 0xefe13d82710849 0x1a1a27cc2ed1151) (w 0x100419884f90536 0x40e02a86790206 0x223c251429b89ae 0x15b619888a88803)) (q (w 0x65c3b181d71145 0x17dc2b682d108d6 0x7743de85a508fa 0x11f444887d90946) (w 0x20e41c3456d8d0e 0x40c27c856c8b1b 0x15433c87ff0662 0x15634288c70536))) (q (q (w 0x40e20682450811 0x123a122c0a303ad 0xe041e1429b8362 0x169e11b832c8adb) (w 0x76c0ec81ad0351 0x172e2dc84a28b83 0x15602a84af0cf5 0xd9423b80850f8d)) (q (w 0x1cfe10f83168e73 0x5523b0c4930945 0x154342415586ee 0x1d8e127836680ab) (w 0x14fa3e3c26906cd 0xe4c10a488386fa 0x13fc09848a3872e 0x1f42d3413189da)))) (q (q (q (w 0x22ae116832c89ff 0x93c233849b0849 0x2841b2836705a2 0x6f2458c3810c32) (w 0x1dba462c07b0232 0x111c21948c7860a 0x233604085a69193 0x1cd618582870e69)) (q (w 0x1522467c1e303ed 0x1694233454984c6 0xb5c16f48d18f7a 0x234e198856685bf) (w 0x1cfa46ac1e30f51 0xcc42bb473f85b2 0x17262e4873e8aef 0x1cfe145828306c1))) (q (q (w 0x21b2143c2870429 0x6940eb486d86da 0x2366177847291af 0x12ea46dc1a51131) (w 0x101a46ec3dd09e2 0xc1439e48df8462 0xac024859c91c3 0x238e0ae813c8b3b)) (q (w 0x143e0c084eb0a1d 0x1cf23a5c2330e95 0x16ca184c30f0612 0xd9a472c0c1010e) (w 0x88c18b48e79146 0x23a63ff84d68447 0xa9a470c30b11c1 0x11bc25348eb844e))))) (q (q (q (q (w 0xcb403b85f688df 0x98446445f78662 0x23b613288ac9193 0x99439e886306cd) (w 0xc5c2ce877c91df 0x1cf41b382d1010a 0x8c4459477d84ca 0xe8e10583a291e3)) (q (w 0x19c2479c0490195 0xa0442448f590b6 0x206e160881a91ef 0xd2a426c2c51099) (w 0x1d2a1a5c209041e 0x1d7c2b883c50562 0x6e247cc0550cea 0x23e447448fb80e2))) (q (q (w 0x66a2bbc67b0aee 0x65c23648e98a2a 0x23f619c83c691f3 0x1d4e24b82b10ea5) (w 0xaba2fbc2310bed 0x1f343be48ff846a 0xf1c2bd857109d2 0xdb447782b10cf6)) (q (w 0x1df602a86750aee 0x85417386770ffe 0x23bc39e82c1058a 0xdcc33c836d0cfe) (w 0x15433a867b0aee 0x23c423e875291df 0x8c446f840d081e 0xe1c11f88388ea7)))) (q (q (q (w 0x4b41e3847d092e 0x1d7c44885710b56 0x19f43a9868107ae 0xdcc1be83790ce6) (w 0x1a0c344867b0aee 0x1d4e02a86750cee 0x4b423e833d0b19 0x17dc34083d71122)) (q (w 0x19cc33e86770ea6 0x15dc1b9837d06f2 0x1a2402a86750cf6 0x8fc10c458d8d06) (w 0x16ac1e38219892e 0x8d420345f78ae2 0x22d23a9c497081e 0x16c43d383c70562))) (q (q (w 0x11f402a86750ea6 0x1a2447783e50cf6 0x1f6a2d8c6870d0a 0x6c1fe84b3047e) (w 0x2143ad80c1062a 0x119c03282d106ca 0x10ac212849b08d2 0xf1c15888ad049e)) (q (w 0x1324411812d098a 0x1d6444887bd0ae2 0x16c434083d70ebe 0xdb432b86730cfa) (w 0xdcc33c837d06f2 0x15433a867b0aee 0x23bc1f2858d0d06 0x1ffc34386850d12))))))) (q (q (q (q (q (q (w 0x23bc1f2858d0622 0x1a24343867b0d0a 0x12416287ec862b 0x19fc34282e7042a) (w 0x2841b3825f06ca 0xe0430c83150c72 0x19e402a867506da 0x19ec2bb868906e6)) (q (w 0x208c09688b08937 0x99434183d71122 0xe0430c80a106ce 0x15dc1b9867906da) (w 0x163602a86750cf6 0x163434087ff0b61 0x1a1c18a86390936 0x215218ac67b0d12))) (q (q (w 0x21405086390f2a 0x18641b682ed06ca 0xc5402a86750702 0x15dc34483730cf2) (w 0x8d4205449b8cf6 0x22cc205458d8232 0x85411a82c5082a 0xd9c1b2825f05d6)) (q (w 0x127439c440b8cfe 0x137c3db85f708f6 0xab4431859d09c2 0x2141fb86730cfa) (w 0x102c11a80a30ce2 0xc541bc837d0d0a 0xdcc33c83810c32 0x15dc1b6867b0d12)))) (q (q (q (w 0x71a24ec0550cea 0x40f18515033a 0x13a426580c1005a 0x16bc2ea857b00d6) (w 0x127415882cb078e 0x28c05086710c72 0x19cc342840b010a 0x126c33b84610cae)) (q (w 0x186402a8675062a 0x1a241b986790702 0x102e2bb836d0cf6 0x16cc337809311e9) (w 0x1242ce800b0c72 0x874156853f0056 0xc6418b8069042e 0x127632b86730cfa))) (q (q (w 0x40cb801b1149 0x104c10a855b0afa 0x30410b822900be 0x19c431c82ad017e) (w 0x21405180a10b3a 0x97c24e82d106ca 0x15941e382b1115a 0x1d7c3ac85710992)) (q (w 0x102c340877d07c2 0xde432b86730cfe 0x126c33b846106fa 0x186402a8675062a) (w 0x1a241b986790702 0x1ffc2bb836d0cf6 0xbca02ac67b0936 0x3341a84315860a))))) (q (q (q (q (w 0x1562c580548817 0x126e203824b0ed5 0xab224ec751078d 0xb6418c45778452) (w 0x1ce3a780728b17 0x1522cec2d9062d 0x65c0db4055913a 0x10061c084008b5f)) (q (w 0x1daa2d8c08d06ad 0x1f406545d587be 0x195e255869e8bef 0xf141c086718d46) (w 0x1e9c3478815056e 0xcb233ac6950a5e 0x1a4419886798466 0x1ea233dc7e70792))) (q (q (w 0x8cc34887d50756 0xe0433d82b1055a 0x19d434f84ab0d46 0x35406986950bae) (w 0x19d60fb852f0f4e 0x1a443ea83ab0785 0x19ec15882ad0466 0x12ac34a86a30702)) (q (w 0x764345467b895e 0xbfc3b4467d83ba 0x2cc058814f04f2 0x9e625586a2829f) (w 0xbfe0fb88cf0cf9 0x1a7a33ec12102d5 0x19f417f467f895e 0x1a4a17fc5310a1a)))) (q (q (q (w 0x19f61b6837306ce 0x15ec14e83c5049e 0x154634a82ff0aa2 0x186a340c3b70951) (w 0x7dc34581ed013e 0x15443408531119e 0xadc0be8671076e 0x19bc2eb867f0d2a)) (q (w 0x124023803d0d1e 0x19fc34a45518056 0x1a0e0f087ce8d03 0x1a160f683810f51) (w 0xbfc2bd867d0789 0x152c14e824f0ce2 0x158401583c70ae2 0x1a44004832d0662))) (q (q (w 0x1a3c15b800d0aa2 0x5f433f86950092 0xbfe063803d0bae 0xcbc198821705f9) (w 0x19ba17ec3ad0652 0x1a2a17fc2ff008e 0xd5c34980a5119e 0x3fa2a8c08505a2)) (q (w 0x74423d81890366 0x5dc0ba81d3026a 0x211c34584010962 0x39c46781ed0106) (w 0xbf419880330cde 0x14c43d885510652 0xe041e2857b0ae2 0x13c17f86990d2a)))))) (q (q (q (q (q (w 0x19fc32b86a30c36 0x100c10d87da8107 0x118c01380250966 0x120405980b100ae) (w 0x1a840f381cb0946 0x1f6405282ed0d16 0x1a4c26e84cb0b06 0x16fc2bd85710ae6)) (q (w 0xf4434a8381078e 0xb44196869b0662 0x4044238013022e 0x19bc0b981750242) (w 0x1a8c041817902fa 0x1964346861b0cae 0x9e17f80850d2e 0x9c02bc0cd0bf1))) (q (q (w 0x20e06985f8804f 0xd7c15741b38bae 0x1dc20e5c8550466 0x2154119832d060a) (w 0x20541d586910437 0xbf61de82ff0d32 0xadc34f867b0d1d 0x86c3ea4401878a)) (q (w 0xef434c82b70d1e 0x86c013868e88c7 0x1f540d982ff0d32 0xef40d982ff08c6) (w 0x167a231c0c505fa 0x78c46a81c702fe 0x16fc16d82d90ce2 0x21434b809f0d16)))) (q (q (q (w 0xf0c2bd84cb0366 0x120606282fd08c6 0xb4c25984d100cd 0x9405885bf05b6) (w 0xf0c2bd84dd0166 0x186c32b86a303da 0x196434686910902 0x31417e81b3010a)) (q (w 0xadc013402588c6 0x1a64012821b0d1e 0x31417e81b305fe 0x941b98670804b) (w 0x7243b38400804b 0x12ac09086a30702 0x5f4337869f02e6 0x39c0f0867502f2))) (q (q (w 0x294050868b0c36 0x31417e80250d26 0x6cc027808505fe 0x17e2012c681077a) (w 0xbfc01280cb00de 0x9e030859e804b 0x19e0478093097d 0x233a0d9c17b0975)) (q (w 0x12f2169c1e30f3e 0x85216dc091012a 0x3c217ec39d0736 0x6b40ed42ff82f6) (w 0x11f423341ad83b2 0x100605181d88737 0xc36186830508e5 0x1492231c03f02e9))))) (q (q (q (q (w 0xf7c186448183c6 0x1376185859089a3 0x5060ba814102ed 0x10e421a828304cd) (w 0xd34105834e8aa3 0xd3e34c80fe869b 0x158624883df0f31 0x15ce3ef8233104d)) (q (w 0xab22c1c4ab0ca1 0xd922c8c2330082 0x2043ef45bf8fa6 0x8cc3ef832f1056) (w 0xa9a33ac8270fbe 0x21ac414467b858a 0x1f7c3fd82a704be 0x15cc40d88270f16))) (q (q (w 0x19d417388270ff6 0x15ce32887df0f16 0xcb233ec4ed0a8d 0x1d3c4144689801e) (w 0x209c3fd878b04be 0x21343cd47398fbe 0xc7c3838739054e 0x15cc1d788270ff6)) (q (w 0x1e2c3ef867505ce 0x1d46457832c8e73 0x85441382c10e0d 0x1e2c3ef867505ce) (w 0x1d2c2b983af0ff6 0x1d4e39c87df104e 0x209c3a982250ea1 0x1c1a112c7390fbe)))) (q (q (q (w 0xb9c12f8215058a 0x15cc1d788270ff6 0x8943ef878b0cea 0x1f7c41387390e96) (w 0x7da2b9c047044b 0x5e409081e10f3e 0x205233ac17502ee 0x1ab431386750226)) (q (w 0x202404280a50142 0x1efc2fb82250ae6 0x922fbc2250ae6 0x15cc05280cb00f6) (w 0x89239cc2250d5a 0x1ce43c2821b00fa 0x1ce62fb85730e02 0xa1a3a8c3150659))) (q (q (w 0xa1e1b58367060e 0x20940a042418482 0x1f4008800f0f86 0x5e44674753844a) (w 0x17dc2b987528ecf 0x69a3b5c7390382 0x1df623c8473035e 0x189c33a81130d29)) (q (w 0x1dac06580850142 0x1dae39c8573044a 0x1e2e15688c70659 0x1e5611988550f86) (w 0x17dc2b98701044a 0x12823b5c76b0f0a 0x1d4c3b54799887e 0x15cc2fb87390382))))))))) (q (q (q (q (q (q (q (q (w 0x17de17684788ae7 0xbb423981af08f1 0x1dae0a4880c8e73 0xbb439c81a708f1) (w 0x188408986748f37 0x29405080c70d4e 0x15cc1d68225010a 0x1e5a3cfc8151012)) (q (w 0x89440a879f008e 0x15cc1d583ad0d9e 0x1ea608a81bc8f3f 0xab40ba845d0dd9) (w 0x32c03e8011001e 0x89402685730756 0x44c34847df8f3e 0xeac3f286230cea))) (q (q (w 0x29405080850ae6 0x8943cf804d0fbe 0x21541af87c28ceb 0x2943a986750466) (w 0x8943cf804d0fbe 0x13403e87948ceb 0x19d437b83ab0dc2 0x8943cf85730752)) (q (w 0x2154182832c809b 0xb2c2f143058466 0x19d60be87070ae7 0x1d4e21c88e30865) (w 0xaaa3cac2310819 0x852120c2af0482 0x115421b479f8456 0x3143e2821a8f87)))) (q (q (q (w 0x89406281cb044a 0x3140658224818b 0x72e096846a818b 0x15a23e2c50d02d1) (w 0x141e11885070f16 0x312282c50502d1 0x1812062c22500fa 0x5f43c5c5e301a6)) (q (w 0x10ac41185848fbf 0xf5c14c82970806 0x211c1768813052a 0x13443488090202) (w 0xf8c0268752852b 0x6f408c884705da 0x4ac14a42979012 0x20dc1af829710ce))) (q (q (w 0x20540de8119108e 0x13443486ad0da6 0x202411280cb014a 0xeb436d4295818a) (w 0xa6625586de852f 0x8c15880530bb9 0x2cc1e4817900a2 0x136c3d3816902de)) (q (w 0x20142908523098e 0x12ac40b838103ce 0xa5c3a988670256 0xd7c176833107c6) (w 0x46400988470d12 0x21a40de8101000a 0x2943538085009a 0x28414a83ad0c42))))) (q (q (q (q (w 0x89406288090196 0x89403e80c5102a 0x205400581bc8047 0x14601182250192) (w 0x1032059c1010379 0x233a062c00b001a 0x12402840c982fa 0x1f02011c2250046)) (q (w 0xd9a026c023009a 0x1032028c0a10732 0x1ec06542958022 0x71408085ae852f) (w 0xf2628684cb02d2 0xbc2290c07b0379 0xeac3834523860e 0x1a522c2c0230dda))) (q (q (w 0x894065807b0756 0x8c3df82250092 0x20943e182aa8b5f 0x1f0601187bf0b0a) (w 0x13409587df05a5 0x1e1405287e5010a 0xb4a3e1c2250046 0x1f0415581210cea)) (q (w 0x1f943e18705104a 0x16bc04280c7014a 0x13411283ab0e16 0x8c3df87850956) (w 0x5f42ef45af8b0a 0xaac09082cb05a6 0x1bc402688250f82 0x1efc2c284ab0b5e)))) (q (q (q (w 0x2943f280c7010a 0x31e0118785044a 0x1bac095883105a5 0x21405287e5018e) (w 0x12ac378804d044a 0x161401185af0f0a 0x12414b8690809b 0x16bc11287bf009a)) (q (w 0x8a441740238046 0x8c2578864809b 0x10d41418438818f 0xcc01c85d0844b) (w 0x190401785dc8507 0x87c14f42838506 0x16be01c875c8b0b 0x14223c2c1ed0c4d))) (q (q (w 0x224318450984c6 0x10d23dfc6b70ca2 0x87c15044498892 0x12a23e0c6db0e46) (w 0x1f7e0f187c39066 0x1f9609784bd0a01 0x1f9e0b9800b02e1 0x192c07f47ed826a)) (q (w 0x44c03a81be8ff7 0x201611a80148fff 0x502404c3df0819 0x10d209bc177026e) (w 0x1e0435d444d889a 0x205602380ca9027 0x205e1b983750c69 0x1ab4412c4af0d6d)))))) (q (q (q (q (q (w 0x20a62a5829c904f 0x20ae42380130ea1 0x20be1b5827d04d1 0x6fa40ac07d1029) (w 0x3406548318226 0xe0437e483380fa 0x1a3a40bc8170c4a 0xf5c34d4837843e)) (q (w 0x154609d85509073 0x20022e2c47b0b89 0x45c0ba4801902e 0x21360848462902f) (w 0x218e004800f02e9 0x135a200c1f30801 0xd62432c3bd0046 0x28c1b2486784aa))) (q (q (w 0x22be095842690d3 0x1d12458c3730c89 0x194245ac24b0486 0x6f40d348c7882e) (w 0x230446c848911ab 0x192c133820f0a82 0x8d411b80110026 0x122c46a48d987be)) (q (w 0x98c10a82eb08e6 0x8bc009801111b2 0x226a46ac3df0c96 0x68c09c87fb118e) (w 0xbba463c3df11aa 0x8dc117821504c6 0x192c46384790afa 0x112420e48c787be)))) (q (q (q (w 0x121c088889b01e6 0x10d417584730916 0x231c112822f042a 0x89413383df0c96) (w 0x99e11a83df118e 0x854177844b1181 0x5d409e444b87be 0x158408884530346)) (q (w 0x31421c849102ba 0x114e1ef857d041e 0x112c22984450ca1 0x192c11b889b080a) (w 0x1016133849107be 0x11cc24584870221 0x1942088c20f05d6 0x192c0888215090a))) (q (q (w 0x99c21c849102ba 0x14a088c40507be 0x5bc0b4828302f2 0x1016257864684cf) (w 0x852088c22f0221 0x158221cc447082a 0x122421c841d0412 0x68c08b813c888b)) (q (w 0x122c222444b88ea 0x57421787fb0896 0xf7c206811b0c96 0x12ea0aec1110e8a) (w 0xecc28544458a26 0x9fc142864104ce 0x192c20a82151192 0x75c1af86450ca2))))) (q (q (q (q (w 0x18e409e80c5000a 0x124409081010e8a 0x122c46081b102ba 0x112c0d784890c96) (w 0xf7c088840d01f2 0x4441ef840d022e 0x11d42be848e800b 0x126409c852702bb)) (q (w 0x103408d80050ff6 0x16088874507be 0x140d7c5830ca9 0x15f40d0863a800b) (w 0x194422484390ff6 0x1d14206811b0c96 0xf7c00284350222 0x44613282aa800b))) (q (q (w 0x18120d8c2490839 0x6da133c6010672 0xce432144398356 0x47408d81748897) (w 0xdb41b288008237 0x149e01c868e88a7 0x22ea1a1c34309b9 0xec42c544dd876a)) (q (w 0x162e04088308b07 0x1e1a246c3bb0919 0xebc3ac4639876a 0x192e3fe88c0875f) (w 0x17223c3c1fd1129 0x3ac3f245c98766 0x1fee00488808fcb 0x15723fec0e91019)))) (q (q (q (w 0xee42d9455d87d2 0xec61d8859c8b67 0xea2aac3b30aa9 0x6f201dc4b9099e) (w 0xdb41b244cf8226 0x1d141ef88848b3b 0x1b7c15b85f09063 0x173c15b86209103)) (q (w 0x225600481bc910b 0x22ee20481030839 0x148209ec13d0869 0x89422845218226) (w 0x160c37148c1886a 0x1bc2463c7090de6 0x10aa464c6ef08fa 0x147c15648d584aa))) (q (q (w 0x1e40dc451f82ea 0x237e16c846691b3 0x1c7a1cec39d10a5 0x238e07f871b08fa) (w 0x3fa477c3ef01fd 0x11f439648f1833e 0x2a40ec48f58e5e 0x23fe02588fe9203)) (q (w 0xd9a481c13b0fcd 0x23c40dc49058146 0x220a483c00f021a 0x90c42448838982) (w 0x2252424c329065e 0x57c21a48958016 0x93c1b5415f9182 0x242608a81b69183))))))) (q (q (q (q (q (q (w 0x23c22cec2d10b39 0x242e0dc81bd021e 0x128a486c5b90a49 0xe2c2db83570b8a) (w 0x14922e2c7590ebe 0x193a3d2c3c30f4a 0x21f2002c653000a 0x12bc01148a7914e)) (q (w 0x1d642a782a0921f 0x244e30480fe9223 0x1bca48ac0890c49 0x245248bc6d304aa) (w 0x25c30a4915812e 0x1dec31c4919811a 0x1c0407f477b82d6 0x1dee017877a9237))) (q (q (w 0x1dea3e2c7c50951 0x21241b2477b8256 0x1daa13ec2ed04fa 0x24760b681690036) (w 0x5a2226c1390899 0x117a48fc1d90242 0x115c0af49218596 0x241c0de415f886a)) (q (w 0x248e01c86d288af 0x11da463c565118d 0x233c3784925834a 0x24a60848174924f) (w 0x190a495c4af0dd9 0x8c3af492d805e 0x9dc461492b9256 0x3c4278853d07ba)))) (q (q (q (w 0x1d643d383c50976 0x220e441833d0676 0x1b9435f833b067a 0x1bc425786e30cbe) (w 0x135a461c90f0956 0x24be25786e3121e 0x13c424b847d07b9 0xde4498c4bb0aba)) (q (w 0x1d04461892f06fa 0x1b9435f817b0f7a 0x12bc371890f0cbe 0x2482461c4ab0de2) (w 0x5cc155851f085e 0x237228fc2cb008a 0x240c35448dd88fa 0x240e25586f103c6))) (q (q (w 0x128c252815111b9 0x124c0a884a0925f 0x24bc1be853d01e2 0xcf419d88910fb2) (w 0x243c32f86e50d7e 0x19dc48186f10dc6 0x1bac25581791186 0x14f2499c6ed095e)) (q (w 0xad429a493586f2 0x147c23e86cf07ba 0x5fc0a885df0942 0xdf41bc89310eca) (w 0x1ef43ec8741125e 0x197c37286bf1122 0x1bc425786e3121e 0x5e446186771206))))) (q (q (q (q (w 0x1bb449986eb0956 0x243c48187ce87bb 0x147e37586ed07ba 0x57c09d887b0d51) (w 0x243c37583d50a3e 0xf7437684ab0de2 0x7dc0f5888282bf 0x1b9435f84a90a62)) (q (w 0x12ac378890f0cbe 0x1b8c19e833b07ba 0x247a28fc6ed095e 0x125c37083f90146) (w 0x7ac35488dd0ace 0x188c0fb81dd03c6 0x14c43a0851f0d0a 0x228425487bd098e))) (q (q (w 0x197c372815f0cee 0x1bc425786e3121e 0x57e1ee86ed0956 0x23221eec0db0c01) (w 0x249a28fc47b10fa 0x236c35445358956 0x14d634885351107 0x5443ef80270391)) (q (w 0x44c0b848c38842 0x4ac15d818091bb 0x13b407885110a7a 0xf1c0cb87df028e) (w 0x120c249837d08ea 0x230c25084a508f6 0x1e9c25484cb07aa 0x7d444887d90eb2)))) (q (q (q (w 0x14c429a86911106 0x243c37186f10952 0x1afc37684af0956 0xf5c377865f0dca) (w 0x6c099415f82be 0xdf41bc853e8303 0x5a40c0816c8a23 0x14d61b986e08303)) (q (w 0x24d2441c33d110d 0x24ac294488786fa 0x46403a81bc9187 0x1b942da81f69207) (w 0xf642c088c30cbe 0xa543d4458182be 0x19dc3488295822a 0x6cc0af86e907aa))) (q (q (w 0xf64278865f0dca 0x5d22c0c58102be 0xf5408a840d001a 0x222248fc15f0dd2) (w 0x247c3484927822e 0xf6c27881b30cee 0x57c32f86e508fa 0x242434843db82f2)) (q (w 0x24ae11f8496923f 0x188c0be80d90bbd 0x65c48f86770702 0x128425184210fbe) (w 0x243c2c0815f0dd2 0x1b8c30088cf07b6 0x1aa40f186ed095e 0x1bb448785b91186)))))) (q (q (q (q (q (w 0x247e43187a88b73 0x221c19e892b078d 0x15c42d585b70946 0x247c33b82ff0ebe) (w 0x7dc0bc83db0d22 0x1bb4257890f0dc6 0x1ba432f86e50d7e 0x12c21edc8c302be)) (q (w 0x7b4311849907ba 0x116c48f43dd87b6 0x57c37483d50f42 0x5a608281689187) (w 0x7642e180a30a69 0x14340b481210842 0x13d446186770952 0x1b8c348851f0976))) (q (q (w 0x1b941ee84af121e 0x188c24c83d50cbe 0xf6c0ee81eb03da 0x7d40af85810b72) (w 0x12ac376415f87b6 0x22ea0afc15f0de2 0x46a1edc4090236 0x45420688bb001a)) (q (w 0x18c3c3411b8f42 0x12ec27a816887bb 0x1086222819a82d3 0x109a222c0411005) (w 0x243c43d451f8b26 0x14d637684ab0de2 0x11a40f580650841 0x2244294812d03ee)))) (q (q (q (w 0x197c37288d10ebe 0x502210c90f02be 0x14d435445818096 0x16e646d86908a6b) (w 0x108437847a18a6a 0x232437785350382 0x108637684ab0f42 0x1cf4175881b1159)) (q (w 0xdb41b986e104ca 0x1bc425786e30dce 0x44c0ba45358956 0x1e82461c04b0f43) (w 0x5e434887a1912a 0x1d8426b46918842 0x8823b0c75f0b6e 0x103c22083fd0402))) (q (q (w 0x130449085330b36 0x14d4252843b0366 0x57c32f86e50dd2 0x5ec0bc84ab0de2) (w 0x1bac376817d0bbe 0x78c1658445051a 0x16dc33b817d0bbe 0x1a4445085890ebe)) (q (w 0x1bc4354890f0842 0x1d82100c6ed0956 0x15c444184c10a22 0x8412c42218ebe) (w 0x804095842b0392 0x1b3c2a2837306fa 0x164c11081b30ec2 0x1afc25488a10996))))) (q (q (q (q (w 0x243c0af865f0dca 0x1aa40f184af0dc6 0x19dc0bd84ab0de2 0x80637684210d22) (w 0xde41c385590365 0x2244486812d06e6 0x19dc10086ef1192 0x1b9435481e30d22)) (q (w 0x1b8c487815f0cbe 0x1bb425586f1095e 0x11062dc82018842 0xb4437088690c45) (w 0x24341b683730702 0x804487815f11a2 0x1bbc46484af0dc6 0x1bb425586f10882))) (q (q (w 0x23720afc42103ea 0x24c25942018312 0x110613285bc8843 0x10da222c4ed0b2d) (w 0xbba276c44704c6 0x108229ac4790afa 0xcf41e04421811e 0x15161b984a28783)) (q (w 0xf622bec12b0f85 0xd425e44f189e2 0x166e09581c48b2f 0x9e0e480270389) (w 0x10aa2dcc8bf0885 0x197e1eb88911046 0xbfa33bc0390c71 0xce41e146918b2e)))) (q (q (q (w 0x12e426a809c8dc7 0x1ba60258816813b 0x5da3e1c8810fc5 0x221447e48178096) (w 0xe0444088fc917f 0x75a371c6e3117e 0x1b4245fc0b9016e 0xdcc2e548c9856e)) (q (w 0x4d40c181728b97 0x60e293863a82e7 0x5d209cc1390891 0xd5a0c3c187020e) (w 0x96a293c38b0626 0x63c07f425b84e2 0x149c3ad418d831a 0x175a0c7c4d70eb2))) (q (q (w 0x23760fb852782fa 0x115a1c8c42f0721 0xdcc2f048fd80ea 0x22c432a49218be2) (w 0xcfe15b833e9163 0xdee1bf837b0a7d 0x7f436085550d8d 0x63e04b818e86ff)) (q (w 0x1472224c1210891 0x43c21c492f832e 0x13240b38638821f 0x78c3ac887b113e) (w 0xfa424b4439812e 0x2cc0b643e987da 0x128c13b88508167 0x9bc1ac449f893e)))))))) (q (q (q (q (q (q (q (w 0xdc444887e30fd6 0x10408c880490a3 0x1a2a402c01700ea 0x5f43bd4931812e) (w 0x14dc2a982bc8ef7 0x1b6269806c8a6f 0x134e0d984f50209 0x18c25c84d50135)) (q (w 0xf0615a83c08137 0xb7e1ac82df06ad 0x100a26ac2d910e9 0x4ac46a4403843e) (w 0x1c5436487688aa7 0xb5440547698cd2 0x73609581cc9267 0x24d635b812b0e4d))) (q (q (w 0x24de35d86390ca9 0x18f21b4c24f06d1 0x173249cc6a70072 0xf142ff893b856e) (w 0x18841c086de927b 0x24f41b98612927f 0x250e13287529283 0x192a422c8450379)) (q (w 0x25043014945861a 0x24de49b86fc9283 0x251e35d80970df9 0xbc2f080970bb1) (w 0xd424a4c0c3017e 0x4ac395494b841e 0x6c4156494d8d76 0x254600981bc929f)))) (q (q (q (w 0x101a087c0f5021d 0xadc414440787e2 0x8c419648298ae2 0x255603c81bc92a7) (w 0x3fa3cec79d02d5 0xedc2c249578c56 0x16160cf88a6876f 0x1662441c3ad1105)) (q (w 0xfac222459987d6 0x16e61f585b8888b 0x24422d7c3bb0b5d 0xee447248a78766) (w 0xeae1d586e291cb 0x219a1d6c3ad0781 0xea42e543c18766 0xb7e1d982de8753))) (q (q (w 0x1f1a2e5c2b70539 0x20bc1788307041e 0x1fc052882a85e3 0x1fec00687508dc7) (w 0x1c2c400890c8ea3 0x45445d47c78e12 0x1aa419c86ac9057 0x219e00088e88d53)) (q (w 0x23a638583390de1 0x1caa41ac2171069 0xcc443c491187ae 0x13ac27b810492b3) (w 0xfac45744eb81da 0x5bc0a684eb07ce 0x4ac3c681cd0392 0x13943db8823098e))))) (q (q (q (q (w 0x193a0a6c09709c2 0xce448d41cd8f1e 0xce438344e589ce 0x4d407f44e78dda) (w 0x13de2c2815c89d7 0x1e3e1b9888f0a89 0x7da447c1a50a69 0xca40af45058a0a)) (q (w 0x183a48dc3310672 0xe641b2495b81a6 0x257e06c860e92bb 0xe2c26b895906ad) (w 0x25663ad80690eb2 0x11b24b0c4ab1161 0x1cc24b1c0ed01de 0x12ac27b49658956))) (q (q (w 0x6940ed813b07c2 0x259e06685fe89ef 0xdcc3f18493093d 0xcf419d875f0b6e) (w 0x25ae06c85e092d3 0x167a4b6c81b054d 0x23242f0496f828e 0x193c1e086409193)) (q (w 0x25ce1eb88d492e3 0x8a499c2dd1265 0x344056497581ae 0x166a056c0230156) (w 0x14a40df851b032e 0x4ac28281f70202 0x99414388708203 0x8c25788608a0b)))) (q (q (q (w 0x8c1e981108a37 0x1adc3bf81008b37 0x29448788730e4e 0x166c0a1889d0196) (w 0x32c05280d112ea 0x8c03d851b0092 0x99412041018a42 0xee448786508287)) (q (w 0xf8a080c10102be 0x99440f8753046a 0x166e08c88888a37 0xee60af83b90ca1) (w 0x214a3c4c1a50f11 0x1602430c0230e2e 0xeec36d45818226 0x20426743bb8ca2))) (q (q (w 0x213c1e8802290e7 0x4060808081037a 0x3cc0dd890b0355 0xf461f8841d01ea) (w 0x1be2063c101018d 0x4041dac651076a 0x1e5c46d80ac883b 0x2b606381010092)) (q (w 0x40437c83b30db5 0x2152056c41d015a 0x2162182c30505e6 0x204182802301aa) (w 0x2b420e8101018e 0xa9a056c023095e 0x6541b040c7863e 0x65625783b88203)))))) (q (q (q (q (q (w 0x2042153c4070935 0x12bc1dd431f85a2 0x97c42943b38046 0xd821ddc0230e2e) (w 0xecc48783bb018e 0x31c3a583b2818f 0xa8a063c023032a 0x218408082e70e2e)) (q (w 0xecc06382bf058e 0xb1c1dc41018046 0x4041d98023018e 0x31c48783b4818f) (w 0x4061308852818f 0x31e01183cf018d 0x8c06380d50bf1 0x1e7c3994023815a))) (q (q (w 0x31e1448432815b 0x193a0cac00d0e91 0x98632286410aaa 0xa26011809706ad) (w 0x1e5a15fc0310be1 0x8c1e24361832a 0x8c1e2870a8767 0xee604b8958876b)) (q (w 0xeee011892f0b89 0xe82203c02310f5 0xe9220ec2090416 0xf1224dc4af12ce) (w 0x8c15b80331052 0x1d2616885548b8b 0x12bc1d280b71029 0x17942ed82208f2f)))) (q (q (q (w 0x8c0f185e30ba6 0x101c0be817b019e 0x12bc1d2879700aa 0xed2110c0230936) (w 0x1e9c067870b1102 0x12bc1d2836d0eb2 0xeea110c0230442 0x8c3b043b5812e)) (q (w 0xadc3d6848c8937 0xa4426e47618046 0x1e443c88748f2f 0x193c2fa863b04aa) (w 0x78c1da86470c82 0x1ed40e4407986da 0x9423cfc0970512 0x1e9c04c8483075a))) (q (q (w 0x1d641dd83a910ea 0x191c32486370c82 0x48401181e30f3e 0xe841458281086e) (w 0x1e445482d1060e 0x1e6257822106da 0x1e437981e30935 0x24da03cc4af06da)) (q (w 0x1f8c27487eb0f2e 0x1bf40e084a91122 0x1c2c1b680230caa 0x1e411086df095e) (w 0x26612a872680f3 0x1a7c06880ab06c1 0x78c1dd80970ca2 0x8860e0807906da))))) (q (q (q (q (w 0x1944128c0cd0c1d 0xe940f183bb012e 0x88603c836d0442 0xd8607e83ef02b9) (w 0x88611080790df1 0x1cba1ddc0230fc5 0xf3403cc0790442 0xf3643287068443)) (q (w 0x191a205c30b0815 0x102c2b381e3076a 0x1bca1dac33106da 0xdb41da840b89ae) (w 0x1e420e83a50662 0x192a1dac0230442 0x120e39583e10e92 0x1e438583311115))) (q (q (w 0x1e60118221076a 0x21aa110c36d10c9 0x12b403c43b5845a 0x1d7e011875e8e93) (w 0x1e23cbc5550c19 0xadc4b5479f8956 0xdb43d6c7e30c06 0x62c0ba47b58046)) (q (w 0x16c402c859e902b 0x13643f581470162 0x224428e889f0f9e 0x1bfc313808d03c2) (w 0x8c230836d0e92 0x1e41cf874c80b3 0x1d24379405980b2 0x12ac318405980b2)))) (q (q (q (w 0xb4444887eb0b62 0x2c6011836d1152 0x1be21cfc2090745 0x2c603c80b10956) (w 0x1e405884ab04a1 0x194401183b88747 0x1ed436843b98956 0xe8c03c836d0772)) (q (w 0x22aa02cc0590162 0x1a2408140798102 0xcc41b683cc8163 0x16602c83cb0f3e) (w 0x1f3a1d1c0230785 0xf3c1d243b98046 0xf0e427885a874b 0x176435682550b89))) (q (q (w 0x8c35386b500aa 0x107418583508797 0x12bc06684ff079b 0xcfc356441d874a) (w 0x1366353863d0bb2 0x392275c1a309d5 0x1fbc07f44ff9196 0x75c09a81a3046e)) (q (w 0x12bc27f45c583b2 0xb443cb44ff883a 0x13fc06c88a90bfe 0x1a4a27fc3a506da) (w 0x16427f86ab11ae 0x13fe1d280b70172 0x2e402c85c509b1 0xf3406c8211016e))))))) (q (q (q (q (q (q (w 0xe94257830b0742 0xdb4205841d09fe 0x8c27f84af0662 0x142e011850a89b3) (w 0x5ac0be85670bc5 0xf2c28581d90242 0x8c02a833106da 0x136402a82830816)) (q (w 0x13fc19883cd01b2 0x2dc05c805906da 0x8c20e83a5095e 0x1aec46b86a28797) (w 0x16405c80b70796 0x6404d43cb874a 0x1ec414e83550782 0xadc1e285710a96))) (q (q (w 0x1fa204dc02304aa 0x2441e043558046 0xcf41c582b30f0e 0xebc3f185550676) (w 0x17421e2c0230ace 0x193c31f86370136 0x17ac2f283c4879b 0x1a5434783cd067e)) (q (w 0x13ac0eb433f8622 0xcec1ee43c583b2 0xf7608b8462879b 0xcfe011833f0f85) (w 0x155415082d10655 0x1e1a195c02304aa 0x1c444b4440b8676 0xcc43d580690656)))) (q (q (q (w 0x135c45085af06fe 0x1ad2195c0230072 0xdb41bfc6a70aaa 0x11c0c48928883b) (w 0x2e604f80b9078a 0xcfc0d1818d1099 0x77427b81d7078a 0x19044ac849b010a)) (q (w 0x2bc23086d30dbe 0x155438244638046 0xcfc06c879689b3 0x118c26c80af08c2) (w 0xe84108841d0172 0xb4402c84af074a 0xf2c1f085790c96 0xb4420e88db06da))) (q (q (w 0xf842bc80590c96 0x1e5c2ff40b98796 0xcac241433f819a 0xb44130868f09b2) (w 0x8c02a83e10c96 0x236c32582d1067e 0x2e41bf84af07c2 0x1641b6864b05a2)) (q (w 0xf2c1f08579074a 0x12bc3d686f28173 0x2e4368802306da 0xf3c25840b9874a) (w 0xcc2f640b98172 0x8c04c82a08657 0xcfe06d85fa8133 0x135a1bfc059074a))))) (q (q (q (q (w 0x1aec35286af12d2 0x1ab420f802306da 0xdfe1bf80590172 0xc2e183830b1151) (w 0xd841ce807905f9 0xdfc1d2867f034a 0xd5c042882085fb 0xdb445482d108e2)) (q (w 0xd5e01188910fd6 0xcc435185670d29 0xa2c140843306ae 0xdfc1d2830b0742) (w 0x249205cc0b905fa 0xe92145c307061e 0x2e417ec1a5117e 0xbf434980b986fe))) (q (q (w 0x2e605c80590d56 0x1e0405c42fd895a 0x8c3de405980b2 0xc3e32b80b8860f) (w 0xd521abc0230711 0x2041e1435584aa 0xbf41cf88d906a2 0xc3c02c828b034a)) (q (w 0x7cc05b88d68517 0x2e418780590516 0x2de01180be80b3 0xc5a05cc0230185) (w 0x8c1e340bf8046 0x30601180c08187 0xc6a145c02306b1 0x8c18e42fd8046)))) (q (q (q (w 0xc5e0118318861f 0xa7218cc02306b5 0x8c14f429d8046 0xa8601182a0853f) (w 0x1fd218dc0230eb9 0x8c254431d8046 0xd66011889086a3 0x22821adc0230eb1)) (q (w 0x8c45243618046 0xe26011841286ff 0x113a1cec0230eb5 0x8c02a439f8046) (w 0x88e011822280ab 0x1d921d0c0230f81 0x8c3ef43a58046 0xf1e01186848787))) (q (q (w 0x23421e5c0230b61 0x8c24e43cf8046 0x107601185c28827 0x1472227c0231219) (w 0x8c2be44638046 0x1276011865e8907 0x63a254c0230f89 0x8c428418f8046)) (q (w 0x1366011889e89af 0x1a0a275c0231279 0x8c21c44f78046 0x13fe011879c8873) (w 0x172a285c0230f8d 0x8c4a4451d8046 0x15b6011856c8a97 0x224a2bec0231281)))))) (q (q (q (q (q (w 0x8c3d245b18046 0x1716011878e8b87 0x1eca2e5c0231119 0xe2c1ad40238046) (w 0x1a0e2b282fc8cbf 0x2e2342c92d0bbd 0x243a847498062 0xa7e41a829e8e9b)) (q (w 0xeca33cc0810cf1 0x3023a8c2b306e2 0x15c406147598112 0x18c40544df89be) (w 0x7c3b5475b85f6 0x2e4060816b00b6 0x14c40fb84e90a1a 0x2ce28680b28ebb))) (q (q (w 0xd623b2c4e906a1 0x5e41dc476b8fb2 0xdfe095837e8f0f 0x21c23c7c1dd0771) (w 0x1b8a123c2470486 0x45420646e391b6 0x1f437181bc881b 0xd5e16c83568dc7)) (q (w 0xc623cbc5650761 0xc0c18c479d85b2 0x1e7e2ca84428607 0x1e960a9814b0391) (w 0xc0e04b83030c71 0xc1a3d6c02f0181 0x8741fe47b18b4a 0x1ed62b2835a8f67)))) (q (q (q (w 0xc3a3dec0db0c41 0x1324060430f8f6a 0xd623e0c03906b6 0x3bc21541cb8396) (w 0x1eac1b047c381d6 0x190c34280c08f8b 0x1f3e1b983a28f8f 0xd823efc0390181)) (q (w 0xdcc1dd47e38b26 0xbe400e880a8fd3 0x135c1e584dd00be 0xd6c26480c10716) (w 0x219411e8089073a 0x49c40643cb8776 0x132406081c90036 0x13761ac87b706b6))) (q (q (w 0xcce19983370a7d 0xd6a3fac3810775 0x202e10f86838d06 0x12ea20ec47d0839) (w 0x23da406c1f702fe 0x90e15582ad0486 0x208626780750c1d 0x1a4a3f1c7e30855)) (q (w 0x25c35b48298762 0x9ec22248358df2 0x1d963b28638909b 0x1e3406084210365) (w 0x1e361a884e90a1a 0x17ba427c1511099 0xe64482485181be 0x1cde132873690b3))))) (q (q (q (q (w 0xa8205bc757016d 0x93c43647578072 0x21ae0cb846290c3 0x61407f486d8372) (w 0x67c100817110f3 0x1fe63fc870290f7 0x1ebe0fb87af0a89 0x1f2c432859d062d)) (q (w 0xa14014459d860e 0x222642083b88053 0x1952445c8b10c8d 0x223635d86350eb2) (w 0x21b2448c37306a9 0xdcc0c7486d80d2 0xa5e0248296831f 0x15de15185771171))) (q (q (w 0xab2425c84b0379 0x22ca449c2af04fe 0xbc2e6489d8026 0xa2423285448b9b) (w 0x1edc3f587d9038e 0xdcc31c809709c2 0x1196436839c8513 0x216a436c2d1017d)) (q (w 0x6e244fc0130022 0x7443f348a1834a 0x229619c83a283a3 0x16fa455c3390185) (w 0x9122dfc20b05ce 0x8241da424583e6 0x16fe10985be876b 0x1d6a098c0eb0261)))) (q (q (q (w 0x7f4499475b83fa 0xed610683b49167 0x26a125c24b07a1 0x1cec060409b86aa) (w 0x24a21aac02f02fa 0xc08f43d18096 0x474025894e8e77 0x47611a87910dd2)) (q (w 0x189a0f2c1e50f31 0xafc32a408d811a 0x184c3fa85f2857f 0x184c1b986028f33) (w 0x25c35348b98766 0xeea45fc6410da2 0xdd41e548cb856e 0x137e26f80c08797))) (q (w 0x1b7a468c9230c8d 0xe436d48d786e6 0x1aea482c65111ef 0x1fce3f9861d03da) (w 0x248246bc8d70da1 0x90b81b2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(2,1040418382992457758),(17,3579082731499056414794),(18,1491103),(19,94904883147790148037869610),(20,111611974221965),(29,193138595101796551330933891082),(38,132505044328590),(40,1139531115805270173),(42,1425454),(43,12215115933),(44,1094496220117393614),(51,15089733922307694649371),(54,215510050594834),(57,8412683683694915084441),(60,118761685852343),(65,12215115921),(70,8264843959346414444571),(76,100954161428869262558674958),(77,17780392065163277217908578819422519313),(78,222849156487367541195838472202),(86,601708682971479263127449272524),(88,8523413694331284431046),(89,15975704609030874193934),(91,194065882890262),(92,157232243326990),(95,1540279456911474758),(96,157232243359758),(97,193520556769360),(98,15503999119),(99,1058470171273437386),(100,1441220604195102737),(120,222108060057634),(128,71032804631086303169601739),(129,127008761258150),(130,19730841639),(135,1089998115900416169),(136,1058466322915647630),(141,1080990919330029743),(142,131956899176623),(146,3948053628023619280914),(150,3416435),(151,10994520702001000833034),(152,3911160128880882573322),(153,10994736881380184383498),(155,837765749569536142),(156,1085496717980688557),(158,8707921672960638042284),(160,1053944579131490446),(161,8670996655768945770638),(166,710609925079028620164107329550),(167,3166841946426044148032764345845681046144917530),(170,8356662271940812681817596153290781),(172,1053945129088696474),(174,1135040711928217778),(175,1753174),(180,747746615026334872448526532642),(185,842269349196734606),(192,747805852612901954708832616486),(193,927841589400035343),(195,824254950418817166),(198,1085492866602901649),(199,4612122917624860860447),(201,131953275027600),(202,14497276047),(205,168229171781650),(206,168232929878034),(214,102816485294234),(215,10604216350),(216,131957033410728),(217,1747451634289860642),(229,63779392602162),(230,747786512751789650465547075598),(232,851283145722814619),(242,14020088509751536082989),(256,1085468127255675049),(259,14794739153262386675778),(268,7626473243893440432978681079103554),(269,1026938926433222798),(272,14831853656),(273,846849518089030855946956030024),(274,129207784546474),(288,8412701699742960402574),(289,8412710712440176369806),(290,1139531114798792861),(291,1058466323519627465),(293,599235523160524119973526028438),(294,72846304000435343800713352),(296,16107430045),(299,1099011915513651410),(300,12175256455500821782538),(301,32039965665507388009103370),(302,12175328519691929477130),(304,70730204155700334916419614),(307,123159664853081),(316,16174727292),(318,8966144560948835467414),(321,927828394320977935),(323,8412701700842472407194),(324,309519770017737200168606097422),(325,1558296054712582170),(327,2515266406971510306941989988876316),(330,127008761110703),(331,113811735699610),(332,132504976588878),(333,138554908508349),(334,1504246261309063182),(335,100953275899579284265820174),(336,1504245711217672206),(337,1026944424327389391),(339,1080990919330308294),(351,9297870661063897899023),(361,562982392235900954),(365,14942272563556993196059),(367,7017998479299053705295269300813850),(368,12470404365078758055954),(369,76171292811814382176207058),(370,12470512453668838203410),(376,8929278094399113904282),(382,1540279456911376406),(383,1819509228327788578),(385,3357676757270472679438),(386,1089990971021189270),(387,420),(388,1103511116020621519),(389,14832820437),(390,133605831155925),(391,47834259308566),(394,133055538471123),(395,1540279456911474710),(396,1558295504352788506),(397,2080555022),(398,8389001245),(399,1666447868993364018),(403,1040450275608510671),(405,1080943080708104207),(409,123314123386405015691821122),(415,123707541659706),(417,8412728729038447386839),(419,1026944424662892697),(420,3579064710499651502097),(421,123159866687693),(422,123159866687640),(423,100067639132328),(424,432),(426,270241818246070289),(427,517964540790104090),(428,416),(429,428),(432,424),(436,990912328638873675),(445,123314123386407213708361757),(447,481917599077490714),(450,2028478672963555933725056765018140),(451,916177787583101432530488442964),(452,846853145309220565352855535686),(453,3514715),(456,130305953980587),(458,1139539913039519898),(461,1666400589322141778),(462,2080587798),(463,1504253408134668358),(464,100954161410918086504693774),(465,193520556802136),(466,6510280784),(467,1094495120471548054),(468,563013731606028348),(469,106394770212927811797917783),(470,1585320401323024457),(471,28723388447),(472,12618090910408166268998),(473,193520556802128),(474,14430052505),(475,12322888959833724805134),(476,491568),(477,6510313552),(479,1630361895557636173),(480,12765628834750780792858),(481,68723436568618),(482,73450656103665879947215002),(483,563003285641232413),(484,130872971751863002314694698),(485,247617327665806401165731291165),(486,2312442312143882537840047045541915),(487,63779392733266),(488,113811266068649),(492,194620672491619),(493,8855477611151066710158),(494,127005405601937),(496,15705358563),(497,16242229475),(498,16242262243),(500,25233760344),(512,1139531114798727325),(513,13208332681419566997542),(514,132501755133982),(515,8389091376),(517,2312442312143882537840047045541906),(518,1040455772025577647),(521,522474737889902672),(524,131957033582792),(525,128108541313192),(526,68727195140188),(528,14351864159359312584731),(540,562999985160183839),(544,1085496717913841871),(545,1639378441399271468),(546,490950638600290338),(548,1085496717980573739),(549,963857188186169374),(550,1139539913509134509),(551,68727195009084),(552,1135039063399170220),(553,9298167934925336166493),(555,1026923531660001430),(561,32989308665882),(562,824191721117311002),(567,9335115471769533120691),(576,1711436585595797563),(577,481918149437308975),(578,1085496717980950733),(582,1288072926217846801),(583,138554908508340),(584,1094504467595583690),(586,1139544311555875029),(589,68725987049532),(590,517972787932512298),(591,63140865388218089759925032312006836290),(596,26391433527334),(601,1751936541212688394),(602,114363102060686),(603,1769950939722170378),(604,1787965338231652362),(605,213311967035426),(606,1823994135250616330),(607,1842008533760098314),(608,224856839127074),(609,1094495120404332698),(610,3449191),(611,3481903),(612,3514655),(613,3547451),(614,1418702609883824188),(615,12282355862),(616,1094503917571219669),(617,3763586177940674895906),(618,4612203985716957077578),(619,53332421484570),(620,32989308600346),(621,3514653),(622,2170465435548075710078634034413586),(623,3579064711049407315982),(625,2810143),(626,8265105214309727010905),(627,131956429471833),(628,3547423),(629,12987435652987310841948),(630,1085496717511073962),(631,127008023134391),(632,213862125977699),(633,1094504467595583658),(634,3186983),(635,3959816221),(636,133605361385687),(638,3186987),(639,1771099123350428139534),(641,3350827),(642,71032804604059206840533146),(643,8523422700980246069390),(644,1058469622188712090),(645,76171255868779487197659196),(646,3547439),(647,3689569516415371984912),(648,123315045737123898500644930),(649,3186995),(652,3350835),(653,73148683042801838890270862),(654,12322861933837510909966),(655,1914089222441812010),(656,12282355871),(657,133055739773139),(658,1711436585595797564),(659,100065222205487),(664,3547457),(665,3187015),(666,1094498968896454834),(667,247613398288011824690650169360),(668,3285329),(669,3318099),(670,14942313105852063088706),(671,15052993570294320398402),(672,1040451374918820039),(673,252563344724350999822212415498),(674,14020088509750865256508),(676,1139539913509396685),(677,86446239720610822038478870),(678,206723823337560),(679,3514703),(680,8670987648019868377263),(681,109411734719758510718410799),(682,481935743771099215),(684,3187027),(686,31738103172507354574192674),(688,76171292834334579537576138),(689,1288079525166702614),(690,3514711),(691,68725987041368),(692,1040449725517127830),(693,12282306713),(694,1585335794821431325),(695,120410483581133),(697,8892339564757392293904),(699,8670996659067816632462),(700,133605831188693),(702,106394770266998495654314081),(704,1053956124741918895),(705,12618090910408166268950),(706,8966135536155247419546),(707,12765709902292852490266),(708,3481959),(709,118209782366383),(710,127558852665527),(712,118211460325521),(713,3481963),(715,122406174417886809864421391),(716,32947139672586426409041964),(717,127008761307319),(718,8080367511959618904086),(719,513465336524537874),(720,3383667),(721,11142315338119445266446),(722,3449203),(723,127008090284182),(724,123615875086320927760375818),(726,3579064711052628934726),(727,43433863667734),(728,68725987016733),(729,1012721393541574235948121702410),(730,1842040973782655010),(732,558506282278289442),(733,1526756559844163594),(734,132506252337354),(735,1139531116678127770),(736,1089973926376063130),(737,4612203985717024194620),(738,4612208489316584456252),(739,12282150963),(740,4243215057748501389391),(741,50031738740758),(742,684626311351885839),(746,73451099037217024275710150),(763,1094498968963571890),(796,1288079525166702606),(805,1135040711928479954),(811,2072758),(815,347),(824,1491068),(826,8265082711149895884847),(827,10551947481162623344671),(828,118761685901495),(829,1085481323207401670),(830,181975885643810),(831,1843382),(832,1491040),(833,48384350666774),(834,7895918111459421577231),(836,118761685827751),(840,247607956941092303461008162831),(852,1008923976758140986),(881,968376736504078491),(884,127007485984943),(921,1094495120471548102),(922,125359158403281),(923,1058466322848489614),(924,1094498968963571893),(925,1044931881915957399),(926,1058466873409683663),(927,130306826453197),(928,3449209),(929,8264979067335235330075),(930,1094503917638443206),(931,16980508768),(932,1288072926217814033),(933,118761685909711),(934,133055538454671),(935,1026940026482163865),(936,1585320401255915597),(937,1058470170803519662),(938,1585320401054597151),(939,12322780866295170981919),(940,1288061931101593614),(941,247616118444883924500303011850),(942,1072086299601816100144589037582),(943,413),(944,3579082724898160984081),(945,120960977158219),(946,50031738740750),(947,175933739737147),(948,1080910095158149164),(949,381),(950,1094495670428688586),(951,1026940026280878283),(952,8412692695292820635790),(953,1058448728514674830),(954,1058459724436398255),(955,1094478076094898346),(956,1080983767806124125),(957,3948013091778682150929),(958,1094498968359354550),(959,131951864815675),(960,16980066362),(961,108205613165563492789141574),(962,1008892086827352125),(963,1450044),(964,1094501715594895529),(965,123155973406736),(966,264949393987797700506261118990),(967,1548336),(968,127558852591791),(969,1013423728900579470),(970,1040455773166624934),(971,15827824379233628250182),(972,1134992878205673552),(973,8966135553749580988598),(974,12765664862997775466522),(975,1747464832456163372),(976,12282364079),(977,132506184548448),(978,1414190210337841178),(979,3514721),(980,127005875363990),(981,3481935),(982,1288055334031802385),(983,4612208489316584226864),(984,371),(985,13208337187768711700553),(986,343),(987,3416379),(988,8412728729038447321295),(989,1040449725382910154),(990,1013423176124317724),(991,1080966175754780699),(992,43433863667738),(993,199018785882147),(994,335),(995,86446092020557445413068826),(996,199018786103370),(997,3449175),(998,3383639),(999,1585335794821455960),(1000,1040432131183337622),(1001,1139536064883155144),(1002,123159665098841),(1003,2892119),(1004,3416445),(1005,14315123807345938333762),(1006,1135006073687965820),(1007,1288072927291629594),(1008,16309330098),(1009,58830449360938),(1010,19949416053143706691321866),(1011,11812593834),(1012,68725987041360),(1013,3416411),(1014,102816149790893),(1015,1085494517078286505),(1016,1040432130981970062),(1017,138550948626493),(1018,68725986951197),(1019,13356163238),(1020,8634112177563386011744),(1021,14430126223),(1022,3689646076509189980170),(1023,100617260753049),(1024,1135030266030686301),(1025,127007553347726),(1026,1040445325658235025),(1027,118211393175694),(1028,1094503917571063974),(1029,463919145969901590),(1030,14316114608058978811921),(1031,100616455241779),(1032,1666400589322010674),(1033,12483264570),(1034,1085463728604979342),(1035,113811198918822),(1036,990912328639144095),(1037,1085492868750647503),(1038,76171182131347190535807180),(1039,1058466322848465038),(1040,16107626671),(1041,3416427),(1042,15101018170),(1043,12483035194),(1044,103371201177185291808202822),(1045,8855477611151603654824),(1046,9335079442422691348680),(1047,1053962723422486682),(1048,133606435258599),(1049,118210855952538),(1050,1080983769818849307),(1051,927841585709375559),(1052,1035927977571737699),(1053,1135020363647705166),(1054,1058466323049865370),(1055,131951059410991),(1056,131953073455153),(1057,123708951281806),(1058,118211594346646),(1059,14430126247),(1060,8412710711340798935190),(1061,936862535504027798),(1062,490950639741141026),(1063,490950639741181986),(1064,1089994815150374928),(1065,1026944424662982860),(1066,118211594543254),(1067,1026944424931451080),(1068,1139531115805499549),(1069,1094477526070509718),(1070,1094477526070542490),(1071,8707921672962785788108),(1072,120402764980251),(1073,11812593815),(1074,6510313560),(1075,2435231454547876659210),(1076,990912328639144093),(1077,98410317701146),(1078,1540347076943732806),(1079,1094498968963555482),(1080,1058466322915647686),(1081,14429905071),(1082,563003285842837578),(1083,8634067138824709456076),(1084,8892357563210970554536),(1085,596756014607177867081553363110),(1086,1099011914909311159),(1087,1630391),(1088,9298086833846011830353),(1089,193520556695625),(1090,7600761199081552486428),(1091,122408351372412926619615298),(1092,131953073455164),(1093,9298167939323516395550),(1094,86447494099215538185011214),(1095,8966135553199758074039),(1096,37782879903088132489469969),(1097,113813212414094),(1098,1499279),(1099,13873572903073956429896),(1100,1499314),(1101,15571149026),(1102,13960339623),(1103,133604018970807),(1104,133603213631638),(1105,1026942225773822109),(1106,193520556802135),(1107,409871001766641678),(1108,14497276114),(1109,193520556761168),(1110,13960339658),(1111,13355929156955920621615),(1112,9298140884736309698590),(1113,284756435391235138336973930506),(1114,1094503917571219657),(1115,129206576603341),(1116,12987642854854590472272),(1117,1080990919329906854),(1118,1058466873409683661),(1119,8043708259925788049435),(1120,120410617364555),(1121,113811735838895),(1122,15503646879),(1123,1062225701984066208323351543830),(1124,8043708236831950323793),(1125,53332488609809),(1126,127008090284215),(1127,175930249535536),(1128,8265069173412978876431),(1129,119305401016411),(1130,13355924648408021327914),(1131,9298140911124588765262),(1132,118209782366361),(1133,16308986039),(1134,1441251945980854319),(1135,13651113095330339184727),(1136,1058466323519676623),(1137,9298248983227028275317),(1138,1012721393541574235948121825294),(1139,8412701696994047139994),(1140,1135030265761988697),(1141,1040445877025063113),(1142,129207314809039),(1143,124806650757288),(1144,8412557571359201657000),(1145,113810125045910),(1146,138554707411061),(1147,1080977163420950543),(1148,1666430276136091730),(1149,100617260621977),(1150,1026923531660001433),(1151,127007486197935),(1152,8043627195683057156252),(1153,15503646873),(1154,1080977170870165519),(1155,1026923531660001447),(1156,127005875388591),(1157,76170370123287036018008080),(1160,9298212923639857995875),(1161,98967590600856),(1162,981870484633411611),(1163,8265123242997524987979),(1164,711654509138894875),(1165,115458788040793),(1166,6125535308260188286704046848622610),(1167,127005875372207),(1171,127008761307311),(1173,1693417237471961161),(1176,837769592356200475),(1178,1080992565912002603),(1179,86447494243346119557873678),(1180,7600896314764337471503),(1181,684626314707738703),(1183,9298086840441269624910),(1185,8670987648569691291822),(1186,1135040711928520914),(1187,9298140900131283918875),(1189,1008925627301560472),(1190,9298212957725321977899),(1192,13356163222),(1193,1040450275608486038),(1194,118209782268057),(1195,810742502202245148),(1197,16107430033),(1198,1139531116342124698),(1199,16107413649),(1200,8892312515114699563038),(1201,203417369329699),(1202,133057081213042),(1206,8892357580805170086086),(1207,4206308036809350012946),(1208,856725236946700783730016108570),(1209,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa43cc18910f1 0x148c1b5490d843e 0x20dc34d436b86ce 0xad42884523817e) (w 0x12ea41bc3a30186 0x12960fb84a502a2 0x7c098c1470261 0x17d2487c1c7038a)) (q (w 0x23660dc88d900fe 0xf220a7c23d029d 0x48e0bd812303be 0xcc419c84f902bd) (w 0xf0632f83c08793 0x1aac04589190c39 0x12342eb4915922a 0x24661ad84c90d1e))) (q (q (w 0x1362490c17d09ed 0x24c434949238256 0x1b2441f875c924b 0x183c06f86690e2a) (w 0x24b644a80ca9253 0xcdc1bd492f80f6 0x1623aac3b30eaa 0xdd446440598986)) (q (w 0xdd643283a5110a 0xba617483410651 0xf7c11588b50161 0x1ad41eb86b28163) (w 0x130e41c869c8653 0x85241cc3390749 0x722123c8e1048e 0x153c15041c9899a)))) (q (q (q (w 0x232617687fa899b 0x134626888b50429 0xbac05388a30e79 0xc6245ac20b0286) (w 0x1ec42364931812e 0x182c24e860c8f63 0x1d400882af049e 0x205c090819f036a)) (q (w 0x1dd41f2859b0096 0x6d2499c11311b6 0xdac15781d30022 0x44c40b804b11b6) (w 0x3fc0c48820927b 0x5d440b81351266 0x1842499c1130096 0x205c09a893311fa))) (q (q (w 0x24f2499c8db0226 0x1c3c389849d049e 0x44c40b81210e36 0x236c3ba83e50b36) (w 0x19f412c48179266 0x9661f5827302a6 0xf5c0b481e90c59 0x3a412c842707ce)) (q (w 0x14340b584a9003a 0x9661b0859306a2 0x11b41f682dd0249 0x108c0ea819708d2) (w 0xd6409682590242 0x9660fd83b903ba 0x17bc211c02f0eb9 0x1c64335867d8ca6))))) (q (q (q (q (w 0x9661a881fb04b2 0x23e233ec6cb0cf9 0x48409281d505ba 0xd6409683d7093a) (w 0x23e4211864c91f3 0x1f0c1dc81dd06a2 0x18fa499c3610b26 0x17a2499c9330f5a)) (q (w 0x19f449985db11f2 0xee40ee87c706a2 0x1f241b085930f86 0x28c05287c704b2) (w 0xd842c98353010a 0x5a447c867c84b3 0x51434283eb03fe 0x4fc0b584290fc6))) (q (q (w 0xee40ee81d90242 0x1f0c1a8850d00aa 0xa5c12783610b26 0xd6c264825906d6) (w 0x205c02a83e50b36 0x16a20b4c28d11b6 0x1d541ce80c1006a 0x178c15885cf0ba2)) (q (w 0x22b404280a3014a 0x176c2f2836b0b7a 0x157212cc5df0ba6 0x206c2f882f7087a) (w 0xffc207845f0956 0x127421281650876 0x17a41eb8259049e 0x179c2ed85d30bde)))) (q (q (q (w 0x5e441f817d02f6 0xd6c3d384c902d2 0x166c1b085930b12 0x236c40b805507ca) (w 0x5a60be842282cb 0x193a17bc0a5052d 0x1c4433385eb02d2 0xbdc1a881650d8e)) (q (w 0x6020b2c81700aa 0x20fc0f485010ffa 0x9642e784bd1112 0xd42f285db0ba6) (w 0x1f1c060806b005e 0xe7426487a70a1a 0x1540e0835b06a2 0xdac0518085083e))) (q (q (w 0xc740d7418184ca 0x6042e8861502fa 0x594132836b0146 0xbdc46d881700aa) (w 0x60627380be82cb 0x6be10b82d102be 0x7a638384e70749 0xb240f442598562)) (q (w 0x212a0f4c2b10596 0xab2008c2a90022 0x1040f482a990fe 0x2254401416582ca) (w 0x6c42b5860e83d3 0x7a62c681e908b2 0x1bd438c88df0dc9 0x2fa17bc3ed07ce)))))) (q (q (q (q (q (w 0x116420c43ff8672 0x225443f82ad0492 0x210c258424983d2 0x23c220cc89510fe) (w 0x12b422682cf041a 0x7a41f188990832 0x224c13582ad11b6 0x225443f82af02ca)) (q (w 0x43439d8456841b 0x64c10680f301ee 0x224c13587750492 0x225443f82af02ca) (w 0x6dc08f88f0821b 0xe22b89070006 0x1bdc38084d50e3d 0x117409c80030e36))) (q (q (w 0x93c08684af0956 0x224c15682af04d6 0xf8c0b2889510fe 0x57c12488db03d2) (w 0x44004884a8007 0x17b401786508023 0xd6c1d288c6821b 0x37404585f2823f)) (q (w 0x35c12785f50f3a 0x59430180030b7a 0xdbc29b41938c02 0xe94432821d04ea) (w 0x64c13386050762 0x18441ad85650716 0x1804303860b0bfa 0xc027828d0c06)))) (q (q (q (w 0x64e46d860f02ca 0xc02082cb0551 0x83647e819283d3 0x8320abc1571201) (w 0x7740ab819101ee 0x34c0b281790772 0x64c00181e901b2 0x46014801082af)) (q (w 0x440b0815b03b1 0x364054815700a6 0x10400b80d302ca 0x37c12c81930006) (w 0x46001819303d2 0x6c41338789023d 0x59415882cb0592 0x6f403488050b1a))) (q (q (w 0x200c00180110232 0x4600180410022 0x5cc0db819f1225 0x1040088113030e) (w 0x23c40da40298006 0x1bdc27283b0823f 0x47c07e86e70e36 0x216c00a821701be)) (q (w 0x15940148075002e 0x44c0c3817306b6 0xc02081650022 0x460b483508007) (w 0x12d200ac02f0be1 0x20442a40298012 0x4d40c2817082af 0x124c1d4415b8226))))) (q (q (q (q (w 0x22a40af416190ca 0x5d422d840882cb 0x186a0b9c117018a 0x1124317419191b6) (w 0x1544ab84830786 0x6e408981970342 0x186c03a81bd0ad6 0x64430e87f30be6)) (q (w 0x22a20c8c4ab0c6a 0x45c1ed4193928a 0x64431840c5818a 0x67e25786308323) (w 0x6f430d41d98c4e 0x118c042845283d3 0x246c30e87f310ca 0x6440cb8471034a))) (q (q (w 0x18c425786270956 0x1d42f941918372 0xce40b241918322 0x64430d41658662) (w 0xcb400981e88323 0xce42f9815f00ee 0x1882106c1d90662 0x188c001862d0b92)) (q (w 0x29431286e3118a 0x8340c88633125e 0x189c44283a48323 0x21fc31780d5103e) (w 0x2ac1bf80d30016 0x17cc0f481b9032e 0x21430e807b041a 0x6442908619125e)))) (q (q (q (w 0x1d4267400b8c36 0x7a62f9861b0323 0x227421087df0c41 0x132409182b10976) (w 0x6f41ad8351074a 0x18740cf862700ea 0x83430f86170c52 0x17cc30c800b0c2a)) (q (w 0x20dc31a400b8c36 0x227431886210956 0xd6c1d287a70562 0x13040de820d0c3e) (w 0x17cc03a8457028a 0x186c0f4800b0c56 0x2e0ec86170c52 0x17434b868d09b9))) (q (q (w 0x1364231839d01d6 0x44c40a412383c6 0x76625786ac833f 0x3ac07788d50ccd) (w 0x1c141e086d283d3 0x92619c856c841b 0x1cb212cc37312c9 0x5f4428426b8956)) (q (w 0x19f2157c6110d0e 0x1c6433580df01aa 0xd4415786110d0e 0xabe06c861081ab) (w 0x2441ce805f0631 0x1bba167c35b0716 0x21a435c43198672 0xd4472878d0c66))))))) (q (q (q (q (q (q (w 0x156c2af87290002 0x19ac37d82e50222 0xb4434387190d96 0x2fc03582fb04b2) (w 0x85c2b284c905fa 0x1c241d1836d055a 0x96606a835b0f4e 0xab412c82330ddd)) (q (w 0xc6212cc72d0596 0x35415687090466 0x10439682590596 0x16c25e82fe81ab) (w 0x3041578633010e 0x1b7401c85af0eba 0xd6c1a884c901aa 0x1a1c38c86cb0cd6))) (q (q (w 0x1b2c3358010810f 0x1a1c04385ef0e32 0x3560668632810f 0x21c32980d30c21) (w 0x18440f680d484b3 0xee2043c0870ca6 0x1a1c12c85ef02fa 0x136c0a74087810e)) (q (w 0xe041ad85b10fea 0x21c135873081ab 0x3c0048772810f 0x1a840c88610829f) (w 0xcec4324087810e 0xae407888870a7a 0xab20c8c17f0576 0x19ea12cc1750026)))) (q (q (q (w 0x774253426b844e 0x247c0d08878855f 0x5442dc42bb9212 0x79e0f3844e8633) (w 0x24221edc2c70e95 0xa7c3a44419832e 0x2024043429f8062 0xdbc1b887da8847)) (q (w 0xdc62fb808686df 0x191a214c4d109f1 0x11e40434449874a 0x5760ae8086889b) (w 0x1292229c475010d 0xe8a22bc36d03da 0x1dfc1dc44599236 0x10e435344758d6e))) (q (q (w 0x11e63e086df0da2 0x71a253c1510889 0x23ba25ac09703c6 0x122c12b44d583de) (w 0xcac36d448b85c6 0x136e27980868657 0x6aa176c2ed010d 0x68404341ab88c2)) (q (w 0x68e0d180868343 0x21a244c489010d 0x11dc043447388e6 0xf7e1ef808688ef) (w 0x21a1f2c46107c9 0x11840d4447188e2 0xbce23082f28353 0x21a243c487010d))))) (q (q (q (q (w 0x118417a42eb85d6 0x6960d2808685eb 0x21a1f1c46107c5 0x192c04344e590de) (w 0x140642d808689e7 0x21a171c2e3010d 0x1d140434495892a 0x157e2bc80868a6f)) (q (w 0x21a248c491010d 0x236c043456b8e66 0x16a62ea80868af3 0x21a186c30d010d) (w 0x1ce404345bd8f36 0x15862b080868ba7 0x21a2eac831010d 0x118447a44f989f2))) (q (q (w 0x179e23088e28bbf 0x21a2f4c87d010d 0x1df404345ed8eee 0x16162c280868bdf) (w 0x21a1d3c3a7010d 0x14d4043427d84fa 0x142e230850a8a6b 0x1d3212bc257010d)) (q (w 0x118418245f788c2 0x92e230824a860b 0x43a28dc4610a35 0x1db4043410f88c2) (w 0xf161e280868c03 0x21a056c0ad010d 0x1184178460790ba 0x182e450808685e3)))) (q (q (q (w 0xc522e0c4610b81 0x1f84043431588c2 0x185e44f80868c23 0x21a1b5c46106d5) (w 0xf24043405980b2 0x2c605880868793 0xbda268c4d1010d 0xba404342f788c2)) (q (w 0x64e0c9808685d3 0x21a230c88f010d 0x23240434619916a 0xaee15d80868c47) (w 0x21a214c429010d 0x1dfc35b40878916 0xb7e44182de8917 0xf02315c315108d))) (q (q (w 0xbb4417437786ee 0xd841eb851e8783 0x18b60f184a08a3f 0xd6c1c587a705bd) (w 0x1a7c2d8827885bf 0x252a319c61b0662 0xb3422f42098412 0x12840bc843b0d3e)) (q (w 0xd1c20781ed063a 0x125c31986950bf2 0x1d7c2d585b708fa 0x1a6430d86570d46) (w 0x17e406d82cd8662 0x160e3da8582868f 0x30400ec01d0f39 0x8e41b784b3012a)))))) (q (q (q (q (q (w 0x160c03583a510ca 0x18ce1ad838b0992 0xb2c12c464b9052 0x2343794045808a) (w 0x175c0c68052811b 0x96634c82b70d3e 0xc3417684ad09e5 0x1a8c05b856c8c9f)) (q (w 0x186c042863b0cae 0x1a443483651032 0x1a5419882ed065e 0x2de2de856b0c9e) (w 0xbb42af865709e5 0xa1412c85ac8abf 0x1dbc10a868f0d2a 0x1c198830d0c9e))) (q (q (w 0x188c27c822d0466 0x180405b824f042e 0x2de34c85d30abe 0x98c116c74f0bf1) (w 0x1a64197823707c2 0x13e430080b705da 0x1f41ce863a816f 0xd9404280b700d2)) (q (w 0x9431d40b785da 0x1a64140822c84b3 0x20543374281816e 0x188c42385d70306) (w 0x16404287610182 0x1a7c012863b0502 0x15ec27482ed0d1e 0x1a641a186950746)))) (q (q (q (w 0x16605b836d0662 0x1a6439a86230485 0x16627c8059016e 0xdc1c484e30181) (w 0x1f6c03384bf0ab2 0x9e205bc06b0a7e 0x30c13a80b706f2 0x196434b88a51106)) (q (w 0x1640af83530d1a 0x125c20785d48487 0x2fc168825708f6 0x15c42ba87cd0e82) (w 0x1640af87d50486 0xacc05b4243877a 0x1a5c3ea88391106 0x57c1a9868d0cb2))) (q (q (w 0xd6c3d383bd00b2 0x229417d890c816f 0x1640af87d5016e 0xd6c3d38565077a) (w 0x1a2c34f82430d36 0xbac2f740b78d02 0x1a7c2428415042a 0x87c34d83df0a6e)) (q (w 0x57c34c80b7042e 0x163c44b40b780b2 0xde43a082188487 0x219418383a504ea) (w 0x1a3434b83f708fa 0xa061a386950662 0xb5616a8301079d 0x66a180c23f0f65))))) (q (q (q (q (w 0x125c16e855d03ca 0x11f428b83cf08d2 0xb54180828f0a7a 0x196434b869b0986) (w 0x9d416680af0d1a 0x1a5419883a510ca 0x16942628741068e 0x1a741ac87d9060e)) (q (w 0xde423e8218851f 0x1a54198868d0d2e 0x88a10cc275068e 0x11f4121422385b2) (w 0x90e3468697110e 0x57a140c2810ce1 0x9431d864b045a 0xcc434983070f96))) (q (q (w 0x1a6434686590d2e 0x8b216ec3470d2a 0x91c147422d8d32 0x175c15b868f0502) (w 0x8b40af834d01b2 0xb741a982cd0d32 0xd1c34a8331074a 0xe1c1eb82188503)) (q (w 0x125c11f82070ab6 0x9b434b83a50e82 0xde418385a50d1a 0x1a542b3847d10ca) (w 0xa041a583110662 0x121434f4219868e 0xe1c1ea82190d3a 0x125c11f82070ab6)))) (q (q (q (w 0x1a4c1bc87410b4a 0x159c4328307074a 0xcc41a5847d0622 0xd1c34a868d0d2e) (w 0x866338828104da 0x30a11fc0d90bad 0x1a4059426d8fae 0xa3e068800a8503)) (q (w 0x1a62166c4af0e2d 0xfbc1fa82dd8bd2 0xd940b282208603 0xf5c389843503a6) (w 0x1694408846905a2 0x1c041f983ef060e 0x3f42f387dd059a 0x5960cb80f701f6))) (q (q (w 0x59438781190811 0x226418083f107de 0x1e9c22c41658d32 0xbcc1b9835b00ea) (w 0x3dc109834f0c12 0x1c0437b80fb01fa 0x3dc3ee8165059a 0xfbc16e80fd01f6)) (q (w 0x1d9c0b8416587ea 0x1d7c1e185290242 0x3f407d80f70fba 0x69c08981650d62) (w 0x59407e8611032e 0x65c3ff8698834f 0x1a62109c6090786 0xf3c16888770b02)))))))) (q (q (q (q (q (q (q (w 0x48421a871307ae 0xea41b686f70426 0xfbc0d385e7089e 0xb3438083f30422) (w 0x1f740b286b103c6 0x69e07e80fb01ee 0x1f8c37b82d106d1 0xf5c1d4836d079e)) (q (w 0x21422985e7089e 0x120c0958923032e 0x69c02a813d0e26 0x1c041f983f507de) (w 0x59435881e3059a 0x3f407d80f70fba 0x3dc44d870e81ef 0x3de25583ef07e2))) (q (q (w 0x1c5a07dc0810609 0x1d42fa40f781ee 0x596190867881fb 0xc5c2e682c904cd) (w 0x15418d83070f96 0xa40af881f0b02 0xb4403480030012 0x69e03a816501fa)) (q (w 0xc5c2a5879304cd 0xc1c1ad87cb0992 0x392108c05502be 0x6840db42139086) (w 0x4dc109818701fe 0x1a400180090422 0xbd400780fd05a2 0x1d407b8165034e)))) (q (q (q (w 0x85c168830e81fb 0x3f4192806902be 0x4de1e9802881fb 0xd6c2b287d5062d) (w 0x4dc0af82d100d2 0x59603b80fd81fa 0x39607e807701c9 0x5942c882cb0c1d)) (q (w 0x1952072c0e501fa 0x2442141658956 0x2607280fd064a 0x39609b869500f6) (w 0xa418b82b104d9 0xb44034815f04ce 0x394004807d026e 0x1dc2004c00900de))) (q (q (w 0x39607b83230682 0x1d3a07ec0f70429 0x3dc3e9413781ee 0x69e07b82a2830f) (w 0xb8a0dbc0f710a5 0x3dc07f421181ee 0x84e07b873481ff 0x16a210ac0f71145)) (q (w 0x3dc10d426d81ee 0x1ce07b80728437 0xa1a151c0f70a0d 0x3dc120428781ee) (w 0xb2607b882c8483 0x206a166c0f70f71 0x3dc47842dd81ee 0xbce07b890685c7))))) (q (q (q (q (w 0x9f217ac0f71091 0x3dc473427d81ee 0xc3607b896c8603 0x402190c0f70a09) (w 0x3dc1e2410181ee 0x63607b818c8647 0x215a056c0f70159 0x3dc43d432581ee)) (q (w 0xd0e07b85768683 0x50a1a3c0f710f1 0x3dc268414381ee 0x47e07b811e869b) (w 0x91a1a7c0f70c31 0x3dc214424781ee 0x21e07b808686d3 0xb9207bc0f70575))) (q (q (w 0xc3c17c80630b76 0xe7400c821f1016 0x1f143ab42bb8636 0xc9c004895285cb) (w 0xc9e43a86c285f3 0x12c374845d1005 0xf16470830c8747 0xf4e0fe81fb1261)) (q (w 0xda61ef848506d1 0xb960fd81f905c9 0x99417c82310789 0xf5617286bc878b) (w 0xf4a0c9c2ed0325 0x7e41ff43d38cbe 0x12bc36443ef83fa 0x98c09b85fc87e3)))) (q (q (q (w 0x14a1f9c60109f2 0x9fc14285db031a 0x9a42e98349000e 0xf84198832f0d7a) (w 0x13bc27c808102ae 0xfc4361868d0c46 0x21430086c90c7e 0x1e1f982ed06ca)) (q (w 0x140417a8397014d 0x1a34423808104fa 0x2112003c00705da 0x1a34176800700fe) (w 0x14e3da83ee800f 0xfc436180070d7e 0x6360c48174800f 0x12ac36684af064d))) (q (q (w 0x1c36081fd03f6 0xc5419640078d92 0x9a60de88470026 0x1c0fe81ff0f61) (w 0x6e4142c19704ff 0x1a3402986bf00fe 0x13143c140538d86 0x9fe13f8307032e)) (q (w 0x7e418780810d7d 0x1a434681fd83fa 0x7e4362827f064f 0x18fa0ffc68d03fe) (w 0x1b2213fc05307a6 0xbc08885db0596 0xe5e029863f0056 0xe4c113830d0d91)))))) (q (q (q (q (q (w 0x187c04283670602 0x13241cb87590182 0x1b0c029863f075e 0x9fc360826503fe) (w 0x14c31f83d50d4a 0x14c172863e84ff 0x16341e2824a85cb 0x1af400188cd0232)) (q (w 0x7fc003868d05ca 0xc14003424b84fe 0x7e401c88a685cb 0x1b04029863f03f6) (w 0xc34641f98496 0x92c0fc86bd05ca 0x1a320fcc32704fe 0x7e41f281ff0b36))) (q (q (w 0x14c31f83d5000e 0x14e04087a8800f 0x1c33982850fa1 0x7f2003c68d03fe) (w 0x1e346800700d2 0x1a080c1010f75 0xbbc108400787e2 0xa9c13686890416)) (q (w 0x12b421183df095e 0x3cc00988ba83f3 0x12bc0fdc3df08a2 0xf7c0fc822509b6) (w 0x150410841fd895a 0x217a0ffc4ad03f2 0xf7c0ff820f046a 0x12bc2b041f983f2)))) (q (q (q (w 0x7e421784ad041e 0x3020fcc1ff03fa 0x6320fec037012a 0x1354191410b8216) (w 0x2d605a85ec831b 0x207413280c711d9 0x7fe0bd84c0818f 0x82e173830b06c9)) (q (w 0xd9a01ec03d0195 0xd7417a40a7814e 0x846024821a841f 0x1a8a112c2cb0b21) (w 0x1a4c011824b86e6 0x111c248824f0d2a 0x9b425581f904da 0xcbc08c82d105da))) (q (q (w 0x2c4198834d0846 0x1d72011c5a7046e 0xe40b680e90d2e 0x1c1b084c706a2) (w 0x5b603482a28163 0xcdc00c80910a85 0x160c18d839d061e 0x125a0fcc00705b2)) (q (w 0x9fe20883fd0476 0x21e043848904ad 0x199212bc0cd0755 0x3be07480ef0806) (w 0x108a142c93b0f31 0x3e011800f046e 0x136426481670eb1 0x1adc328835b08ea))))) (q (q (q (q (w 0x9a011c48b0c62 0xa4c1d240278996 0xa940a042378d06 0x12a2149c40d022a) (w 0xd8426385a30d22 0xf5c39342a5800e 0xbbe01580b285cb 0x15217ac1e308c9)) (q (w 0x492182c0070022 0x1c0aa4125800e 0xc2e00384b882ab 0x12f2000c0070001) (w 0x1c25f430d800e 0xcde00385b2864f 0x14f2103c007040d 0x1c3ed435d800e))) (q (q (w 0xe5e003853e8727 0x12da1e9c0070965 0x1c1c243d5800e 0xb6e00382da870b) (w 0x1f92033c00700cd 0x1c3fe43ef800e 0xfce003855c87e3 0x221a1fac0070b31)) (q (w 0x1c48e43ff800e 0x102600385108807 0x1082208c0070b2d 0x1c1bd4415800e) (w 0x276003809c86f7 0x26a210c007093d 0x1c3ae409b800e 0x10be00384dc8853)))) (q (q (q (w 0xf2a199c0070665 0x1c01d43cb800e 0x10d600388368077 0x5a2008c0070021) (w 0x1c4334169800e 0x35600380d4888f 0xdba0c8c0070321 0x1c319436f800e)) (q (w 0x1e00382ba88a3 0x1a7a05ac0b50c0d 0x2ec48a42bb8af2 0x3d40d581ba88b3) (w 0x70c0b541ab8362 0x143406081b183ee 0xd6c1a884c90a62 0x17440be81cc8387))) (q (q (w 0xd5432341cd80aa 0xac41dd43558bc6 0x11d644080c288bb 0xfba23dc2ed06c9) (w 0x95446a84250296 0x5f4019816a87df 0x109621483508067 0x122615b88390de1)) (q (w 0x122e11c82750eb5 0x12ea023c04700a9 0x2052248c3b903d6 0x203c0e3403f807e) (w 0x17ec2038612893f 0x133c03a817502f2 0x12b408988950ee6 0x12ce040821a8953))))))) (q (q (q (q (q (q (w 0x12a430780df1111 0x1efc01144b7895e 0x12e61e984ba8047 0x113222ec36d08b9) (w 0x3541dc44bd832e 0x13341ad40d583da 0x82412344bf843e 0x9c41dd420985f2)) (q (w 0xd6c2a782b3053a 0x9c648f8054848f 0x1be214ec17905fe 0xf5403640998132) (w 0xf561b9841c80db 0x152266c7c100a9 0x52c22244d1823a 0xa8c07282f88297))) (q (q (w 0x135609b83a681cb 0xe9c176873f026d 0xcb418a832e874f 0xcbe19882f8862b) (w 0xe5a26dc47d0c59 0x62c02a44dd8982 0x78c1b9816089c7 0x1416001858089f3)) (q (w 0x976185854704b9 0x1f8a185c0850b39 0x17fa283c01f0042 0xb6c17f45118f7a) (w 0x14f60c280548a6f 0x15209ac13500a9 0x8dc18d415b82b6 0x3160628054846f)))) (q (q (q (w 0x6360c681f10645 0x7c61d784510f2d 0xe9436a865d0915 0xc6c00c823710ca) (w 0xd6c2b28317073a 0x202c2b286d305fa 0x8dc381401986b6 0xdba00cc0190dae)) (q (w 0xec411c82230a66 0xd6c43283a50aca 0x19042e486448447 0x200217ec6430c9a) (w 0x15641c943b1819e 0xe7c1bc82b50712 0x21941d287cb0f56 0x12fa1c9c30706c2))) (q (q (w 0x22cc01b80c10042 0x1eac1cf82b5121a 0x21941d284e90f96 0x87c1a8830706c2) (w 0x114618684fa873f 0x1bca245c0d90c35 0x21426f45338e86 0x3c40ef880c8a7f)) (q (w 0x14c42a0c30d07a6 0x30c04780930af6 0x1a5c2eb82b70692 0x20aa061c68f0cb2) (w 0x196c1cf410f821e 0xd2635386a90d5e 0x139c3918715073d 0x139e18384c501de))))) (q (q (q (q (w 0x1aac35485670d75 0x1f3c33681f08a87 0xd2431e45478672 0x1ac193434982be) (w 0x88c0fc84d70666 0x6160c287ec83f3 0x88e33481f10df1 0x5ba26bc0d90bb1)) (q (w 0x1d92074c0eb01d2 0x1a2c49281f9003a 0x258c1ad838b0d2a 0xbdc16c8359025a) (w 0x760af8359025a 0x30a2a5c7e30d39 0x1a3a061c68b0faa 0xce411b40b7816e))) (q (q (w 0x6619c80188abb 0x248a2afc17b004d 0xa44145456183c6 0x1a43d4428b8776) (w 0x17ea2b5c39d0523 0x25c255854312aa 0x150e2b58533022a 0x1bf42038179123d)) (q (w 0x150e2a186ab0956 0x1324060824b0515 0x249434a824b86b6 0x150c1ac87eb0956) (w 0xa7e198829e8517 0xa2e2a1828b0d25 0x16d42a1c33b072d 0x24dc1b9856702c2)))) (q (q (q (w 0x1abc3a888830956 0x2ec3e086390a66 0x3a41ad87a70992 0x143414580550072) (w 0xf4c0d9416186a2 0x15d6049808f0adb 0x1bd435587c10362 0x15401c80e902c2)) (q (w 0xd44298850d0516 0xa2e1ef817282c3 0x176214ec3ff0539 0x12bc0b0457781be) (w 0x1edc20c84b482c3 0xa46148856309c2 0x5b21eec18b07b9 0x258c12d416d8056))) (q (q (w 0xb641ab806b0f3a 0xac01a82a302be 0x1d941c5812d00d2 0x25c1ad83590b96) (w 0x7e42b982aa84b7 0xb643ce8963049e 0xbc151815f05ee 0x4b4034802b006a)) (q (w 0xd642e587650fd6 0x17ea017c09707ee 0x11e402a44198aee 0x58405d88bf0ad6) (w 0x159c02986a8896b 0x15ac04b89470a66 0xcec0a983f480a7 0xf542a2823d04ee)))))) (q (q (q (q (q (w 0x1ab423e87e90ace 0x14c02a802f0d76 0x12d40b083590fb2 0xf6a029c41f0956) (w 0xcfa080c2c70202 0x54e2b58459012e 0x96c11ec0110831 0xbdc4b1815300aa)) (q (w 0x57c16c8359025a 0x58420f80530202 0x159a029c4ab096a 0x25c4a385330d52) (w 0x40608a856b0f2a 0xdcc432832f02bd 0x1abc35d86ad0a8e 0x1e9c0808055005e))) (q (q (w 0x12ac25a816106b6 0xbe257805307ca 0x1a2c2e5816d0ec9 0x14c33f801c80a7) (w 0x5841fb802f0d1e 0x10e41488054803b 0xb2c00a84de805f 0x1caa00ac0550562)) (q (w 0x104428b4053805e 0x172c02e8101833a 0x1a3c01786de825b 0x54e25581610d4e) (w 0x7620b0c3df0b35 0x17640b4857b0f9e 0xcc42c08055044a 0x1aec32d86af05f2)))) (q (q (q (w 0x74255815302c2 0x1ab435487ce82db 0x1d7c2b884af03b3 0x5b625586bb02da) (w 0x17c20a6c14d0c71 0xb3c0804225805e 0xbc04b866d06fe 0x89416582ab049e)) (q (w 0xfdc0a6802b0ef6 0x5b42c0805500a6 0x74255815302c2 0xbe160822c803b) (w 0x1a52029c01d0d15 0x40625786a3031e 0xac18182d10ff5 0x8c43dd82ad049e))) (q (q (w 0x54c34582f9005e 0x404029402f803a 0x74255802f02be 0xbe4818602803b) (w 0xba029c36d089d 0x7600e8693003a 0x25c26680970ad5 0x40603487d0805f)) (q (w 0x152017c02f0db5 0x1be20a9c7c10ad6 0xbe00e86b7005e 0xbc0b6c01d0d3d) (w 0x63e00e86b6805f 0xd415181f902bd 0x7e602a80690056 0xa8a112c4310fe1))))) (q (q (q (q (w 0x15ac0fc422d8102 0xa341fb87650b96 0x1c1c3348715012e 0x7e60c7802f003a) (w 0x7e60fc801d0df1 0x15401180dd0219 0x25c05d87650ad6 0x1be400e818f03f2)) (q (w 0x145a06ec16d003a 0x46a086c19d061a 0x4b40a6418f87be 0x1c9c2c0805506fe) (w 0x1adc334883502c2 0xbc06e801d07ee 0x760b6801d0df2 0xc446588610a39))) (q (q (w 0x1a9c35685d902a6 0x1e42017c35b0a9e 0xac0ba845b10fe 0x4543d480690636) (w 0x24c04784b88063 0xd4428680dd81d2 0x1794096c7c102f6 0xa0c0e1817d0bba)) (q (w 0x2ec017803100aa 0xdf41d94031803a 0x62c48f414d8566 0x1fcc1c0844e82c3) (w 0x10720b6c6bb0c3a 0x1aec17f844507fe 0x10a4123817b0956 0x220c0b080551272)))) (q (q (q (w 0x1abc32d86a70d5a 0x15c41a8841f0176 0x59c26c418b8ebe 0x1b7c38e812c82cf) (w 0x12841be8444825b 0x4b40f1847d089e 0x14c407481b102f6 0x1d7c2db83510a1a)) (q (w 0x10540d98406825b 0xe436a865d0dbe 0x113c42684a083f3 0x1c2c0f1847d04b7) (w 0x3a40d8812d02f6 0xd44286853103f2 0x101a096c75f0b6e 0x30436f81e302ce))) (q (q (w 0x154255812d02a6 0xd44274818b02c2 0xe1a018c41f0062 0x1f6412d416187b2) (w 0xc4345416789c2 0x7e620386a28317 0xe94274854f053d 0x30a12dc35106b6)) (q (w 0x59c3a480690b4e 0x196410c85d702fe 0x62c0f18031083e 0x12ac0fc86a308fa) (w 0xc434780310316 0x4b609687c08187 0x30e01880c30d29 0xce42bf855b02c1))))))))) (q (q (q (q (q (q (q (q (w 0xde412183ff040e 0x1e9c292814d1106 0x14bc2d087d90e82 0x1a5c294852b0a5a) (w 0x1dac250416188fa 0x584467850f02a2 0x196435181e308fa 0x107c1a983f70d2e)) (q (w 0x62c255841f025a 0x7401880c3009e 0xc434a80310d1e 0x154112810e8063) (w 0x183a027c02b0072 0xc434f80311206 0xad414e84288063 0x30e41c835110ca))) (q (q (w 0x586082801f02dd 0xa2c02a89390185 0x1aec32d86af0176 0x12ac0af86a90d16) (w 0x1ab4018801d06d2 0x46408141678d6e 0xf7c24284e501fa 0x62e04281528207)) (q (w 0xfa406e41038206 0xd440bd85ab0a1a 0xe43e081c30ebe 0x40c00e40dd8672) (w 0x2dc2ae41038062 0xda40af8103016f 0x2b2081c031003a 0x3740af40ad892a)))) (q (q (q (w 0xf7c2a4834d015a 0x12c40c78055003a 0x2b608181670062 0x2b42de80b702bd) (w 0x2b601883df003a 0xe43e085750385 0x40e1458054816f 0x198c0b38031016e)) (q (w 0x2b438380ad0dfe 0xffc11c8388815b 0xde40d982ff0ab2 0xebc203849b0aca) (w 0x59e19c81e31072 0x81e36a865d0dbe 0xda40af810306a6 0x1b6c353801d0956))) (q (q (w 0xc601880ad0da6 0xac42c6840f0825 0x52056c47d11da 0x23b40428009099e) (w 0x99410a83010e7a 0x88405340158956 0x57c19c80ad002a 0x99413580bb078a)) (q (w 0x2ec02980a6802b 0xd52029c6ad03c6 0xc0447680850596 0x78c1d1805500a6) (w 0x12ac00a870b0d5a 0x7413280bb04d6 0xac429f40158062 0xd1419080538056))))) (q (q (q (q (w 0x8c411687bb0662 0x29e132820905f2 0x23b4029c0530a35 0x57c19c826506d6) (w 0xc400a811d014e 0x5600a8707003a 0x1a8a053c1e30d45 0x29e05383390b86)) (q (w 0xd9a056c26511fd 0xce41b688ed00a6 0xf14255815f014e 0x99400a868b015a) (w 0x5434a8031003a 0x250a00ac0150d3e 0xc400a83df124e 0x113c35d4015803a))) (q (q (w 0xdb41c7838d0fe6 0xc40c583668063 0x12bc00a40318d4e 0x2c044815280a7) (w 0x29e00e838f0db6 0x154056c7c10db5 0x29c1b380850952 0x7400a80530062)) (q (w 0x29e02986b68063 0x224420895f0c61 0x12a402a87c10386 0xc40298015009e) (w 0xc602986db014e 0xc6018867f0029 0x22ec0fd80f30279 0x1d4c13181190846)))) (q (q (q (w 0x14c256818f07be 0x19fc018801d002a 0xb344754031802a 0x12bc0d5404f864a) (w 0x163439e800911da 0x19fc132804f0232 0xb0c11a82c704da 0x7400a803111da)) (q (w 0x56117824c8013 0x113c36f80391119 0x13240bc891f00aa 0xc605d835b0772) (w 0x1a52027c7bf02a5 0x14e3af8571114a 0x229435640a782be 0x40e206805481e7))) (q (q (w 0x47635684ab02d9 0x23c07486290ad9 0x54c01c80890126 0x4f61a8850d127e) (w 0x1c1431380891245 0x5e448f8055027a 0x12ac3f980310772 0x135a018c009023a)) (q (w 0x233208ec6ad1196 0xffc2c788970662 0x1ab435783f7023a 0x4763af85ab08fa) (w 0x474354854d1135 0x1e9c2d588830bf6 0x1aec1d7847d0ebe 0xf9425586a70d5a)))))) (q (q (q (q (q (w 0x3a42288104823b 0xe42d18093011e 0x14341fb812d02a6 0x15d426c412d86a2) (w 0x1b7c09581e3080e 0x4b436a865d0db2 0x4b414a8054825b 0xc408e83e50956)) (q (w 0xadc12d40318012 0x1a5c32c850e823b 0x4b6351847d03ca 0xfb41f38205070d) (w 0x23c000856d0ab6 0xe43e080e90126 0x1d7c2db811d025a 0xd4428683070b4a))) (q (q (w 0x1a2c34a81f90622 0xd4c255868f0d3a 0x4760048031003a 0x37441c82b70259) (w 0x1a540fc875f0b6e 0x12ac347869d0d16 0x24018811d02be 0x23c38a856c8063)) (q (w 0x54c0e180e90126 0x1b6c1a8850d0072 0xf9408780550d6e 0xc434f80310012) (w 0xde40a883f48063 0xe5c19d8434823b 0x166a096c14d1106 0x13ec082413d87ca)))) (q (q (q (w 0x70c1dc84110806 0x21443683628317 0x10342b58293042e 0xa920c7c35b0aca) (w 0x62e095818b09a6 0x62c07683c30cd9 0x2409e80308357 0x81610c82f883f7)) (q (w 0x11f4104c92b0485 0x229419c84ab0d46 0x16ac2b883f71072 0x1a54102815f0ebe) (w 0x1a7a018c03103f6 0x15a2018c03103f6 0x13ba0fdc2ed0102 0x30c02a420585da))) (q (q (w 0x54c11b83dd017a 0x1aa425586bb005e 0x74018820502be 0x1ab4353865b0d5e) (w 0x81400e402f8d6e 0x37410340c38062 0xd4c07b80550956 0x57c0178031003a)) (q (w 0x5e413840c38186 0x12ac3858407016e 0x30c33186ff0da6 0x11c408040c3805e) (w 0xdb404283650b3a 0xce4080c8650ad6 0x81e08d820502be 0x8140af80dd0db5))))) (q (q (q (q (w 0xc400e820700aa 0x30c38380c3005e 0x10ba061c68b005f 0x78c204865900ce) (w 0x8dc35182b500d6 0x16ac347869d07d2 0xbc02988390ebe 0x12ac004815f0672)) (q (w 0xc400e80c300b2 0x14e0178695005e 0xbe029802f0d3d 0x201428283050bb1) (w 0x196c35781fb0bf6 0x30e185839c80a7 0x37633381670e55 0x15406e812b0355))) (q (q (w 0xd4428683f701ee 0xfa4061806b0956 0xce41a9875f0b56 0x7ec0af800900a6) (w 0x4ac0134053803a 0x78c203805502f6 0xd44255870b0b02 0x1bfc35680090e0a)) (q (w 0x14e018802f00a6 0x21941b68101031d 0x1c9c334818a81bb 0xfa435b80dd00aa) (w 0x30c2d5850d00d6 0x57c19c875f06a2 0x7400483f703f6 0x1c1c0298031005e)))) (q (q (q (w 0x8fc30d402f80a6 0x1a8c0fc82490322 0xfa42fc868b0cb2 0x1640af83391072) (w 0x12ac3af85710b56 0x1a54017801d0062 0xbe017869f005e 0xba018c3390185)) (q (w 0x3a42ba4053895e 0xba061c0c10362 0x62c39340dd895a 0x304074808f0e2a) (w 0x43c02a86b711ee 0xd44264850d00a6 0x241f283f706b6 0xe3c02786da81ef))) (q (q (w 0x1a418d404f8176 0x504238802b0fa2 0x15ac08d808506ca 0x78c0134101822a) (w 0x1cbc0bd8715126a 0x15435b88f70386 0xd44257804f0202 0x3dc017800901ba)) (q (w 0x2409e8027803a 0x13243df80c0809f 0xab401580bb06b6 0xe3c1668325044e) (w 0x14c00e8027005e 0x101c0f1855e804f 0x1adc38a872f126a 0x9c080805506a2))))))) (q (q (q (q (q (q (w 0x14c00e804f0012 0x14c34f400981ba 0x83437940098012 0x9e41a80ac803b) (w 0x57c17b83390445 0x13e18385a5005f 0x15402788730d3d 0x12ac38384ab004e)) (q (w 0x169407d802e809f 0x13c383869f060e 0x139c0af402f8956 0x15448280c2809f) (w 0x1d7c29480bb10e6 0xd44286835b0992 0x1b6c027869f0e2a 0x1e04255804f8012))) (q (q (w 0x201c0d782c880a7 0x9940258737103e 0x3761588838815b 0x250c43988ed02be) (w 0x2140a140f787c6 0x14c05689428203 0xbc1f1835b0aca 0x12ac38380090956)) (q (w 0x9e0138054815b 0xd9c04287a50b71 0x1f8c213824f04e6 0x8c49a83d70732) (w 0x126433487230e4e 0xd6441183510996 0x2ec2c080550d6e 0x2b4029869f0012)))) (q (q (q (w 0x12ac383802f0956 0x220c19d84208047 0x11f41b987e90ace 0x1abc35d86ab0d4e) (w 0xbe3af85b70ae2 0xac15f819f00a9 0x2ec3b2867709f2 0x1362029c35b0992)) (q (w 0x78c25080670296 0x1bf423e814d025a 0x15c402986610dea 0x1b7a029c75f0b6e) (w 0xbc02988d70902 0x143a029c75f0b6e 0x123426d84070f4a 0x1bfc38586d30cee))) (q (q (w 0x1bcc29986ad0cc6 0xd6c264875f0b6e 0x19e01183510996 0xd6c1c580970495) (w 0xbc029868f0d26 0xc7a017c02300ce 0x21402d83650336 0x1d4c10785af0f82)) (q (w 0xf8c439808100aa 0xd2409685190d16 0x1abc35d86b30d4e 0x16943af85710176) (w 0x14e0048023060e 0xfc033c4890be1 0x30a056c11310e6 0x1c7405680550072))))) (q (q (q (q (w 0xd44286835b0992 0x1282087c75f0a52 0x78c20384a3023a 0x220c087847d029a) (w 0x1d7c2db8571083e 0x12841be84a6821f 0x78c20384a30237 0x43c32e86df1076)) (q (w 0x43e3af85b7083e 0x78c2508659094d 0x7e4351847d029a 0x15c4029810f0d1e) (w 0x1214011875f0b6e 0x241f1841f005e 0x128c42784a0805f 0x1c2c23e81e3080e))) (q (q (w 0xbc029c6ad0cc6 0x107c011875f0b6e 0xcec19e8420805f 0x16dc1b987e90ace) (w 0x3dc345410f8ebe 0x1aec23e810f0d56 0x1a8a08ec41f0d5e 0x151c015815f0966)) (q (w 0x2ec37e871d126e 0xd6c264875f0ae2 0x5443308444827b 0x126c25083a906fa) (w 0x4f423e81e3080e 0x1a8a09ec75f0b6e 0x3dc219843b09b6 0xf8c08e813d04ca)))) (q (q (q (w 0x243af85b7083e 0x8c3af85b700a6 0x4c2017c02f083e 0x1ebc0e486970036) (w 0x11f404b83730512 0x1be2029c43903c6 0x3ec01340f78b8a 0x14c37c402790e6)) (q (w 0x3dc19c815f004e 0x13a013c47d03c6 0x1cbc01383e3018e 0x107c01780090d6e) (w 0x9e01787070046 0xeec21e81910579 0xffc0968491083a 0x145c28c85130a72))) (q (q (w 0x11a4032819b0a2a 0x16ac26285a504fe 0xf3c3af83070f4e 0x1acc194847d06b6) (w 0x1abc32d86b50d76 0x160405686de805f 0x16540bd8442809f 0x1f0401c84150386)) (q (w 0x1b7c16588ac80a7 0x17c4139824f00a6 0x253400888af0fc6 0x19b438e804f00aa) (w 0x208c392872b07ae 0x9c01786a306b2 0x109a027c0090046 0x46a029c127087e)))))) (q (q (q (q (q (w 0x1d7c203849b0b6e 0x160402a40ad83c6 0x3de33380ac818f 0x24c04780ed0971) (w 0x1e8402a89230906 0x12841f5815101ee 0x1d7c20385b702f2 0x9fc26e40ed83c6)) (q (w 0x130c34d86970cb2 0x13141be837903ca 0x126c07b85ab0b6e 0x11f40f1875f060e) (w 0xbc027847d01da 0x13e0048023004e 0x1c8c3b483d704fd 0xdf41bc81510e4e))) (q (q (w 0x101c23e849b0942 0x16dc262872f03c6 0x13c3af83070b56 0x9c0118009005e) (w 0xefc17d84dc805f 0x208c227827f03ca 0xf3c2d585b7098a 0x1d7c183835903c6)) (q (w 0x1bfc381870b08fa 0x1fe438286ad0cc6 0x240118027005e 0x8a013c4af0047) (w 0x8e013872f095a 0x113c13d86690889 0x1d7c2db84a102a2 0xbe203847d03c6)))) (q (q (q (w 0xf3c13f82fb0ed1 0x544017872307ae 0x16dc26284a104f6 0xc1c203844f0b56) (w 0x1adc0f1847d0ebe 0x8e0118009004e 0x20d2013c17500a9 0x2192017c9470956)) (q (w 0x13e23d836d0792 0x9942c083050579 0x243405f86df043a 0xcdc35182d10aae) (w 0x9d405e836506ce 0x20e4452859d06da 0xef4027815f11d2 0x13243af8571010a))) (q (q (w 0x1c74392835b0aca 0x36c309404f8cda 0x12ac31a804f0e16 0xbc40980930112) (w 0x18c2027c0090046 0x1a7a076c2ed12ba 0x2f40618055099e 0xce41f4859d00d2)) (q (w 0x14a404480ed02be 0xd6c264875f0b56 0x21440983510a1a 0x1d1c0278023005e) (w 0x2f4003402f809e 0xbc39740ed897e 0x20413e402f809e 0x133c03a85fe809f))))) (q (q (q (q (w 0x3de43980548103 0x152016c02d0a81 0x1a447b811b899e 0xd6c26480c1073a) (w 0x1a7c017811d8956 0xabc23141278956 0x11dc2398197085a 0x2fc07e82d1090e)) (q (w 0x22b415682170452 0x22ac1b682b1116e 0x12cc0af8339114a 0xd6c2b2875f0ae2) (w 0xe74034821a8263 0xd6c26480c10056 0x65c1bf8726827b 0x160402a813d0a6a))) (q (q (w 0x304015813107c2 0x12ac093835b0992 0xbc00480231026 0x49e32b84ab0e8e) (w 0x133c02a84b308f1 0x242a098c39d00d2 0x184c03588a5005a 0xf2c31a813102be)) (q (w 0x19b438e84af0e16 0x14a437e87650056 0x1cbc1ce875f0ae2 0x1a8c01781271026) (w 0xbb40ab4127824e 0xdfc28b819c8263 0x23dc02a413d8822 0xd6c26480c110e6)))) (q (q (q (w 0x6020a0c2ed02ae 0x85c1a782d10686 0x99439b881f0592 0xac1ad85650176) (w 0x4f4393414b82be 0x52c2c080550cd2 0x5040af806b023a 0xd6c1ce84c90182)) (q (w 0x4c0dd411d8956 0xab4395837f032e 0x1b7c2f882cb0222 0x133c02a80390f5a) (w 0x1a439780c10056 0x4741ad839d0992 0x49c01780231026 0xbc3518657005f))) (q (q (w 0x22ac15888ec805f 0x12bc0968532823b 0x49e3af8571064e 0x20d209ec3270259) (w 0x52e2998141895e 0x2540488571027a 0x1abc32d86ab0ebe 0x54606d8532829b)) (q (w 0x1d7c2b8813d0c06 0x24c04786610dea 0x53622c814d012e 0x52c0abc8d30cf1) (w 0x2ec0a688bf0d56 0xac03680b88297 0xd6c26483110966 0x25c049808f0cc2)))))))) (q (q (q (q (q (q (w 0x2ec0a688bf0296 0x1f04034811a8173 0x52e01780b9073a 0x1aac3538157104d) (w 0xbc05c814b05ea 0x17400d806c8173 0x78c23184d90cb2 0x24941ce80c10d16)) (q (w 0xc4405c835b0992 0x1abc093401b805e 0x20d43558091012a 0x57c18384c501de) (w 0x2dc086890e8123 0x24c04784070dea 0x3bc04881e3012e 0x13140af8023083e))) (q (q (w 0x6c1a884cb060e 0x762048c02f0012 0x1d7c2b886ab0282 0x49e4618054821b) (w 0x544203817902ce 0x198437a86030283 0x24445f810d012e 0x6c0af80bb08b2)) (q (w 0x152048c02f0046 0x762086c7c10952 0x1d7c2b886ab104a 0x6c04882f50297) (w 0x1ac4b74091805e 0x1a5c1ce846309b2 0x1a2c0f181f9124a 0x8c00d815f0122)))) (q (q (q (w 0x54200dc02f0932 0x24c22c8571027a 0x180c37a8661011e 0x22fa048c0970ebe) (w 0x1bd430180910282 0x2ec22c80970cc2 0x57c0a581e308ca 0x24601780230172)) (q (w 0x249409140978d16 0x6c017869d012e 0xbfc214401b8122 0x21c41ff858100aa) (w 0x243410b821d0d4e 0x2f41b282d1017e 0x20e42ce836d0562 0x1abc35686a901e6))) (q (q (w 0x15c41a886b30cb6 0x2143af835b0aca 0x115c04e409182be 0x8402d836707a6) (w 0xd4c0768007049e 0x2143af85b70a52 0x2763f984b6812f 0x2e61328367071e)) (q (w 0x2e42c0823d00a9 0x57c04880970d4e 0xbc24c8085009e 0x196c35780230036) (w 0x3da048c0090d66 0x4f204bc1311272 0x4743538037806e 0x69a05cc65b0d5e))))) (q (q (q (q (w 0x4343538111069e 0x1d7c2b880b90d5a 0x25c0af806b0056 0x2ec1ad84c90182) (w 0xbfc24840b9873a 0x3b601a841107a6 0x1abc01b85810d4d 0x3b402a88270cb6)) (q (w 0x25c0af806b0172 0x1324048839d0182 0xbc3af835b0ae2 0x1abc05d801b0046) (w 0x8412e40378cb6 0x2461db82a104de 0x1c0a027c085009d 0x131407780070032))) (q (q (w 0x2b437f4019860e 0xf0c0a380f107da 0x41868515033a 0xc1c262840701de) (w 0x59c0408054812f 0x20636986d50cba 0x10542524097812e 0xd9c33186ff06da)) (q (w 0x107c04b8265023a 0x24c04281e306a6 0x16dc2b88529011e 0x120c08d40ad8ebe) (w 0x1a40008515033a 0xc1c26280ef0032 0x6040809703c6 0x1bfc01680ed0075)))) (q (q (q (w 0xc6c18b83390cc6 0xd6c2b2875f0a52 0xfa406180548033 0x152016c3390b02) (w 0xb437f80c30a0a 0x41468019017a 0xf8427284f305a2 0x24c0428353015a)) (q (w 0x16ac294815f011e 0x14341ad84c90ebe 0x624c804f06a2 0x661f683eb0941) (w 0x3bc1a980070e45 0x3fa003c307098a 0x41c0d084bb028a 0x1a40de81b9082a))) (q (q (w 0x2dc02a84af000e 0x6418384c501de 0x1e0f1875f0b6e 0x1284251827b0709) (w 0xc5c11d83350926 0x139427982d1061e 0xc6c015814307c2 0xd6c2b283530932)) (q (w 0xb63af85b70032 0xb405e80c3024d 0xef400c80070a22 0x16dc264850d0002) (w 0xd6c1a881790a52 0x13c0af84070ebe 0x8c00480850112 0xbc01b81e30036)))))) (q (q (q (q (q (w 0x51c00c859e8003 0x118c26c85b700ba 0x78c203875f073a 0xbc01180370002) (w 0x2fa003c68b0003 0xcdc16884090472 0x16741b680bd06ca 0x1a543ea88a51072)) (q (w 0x21404986590cfe 0xd6c2b284c90ae2 0x57c3af85b70032 0x400381e300b2) (w 0x6011802f0036 0x13641ce805d12dd 0x16dc00c800108c6 0x1c0f184070ebe))) (q (q (w 0x12ca000c023005e 0x3a421440078096 0xccc1cf40098a1a 0x1d5c0c387628037) (w 0xd32011c2170456 0xbec432402d8696 0x6e19b801a805f 0x1aea01bc4ed09a9)) (q (w 0xe4a01dc6ab03b2 0xa142ff404f8ace 0xb4446087e28103 0x22618385a508da) (w 0x17cc309838109d5 0x24e09d8054811f 0x15204bc11300a9 0x45c02a404b8096)))) (q (q (q (w 0x2de0848054815b 0x15205cc79100a9 0x62402a40bd82e2 0x3ce0b1813e8187) (w 0x152083c17700a9 0x10c02a4109822a 0x4363f780548087 0x152089c1630ea5)) (q (w 0x154402a41158fce 0x48e2c58054822f 0x152098c52100a9 0x80402a413b90c6) (w 0x5061918054827f 0x1520a2c16302b1 0x74402a41479042 0x53648480548297))) (q (q (w 0x1520a8c34100a9 0xd1c02a415787a2 0x59e0b9805482b3 0x1520a7c14f00a9) (w 0x11402a4171830a 0x5ce1d18054808b 0x152085c10b00a9 0x58c0e64175831a)) (q (w 0xfe01f805482c7 0x1942003c00700a9 0x1f3443640558002 0x207c2b882c9042e) (w 0xce4132811d0e6e 0xfb41f3846882ef 0xa405588f28303 0x61e1728722830b))))) (q (q (q (q (w 0x18ea027c21f009d 0x92063c001018e 0x62e02a81898262 0x19120c6c00104b1) (w 0x19542b382d30202 0xce40bc81210956 0x57c093804b020e 0x6340c58007012e)) (q (w 0x420280010c7a 0x63409880c70316 0xf406780aa818f 0x5dc0af410180f6) (w 0x1ec10887070962 0x2aa093c69f00aa 0x1ec479812704a2 0x272093c69f00aa))) (q (q (w 0x15409384ad01a2 0x27602a80490d3e 0x1c9c35b85c706fd 0x1ec479808500f6) (w 0x1a7c04e80c700aa 0x49e06d85f4813b 0x37c2e841778002 0x7840fb85f502fa)) (q (w 0x18f406381770c2a 0x5de000875f0a52 0x57c452811d12c1 0x18ec1ad87a70966) (w 0x404e81770c8e 0x17440648164831f 0x14a431e818f0082 0x404e80c70ebe)))) (q (q (w 0x20e415882a88193 0x5dc32384b302be 0x58a0b2c0010c76 0x3240b2802b0082) (w 0x406383510a1a 0x78404188dc8193 0x14a434580570c36 0x20e06480c70ebe)) (w 0x136c227817b1099 0x58e38581e3119e 0x596331841f0956 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523743),(1,117661637238967),(2,1040418382992457758),(3,118211393019950),(4,15975330754186642186254),(5,1277980),(7,129208120172658),(8,450385803542257681),(10,8892371093803142553736),(12,208915598712892),(13,3189163110394501667810622568855292361517940746),(14,70730425570698803507068954),(17,55500400845644456337817044060641550367),(18,1491103),(19,96768164479022),(20,13960339607),(22,8671010169317278531698),(23,53332220223571),(24,986341650546810902),(25,1360130521329647633),(27,596758131408097923638817374322),(29,106394770294026694649397306),(30,87421510402193),(31,132502292406318),(33,87420906364974),(34,1085481321462112302),(35,10671480878),(37,13892706350),(38,132505044328590),(39,309519468007683778135385104463),(40,1139531115805270173),(41,13356005718149585920045),(42,16107651230),(43,12215115933),(44,120410953138290),(51,9298122862643030794319),(54,387328261195186186),(57,968386083359547545),(60,118761685852343),(64,9298086840444961030241),(65,13893058742),(67,1058472920119418994),(68,66194370739048437453832234),(70,8265123215508995792923),(71,106394770212927812335173729),(72,454634856566628982002629350540937854599182),(73,129205167022126),(75,12282290222),(76,100954161428939081547038734),(77,2170458015767001613509831155744785),(78,16107823290),(83,123159665098844),(86,15503515694),(88,819698566112337951),(89,15975704609030874193934),(90,842273747042017394),(91,11342766126),(92,127558852591662),(94,96768433111086),(95,1540279456911474758),(96,157232243359758),(97,132503030800430),(98,131956899332142),(99,13893058606),(100,13893058718),(106,4612136431718720839706),(110,14026547287),(114,1040449725315358862),(116,166029410197518),(118,37782621423459779884498959),(119,1612415116274950179),(120,222108060057634),(121,128654404575279),(123,14429904942),(125,981902930159788147),(126,14228750536),(127,12081004712),(128,981886985630376081),(129,1040455772025577518),(130,19730841639),(131,93469629595694),(132,127005875298350),(133,1085494515131858990),(134,1085494517078237230),(135,4612208494264990834779),(136,1058466322915647630),(137,1058470170803519535),(138,11812552750),(139,8670987648019868377134),(141,12282150958),(142,12987566294214371975255),(143,6899906536868456743062),(145,118209782366254),(146,481940138864500754),(147,123705662611486),(150,15054128499942016950351),(151,10994520702001000833034),(152,12282224686),(153,10994736881380184383498),(154,102815948431406),(155,119311441690777),(156,1085496717980688557),(157,11812397102),(158,871547570278556378029449429002),(159,1085468126920122414),(160,6936818037214422122542),(161,1058466322848104590),(162,1053945129088532527),(163,16107626542),(165,851283145722650670),(166,127005875388462),(167,129205166858286),(168,72844680538322124657705006),(169,1040432124538380314),(170,1020100374992774985571289522205),(171,113811266019374),(172,132503232192558),(173,1085470326815825966),(174,1135031362992357490),(175,1753174),(176,91284746525812846233763851),(177,63144820794846156386425147560886132770),(178,7708108003859229014841487086018607),(179,132506655146030),(180,15975330753636013957137),(182,9297996768449930207290),(184,132503701921838),(185,132506654990382),(186,68613440102104832433602606),(192,203417369485362),(193,927841589400035343),(194,8043717278671794593948),(195,1080992568865349731),(196,1302574),(197,16107651118),(198,1523894),(201,1135031365609906290),(202,14497276047),(205,168229171781650),(209,102816485367922),(210,102816619585650),(212,100067639189619),(214,102816485294234),(217,1747451634289860642),(219,123709622509772),(229,63779392602162),(243,563013181514407965),(244,1630431714076123171),(248,284756435760206055206260326431),(254,1288079526508879883),(255,1842027226464641058),(260,62477407509958983543820540651502239825),(261,120410953392282),(264,118211392823446),(265,14832836817),(268,14564114547),(269,118211392749710),(287,100066095472656),(288,986402131404865678),(290,1139531114798792861),(291,53331616178190),(292,1585335794821423133),(299,871585957584318149998381113431),(304,70730204155700334916419614),(307,123159664853081),(308,981902928548905075),(316,16174727292),(318,986406526230118514),(319,13873563895874768879689),(320,15975704552955713871886),(321,927828394320977935),(323,986403230916870298),(327,15100796956),(331,113811735699610),(332,132504976588878),(333,138554908508349),(339,1080990919330308294),(349,16107659378),(359,50032745373715),(362,517967839459205205),(365,1824007879146070043),(366,132505379938511),(367,284756435760210560454618267674),(368,12470404365078758055954),(369,842273747646120104),(372,968391028141899890),(373,120410819158130),(374,120410953375858),(375,15975704609037249544239),(376,8634062632476034154611),(377,102816619528359),(379,1666451723256750181),(380,127008090284239),(382,569518312424578215683681878046),(383,1819509228327788578),(387,420),(388,1103511116020621519),(390,222653386473482),(394,981902929555538035),(396,558506282278330402),(397,2080555022),(398,8389001245),(403,224852409729034),(405,1080977169930641423),(424,432),(427,517964540790104090),(429,428),(430,1824012830304206920),(432,424),(439,14315123814493904920648),(440,1017933926738837618),(442,8043708243432174264408),(443,4612167953620597448730),(445,15052993577442286829597),(447,481917599077490714),(453,3514715),(456,130305953980587),(458,1139539913039519898),(459,1837523629186318408),(461,1666400589322141778),(462,2080587798),(464,100954161410918086504693774),(467,8744743097464490475634),(468,563013731606028348),(469,106394770212927811797917783),(470,1585320401323024457),(472,9298167939323583930461),(473,193520556802128),(474,14430052505),(476,491568),(477,6510313552),(479,1630361895557636173),(480,8634062633025789968498),(483,563003285641232413),(486,2312442312143882537840047045541915),(487,63779392733266),(489,213857293451274),(495,129208120270962),(496,15705358563),(497,15436898419),(498,15705333875),(500,25233760344),(503,7342497225312352008643822783447050),(504,450384154610253834),(505,3874280172425214001186),(511,14942425704640249831496),(512,1139531114798727325),(514,132501755133982),(515,8389091376),(517,2312442312143882537840047045541906),(525,128108541313192),(526,68727195140188),(530,3689565013364829315086),(532,130869909538296972991258638),(544,1085496717913841871),(546,490950638600290338),(547,261236818215845898),(548,1008893183855820830),(549,963857188186169374),(550,124258908258418),(551,68727195009084),(553,134155586650226),(558,14832771169),(560,8338910223695779127410),(561,32989308665882),(567,9335115471769533120691),(570,106394770212921213385973848),(571,134154512908402),(578,1085496717980950733),(581,100065826971676),(583,138554908508340),(589,68725987049532),(590,517972787932512298),(591,94907429095759373452927002),(601,118211393020046),(604,450384154274709514),(606,124258907734067),(608,224856839127074),(609,1053968768856645731),(611,3481903),(612,3514655),(613,3547451),(616,131956899176494),(620,32989308600346),(622,3689727158896883499042),(625,132503030603822),(628,3547423),(632,213862125977699),(634,3186983),(635,3959816221),(638,3186987),(639,1771099123350428139534),(640,842273746773524594),(641,3350827),(643,58830448975883),(644,1058469622188712090),(645,76170591758937148277653564),(646,3547439),(649,3186995),(655,517973337956999210),(657,103371644007166285533864018),(658,1711436585595797564),(659,100065222205487),(667,30226503018489367052410907),(669,3318099),(670,132503030833198),(673,15052993577442018426952),(677,1053942374940098602),(679,3514703),(681,109411734719758510718410799),(682,481935743771099215),(688,563008781253206042),(690,3514711),(691,68725987041368),(695,120410483581133),(700,12550856818),(702,106394770266998495654314081),(706,8338770595064497520754),(707,12765709902292852490266),(708,3481959),(713,3481963),(718,8080367511959618904086),(722,3449203),(727,43433863667734),(728,68725987016733),(730,1842040973782655010),(735,1139531116678127770),(736,842273197286178931),(739,12282150963),(746,129208187412594),(751,138554572185715),(763,119861197004915),(771,842273747041992818),(773,102816619348082),(779,109413957820530),(789,981904030208155763),(811,2072758),(826,8265082711149895884847),(831,1843382),(836,118761685827751),(881,968376736504078491),(936,1585320401255915597),(939,12322780866295170981919),(943,413),(956,1080983767806124125),(962,1008892086827352125),(963,1450044),(965,123155973406736),(967,1548336),(972,1134992878205673552),(975,1747464832456163372),(977,132506184548448),(979,3514721),(986,343),(992,43433863667738),(999,1585335794821455960),(1002,123159665098841),(1009,58830449360938),(1012,68725987041360),(1017,138550948626493),(1019,13356163238),(1020,8634112177563386011744),(1024,1135030266030686301),(1032,1666400589322010674),(1047,1053962723422486682),(1049,118210855952538),(1052,6510272592),(1053,1135020363647705166),(1054,1058466323049865370),(1055,131951059410991),(1058,118211594346646),(1068,1139531115805499549),(1074,6510313560),(1076,990912328639144093),(1077,98410317701146),(1082,563003285842837578),(1088,9298086833846011830353),(1089,193520556695625),(1090,7600761199081552486428),(1093,9298167939323516395550),(1096,37782879903088132489469969),(1098,1499279),(1106,193520556802135),(1108,14497276114),(1110,13960339658),(1111,13355929156955920621615),(1112,9298140884736309698590),(1116,12987642854854590472272),(1118,1058466873409683661),(1122,15503646879),(1128,8265069173412978876431),(1132,118209782366238),(1142,129207314809039),(1145,113810125045910),(1149,100617260621977),(1153,15503646873),(1154,1080977170870165519),(1160,9298212923639857995875),(1163,8265123242997524987979),(1164,927841588460380186),(1165,115458788040793),(1168,32438747373585),(1169,481918149437284378),(1172,15975961355441253113870),(1174,100615985512598),(1175,12282224794),(1183,9298086840441269624910),(1190,9298212957725321977899),(1192,13356163222),(1197,16107430033),(1198,1139531116342124698),(1208,856725236946700783730016108570),(1209,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8420bbc4af0139 0x12ac01d418f80f6 0x57c04e86ad023a 0xd6c3d380c9031e) (w 0x1104055411d8106 0x78c30940d181a2 0x4c0c2849f019a 0x12415688ed0956)) (q (w 0x23cc068811d010a 0x132c04e80c900f6 0x1e8a0c2c08306a2 0x61406e8675080e) (w 0x4740c7815f018e 0x20c03d88f301a2 0x272068c09d0192 0x354005411d8956))) (q (q (w 0x47401d86bb0142 0x1abc0bb86ad0966 0x23cc04280490cb6 0xd6c3d380c900f6) (w 0x127425e403b8106 0x1cac392894d06fe 0xce405f82d1023a 0x93c1ad856507c2)) (q (w 0x127c0f18217115a 0x57c06e82ad0026 0x23cc04283510996 0xec03d80c701a2) (w 0x20c06480490966 0x1c2c2b0870481bb 0xec06e811d095e 0x34403d88f3010a)))) (q (q (q (w 0x20c04e80c9018e 0xee04180c9118a 0x20e024807d0435 0x256c41f832b0165) (w 0xd4434f807b0076 0x2ce03f8268813b 0x15602a809d0315 0xfa04ec0750235)) (q (w 0xffc17f40c7812e 0x101c0f185250193 0x406c85f481a3 0x404e863a81b3) (w 0x137204ec0010bea 0x11240ef833d0676 0x192431b82470772 0x190432382b702fa))) (q (q (w 0x18f401d85d10506 0x36404e81270002 0xacc2a140d98002 0x220c1bd83bb10ca) (w 0x174426080df0c8e 0xee43d3817d02f6 0x784324863706b6 0xec00086410c7a)) (q (w 0x27406c86150bea 0x13041bd40018002 0x3662558054813b 0x138c01380970049) (w 0x10e02a80010086 0x11f40bf84450941 0x178c0fb81e70706 0x1ab433186270e16))))) (q (q (q (q (w 0x14a42b885b70756 0x3763f9803b0ebe 0x9407b80cd02be 0x1a402380ca81bf) (w 0x204023c0a10b3a 0x3dc0af82670c0a 0x107c06f80250076 0x15c42be86048103)) (q (w 0x2043af811b8076 0x10c20f80d901be 0xadc41c40818002 0x47636c85eb01bf) (w 0xdd407b833902bd 0x11c07341278076 0x15c41d580cd04ce 0x3dc0af803b0ebe))) (q (q (w 0xfcc1fe4047804a 0x149402983bf05aa 0x1fe438281e3043e 0x198c36987030e16) (w 0x3dc0af80470d5a 0x16243af85b7004a 0x11e01d83610b26 0x3343f981270a15)) (q (w 0x1d7c06c80470236 0x402180250102 0x11e18c84f68087 0x16dc44180d104f1) (w 0x1a54347875f0ae2 0x15434586590d2e 0x4f430940538076 0x3ac0948199127e)))) (q (q (q (w 0x13640e383e910ca 0x17ec1af80851236 0x33c089803d0fe6 0x16ac1ad87a700f6) (w 0x12ac1a884cb0ebe 0x34c01d83e300aa 0x1ab433181628103 0x3463af85b70a52)) (q (w 0x3740af895100e5 0x2042428071019a 0xf8c02a84ab01a2 0x40218053083e) (w 0x23c050892e80e7 0x1e9c068808100e6 0x15420f84ab06b6 0x402180530076))) (q (q (w 0x214491860c80e7 0x33c01e87f30bf6 0x20606980d900f6 0x126402880470c4d) (w 0xd72023c6630d5a 0x119c13f82ff05f6 0x11f420381e30946 0x93c12980470e16)) (q (w 0x1c14457812b0856 0x198c36987030ff2 0x16dc2d586ad0dfe 0xd842c985890ebe) (w 0x11e01d83070b4a 0x1462f589210c5d 0x3462ee89210c41 0x173c0f085c70389)))))) (q (q (q (q (q (w 0x14409580d10066 0xec1a884cb0a1a 0x5b406685fa8067 0xcc050892c80a3) (w 0x20406c807b00a2 0x10c0298073008e 0xec445240338002 0x2cc02a84ab02be)) (q (w 0x11e029835b0f4e 0x5943fc85530e09 0x15435686d30de6 0x164c3af85b70a52) (w 0x46a028c03b06c2 0x57c02a84ab04ae 0x1e9c3af80530166 0x144023803b06b6))) (q (q (w 0xce00080430066 0x401288c50001 0x12bc02a40338066 0x16c436f40338066) (w 0x272021c6d30c42 0x11e27b886502f6 0x24b2028c07f04f9 0x1440af859d00d2)) (q (w 0x181400080330142 0x334019805104ce 0x146000818d0142 0x63403f82ed1089) (w 0x17ca019c0330002 0x4c40c64047808e 0x3bc02340538002 0x1e6402183e9056a)))) (q (q (q (w 0xeac06982670bf6 0x16ac2b8815f0076 0x1e2c1b085890ebe 0x1fcc02983b902fa) (w 0xcc028800101b2 0x1d7c066811a8067 0xcc02a84ab019e 0x2ac41940438002)) (q (w 0x4041ba8331065a 0x2362023c07f0076 0x189c04681e110d6 0x2ec02180470d5a) (w 0x11e000818d0066 0x10c08084ab0755 0x1d7c2b8803300aa 0x57c01d8001031a))) (q (q (w 0x65c47d403b808e 0x2340f084630c0a 0xec35680430c4e 0x12bc0198001031a) (w 0x40c688c500aa 0xce133859c8003 0x1a7a01dc1c10001 0xe442374043828e)) (q (w 0x2164122839912ba 0x11e00080a303e6 0x2028c5c10001 0x7bc00040538346) (w 0x1ce049800080ab 0x203fc0a30001 0x74c0004081814a 0x24e04f8000811b))))) (q (q (q (q (w 0x204ec1d50001 0x76c000409f83ae 0x28e01d81328143 0x4ba052c03b0335) (w 0x69400040ab8076 0x2ee09a80008167 0x2066c1cf0001 0x15e400040cf8a02)) (q (w 0x36608b800081a3 0x206ec8690001 0xb8c00040e78802 0x3be179800081d7) (w 0x207bc5850001 0xec04d41018282 0x44e0a280008137 0x208bc6070001))) (q (q (w 0x52c000411b8dc6 0x4a60a88000824f 0x2095c60b0001 0x185c000412f8272) (w 0x4d601d84468267 0x208fc11f0001 0xc000413988c2 0x4f60ad80008007)) (q (w 0x20a0c14f0001 0x5c40004145835a 0x53e0ba80008297 0x205ac0b50001) (w 0xec1f740018576 0x17c261846c8077 0x92430d415180ba 0x2341e0415b8d46)))) (q (q (q (w 0x35430d416386e2 0x59632c86970d46 0xd92003c0070005 0x8cc17382ad08ba) (w 0x55e061815682db 0x57c3af857102b5 0x5b40ab80ff00aa 0x90412f80fd0956)) (q (w 0x10c0a5804b009a 0xce4291415b813e 0xe6c351416d82be 0x169425581718986) (w 0x56c41782d1060e 0x56e03980430d2a 0x5940bac4ab0085 0x56c34a808500fe))) (q (q (w 0x1342b780fc82b7 0x5b2026c04b05ba 0xbac34a804d0f6a 0xdc4021844d05a2) (w 0x13603983e102b6 0x1cc09084c30a95 0x2340258241049e 0x1fe4044404b809a)) (q (w 0x244439240898e0a 0x169423684ab08fa 0x20bc16883070396 0x65c03980430096) (w 0x1a52025c04d011a 0x58c16887b502da 0x12c0808157105e 0xf84026808d019a))))))) (q (q (q (q (q (q (w 0x49a025c04300e6 0x27405081dd0f0e 0x1a542558164809b 0x10c028808500fe) (w 0x2dc05e409d8096 0x134029815901fe 0x10c0a5804b013a 0x11627180448097)) (q (w 0x13638580670dbd 0x3ac0a080970369 0x1cc09f81150a7a 0x19e003804a80a7) (w 0x224408833108e9 0xfc0138197032a 0x1d7c2b880970246 0x48425583070b4a))) (q (q (w 0xbc4029882f05a2 0x25c05e408980a6 0x3dc0ae40898112 0x27a04ec4ab0166) (w 0x14f406180eb0f1e 0xf8404e808902f2 0x12c021806700a6 0x25c09d81be80a7)) (q (w 0x12c0298115011a 0x23c03a811e80cf 0x189a03ac75f0ae2 0x5d40268075063a) (w 0x138c06180eb0246 0x1fc03381790a7a 0x10c0298097000e 0x18ac34440438096)))) (q (q (q (w 0x4e2fb80270026 0x1a6c34989730d1d 0x159c249810e804f 0x1a8c34b86930097) (w 0x10c34f84ab083e 0x16d41cb404d8d2a 0xae419e833b0936 0x175c2b383730fd2)) (q (w 0x196434b86930d46 0x10c32b869f008a 0x140c05540458d2a 0x7f409683a90292) (w 0x1a3c351847d004e 0x13a434986970d3a 0x164c3af857106a2 0x10c32b863b06c2))) (q (q (w 0x102a013c04d008a 0x159c16788750672 0x1a8c12a87511106 0x1a5c34e86930d1e) (w 0xf32029c75f0ae2 0x219445283ad0ea2 0x22c4320826112e2 0x9c02986490c8a)) (q (w 0x1d7c1ad85710716 0x13402280430cae 0x1e00380278d2a 0x11602183e301b2) (w 0x11408b80b50151 0x116013804300e6 0x1b82026c11d0dd5 0x14e36885e101be))))) (q (q (q (q (w 0x1b3c033c33903e1 0xb5c2aa40758cba 0xc9c1e9839706de 0x1d440fe8883059e) (w 0x14c03a825503d2 0xd4427482f7009a 0xd842c9875f0ae2 0x3aa026c3070b4a)) (q (w 0x4f409180130186 0x13422582fc8027 0x10c0a380c70026 0x4e0038045004e) (w 0x1b4c16781fd0075 0x1bcc38287f9122e 0x13a42c980130c8e 0x114003835106c2))) (q (q (w 0x48c09c40078086 0x1141f080070166 0x94003c0270086 0x4c09880068027) (w 0x114a009c67f000f 0x4a013c0cd0536 0x1e00384af028e 0x4e03983e5018a)) (q (w 0x1a4c30d808b06ed 0x18ec34e86a30d1e 0x10e04d85d08077 0x1a7c022c3e502cd) (w 0x1360288073000e 0x1a029c14f01c5 0x14a03ac69f02e6 0x14e056803f095e)))) (q (q (q (w 0x226085800d0219 0x20bc175802700a6 0x1d434f80070956 0x9e026809f00e6) (w 0xec02a808901fd 0x1c255809f004e 0x1d405d80730d3e 0x3340448100804f)) (q (w 0x1a7c0268027000e 0x56405680bc804f 0x1c34f8027028a 0x4c0398044804f) (w 0x13440034013800e 0x191a01dc00702e6 0x2b401f891902ca 0xec013808500fe))) (q (q (w 0x1c34f84ab095e 0x222c0218646808b 0x18dc00286450c82 0x2bc056803f1232) (w 0x12bc01d8027010a 0x1c009869f0956 0x59400e4005808a 0x12ac02280051002)) (q (w 0x21401d869f095e 0x2e2002c073004e 0x41c006801388b6 0x1a7c00380ad022a) (w 0x360a38005800a 0x1cc1f287f70205 0x7600380050212 0x42400e81290299)))))) (q (q (q (q (q (w 0x760038005001a 0x33c09980130275 0x14084800d003a 0x1e142854005800e) (w 0x62400240078e16 0x9cc1e9879e800b 0x1a3a006c51f0fc6 0x843498757107a)) (q (w 0x19641f883fb05b6 0x7c05140138d2e 0x11a4168801302de 0x13f428980a50396) (w 0x16c0bd82ff0366 0x107c18d80c10012 0x13241a886970cb2 0xd84263835b0a9e))) (q (q (w 0xb3a009c3070b4a 0xb2c34982ab049e 0xac0c180ed0286 0x11f400885d70026) (w 0x1a5c34d863b0d46 0x195c34f80050cb2 0x141c03281348027 0x11a41ad84c90182)) (q (w 0x4d200ec3070b4a 0x11a4032801d006a 0x1a8c261847d0d3a 0x169432c863b02e2) (w 0x195c0028013060e 0xd84263816a8027 0xd62578694804f 0xaac349824f0b0e)))) (q (q (q (w 0xb2c060802b0222 0x1a3c2eb84c90716 0x1a8c3e0801106b6 0x1432c86970c76) (w 0x195c34f8013010a 0x1a5c32c80ec8077 0x3040a886570d46 0x13a42d2863b073a)) (q (w 0xec0428351060e 0x262009c0050026 0x8e00282170046 0x2c201dc12502dd) (w 0x1a5c32c812d03fe 0x1a3c1ad87a70c76 0x1434f80350d46 0x82445240358cae))) (q (q (w 0x57c34a87d51072 0x15c42d584af08fa 0xd417c869f0ebe 0xfdc32b82190d46) (w 0x240c2ff40138026 0xfe02380e6806b 0xe41a882810b5d 0xc6c03481bc8087)) (q (w 0x4c00289050232 0x54c29b86f8808b 0x1942023c6690086 0xed40704045808a) (w 0xfc2df839501fa 0x16c04a806c807f 0x13401f86f8809b 0x1b6c18d87c1010a))))) (q (q (q (q (w 0xc440028669120a 0x10940ff812c807f 0x241436d872f0e0e 0xd6c3d386690e2a) (w 0xfe002803f009b 0x82c0db807901f9 0x241406080850a12 0x4c01f835b0992)) (q (w 0x14dc212403f800a 0x1c5448286f90182 0xd6c2648669007e 0x8400d403f800a) (w 0x1c8c1d082470182 0x241436d87070dda 0x13242a786690e2a 0xfc022800506b6))) (q (q (w 0x8607781bc8037 0x141a889051251 0xcb200dc6510036 0x153c1f28023054e) (w 0x1f04042831b00d2 0x8e36d800506b6 0x1bb403382f10df1 0x1c1c33487150046)) (q (w 0x1436d87c1010a 0x61c28384b88047 0x1f040bd805b0046 0x1b6c39384250636) (w 0x1438a8669120a 0x8e002804d0036 0x2044168882f008d 0x1cbc0d98513014a)))) (q (q (q (w 0x1694042805b095a 0xc1c212831b0f82 0x1b6c3348715000a 0x7600e83ce807f) (w 0xfc0c384ad0bbe 0x8c33489050e4e 0x194400d80050026 0x13d4082803a8037)) (q (w 0xbc23540238366 0x3c41ae847f0676 0x1e9c38582471106 0xc1c2d2818106b6) (w 0x6cc2788468805f 0x65c0c0802f08fa 0x1a40bd80e90372 0x16bc021850d0b4a))) (q (q (w 0xe41fb8351060e 0x582017c4ab083e 0xbfc0d9830d09ea 0xbc002403b81d2) (w 0x113c00c80c8805f 0xd6c3d3888303ea 0x1caa01fc75f0b6e 0x1434074871d0046)) (q (w 0x1c12022c03906a2 0x11401f86ff0046 0x143402d80e90086 0xbc1a885af0f82) (w 0x4c00d84ab07ee 0x5ba017c0050072 0x16c01d403f8146 0x6c257802e8077)))))))) (q (q (q (q (q (q (w 0x14340748022805f 0xd2022c03906a2 0x2042017c013005e 0xc6c076806300c2) (w 0xd618385a5073a 0x11e02e805f0395 0x4bc2d780690041 0x4c14c83e3000a)) (q (w 0x32010c02f0036 0xf5c0bd8507024a 0x1c9438e872b0852 0x1f04074805b0956) (w 0xd4428680390b5e 0x6c0108299000a 0xec214400d805e 0x8628680e90e1a))) (q (q (w 0xee02d821f0121 0x80c17d84450839 0x144c052881105c2 0x5ec17f81b30a76) (w 0x13628680e90852 0x13400c81f50085 0x16dc1ad854f0076 0x3a418385a50ebe)) (q (w 0x16c1a8850d0072 0xfa00cc5af0f82 0x5ec0d983f109fa 0xee28680e90852) (w 0x7f401d81350301 0x3a402d80210032 0x132401c85af0f82 0x16941a8850d06b6)))) (q (q (q (w 0x6620f8005060e 0x11a418983f9092d 0x1340b780a51022 0x6cc04a801f0a26) (w 0x132406084290076 0x1d7c2d5850d06b6 0x11c1a883070b4a 0x11c076801f806a)) (q (w 0x1b5432e883b006a 0x1420f80190dae 0x11421440198932 0xe4074870d0e42) (w 0x1f0402d83510a1a 0xf5c00e40218b5e 0xd4428680e9003e 0x141c09a401d88fa))) (q (q (w 0x741f387110302 0x1f04074805b0042 0xd4428680390b5e 0x3b200fc3070b4a) (w 0x20ec00e8035008e 0x7c36b86d50cba 0xbc00684990032 0x6a006c013000a)) (q (w 0x4b420240198956 0x192431b817b0982 0x13040968646803b 0x18540f585f501b6) (w 0x195400e831d0772 0x6c1ad87a70032 0x1432086490c6e 0x2254259400d801a))))) (q (q (q (q (w 0x4c0018013001a 0x1f401e400d801a 0x6a407c80f28027 0xbba00cc11300a2) (w 0x1ec01e80cb107e 0x1a7c006800506a2 0x1be43bc82de8037 0x1b6c38a86690e0e)) (q (w 0x6c0498081010a 0x3ec001401d801a 0x1a7c00d8081003a 0x7b44424003801a) (w 0xac29380268037 0x1403e80130196 0x4e00680510242 0xca00ec4ab0005))) (q (q (w 0x57c01e80d300d2 0x1e9c02b83aa803f 0x740af801f06b6 0xc52009c00d0026) (w 0x95a00fc07d1066 0x740af85f901a6 0x4c1ad87a7003e 0x32009c695001a)) (q (w 0x2202009c013125e 0x1a5200ec3bb089e 0xd6c3d384ab1172 0x50c03780290562) (w 0x4c006804911e6 0xa5c00280190006 0x2202009c00d0026 0x17e4069801d0036)))) (q (q (q (w 0x12ac40080070766 0x204049835b0f4e 0x6600680030026 0x198437e80d50c49) (w 0x12ac40083570de6 0x57c18385a505ee 0x34c1d5815e8037 0x21943d3811b04ce)) (q (w 0x12ac400800706b6 0x4c04080930006 0x32003c019001a 0xa003c0070106) (w 0x20404980850036 0xe003800d0026 0xc741474007895a 0x12bc06b883f0e5e))) (q (q (w 0x140068003000e 0x17e4003c0d10007 0x3fc20b85d4801b 0x4e1ef812f010e) (w 0x625580030001 0x1b7a007c003001d 0x5a42eb4019878e 0xbac00a80fc8037)) (q (w 0xadc2eb8013002e 0x1a5434788390562 0x3c016848502be 0x1a7c006800307be) (w 0x234401c8018801f 0x106c22f817909fe 0x11dc109848f01ea 0x48404688bd0016)))))) (q (q (q (q (w 0xcc409b808500fe 0x9f417483a7006e 0xbb403b88a9076a 0x14255800d0006) (w 0x1f5402786a28017 0x1a5c34a868f0d36 0x12ac001800b02be 0x2e31d869f001e)) (q (w 0xc2421b808d08ed 0xb7422a828705d6 0x2c13288ad058a 0x2e00380030d3e) (w 0x1a54349804b0d45 0x4005841f0d2e 0x6003867f000e 0x2e006804101c9))) (q (q (w 0x1ac07680230011 0xd841a88031098e 0x1a74351805902be 0x1432c86970d2a) (w 0x195c1fb80010006 0x1a3c448823e801f 0x6c2bd4013801a 0xbe419887cf0016)) (q (w 0x1a4c34b86590026 0x7b430d80a7000a 0x1a8c34983730936 0x195c00786950d3a) (w 0x8741ff400b8002 0x2416882ff017e 0xdb430d80ed01ba 0x21942d8856500d6)))) (q (q (w 0x1f541ad803106a2 0x1a5c34a86a30d36 0x195c0c9815f0cb2 0x400283e10006) (w 0x55424540018016 0x442b385d7067a 0x1a5c34a86a30d26 0x432b875f0cb2)) (q (w 0x1c31d800d000a 0x94000c0070cfe 0x14038812a800b 0x680030002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h69 h80 h95 h96 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),(R Z3929 u12 12)⟩,⟨(R u67 Z558 67),(R u98 Z1936 98),Z2971,Z4028⟩,⟨Z917,(R u34 Z2134 34),Z3524,Z4134⟩,⟨(R (R Z1205 u20 20) u56 56),Z2345,Z3774,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1768 u3 3),Z2707,Z3949⟩,⟨Z648,(R Z1984 u55 55),(R (R Z3199 u61 61) u64 64),(R Z4047 u27 27)⟩,⟨Z1023,Z2200,Z3594,Z4153⟩,⟨Z1265,Z2376,Z3833,Z1265⟩⟩,⟨⟨(R u67 Z333 67),(R u98 Z1826 98),(R Z2776 u56 56),Z3969⟩,⟨(R (R Z748 u16 16) u31 31),Z2040,Z3328,Z4083⟩,⟨(R (R Z1074 u69 69) u81 81),Z2253,Z3642,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1447,(R Z2456 u64 64),Z3881,Z1447⟩⟩,⟨⟨(R u1 Z423 1),Z1881,Z2912,Z3997⟩,⟨(R (R u80 Z826 80) u96 96),Z2086,Z3462,Z4114⟩,⟨(R u82 Z1119 82),(R (R Z2323 u111 111) u125 125),Z3716,(R u82 Z1119 82)⟩,⟨(R u32 Z1503 32),(R (R Z2537 u81 81) u97 97),Z3908,(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),(R Z3933 u12 12)⟩,⟨Z621,(R u98 Z1943 98),Z2998,Z4033⟩,⟨(R u67 Z949 67),(R u98 Z2151 98),Z3539,Z4138⟩,⟨Z1215,Z2356,Z3789,Z1215⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u67 Z1779 67),(R (R Z2724 u55 55) u61 61),Z3953⟩,⟨(R (R Z666 u69 69) u73 73),(R Z2006 u111 111),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4054⟩,⟨Z1037,(R (R Z2219 u111 111) u123 123),Z3614,Z4159⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 Z2385 63),Z3854,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z344 67),(R u98 Z1837 98),Z2783,Z3973⟩,⟨(R u80 Z755 80),Z2046,Z3337,(R Z4095 u56 56)⟩,⟨(R u18 Z1081 18),Z2267,Z3670,(R u18 Z1081 18)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2461 u16 16) u64 64),Z3885,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z512,(R (R Z1901 u69 69) u97 97),(R (R Z2934 u59 59) u61 61),(R Z4009 u56 56)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2093,Z3467,Z4118⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2327 u125 125),Z3735,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1514 32),(R u34 (R u18 Z2557 18) 34),Z3912,(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u98 Z1740 98),(R u60 Z2655 60),(R Z3937 u12 12)⟩,⟨Z631,Z1962,(R u60 Z3085 60),(R Z4039 u27 27)⟩,⟨(R u67 Z953 67),Z2170,Z3547,Z4143⟩,⟨(R Z1230 u96 96),Z2361,Z3803,(R Z1230 u96 96)⟩⟩,⟨⟨Z309,Z1789,Z2745,(R Z3957 u56 56)⟩,⟨(R Z694 u16 16),Z2011,(R u128 (R (R Z3316 u96 96) u124 124) 128),Z4058⟩,⟨Z1046,Z2223,Z3619,Z4166⟩,⟨(R u82 Z1332 82),(R u63 Z2394 63),Z3863,(R u82 Z1332 82)⟩⟩,⟨⟨Z356,Z1854,Z2805,(R Z3977 u56 56)⟩,⟨(R u80 Z807 80),Z2064,Z3412,Z4104⟩,⟨(R u18 Z1089 18),(R Z2275 u124 124),Z3688,(R u18 Z1089 18)⟩,⟨Z1481,(R u128 (R u80 Z2480 80) 128),Z3897,Z1481⟩⟩,⟨⟨Z544,(R u34 Z1910 34),Z2958,Z4018⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R (R Z2114 u73 73) u97 97),Z3495,Z4123⟩,⟨(R (R Z1177 u95 95) u119 119),Z2331,Z3758,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1534,(R u98 (R u82 Z2583 82) 98),Z3917,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1751,(R Z2694 u124 124),Z3943⟩,⟨Z637,Z1976,Z3177,(R Z4043 u27 27)⟩,⟨(R u67 Z963 67),(R Z2193 u59 59),Z3561,Z4147⟩,⟨Z1254,Z2365,Z3816,Z1254⟩⟩,⟨⟨Z320,(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3963⟩,⟨(R u80 Z713 80),Z2026,Z3321,Z4062⟩,⟨Z1058,(R u60 Z2229 60),Z3635,Z1058⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 Z2401 63),Z3874,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z415 1),Z1874,(R u128 Z2902 128),(R Z3983 u27 27)⟩,⟨(R u80 Z814 80),Z2076,Z3452,Z4109⟩,⟨(R u82 Z1107 82),(R Z2300 u61 61),Z3697,(R u82 Z1107 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2511,Z3902,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z548,(R u34 Z1918 34),(R (R Z2964 u123 123) u125 125),Z4024⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),Z3503,(R Z4129 u56 56)⟩,⟨Z1182,Z2341,Z3763,Z1182⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2598,(R (R Z3923 u12 12) u27 27),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u34 Z1723 34),(R (R Z2620 u55 55) u59 59),(R Z3930 u12 12)⟩,⟨(R u80 Z604 80),(R u98 Z1937 98),(R u60 Z2977 60),Z4029⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u34 Z2137 34),Z3525,Z4135⟩,⟨Z1211,Z2349,Z3784,Z1211⟩⟩,⟨⟨Z247,(R Z1769 u3 3),Z2719,Z3950⟩,⟨Z654,Z1985,(R (R Z3200 u61 61) u64 64),(R Z4049 u27 27)⟩,⟨Z1025,Z2205,Z3595,(R Z4154 u56 56)⟩,⟨Z1268,Z2377,Z3835,Z1268⟩⟩,⟨⟨Z334,(R u98 Z1827 98),(R Z2779 u56 56),Z3970⟩,⟨(R (R Z749 u16 16) u31 31),Z2042,Z3331,Z4085⟩,⟨(R (R Z1075 u69 69) u81 81),Z2254,Z3651,(R (R Z1075 u69 69) u81 81)⟩,⟨Z1455,(R (R Z2458 u16 16) u64 64),Z3882,Z1455⟩⟩,⟨⟨(R u1 Z424 1),Z1886,Z2921,Z3999⟩,⟨(R (R u80 Z827 80) u96 96),Z2088,Z3463,Z4115⟩,⟨Z1129,(R Z2324 u111 111),Z3719,Z1129⟩,⟨(R u32 Z1504 32),(R (R Z2538 u81 81) u97 97),Z3909,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),(R Z3934 u12 12)⟩,⟨Z622,(R u98 Z1948 98),Z3001,(R Z4034 u27 27)⟩,⟨Z950,(R u98 Z2154 98),Z3540,Z4140⟩,⟨Z1218,Z2357,Z3791,Z1218⟩⟩,⟨⟨Z300,Z1780,(R (R Z2726 u55 55) u61 61),Z3954⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3292 127) 128),Z4055⟩,⟨Z1038,(R Z2220 u123 123),Z3615,Z4161⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 Z2388 63),Z3858,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z345 67),(R u98 Z1839 98),Z2787,Z3974⟩,⟨(R (R Z776 u95 95) u111 111),Z2047,Z3339,Z4097⟩,⟨(R u18 Z1083 18),(R Z2270 u124 124),Z3680,(R u18 Z1083 18)⟩,⟨(R Z1472 u61 61),(R u128 Z2473 128),Z3886,(R Z1472 u61 61)⟩⟩,⟨⟨Z525,(R (R Z1903 u69 69) u97 97),(R (R Z2935 u59 59) u61 61),Z4011⟩,⟨(R u18 (R u1 Z836 1) 18),Z2096,Z3488,Z4119⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3739,(R (R Z1153 u31 31) u55 55)⟩,⟨(R u32 Z1515 32),(R u34 (R u18 Z2560 18) 34),Z3913,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u98 Z1742 98),(R (R Z2670 u20 20) u56 56),(R Z3939 u12 12)⟩,⟨Z632,Z1965,(R u60 (R u28 Z3087 28) 60),(R Z4040 u27 27)⟩,⟨(R u67 Z960 67),Z2174,Z3553,Z4144⟩,⟨(R Z1232 u96 96),Z2362,Z3806,(R Z1232 u96 96)⟩⟩,⟨⟨Z310,(R u67 Z1790 67),(R (R Z2747 u119 119) u125 125),Z3958⟩,⟨(R Z695 u16 16),Z2013,Z3317,Z4059⟩,⟨Z1048,Z2224,Z3620,Z1048⟩,⟨(R Z1337 u92 92),(R u63 Z2396 63),Z3866,(R Z1337 u92 92)⟩⟩,⟨⟨Z402,Z1855,Z2898,Z3978⟩,⟨(R u80 Z808 80),Z2065,Z3424,Z4105⟩,⟨(R u18 Z1094 18),Z2276,Z3691,(R u18 Z1094 18)⟩,⟨Z1490,(R u128 (R u80 Z2481 80) 128),Z3898,Z1490⟩⟩,⟨⟨Z545,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z4020⟩,⟨(R u82 Z906 82),(R (R Z2115 u73 73) u97 97),Z3496,Z4124⟩,⟨(R (R Z1179 u95 95) u119 119),Z2332,Z3759,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1536,(R u98 (R u82 Z2586 82) 98),(R Z3918 u12 12),Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1752,(R Z2697 u124 124),(R Z3944 u27 27)⟩,⟨Z639,(R Z1979 u55 55),Z3194,(R Z4044 u27 27)⟩,⟨(R u82 Z1000 82),(R Z2195 u59 59),Z3589,Z4148⟩,⟨(R (R Z1256 u26 26) u27 27),Z2368,Z3817,(R (R Z1256 u26 26) u27 27)⟩⟩,⟨⟨(R Z323 u3 3),(R u34 Z1801 34),Z2753,(R Z3964 u27 27)⟩,⟨Z724,Z2029,Z3323,Z4064⟩,⟨Z1064,(R u60 Z2235 60),Z3637,Z1064⟩,⟨(R (R Z1391 u92 92) u123 123),(R u63 Z2402 63),Z3875,(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z417 1),Z1875,(R u128 Z2903 128),Z3985⟩,⟨(R u80 Z816 80),Z2077,Z3456,(R Z4110 u56 56)⟩,⟨(R u82 Z1108 82),(R Z2302 u61 61),Z3703,(R u82 Z1108 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2512,Z3904,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z555 67),(R u34 Z1922 34),Z2965,Z4025⟩,⟨(R u82 Z912 82),(R u34 Z2122 34),Z3505,Z4130⟩,⟨(R u32 Z1184 32),Z2342,Z3764,(R u32 Z1184 32)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2610,(R Z3924 u12 12),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u34 Z1726 34),Z2630,(R Z3931 u12 12)⟩,⟨Z618,(R u98 Z1938 98),(R Z2990 u26 26),(R Z4030 u56 56)⟩,⟨(R (R (R Z941 u3 3) u20 20) u27 27),(R u98 Z2145 98),Z3536,Z4136⟩,⟨Z1212,Z2351,Z3786,Z1212⟩⟩,⟨⟨Z249,Z1777,(R (R Z2721 u55 55) u61 61),Z3951⟩,⟨Z660,Z1997,(R (R Z3201 u61 61) u64 64),Z4051⟩,⟨Z1027,Z2211,Z3596,Z4157⟩,⟨Z1274,Z2378,Z3837,Z1274⟩⟩,⟨⟨Z336,(R u98 Z1828 98),Z2781,Z3971⟩,⟨(R u80 Z751 80),Z2043,Z3333,Z4091⟩,⟨Z1076,Z2258,Z3661,Z1076⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2459 u16 16) u64 64),Z3883,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z426 1),Z1892,Z2922,Z4005⟩,⟨(R (R u80 Z828 80) u96 96),Z2089,Z3464,Z4116⟩,⟨Z1130,(R (R Z2325 u111 111) u125 125),Z3722,Z1130⟩,⟨Z1509,(R (R Z2539 u81 81) u97 97),Z3910,Z1509⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u98 Z1737 98),(R (R Z2646 u119 119) u123 123),(R Z3935 u12 12)⟩,⟨Z628,Z1958,(R Z3015 u124 124),(R Z4036 u27 27)⟩,⟨(R u67 Z951 67),(R u98 Z2157 98),Z3543,Z4141⟩,⟨Z1224,Z2358,Z3794,Z1224⟩⟩,⟨⟨Z302,(R u67 Z1781 67),Z2732,Z3955⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),Z4056⟩,⟨Z1039,(R (R Z2221 u111 111) u123 123),Z3616,(R Z4162 u56 56)⟩,⟨(R u82 Z1319 82),(R u63 Z2390 63),Z3860,(R u82 Z1319 82)⟩⟩,⟨⟨Z346,Z1850,Z2788,Z3975⟩,⟨(R u80 Z804 80),Z2051,Z3341,Z4101⟩,⟨(R u18 Z1087 18),(R Z2272 u124 124),Z3684,(R u18 Z1087 18)⟩,⟨(R (R Z1473 u31 31) u61 61),(R u80 Z2474 80),(R Z3895 u12 12),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u12 12) u27 27),Z1905,(R (R Z2938 u59 59) u61 61),Z4015⟩,⟨(R u18 (R u1 Z838 1) 18),Z2102,Z3489,(R Z4120 u56 56)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2329,Z3745,(R (R Z1154 u31 31) u55 55)⟩,⟨(R u32 Z1516 32),(R u34 (R u18 Z2561 18) 34),(R Z3914 u56 56),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z3940⟩,⟨Z633,Z1969,(R u60 (R u28 Z3091 28) 60),(R Z4041 u27 27)⟩,⟨Z961,Z2185,Z3559,(R Z4145 u56 56)⟩,⟨(R Z1233 u96 96),Z2363,Z3810,(R Z1233 u96 96)⟩⟩,⟨⟨Z314,(R u67 Z1791 67),(R (R Z2748 u119 119) u125 125),Z3960⟩,⟨(R u80 Z700 80),Z2016,Z3318,Z4060⟩,⟨Z1051,(R u60 Z2226 60),Z3632,Z1051⟩,⟨(R (R Z1388 u92 92) u95 95),(R u63 Z2398 63),Z3868,(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R u1 Z408 1),Z1866,(R u128 Z2899 128),Z3980⟩,⟨(R u80 Z810 80),Z2067,Z3445,Z4106⟩,⟨(R u18 Z1095 18),(R Z2297 u61 61),Z3692,(R u18 Z1095 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2488,Z3900,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z546 67),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨(R u82 Z907 82),(R (R Z2116 u73 73) u97 97),Z3498,Z4125⟩,⟨(R (R Z1180 u95 95) u119 119),Z2333,Z3760,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R u98 (R u82 Z2587 82) 98),(R Z3919 u12 12),(R u32 (R u28 Z1617 28) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1754,(R Z2699 u124 124),Z3945⟩,⟨Z643,(R Z1982 u55 55),Z3196,(R Z4045 u27 27)⟩,⟨(R u82 Z1009 82),(R Z2196 u59 59),Z3591,Z4151⟩,⟨(R (R Z1259 u26 26) u27 27),Z2370,Z3823,(R (R Z1259 u26 26) u27 27)⟩⟩,⟨⟨(R u67 Z331 67),(R u34 Z1810 34),Z2761,Z3965⟩,⟨Z735,(R Z2034 u56 56),Z3325,Z4079⟩,⟨(R (R Z1070 u69 69) u81 81),(R u60 Z2240 60),Z3639,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2435,Z3878,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),Z1877,(R u128 Z2905 128),Z3993⟩,⟨(R u80 Z818 80),Z2080,Z3458,Z4111⟩,⟨(R u82 Z1109 82),Z2307,Z3704,(R u82 Z1109 82)⟩,⟨Z1500,Z2513,Z3906,Z1500⟩⟩,⟨⟨(R u67 Z556 67),(R u34 Z1924 34),(R u60 Z2966 60),Z4026⟩,⟨(R u82 Z914 82),(R u34 Z2126 34),Z3517,Z4132⟩,⟨(R u32 Z1190 32),Z2343,Z3765,(R u32 Z1190 32)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),(R Z3926 u12 12),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),(R Z3932 u12 12)⟩,⟨Z620,(R u98 Z1942 98),Z2997,Z4031⟩,⟨Z948,(R u98 Z2148 98),Z3538,(R Z4137 u56 56)⟩,⟨Z1214,Z2354,Z3787,Z1214⟩⟩,⟨⟨Z262,Z1778,(R (R Z2722 u55 55) u61 61),Z3952⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z2005 u111 111) u119 119),(R Z3228 u125 125),Z4053⟩,⟨Z1032,(R (R Z2217 u111 111) u123 123),Z3613,(R Z4158 u56 56)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2379,Z3848,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z343 67),(R u98 Z1836 98),Z2782,Z3972⟩,⟨(R u80 Z752 80),Z2045,Z3335,Z4093⟩,⟨(R u18 Z1077 18),Z2262,Z3665,(R u18 Z1077 18)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2460 u16 16) u64 64),Z3884,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u12 12) u26 26),(R (R Z1900 u69 69) u97 97),(R (R Z2933 u59 59) u61 61),Z4007⟩,⟨(R (R u80 Z829 80) u96 96),Z2091,Z3465,Z4117⟩,⟨Z1132,(R (R Z2326 u111 111) u125 125),Z3733,Z1132⟩,⟨Z1510,(R u34 (R u18 Z2551 18) 34),Z3911,Z1510⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u98 Z1739 98),Z2647,(R (R Z3936 u12 12) u56 56)⟩,⟨Z630,Z1959,(R Z3017 u124 124),(R Z4038 u27 27)⟩,⟨Z952,(R u98 Z2160 98),Z3546,Z4142⟩,⟨Z1227,Z2359,Z3799,Z1227⟩⟩,⟨⟨Z308,(R u67 Z1782 67),Z2736,Z3956⟩,⟨Z671,(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),Z4057⟩,⟨Z1044,(R (R Z2222 u111 111) u123 123),Z3618,(R Z4164 u56 56)⟩,⟨(R u82 Z1323 82),(R u63 Z2392 63),Z3861,(R u82 Z1323 82)⟩⟩,⟨⟨Z353,Z1852,Z2793,Z3976⟩,⟨(R u80 Z805 80),Z2063,Z3385,Z4103⟩,⟨(R u18 Z1088 18),(R Z2274 u124 124),Z3686,(R u18 Z1088 18)⟩,⟨Z1478,(R u128 (R u80 Z2477 80) 128),Z3896,Z1478⟩⟩,⟨⟨(R u67 Z543 67),(R u34 Z1906 34),Z2948,(R Z4017 u27 27)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2112 u73 73) u97 97),Z3491,Z4121⟩,⟨(R (R Z1155 u31 31) u55 55),Z2330,Z3756,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1532,(R u98 (R u82 Z2577 82) 98),Z3915,Z1532⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1746,Z2680,Z3941⟩,⟨Z634,Z1973,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4042 u27 27)⟩,⟨(R u67 Z962 67),(R Z2191 u59 59),Z3560,(R Z4146 u56 56)⟩,⟨Z1235,Z2364,Z3813,Z1235⟩⟩,⟨⟨Z315,(R u67 Z1792 67),(R (R Z2750 u119 119) u125 125),Z3961⟩,⟨(R u80 Z701 80),Z2020,Z3319,(R Z4061 u56 56)⟩,⟨Z1053,Z2228,Z3633,Z1053⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 Z2399 63),Z3873,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z414 1),Z1867,(R u128 Z2900 128),Z3981⟩,⟨(R u80 Z812 80),Z2070,Z3451,Z4108⟩,⟨(R u82 Z1103 82),(R Z2299 u61 61),Z3696,(R u82 Z1103 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2499,(R Z3901 u27 27),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u67 Z547 67),(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨(R u82 Z909 82),Z2117,Z3500,Z4126⟩,⟨(R (R Z1181 u95 95) u119 119),Z2339,Z3762,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2594,(R Z3922 u12 12),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1763,Z2700,Z3947⟩,⟨Z647,(R Z1983 u55 55),(R (R Z3198 u61 61) u64 64),(R (R Z4046 u27 27) u56 56)⟩,⟨(R Z1021 u92 92),Z2198,Z3593,Z4152⟩,⟨Z1262,Z2371,Z3830,Z1262⟩⟩,⟨⟨(R u67 Z332 67),(R u34 Z1811 34),Z2762,Z3967⟩,⟨(R (R Z747 u16 16) u31 31),Z2039,Z3327,Z4081⟩,⟨(R (R Z1072 u69 69) u81 81),Z2250,Z3641,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2446,Z3880,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),Z1880,(R Z2908 u119 119),Z3995⟩,⟨(R u80 Z821 80),Z2083,Z3460,Z4113⟩,⟨(R u82 Z1115 82),Z2320,Z3706,(R u82 Z1115 82)⟩,⟨(R u32 Z1502 32),Z2525,Z3907,(R u32 Z1502 32)⟩⟩,⟨⟨Z557,(R u98 Z1932 98),(R u60 Z2968 60),Z4027⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z2132 34),Z3521,Z4133⟩,⟨(R u32 Z1196 32),Z2344,Z3773,(R u32 Z1196 32)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),(R Z3928 u12 12),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
