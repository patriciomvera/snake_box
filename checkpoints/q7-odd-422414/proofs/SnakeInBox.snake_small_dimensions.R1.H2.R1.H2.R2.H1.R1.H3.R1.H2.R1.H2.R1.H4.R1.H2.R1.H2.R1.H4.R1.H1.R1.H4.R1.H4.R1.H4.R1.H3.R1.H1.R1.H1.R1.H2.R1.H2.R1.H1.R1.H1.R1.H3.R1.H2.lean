import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2398494 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131956428636256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466419) (lf 66526426882121) (lf 3162407)) (node (lf 5301854223) (lf 4094058523) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 12416393353) (lf 50033081294923) (lf 62129722712109) (lf 83572547584016)) (node (lf 1384611) (lf 132505178595529) (lf 66527500640313) (lf 704547))) (node (node (node (lf 9597689991) (lf 136355548954736) (lf 9597689991) (lf 9597689991)) (lf 7852171315) (lf 1117015867454554264) (lf 3522871)) (node (lf 3422773267) (lf 1491102) (lf 1612345298024710182) (lf 3359079)) (node (lf 87421711769747) (lf 129207314768011) (lf 13577380161132188991568) (lf 85772107743256)) (node (lf 127005875314855) (lf 50033618231379) (lf 1999084) (lf 16644333688))) (node (node (lf 1138699) (lf 1396146674501828630) (lf 14698561690) (lf 3178821)) (node (lf 1237015) (lf 14228750536) (lf 57731273269289) (lf 3244397)) (node (lf 17044242358287) (lf 1062963875027697804) (lf 1666395641519816754) (lf 86871887822876)) (node (lf 368683) (lf 1744981) (lf 3195139) (lf 15435874371))) (node (node (lf 24740957921293) (lf 3825639449) (lf 6376087631) (lf 3490127)) (node (lf 84023517438318590189256710) (lf 5436416071) (lf 1080992019110232232) (lf 3309941)) (node (lf 15100780689) (lf 53331750412365) (lf 13724918087123332661300) (lf 10603749406)) (node (lf 15906218155) (lf 52232775720983) (lf 3211543) (lf 827478)))) (node (node (node (node (lf 1204363) (lf 15704342629) (lf 1204363) (lf 1204363)) (lf 7717969971) (lf 66526963769417) (lf 3359023)) (node (lf 113810124955787) (lf 172627352502298) (lf 133056612294818) (lf 3244381)) (node (lf 50029859676187) (lf 58829979607051) (lf 16175177963) (lf 100065222246416)) (node (lf 1482921) (lf 132505178595473) (lf 13872528070709319761976) (lf 15033172003))) (node (node (lf 11208351879) (lf 12416622771) (lf 51133398278219) (lf 3440955)) (node (lf 10403111059) (lf 21475885116) (lf 127558852821190) (lf 3539303)) (node (lf 120407060603019) (lf 1679437) (lf 132507057856721) (lf 100065759117336)) (node (lf 3825541159) (lf 63227757748243) (lf 16376496316) (lf 119858981978166))) (node (node (lf 2885902347) (lf 12416639143) (lf 53332555817037) (lf 3342661)) (node (lf 47830836387863) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3375473)) (node (lf 1288081172555055118) (lf 52232104501263) (lf 134706483716275) (lf 10469687324)) (node (lf 876587) (lf 6241853525) (lf 3326211) (lf 16643981379))) (node (node (lf 1171471) (lf 8120639513) (lf 6375989279) (lf 3342673)) (node (lf 100615582834823) (lf 7047159881) (lf 1630362445917470794) (lf 3424633)) (node (lf 123155906756752) (lf 62128917192783) (lf 16443662549) (lf 123155906297886)) (node (lf 15906349229) (lf 103366625961301253300994070) (lf 3375389) (lf 16241279062)))) (node (node (node (node (lf 1105927) (lf 128658296356966) (lf 1105927) (lf 1105927)) (lf 133602945163411) (lf 123709622493337) (lf 3506479)) (node (lf 1225023080250851336) (lf 499765) (lf 958565) (lf 3440993)) (node (lf 6107144219) (lf 120410416455883) (lf 15906726061) (lf 119856431841296)) (node (lf 3691323431) (lf 132506252353737) (lf 136904835801273) (lf 15436374118))) (node (node (lf 13356032135) (lf 12685090997) (lf 52232909840411) (lf 3350935)) (node (lf 14161436819) (lf 680003) (lf 127558852591782) (lf 3342697)) (node (lf 981870491076804746) (lf 6241787981) (lf 132506990739632) (lf 119856968712216)) (node (lf 12416524455) (lf 133605361361107) (lf 8658034801) (lf 128655075131446))) (node (node (lf 10403045515) (lf 828762948696850582) (lf 53332555702301) (lf 3162443)) (node (lf 30238650327059) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3506545)) (node (lf 1302671) (lf 12322848423038629232654) (lf 134156727894194) (lf 126454307012636)) (node (lf 94569476931722) (lf 14295916693) (lf 3514795) (lf 13825253454))) (node (node (lf 2080514063) (lf 136901614297257) (lf 12987084341976450695248) (lf 3359063)) (node (lf 819742003734659206) (lf 15638012103) (lf 130307900334283) (lf 3416479)) (node (lf 352291) (lf 62128917192777) (lf 16443416757) (lf 131951999451166)) (node (lf 20267221006) (lf 12617996332616565440534) (lf 3473695) (lf 126458467762266)))) (node (node (node (node (lf 4764852231) (lf 131957099724906) (lf 4764852231) (lf 4764852231)) (lf 1089971177395601554) (lf 136904298930329) (lf 3359031)) (node (lf 1204243) (lf 12685058205) (lf 56631493189671) (lf 3539297)) (node (lf 50029859659787) (lf 120410282221707) (lf 132507057627309) (lf 128652524994576)) (node (lf 6912663591) (lf 8265082710607389065360) (lf 1121530463204868280) (lf 16107462768))) (node (node (lf 9740205152083657170950) (lf 1499191) (lf 12765570287955624935450) (lf 3473729)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 62129454243913) (lf 3457387)) (node (lf 10478020865789331144716) (lf 15906480331) (lf 1990771) (lf 128653061865496)) (node (lf 15637881001) (lf 133055538430163) (lf 1056881) (lf 13825065027))) (node (node (lf 13624369291) (lf 3825655833) (lf 6510338135) (lf 3359055)) (node (lf 47830836371463) (lf 127007486173319) (lf 136905372803273) (lf 3424627)) (node (lf 15100797081) (lf 114363102478478) (lf 66528306159701) (lf 136349911810076)) (node (lf 7315234859) (lf 1098997070630109332) (lf 3375377) (lf 133054732320846))) (node (node (lf 43432789794827) (lf 833265998702641304) (lf 1859683) (lf 3490135)) (node (lf 10330573028832560988180) (lf 15638143177) (lf 129758144315562) (lf 3441023)) (node (lf 1400995) (lf 123709085573325) (lf 66528306077785) (lf 12215148598)) (node (lf 132503030800529) (lf 48934106603545) (lf 3195173) (lf 136354072559706))))) (node (node (node (node (node (lf 1138823) (lf 133055940280416) (lf 1138823) (lf 1138823)) (lf 3691421747) (lf 48934106505241) (lf 3211559)) (node (lf 113809185431691) (lf 4093992987) (lf 133606435250403) (lf 3490139)) (node (lf 7969822186296669536392) (lf 58829174317131) (lf 59930564993069) (lf 85771570872336)) (node (lf 1417379) (lf 114912858284177) (lf 13872528070710125199448) (lf 1335382))) (node (node (node (lf 11208302727) (lf 136355683172466) (lf 11208302727) (lf 11208302727)) (lf 4094107701) (lf 1117012018828214424) (lf 3211577)) (node (lf 5570256915) (lf 21475328056) (lf 128108608643271) (lf 3408231)) (node (lf 87421711769739) (lf 981897982156300426) (lf 1657395039200706664) (lf 86871619387416)) (node (lf 127005875298439) (lf 63227757764691) (lf 16376496316) (lf 12214362166))) (node (node (lf 1812062219) (lf 1396146674501730326) (lf 14698496154) (lf 3195205)) (node (lf 17044108140563) (lf 1630279) (lf 66528037642313) (lf 3309933)) (node (lf 52228882915343) (lf 1695823) (lf 1666395641519685682) (lf 10469269532)) (node (lf 7181017131) (lf 5973385299) (lf 3227907) (lf 15704342595))) (node (node (lf 42333143965709) (lf 8120639541) (lf 6376087583) (lf 3539279)) (node (lf 84023517546404981246148614) (lf 7047028807) (lf 1117020816129196200) (lf 3342709)) (node (lf 15100747921) (lf 62127843434573) (lf 16712114419) (lf 113260301500446)) (node (lf 12685025453) (lf 48934106488855) (lf 3277079) (lf 15435874390)))) (node (node (node (node (lf 1335435) (lf 16107044965) (lf 1335435) (lf 1335435)) (lf 7717937171) (lf 66526963769369) (lf 3408175)) (node (lf 113810124955783) (lf 172627352436762) (lf 827491) (lf 3342685)) (node (lf 1946378259) (lf 99739700883462732043010058) (lf 132507057873101) (lf 9664225296)) (node (lf 1482925) (lf 132506252353741) (lf 136905641238745) (lf 15033720928))) (node (node (lf 13355835527) (lf 12685058227) (lf 51133398278171) (lf 3473723)) (node (lf 14161207443) (lf 21475885112) (lf 127558852821158) (lf 3178857)) (node (lf 120407194820755) (lf 5436448843) (lf 132507057856689) (lf 10201096216)) (node (lf 7046766631) (lf 63228026183699) (lf 16376496316) (lf 123157516910646))) (node (node (lf 5033385995) (lf 12282388647) (lf 53332555816989) (lf 3162439)) (node (lf 30238247673863) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3441009)) (node (lf 1288081172555022350) (lf 12322848423588720623686) (lf 134706483585203) (lf 119857237147676)) (node (lf 7181000715) (lf 7852499029) (lf 3350935) (lf 13825130574))) (node (node (lf 17043571204107) (lf 94300641405253634983526424) (lf 1843297) (lf 3162451)) (node (lf 711652314142883974) (lf 5973286921) (lf 1630362445917470762) (lf 3449251)) (node (lf 123155772539024) (lf 53331750412305) (lf 16443662517) (lf 10604027934)) (node (lf 15906218125) (lf 12617996333166656897046) (lf 3359007) (lf 16643981398)))) (node (node (node (node (lf 2617319431) (lf 131956831289446) (lf 2617319431) (lf 2617319431)) (lf 819754100241744018) (lf 136903762026649) (lf 3522863)) (node (lf 9731956873) (lf 499757) (lf 1892455) (lf 3473761)) (node (lf 2080595987) (lf 129206509478091) (lf 130307900154029) (lf 123154966773776)) (node (lf 6912548903) (lf 123709085524113) (lf 136905574121688) (lf 15704342563))) (node (node (lf 7305658333200028598407) (lf 16443187381) (lf 50033349713947) (lf 3375425)) (node (lf 7748434236364146507923) (lf 811075) (lf 127008761233574) (lf 3359083)) (node (lf 981871590588432522) (lf 7315529805) (lf 1085497268139327664) (lf 123155503644696)) (node (lf 15637749927) (lf 120410819158163) (lf 8658034785) (lf 131953610063926))) (node (node (lf 11476787339) (lf 1515577) (lf 12839352759550854397980) (lf 3244363)) (node (lf 47830836371475) (lf 127007486189767) (lf 136904835915977) (lf 3539313)) (node (lf 10671595673) (lf 114912858300615) (lf 134156727763122) (lf 128653330300956)) (node (lf 1417261) (lf 16443449557) (lf 3547567) (lf 126457662455886))) (node (node (lf 43432789811215) (lf 136901614297241) (lf 12987084341976450662480) (lf 3408215)) (node (lf 1253401) (lf 13490512009) (lf 130307900137643) (lf 3359103)) (node (lf 417827) (lf 53331750363153) (lf 1117027414004367540) (lf 133051511095326)) (node (lf 20267188238) (lf 1777753) (lf 3490079) (lf 128657491050586)))) (node (node (node (node (lf 2617434119) (lf 133056611369066) (lf 2617434119) (lf 2617434119)) (lf 1482805) (lf 136903761928345) (lf 3424567)) (node (lf 1812127763) (lf 12684992669) (lf 1612345848116297798) (lf 3162467)) (node (lf 6107160603) (lf 129207314800843) (lf 15906480301) (lf 131951059927056)) (node (lf 6912532487) (lf 8855378520966094717072) (lf 136904768684216) (lf 16241279011))) (node (node (lf 92919001391241) (lf 31339772796967) (lf 12765570287405265141786) (lf 3506497)) (node (lf 810733705035423890) (lf 1679561) (lf 62129454243881) (lf 3506539)) (node (lf 12684861595) (lf 13758980237) (lf 64329148555347) (lf 131951596797976)) (node (lf 15637749897) (lf 119860996235410) (lf 1056865) (lf 704579))) (node (node (lf 13624500363) (lf 8120639543) (lf 6510338127) (lf 3408207)) (node (lf 47832447049751) (lf 113263121064070) (lf 136905372803241) (lf 3473779)) (node (lf 15100797073) (lf 114363102445710) (lf 66528306159669) (lf 10603487262)) (node (lf 7315365933) (lf 48934106587207) (lf 3490065) (lf 136353267253326))) (node (node (lf 5301723147) (lf 1116994424628740248) (lf 63229100089443) (lf 3539287)) (node (lf 10330573028832560988168) (lf 15638012041) (lf 129207784521898) (lf 3473791)) (node (lf 1466531) (lf 132505178595533) (lf 66528306077753) (lf 1335363)) (node (lf 97318323159184) (lf 53332287348809) (lf 3227941) (lf 15033213024))))) (node (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (lf 7717953587) (lf 66526426882073) (lf 3309863)) (node (lf 113809185431687) (lf 3422904347) (lf 128658297348258) (lf 3178845)) (node (lf 1269787) (lf 58829979639883) (lf 13429720636300764741676) (lf 86871082516496)) (node (lf 1482915) (lf 132506252353743) (lf 13872528070710125199416) (lf 14630469667))) (node (node (lf 13355786375) (lf 7852204085) (lf 1117015867454455960) (lf 3359035)) (node (lf 12013707411) (lf 175930450870328) (lf 128108608643239) (lf 3424615)) (node (lf 120407194837147) (lf 1053955576194228362) (lf 1657395039200706640) (lf 10200834072)) (node (lf 819747502366670982) (lf 63228026216531) (lf 1999036) (lf 113261912113206))) (node (node (lf 2885804043) (lf 1396146124410372118) (lf 120410617757850) (lf 3227973)) (node (lf 47830433718291) (lf 47834058006599) (lf 66528037642281) (lf 3342701)) (node (lf 10551960965571011592206) (lf 44535523106831) (lf 1666395090623021106) (lf 100066027552796)) (node (lf 7181017131) (lf 6241820755) (lf 3260675) (lf 16107044931))) (node (node (lf 774704907479523466) (lf 3825541145) (lf 6376054863) (lf 3178833)) (node (lf 100615582834835) (lf 5973352521) (lf 1117024664621220008) (lf 3252619)) (node (lf 86871888822416) (lf 53331750412361) (lf 136905641320661) (lf 10603905054)) (node (lf 11879686285) (lf 47834326425623) (lf 3293463) (lf 15704342614)))) (node (node (node (node (lf 1335443) (lf 16241279077) (lf 1335443) (lf 1335443)) (lf 92487031301390908245950482) (lf 103972048137830297449857048) (lf 3440943)) (node (lf 711647915559436422) (lf 172626681348122) (lf 860261) (lf 3318163)) (node (lf 1946378251) (lf 99740291179273090748661770) (lf 132507057873069) (lf 113259361976336)) (node (lf 98967590600866) (lf 123709085556881) (lf 136905641238713) (lf 1335397))) (node (node (lf 11208417415) (lf 12148170901) (lf 51133398212635) (lf 3506491)) (node (lf 12013756563) (lf 581699) (lf 1044962122311188646) (lf 3211625)) (node (lf 120407194820747) (lf 6241755211) (lf 132507057660081) (lf 113259898847256)) (node (lf 7046897705) (lf 102157552558725185994768402) (lf 1056863) (lf 12214640694))) (node (node (lf 11476770955) (lf 12282388631) (lf 51133398229021) (lf 3211591)) (node (lf 47830433718279) (lf 56630151012359) (lf 136905372803303) (lf 3457393)) (node (lf 1302683) (lf 12322848423588720623630) (lf 133605898215603) (lf 123155772080156)) (node (lf 7181000715) (lf 14564368595) (lf 3449251) (lf 119860592590926))) (node (node (lf 1140973579) (lf 136901614297269) (lf 53332555800657) (lf 3293523)) (node (lf 819742003801809042) (lf 14027399367) (lf 1630362445917274154) (lf 3187075)) (node (lf 1335331) (lf 62127843434513) (lf 16712114389) (lf 126454441230366)) (node (lf 2886000655) (lf 12617969311018801217558) (lf 3408159) (lf 123159932829786)))) (node (node (node (node (lf 1543626759) (lf 133056342933606) (lf 1543626759) (lf 1543626759)) (lf 1089971177462849698) (lf 136904298930377) (lf 3162419)) (node (lf 11879456911) (lf 499741) (lf 57731273482279) (lf 3490145)) (node (lf 50029859659795) (lf 113813212455051) (lf 16175177933) (lf 9664503824)) (node (lf 56628540153895) (lf 132505178546321) (lf 136905574121656) (lf 15704809578))) (node (node (lf 13745036271623) (lf 16443220149) (lf 12765570287955625001034) (lf 3408193)) (node (lf 15944596496403) (lf 630857) (lf 1908841) (lf 3391851)) (node (lf 1286173) (lf 7315628109) (lf 132506990543024) (lf 10201374744)) (node (lf 12416589993) (lf 133604958691475) (lf 1056889) (lf 133053121708086))) (node (node (lf 13624270987) (lf 3825655861) (lf 12839366271999003951132) (lf 3293515)) (node (lf 47832446984211) (lf 113812943986823) (lf 136904835915945) (lf 3359091)) (node (lf 10671595665) (lf 114363102478534) (lf 133605831098546) (lf 131951865233436)) (node (lf 4094009387) (lf 14564368533) (lf 3383707) (lf 128656685744206))) (node (node (lf 5301739535) (lf 136901614280857) (lf 15101272273) (lf 3424599)) (node (lf 31337759301653) (lf 14564335817) (lf 129758144512202) (lf 3383707)) (node (lf 811043) (lf 62128917192721) (lf 2039929) (lf 136350046027806)) (node (lf 166029074677774) (lf 53332287348821) (lf 3522847) (lf 131956025983066)))) (node (node (node (node (lf 4764917767) (lf 136355146301546) (lf 4764917767) (lf 4764917767)) (lf 3825639475) (lf 1117015867454554312) (lf 3473719)) (node (lf 3422740499) (lf 103915929829532) (lf 1612345848116297766) (lf 3309923)) (node (lf 6107127827) (lf 120410416439435) (lf 1080994218401956012) (lf 133050571571216)) (node (lf 88859811120682653817520134) (lf 8855446076609772716176) (lf 1121530463204868280) (lf 16241680498))) (node (node (lf 756688309946753158) (lf 31339772796951) (lf 120410684874907) (lf 3522881)) (node (lf 954862087250813074) (lf 1745097) (lf 66527500755017) (lf 3539307)) (node (lf 846763051944411276) (lf 15906513101) (lf 64329148424243) (lf 133051108442136)) (node (lf 8560118009301034123400) (lf 133055135768722) (lf 3162371) (lf 14630469699))) (node (node (lf 1155085) (lf 66524279136297) (lf 6510338079) (lf 3440975)) (node (lf 47832446984199) (lf 126457260597382) (lf 132506789159081) (lf 3506547)) (node (lf 10537345169) (lf 113813011087502) (lf 64329148440629) (lf 10940039198)) (node (lf 11879686315) (lf 48934106587159) (lf 3522833) (lf 14630469718))) (node (node (lf 2080497671) (lf 1116994424628641944) (lf 106993846205060452603936802) (lf 3211609)) (node (lf 12416393367) (lf 8560262142083443769480) (lf 1941613) (lf 3506559)) (node (lf 1859747) (lf 114912858316945) (lf 66528305946681) (lf 13825064995)) (node (lf 131953275011216) (lf 66526963769431) (lf 3309861) (lf 126458870415456))))) (node (node (node (node (node (lf 1335431) (lf 15435874405) (lf 1335431) (lf 1335431)) (lf 3691405331) (lf 66526963769429) (lf 3326247)) (node (lf 113810124972175) (lf 172627352502314) (lf 133056343859362) (lf 3195229)) (node (lf 2080612379) (lf 50033081278475) (lf 13429734148748914294828) (lf 10939924496)) (node (lf 1417385) (lf 123709085573265) (lf 13872528070710125068344) (lf 14631067738))) (node (node (lf 10134610055) (lf 7852236853) (lf 1794139) (lf 3391803)) (node (lf 14161191059) (lf 175930450870328) (lf 127008828350631) (lf 3457383)) (node (lf 120407060603027) (lf 1053962173263995018) (lf 1657395039200673872) (lf 10939990040)) (node (lf 1035920284480454790) (lf 50033618214931) (lf 1933500) (lf 12214517814))) (node (node (lf 5033287691) (lf 12416639155) (lf 53332555817045) (lf 3293509)) (node (lf 30238650343447) (lf 56630687899719) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 1288081172555055126) (lf 52232104534031) (lf 134706483716307) (lf 113260167282716)) (node (lf 352267) (lf 7852433491) (lf 3293443) (lf 16241279043))) (node (node (lf 918828891648401546) (lf 8120639529) (lf 6376054815) (lf 3211601)) (node (lf 100615985504407) (lf 7047094345) (lf 1925227) (lf 3375481)) (node (lf 123155906789520) (lf 62127843434569) (lf 136905641320629) (lf 119857371365406)) (node (lf 15906250925) (lf 12617996333166656897094) (lf 3424537) (lf 16107044950)))) (node (node (node (node (lf 89070240874630) (lf 16643981413) (lf 89070240874630) (lf 89070240874630)) (lf 133602945179827) (lf 136904298930389) (lf 3457327)) (node (lf 1225023080250851340) (lf 1548349) (lf 893029) (lf 3375457)) (node (lf 50029725442059) (lf 99740291233316286277107722) (lf 15906726093) (lf 9664380944)) (node (lf 1368103) (lf 132505178579089) (lf 136905641107641) (lf 15435874339))) (node (node (lf 13355901063) (lf 16443154611) (lf 52232909905947) (lf 3522875)) (node (lf 14161240211) (lf 614467) (lf 1044962122311188646) (lf 3309929)) (node (lf 711654513434574986) (lf 7315497035) (lf 132506990739664) (lf 10201251864)) (node (lf 11879653543) (lf 102158438020455122562727954) (lf 25636634718) (lf 126456051843126))) (node (node (lf 13624254603) (lf 12282290327) (lf 53332555767837) (lf 3342663)) (node (lf 47832447000599) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3482023)) (node (lf 1302679) (lf 12322848423588720590862) (lf 134156727894226) (lf 10469810204)) (node (lf 129204227498123) (lf 16443416787) (lf 3482023) (lf 123159127523406))) (node (node (lf 17043571204103) (lf 101717107875993) (lf 12987084341976450695256) (lf 3342675)) (node (lf 819742003801809030) (lf 14564270279) (lf 1630361895557480490) (lf 3219847)) (node (lf 319523) (lf 62128917192781) (lf 16712114357) (lf 128653464518686)) (node (lf 20267221030) (lf 12617996333166656798742) (lf 3440927) (lf 14630559834)))) (node (node (node (node (lf 2617368583) (lf 136354877866086) (lf 2617368583) (lf 2617368583)) (lf 1089970077883973778) (lf 123709622395033) (lf 3309875)) (node (lf 7674638247921714299016) (lf 4094009373) (lf 57731273252903) (lf 3514795)) (node (lf 2080595979) (lf 129207314784459) (lf 16175177901) (lf 126453501706256)) (node (lf 3691307015) (lf 132506252353681) (lf 136905573990584) (lf 16107044899))) (node (node (lf 40133852274697) (lf 16443154581) (lf 12765570287955625000986) (lf 3440961)) (node (lf 46731190542357) (lf 696393) (lf 66528037642343) (lf 3441003)) (node (lf 51131384569883) (lf 14027432139) (lf 132506722107568) (lf 126454038577176)) (node (lf 15637815465) (lf 133605361344659) (lf 8657969249) (lf 136351656640566))) (node (node (lf 11476885643) (lf 3825655849) (lf 6510338139) (lf 3342667)) (node (lf 30238650327047) (lf 127007083520135) (lf 128108608430249) (lf 3391859)) (node (lf 15100797085) (lf 936862535504150670) (lf 2007157) (lf 133051376877596)) (node (lf 3020251149) (lf 16443416725) (lf 3293449) (lf 131955220676686))) (node (node (lf 2080497675) (lf 136901614182553) (lf 15101264080) (lf 3473751)) (node (lf 48932092846103) (lf 15638077641) (lf 129758144512170) (lf 3408255)) (node (lf 1368227) (lf 101553901283135817486237712) (lf 70926621122649) (lf 12214255651)) (node (lf 132503030833297) (lf 66526426882133) (lf 3178789) (lf 133055537627226)))) (node (node (node (node (lf 4765048839) (lf 133057014022256) (lf 4765048839) (lf 4765048839)) (lf 4094074931) (lf 1008925627771322520) (lf 3506487)) (node (lf 5570224147) (lf 1499295) (lf 1612345848116068390) (lf 3342691)) (node (lf 6107127819) (lf 129206509461643) (lf 1974385) (lf 136349106503696)) (node (lf 100616656707719) (lf 1728595) (lf 16443613373) (lf 16643981347))) (node (node (lf 900812294115631238) (lf 1396146674501828646) (lf 14698561738) (lf 3547567)) (node (lf 954862087519273109) (lf 1745101) (lf 66527500754985) (lf 3178861)) (node (lf 1302559) (lf 15906480269) (lf 1666395641519816786) (lf 136349643374616)) (node (lf 1400875) (lf 133055538421906) (lf 3187075) (lf 15033172035))) (node (node (lf 15944059559947) (lf 66524279136281) (lf 6376087639) (lf 3457359)) (node (lf 84022336846697872777953286) (lf 1646665) (lf 136904835670185) (lf 3539315)) (node (lf 15100780697) (lf 1712209) (lf 13724904574675183108148) (lf 100066161770526)) (node (lf 12684992683) (lf 52232775721031) (lf 3162391) (lf 15033172054))) (node (node (lf 43432789794823) (lf 4094058539) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 14563877015) (lf 1663051) (lf 62129722712141) (lf 3539327)) (node (lf 10773348927599370633250) (lf 123709085573321) (lf 70926621024345) (lf 13825761358)) (node (lf 131953274978448) (lf 53332287348761) (lf 3326245) (lf 128657893703776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd2a412c48f0a09 0x126a413c36908b6 0x1272414c2ad0566 0xb02415c16f02ea) (w 0xbb41ac482d85ea 0x1bd4350482f86ba 0x17ae37a85ea8d43 0x1bac30648318c66)) (q (w 0x20d637a86329067 0x1cea41bc8310551 0x20e641088010816 0x115c41dc11b028d) (w 0xd6241ec7f90eea 0x174c31e483f86fa 0x18ea421c2ab1083 0x21162f982ab0ba2))) (q (q (w 0x18dc423c6eb0dd1 0x1ba437586ca9093 0x212e24184a88d97 0x1a42426c6f50c11) (w 0x11ca348c6e90dd6 0x12dc2c146e988ba 0x21462f5868e909f 0x174437ec6fd0b5d)) (q (w 0x21560a588538be6 0x215e2ea86f30b5d 0x214437448598dce 0x1a3c37a86f290a3) (w 0x2176239885b8b5e 0x1c5a42fc6f50c49 0x1c12430c81306ea 0x17f2431c77106ea)))) (q (q (q (w 0xae40bf86470d1a 0x219e42c858690cb 0x1284353c5cf0d4d 0x2146428814690d3) (w 0x1822435c859109d 0x20d61558609906a 0x10fa436c1530ec9 0x6cc272486f8636)) (q (w 0x20b619b882c90e3 0x1bd4364487386b6 0x12dc2d785270de6 0xdf41c182c08de7) (w 0x17d62e985f486fb 0x14142fd86e50d81 0x1a5c2ed450582fe 0x1b060cc81ee8bb7))) (q (q (w 0x1d5243ac84d0d91 0x17c243bc7f50896 0x7ba43cc60f0d9e 0xa543aa4835906a) (w 0x21f61ba847290f7 0x21fe22b84590fb9 0x21fc3ef845f0fd9 0x220608d814890ff)) (q (w 0x149a439c87306b9 0x7240f84883896e 0x16062c08526910b 0x1a3c36482ab08e6) (w 0xe1c1ad48878c66 0x17dc37686149113 0x8fa30ac17f041a 0x21e40a4488b84b6))))) (q (q (q (q (w 0x223e1148212911b 0x22460ef81e10b45 0xa1c449c85f0c65 0x14242974895854e) (w 0x173c30781f2912f 0x226e2b185529133 0x3a44ec4d90b25 0x1a5c34a489f8f06)) (q (w 0x197a451c63b1143 0x16ec3b4465f8d9e 0x229e2dd8732914b 0x1844330c6970cc1) (w 0x17362e6861a9153 0x189a455c45f0ecd 0x16ec3f648ad8de2 0x1e1e3c3800e915f))) (q (q (w 0x16ba3c5c78b001d 0xc4422146f98df2 0x22ce45182a89163 0x22d623084650fb9) (w 0x18e245bc5cf0c1d 0x11943ef48999132 0xde416048b988b6 0x1d8c23387ca9177)) (q (w 0x11a42328764917b 0x117c3d448bd917a 0x1bd430c48bf8f4e 0x90c460c6330c33) (w 0x19f437786429187 0x174430f467d8572 0x19d2462c5f30486 0x231e2f786758dd6)))) (q (q (q (w 0x1bd433848c987de 0x17ba465c6e70ce3 0x174c36948cd8b9a 0x18ca31ec63d0a4e) (w 0x234615488cf90ae 0x1bea3bcc779001d 0x183e2d7860f0d9e 0x7cc309c5d30c25)) (q (w 0x19d432e48d38cf6 0x1e9c12d87ea91ab 0x1e9c1fe87b691af 0x19c434748d98f56) (w 0x17462e885f291b7 0x18cc2ea86250511 0x1eac12d88048bab 0x188c37785f88be7))) (q (q (w 0x1e0c0c6462382fe 0x1e0e32082b88c4b 0x172e0bf85cb0bfd 0x165a2ffc31d0885) (w 0x237e20c88dd8ac6 0x238623384590ed1 0x14ba471c85b08e1 0x158c2a848e58a2a)) (q (w 0x23a624184f691cf 0x19fa32cc6f50cb1 0x23b633988eb8de2 0x11da477c5b50ee9) (w 0x15b426c82c10716 0x23ce2cb859b11e3 0x164a47ac5b50fd5 0x197c2f848f78ac6)))))) (q (q (q (q (q (w 0x1f8a47dc34f11f3 0x201247ec7e7099a 0x14d247fc5b10b6e 0x16d440249018a2a) (w 0x134425849038b76 0x7cc419861a920b 0x154046461b8486 0x52a419c35b06aa)) (q (w 0x1bac32e49079192 0x22ae45587649213 0x22ac23384630fb9 0x242e18e843e9157) (w 0x1d42486c3a50fe1 0xa543ab490f852a 0x1dd423387ea9223 0x2116422814a9227))) (q (q (w 0x203c135c62304d5 0x1dfe3bf800e8c47 0x23843ef845d0ec9 0x245623d876e91c3) (w 0x11ec3ff49178ee6 0x1d3408487ec9233 0x69e0bb81a69237 0x24760d781b30a6d)) (q (w 0x23fc40085b31041 0xbd417c853691ff 0xbd419b839c923f 0x1b32490c35b06ba) (w 0x7a427c49238b9e 0xafc1ce492583be 0x1bd43594927857a 0x24a616c835a8d67)))) (q (q (q (w 0x9ea495c1c90515 0x148a13dc27d0312 0x1bac36c427d90ea 0x1b52314c62910eb) (w 0x6d40fd46d58dea 0x17562ea82a68deb 0x17dc496c6ed0b79 0x1612497c17f0002)) (q (w 0x1bc436b4931896a 0x24d60e481f49267 0x1a8e36b86f10d45 0x1b5e0f886090551) (w 0x16f62df85bd0001 0xd6a2dfc2ed05b9 0x4ac3c54937805e 0xd742df83589273))) (q (q (w 0x24ee378860a8b7f 0x96c39f493d8c4e 0x224c145493f84b2 0x25061c082c09127) (w 0x12822e9c5d30c5d 0x5f4243462f8332 0x250e18d835c890f 0x2516029805509f5)) (q (w 0x251e3e784590f95 0x252645c887f0636 0x16224a5c25b0555 0x142427b494d896e) (w 0x173e2e78638929f 0x17524a8c5570b41 0x1b322eac5ad052a 0x254e15585cf8b9e))))) (q (q (q (q (w 0x155c4aac28f0b49 0x256628485a092af 0x15122eac2090ba9 0x15e429f495b8412) (w 0x22e645c89468af3 0x15ca13ec27d03e1 0x2304120494787a6 0x8bc2d2495d854e)) (q (w 0x14fc27e895092bf 0x258e2ab85a492c3 0x18ac35cc6cf0d71 0x169c11a85a092cb) (w 0x25a6104828892cf 0xa2a4b5c1c909d9 0x724276896d92ca 0x25c637886b492df))) (q (q (w 0xd6a4b9c3cf0779 0x13f42d349758702 0x1ada4bcc28f12ef 0x14fc27486d90dd6) (w 0x25ee2e982868db3 0x1ad24bec4cf0a5d 0x13f427446b59276 0x19ae376866a9277)) (q (w 0x11da328c6ed0ca1 0xc6c222497f870a 0x26062d682aa888b 0x25324c1c56d0b49) (w 0xb4c1ad494d8b5a 0x261e37586a4930b 0x2626221805106b1 0x138a4c5c12b0881)))) (q (q (q (w 0x138e2978535036e 0xb024c6c3d30581 0xbbc160498f882a 0x264e0a684429323) (w 0xd624cac0af087d 0x10142c3499782a2 0x7fc0c381fc9333 0x7fe4b084e883fb)) (q (w 0x164a4cdc6190d91 0x12d42cd499d8aae 0x8a413c499f84a6 0x165c0dc84e09343) (w 0xdfc45d49a38b26 0x269e45b81f0934b 0x3a4d4c38506a9 0x24b432047278e4e))) (q (q (w 0xd4320c2b90002 0x3ec05b80b5006e 0x81c497403581f2 0x60400740378406) (w 0x2de1c882c0816b 0x22d43e6845f0f95 0x3ee25a859481f3 0x16820c0c28f0b4d)) (q (w 0xf3421f48b587a6 0x1f9c23287d6925b 0x1f7408887489357 0x1f8c22f87f0935b) (w 0x1cbc22f8730935f 0x1f9c22f87f49363 0x26d617782da9367 0x1102368c6970da1))))))) (q (q (q (q (q (q (w 0xc6c1aa49b78762 0x164c0dc85969373 0x230646082aa9377 0x1c438449bd8482) (w 0x119c0648146937f 0x270e25384869383 0x11ba4e2c6f10bd9 0x23ac37b485b90b6)) (q (w 0xc041838640938f 0xbdc17684b09393 0x2736241854e9397 0x273e2d281e90b41) (w 0x110421f80590649 0x904466814a93a3 0x8bc2a5857293a7 0x11dc0b0839a93ab))) (q (q (w 0x15124ebc2bf057a 0x160a142c4ef050a 0x14da4ecc4b50aae 0x271433f49db899a) (w 0xe9c1d086408cff 0xe9e37d85ae8743 0x104416046fb8d9e 0x9a415549c5882e)) (q (w 0x263e207898e93bb 0x232205bc38b016d 0x277e4e080c907fe 0x27861ad80291065) (w 0xc342e486310cad 0x143c27a49e38002 0x1a524f3c31313cb 0xdc429046958da2)))) (q (q (q (w 0x214c0a346d18972 0x2336466824093d3 0x27ae1f588c70295 0x51a4f6c3690a41) (w 0x27be06d88c99192 0x27c60d084d10955 0x27a24f9c36508e5 0x1bdc2d749f58236)) (q (w 0x192632482b88def 0x11da4fbc5690a9d 0x14a42c949f986be 0x27f606d814a93f7) (w 0x19e237dc6fb0d99 0x174c37f46798d2e 0x1bda4ffc5af051a 0x18fc31046f18de2))) (q (q (w 0x16bc12086ff0c43 0x166613985989403 0x280e1ac802b06a9 0x280a502c2730b2d) (w 0x18841224a07870a 0x282e1b484709413 0x28361aa8a0305b9 0x11ca507c50f0581)) (q (w 0x148436686cf0d26 0x1b3606d81468d27 0x157c323868d0dc1 0x12dc24d46cf8572) (w 0x12ac0d8859a9423 0x6842554a1389aa 0x154250bc4d5142b 0xae250cc567041e))))) (q (q (q (q (w 0xc416d46458c8a 0x28762548a1b8956 0x12ca50fc2d90965 0x189a438c4a910e2) (w 0x1bc614586278de2 0xd6a510c4cd0b25 0x158c2d04a238052 0x289e18b843e944b)) (q (w 0x2832514c11b0519 0xb044d28a2b8626 0x28be0d984e0945b 0x28c62b3820f0aa5) (w 0xae2519c11b0871 0x21642c446478c8e 0x1a46348858290b3 0x126c25081ab0995))) (q (q (w 0x132e34b86828357 0x4f2341c0db0481 0x189c144469780ce 0x13d402d83228c4f) (w 0x24243524a3589ee 0x24262b485a08d4b 0x271e2d789c7086d 0x209a51bc2c90695)) (q (w 0x77c0e84a398592 0x28f6266852e9477 0xaaa51fc0730291 0x23ec0a44a4184b2) (w 0x5f424248fb80e6 0x85e0bd8216890b 0x12220d2c1770349 0x5e40e8448982fa)))) (q (q (q (w 0x8660bd821883a3 0x84a10ac17b0429 0x5ec447421382f6 0x28ee0bd8a3a911f) (w 0x131a427c5b1109d 0x12442af44c7891a 0x1ba62dd86e88abf 0xc32187c2af061d)) (q (w 0xabc185430d855e 0x132624684c88617 0x8322b0c4910ac1 0x123c283420d82e6) (w 0xebe15883ae8a0f 0x6721d6c2b10759 0xab4168419d82de 0xb3e15682ce85a3))) (q (q (w 0x11f223fc17508fd 0x5d4240447d82ea 0x20ee231883a8903 0x220243ec5b710f9) (w 0x5cc30a4a4388ba 0x188e3cf86228c2b 0x27224f1c2af13c5 0x11744ef49c9855e)) (q (w 0xe8615883a093bf 0x23ea428c45d10a1 0x16d444348fb88d2 0x171e2e38000910f) (w 0x22e4c5c90001 0x170c00045c18b82 0x62e280008b87 0x5fa2e2c5f702fd)))))) (q (q (q (q (q (w 0x17ec0bf45f78bf2 0x5fe2fe817e8bf3 0x16ba15cc6430571 0x1bac2f345af8dfe) (w 0x177631f85dc8bcf 0x192a2fdc6ed0d35 0x1bb42ef45fd8dda 0x180637686008bbf)) (q (w 0x170231fc6ef0d0d 0x1bbc2fb45c18dde 0xae637782b88bef 0x17e22e1c6e50b85) (w 0x1b9432245f98dca 0x636380008c87 0x17922ebc68d0bad 0x1a3432a45e58d1a))) (q (q (w 0x192e346866c8c8b 0x191a2e3c68d0b8d 0x18c430346478d1a 0x172631885c88c0f) (w 0x3a0bbc177001d 0x5f40074185830a 0x5b60b6800e82fb 0x3a0bcc179001d)) (q (w 0x60c007417b82f6 0x18c63bd800e8307 0x3a32ac78d001d 0x1e44007466d8eba) (w 0x1a363ce800e8d0f 0x3a34dc799001d 0x1e5400746c78f42 0x3e383800e8dcb)))) (q (q (q (w 0x632003c0070319 0x340c6400b8016 0x636159847e801b 0x120223ec2b308f9) (w 0x122c0c6447f8566 0x11f6245847c831b 0x275223fc48b08fd 0x119c3664481879e)) (q (w 0x1bae2d888828d9b 0x1bb62d0858b08ed 0x28da377c0b10775 0x27ec2d046ff860a) (w 0x1d761d889f68e0f 0x1dee005800702f5 0x15423c6c295054d 0x14542d046ef8dde))) (q (q (w 0x1e5628a84e28f23 0x110a2e7c5cf0a49 0x41c14443198632 0xc445064799852a) (w 0x1e862b1854e8f3b 0x220e2a883cf0aa9 0x27561a888f90291 0xd6c1aa8055064d)) (q (w 0x16940f4851c946f 0x5342204a458b42 0x292606985c8948f 0x2882525c14b01b2) (w 0xb143204a4d8aca 0x233c1554a4f8596 0x294e2e4869e94a3 0xaa22e7c5cf0551))))) (q (q (q (q (w 0x21242c44a558c66 0x17243374a578556 0x296e133861494b3 0x169a52ec1091381) (w 0x78c0fd4a5f8672 0x14bc29a85a709a2 0xe7c2204a618a2a 0x29962078a4c94c7)) (q (w 0x1972472c4cd11c9 0xa9a533c53f10ea 0xb741ad4a69919e 0xc9c535c0550006) (w 0x1692537ca0d14db 0xa3c4684a71879e 0x29d6499853e94e7 0xf9c27486b90ced))) (q (q (w 0xe9418282c908f6 0x172432782d094ef 0x29ee2b68a4494f3 0xbfc53ec1050885) (w 0x2a062b685a094ff 0x2a0e1cf82ff087d 0x169a31ec63d0555 0x8d42b94a85846a)) (q (w 0x15ce43a8680846b 0x169a340c4b50a5d 0x131a11ac5a1046a 0x172c3624a87835a) (w 0x2a2e45a82349513 0x14ba546c4cf0951 0x14c2547c2f105da 0xd42548c53505ee)))) (q (q (q (w 0x2a4e16583ef002a 0x157a54ac48309e9 0x12c22afc589044a 0x157c2c14a978342) (w 0x2a662b585508abf 0x2a6e284851513a1 0x2a76198832d0695 0xf9c1f7809f075d)) (q (w 0x160c5438586953f 0x190c3448452950f 0x2a8e1b4885c9543 0x2a96285831709e9) (w 0xd3c1a58047061d 0x2a9e1b48472861f 0x2aa619a832d09d1 0x742358c5cb0d61))) (q (q (w 0xc842214aab83be 0xee01d81bc955b 0x6f625982f10955 0x14ba340c6810935) (w 0xbe444b4aaf86be 0x2bc1de4ab185ea 0xc5c5138ab38886 0x241dd4ab5857e)) (q (w 0xb241f34ab78646 0x2aee17f84429573 0xce4559cab3087d 0xafc28a8234957b) (w 0x2bc1928442957f 0x2b064e883bd0012 0x255e4338957054d 0x1e0a561c253054d)))))))) (q (q (q (q (q (q (q (w 0x150a187c30f0ca2 0xc40d24ac58416 0xe7c17f81fe958f 0x12a20ffc4410886) (w 0x165a563c4ab158e 0xfcc2cb4ac981fa 0x9245634acb84a6 0x9262558a130b36)) (q (w 0xfc2566c2530b29 0xb02567c3a901a6 0x134c2544ad189b2 0x12a41778a1c95a7) (w 0x106c20982c095ab 0x2b66064885095af 0x169a56dc50b0a5d 0x11ca492c511124a))) (q (q (w 0x49c22048b39166 0x2b7e266824895bb 0x1652570c4cd15a9 0x2792571c56f04da) (w 0xcdc55949e5862e 0x1be443a853e95cb 0x2ba615e8ac095cf 0x165a575c4b50951)) (q (w 0xa6c2d34aed84da 0x9c42cd4aef8a22 0x14c40da859a95e3 0x1682579c50909b6) (w 0xe9455c4af58a1e 0x2b6e05b8ada9573 0x2bb257bc8750df1 0x284c5634aed8ace)))) (q (q (q (w 0x2bee1db855495f3 0x84a57ec4fd0b45 0x2bfe11480ad048e 0x168a580c339087d) (w 0x14545124b038a2e 0x2c1e1d88b058582 0x171a377c6ef0a9d 0x120c1244b098136)) (q (w 0x21bc1e68ab28493 0xd541778a0c9617 0x2c3e1e6886e961b 0xb02588c3111565) (w 0x7840e84b138626 0xb0c23d849a962b 0xaf42b689a2962f 0x2c6e1e782c09633))) (q (q (w 0x14fc2a282210ac1 0x2c7e2b682c0963b 0x2be2590c3cf10dd 0xb02591c59b04e6) (w 0xafc5884a7b94f6 0x2c9654082c09623 0xfac1f3801d05a1 0xb041e98958964f)) (q (w 0xd62594c2f506f6 0xc7c27d805380a6 0x2ac445a841c9657 0x65424e4b2d8a12) (w 0xbfc1ac4195897e 0x2cbe1da82c0897f 0xd62598c0ad0881 0x15942a74b33863e))))) (q (q (q (q (w 0x20fe189883e966b 0x250259bc31306a9 0xaec515494186f6 0x2ce645a82c09457) (w 0x1a6259dc5091562 0x6d429b4b3d9086 0x21045618594967f 0xaec15f841c9587)) (q (w 0x2d0e06d883a9683 0x84a5a2c2f90839 0x191c3704b478456 0x2d2e1d984409693) (w 0x2b7250fc1a3143d 0xb642584add876e 0x6bc2584b4d8346 0x2d4618f81d0969f))) (q (q (w 0x2d4e25482f910e1 0x166a348c69108e5 0x2b4a5aac4d504ee 0xa541454ad385a6) (w 0x2d6612882a096af 0xb025adc1af0349 0x9c42ca4b5d867a 0x68c4824b5f89aa)) (q (w 0x1a54293490585b2 0x2d8616a835a8d2b 0xf9a5b1c3a507d5 0xe944f54b65874a) (w 0x2ac451b49eb8192 0x11da5b3c2bb05de 0x15bc2cb4b69934a 0x2db62b785a496d7)))) (q (q (q (w 0x1925b7c3d30b29 0xd0449284f9009a 0x274a5b8c98f0a1e 0x14a42d049d3818e) (w 0x15b42c980b70ada 0x29d653a867296e7 0x14bc5bac58b0b41 0xf344e84b778a2a)) (q (w 0xde44c74b798582 0x2df62e386e096f7 0x11ca5bfc58b0a5d 0xcec03346958d2a) (w 0x2e0e08884369703 0x5da5c2c48310e1 0x1c225c3c02d0156 0x2cf42394b8982aa))) (q (q (w 0xa544684b3d84d2 0x2e3613487b69717 0x13ea5c7c2950551 0x45c2e44b918906) (w 0x4642e34b938226 0xccc2834b95822a 0xa4413082a6972f 0x24061c7890084c3)) (q (w 0x2e66006800b0ef1 0x2d6a5cdc2670b95 0x1c5cc4b5b8052 0xf4c1e6854e9733) (w 0xeea5cfc483173b 0xcf427c4ba1879a 0x2e9646d86e89747 0x270a5d3c04713c5)))))) (q (q (q (q (q (w 0xc6c58549c38a72 0x26564ca84429617 0x241a5d4c2990b49 0x2b6c4c749078192) (w 0xcdc1934adb881e 0x10ec47683e69757 0x108415e842491db 0x10965a4855e8843)) (q (w 0x295a5a4c5bb0df9 0x79c2d34a57896e 0xbe41604bad83c6 0x2ec60f18534975f) (w 0x2ece08484630291 0x22c45dac2d30581 0x2ee627e88b4976f 0x1a024a8c9510a7d))) (q (q (w 0x12d429946818d4e 0x25c449981fe8a67 0x1960f280649777 0xd520f2c2090a81) (w 0x1a8c29f4bbd8702 0x17e62fc8652977f 0x2a2a5dccbb909d1 0x184c0f84bc189fa)) (q (w 0x2f1619b83989787 0x2572449c8930551 0x257614a85ad04b2 0xaaa5e3c2591379) (w 0x8bc10948c39186 0xd6a5e4c5550a9e 0x7544974bab9756 0x2f1e2d68bc69797)))) (q (q (q (w 0x692461c2591185 0x69625484b30366 0x2741048a5308fd 0x12840e481c7002a) (w 0x7bc0f98243047e 0x18cc42686190d42 0x294e0cc85ad0556 0xa2a5e6c1c903dd)) (q (w 0x964529493d927a 0x2f461c48712979f 0x1ff249cc12d1271 0x120c12b82c314a6) (w 0xc6c27d817f06ba 0x8243ff85c71006 0x7040e382070406 0x7bc14481bf0392))) (q (q (w 0xaa4319884d10be 0x1e243fd87bf0b5a 0x13ec58a84f494a7 0x2f5635a84ec97a7) (w 0x24ba5ebc2f90961 0x16525ecc19b0326 0x150a5edc217045e 0x13f427c4bdd8412)) (q (w 0x2f86499854297bf 0x8fa5f1c61303dd 0x18240f74be58412 0xacc245892e97cf) (w 0x18cc30c823e97d3 0x26ec118827897d7 0xac2594bed8b2e 0x2f7c2924bef8052))))) (q (q (q (q (w 0x29c11b80bc97bf 0x11042d4813d079e 0x4940a984fd00ba 0x176c3a484ed011e) (w 0x1844147829512e2 0x7240f886d70c16 0x16b417f831b0fca 0x8de092844280bb)) (q (w 0x7244918bdf0fc9 0x2e3c36b8639037e 0x17411b8749052a 0x21fc45c88e10b5a) (w 0x149202ec37508b2 0xd642edc4fd06be 0x248c3f2894909f2 0x1b5c31c81bf0392))) (q (q (w 0x22e42d682950552 0x1c3c04381550e92 0x116445c88e100ba 0x13e42ed8a0280bb) (w 0x6fc0e487e51292 0x18e442f89230516 0x227c14a82a90c66 0x494096812b0e92)) (q (w 0x21fc45c85ad020a 0x110a2edc8e108b2 0x1f8a4a4c87f1292 0x11e424a84b5095e) (w 0x7bc2778527031e 0x18e442686b31246 0x166c3f544af8c66 0xe74490826905ee)))) (q (q (q (w 0x1d240a981550e5e 0xaa4155829504a6 0x16b41af8353095e 0x25243f281c90a3e) (w 0x116402e80690bb6 0x22e418882ff11c2 0xecc44f44af90fe 0x2f3c3f18929176e)) (q (w 0x1d240a9872f0882 0xb0c3dd8781052a 0x2fa2490c29f0f4e 0x10c05082030a02) (w 0x13bc00b81910407 0x7bc145828709da 0x18cc426885f0d66 0xa7c3d389210552))) (q (q (w 0xbfc18e84af06b6 0x21fc45c85ad0886 0x25243f281c90f02 0x116402e80690bb6) (w 0xa7c3d5405d91c2 0x23842d68a41095f 0x25dc27645db80ba 0x176c31986b31243)) (q (w 0xbfc18d87ff0392 0x1d340a982370e66 0x21fc45c88e1052a 0x294a2edc28f00ba) (w 0x252408289390022 0x7cc0e480690ffe 0x21fc45c88e103de 0x1741548633109a))))))) (q (q (q (q (q (q (w 0x13b249cc5ad0bb6 0xa1c14584ef0406 0x213442f86b303e2 0x18cc0cb81910392) (w 0xaa449c82ff0ffe 0x1eac0a684431292 0x1e2443f88e10b5a 0x238414f85db00ba)) (q (w 0x1f9c22c880080bb 0x217c52a405d80ba 0x176e1048203850e 0x25cc28b80a70d2d) (w 0x5542d284410b4e 0x176c14782950e92 0x2f434b40a78fd2 0x2b741e7856b0a2e))) (q (q (w 0x5542d284410b4e 0xa3c14a874902a6 0x1a5e2d682a88bb7 0x227c49cc2d512e9) (w 0x15544db83b70582 0xa1c277820108f2 0x1a5c319885f0d66 0x25243f281c9014e)) (q (w 0x110c17f8311063a 0x53414f87a702a2 0x238443f805d1172 0x72405385db0b5a) (w 0x2524188831d0fca 0x1742d687a70886 0x23840a6829f1172 0x26dc16040a790fe)))) (q (q (q (w 0x1e2c1db84408bb7 0xc7418885db1272 0x17405384590886 0x21fc470814d02a2) (w 0x16b4101405d9172 0x5344a487ff0392 0x1eac02e88030412 0x238414f80a708b2)) (q (w 0x1a5e53884408407 0x54c39980cf178d 0x82410182950e9a 0x11643d5805d1006) (w 0x176470829f014e 0x23f2053c4cd0955 0x230a101c52f0d82 0x26c443fc5ad019e))) (q (q (w 0x22e6455805d02b2 0x2f5a470c08b1251 0x148c4d948fd85a6 0x25262d684b5099a) (w 0x263c244831316e1 0x16542cd856316f6 0x3e44a489758956 0x174455815b02ae)) (q (w 0x14f42a987f69293 0x12c416183ed073e 0x161c2c48557096a 0x80422f85ad080a) (w 0x149c1af86ec87db 0x25d425a84cd1366 0xfb43fc894909fa 0x56c0ab80f908be))))) (q (q (q (q (w 0x18cc33880cf178e 0x18e44918637108e 0x5644d882590556 0x26bc455805d0b5a) (w 0xfb645c818f0332 0xfb4376c29f0f51 0x25721f6c45f1156 0x33c3fb88b98412)) (q (w 0xa7c2c988bf0aca 0x26c422f81570e96 0x12d402e88ab02b2 0x248c1c289b30a4e) (w 0xfb412982ab0c72 0x1744d285ad06be 0x22fe02e847701f2 0x14e42448313132d))) (q (q (w 0x63c255898f08ea 0xaac319884d03e6 0x22ac02e82530b5a 0xfb445f859101f2) (w 0x120c0e487f281f3 0x164425580f90fee 0x7cc0c781f1117e 0x16b41558633109a)) (q (w 0x3e622f83ed04a6 0x3e44d781990dd9 0xaac319884d03e6 0x22ac1f682530b5a) (w 0x33c37640f988be 0x1fbc07c806d006a 0x55c3a587bd0f0a 0x18dc2f381591362)))) (q (q (q (w 0x16b40ad87110556 0xfcc45583ed04a6 0x17445f898f0652 0xa7c13d403588be) (w 0x1741f68159006a 0xbc416e40359156 0x269423a8b1880db 0x9ee2b6859681f3)) (q (w 0xb721f6c98f08ed 0x21244a642dd85de 0x16b413484050556 0x17c030892e8bcf) (w 0x1bb626c852e80c3 0x165245fc88f0b2d 0x2c445f888f175e 0x2e742b185510a9e))) (q (q (w 0x153c0588af5117e 0x13ea45fc5630aa2 0x9f24a4c4f70672 0x204382427d8b72) (w 0x1c4386494d80ea 0xd3a4aec94d0ec6 0xdb429349758592 0x26be30781f4932f)) (q (w 0x1a4e2db83690d25 0xfaa4d8c08110a9 0x16dc55349b381b6 0x1d8c083874694a7) (w 0x1dc4083875494e3 0x204c1648350954f 0x16dc4f64b718fae 0x25ee4bd85ae93db)))))) (q (q (q (q (q (w 0x1a3600580070d19 0x34003800b0cd9 0x2f1e0de82da975f 0x12aa5e7c4830965) (w 0x12044e74bdf8906 0xdac1ba87d697e3 0x2fd6284853097e7 0x5aa5fbc3050699)) (q (w 0x158c2d1416b827a 0x2fee16487a497f3 0xe825fec47b0f5d 0xa92183c3070602) (w 0xe4c1604beb97d6 0xbe45174393871a 0xe2517c5950b2e 0x5fa009c2eb0026))) (q (q (w 0x2440eb80130bae 0xafc1cc4013811e 0x24616481aa8073 0x148a0ebcb9d08ed) (w 0x6bc5d742eb896e 0x175e29785370a2e 0x25625ffc5fd0b89 0x14c2542c509150a)) (q (w 0x145c2d34c01899a 0x300c0f18a909807 0x24943b74c058a2e 0x2f142dd86d70392) (w 0x169c4ae828f0ed2 0x215a603c517180a 0x23bc5c78633117a 0x301c05b85a10ada)))) (q (q (q (w 0x145c2d3829b0e82 0x1d941fe8690980f 0x16843ba85571813 0x1741bd835f164a) (w 0x14c425a83850ed2 0x301c1c287690b76 0x145c60285a703c6 0x110402c812e980f)) (q (w 0x12d46044c0b887e 0x16842ab87750a62 0x1743b485bb164a 0x78c6038397071e) (w 0x145c1af8c050b4e 0x2cfe26d8b3e980b 0x29a2603c0b708ed 0x2bdc2a04c098b76))) (q (q (w 0x1d7c3b68209122e 0x12240d882710956 0x155c26d8af30b36 0x1742dd85630ee6) (w 0x26ea57bc9bb08d6 0x2bdc3b48c070ada 0x15bc11885a495ef 0x303e28485a2981b)) (q (w 0x30462b78c0d0b2d 0x263a57bcaf7175e 0xb1c4324c138f22 0xa9c24d81c504ca) (w 0x25c431986a709d6 0x215c1d3885b0662 0x245c2dd885d0dee 0xf042d28b9d051e))))) (q (q (q (q (w 0x2b5c16087650e46 0x1d6c2d084fd0a2a 0x12d41f9876b0ec2 0x304c3b4805d0436) (w 0x25643b7848509b2 0x2ebc266876d0b16 0x3022609caf709b6 0x1743b4859504a6)) (q (w 0x16841478515131e 0x25c42754c158b4a 0x245c2dd81c90dee 0x13f43b6805d0ed2) (w 0x14bc2eb84ab131e 0x30542b1848916ee 0x22ca2ebc8970ede 0x2dc45e87690b76))) (q (q (w 0x169c45a828f1282 0x175c296835f07e6 0x11cc56186989167 0x15b42d2828f0b76) (w 0x263c160805d0ed2 0xfcc45985310a2a 0x2bdc2eb82f506be 0x15bc2d045d79826)) (q (w 0x169411885949167 0x175e60985d70ade 0xb02561c3050871 0x1a9424d4af7872a) (w 0x2efe5df849a8d4b 0x16440dc82f909c9 0x7c4021828a9827 0x30560e4884d10be)))) (q (q (q (w 0x212a60bc1c909d5 0x2f4a60cc2f905de 0x2ebc0d082130012 0x120c2a785550ace) (w 0xc4c2878a949837 0xb4c5cf82c1183b 0x159c5098bae983f 0x285c5d74c218906)) (q (w 0x30842a888bf041e 0x2cba60fc483183e 0x73c54a866d0626 0xb4c16c8c1f03c2) (w 0xb041da866c965f 0x2cbc27d8949063e 0x2cbe16982d90906 0x306c5d784d50955))) (q (q (w 0xb041898a950a26 0x2cbc2a785650ace 0x4f2289c2d30906 0x4441438741051e) (w 0x16c437b89ff115a 0x15c02685090ee2 0xc7c54a84fb037e 0xed43b388ab0cda)) (q (w 0x220c10083b107a2 0x307416089f70906 0xb6416985130eea 0x16c0e845138906) (w 0x2cbe0ef85a693ef 0xb0260dc4f313ee 0x141dd4c1d8eba 0xc843364c1f85b6))))))))) (q (q (q (q (q (q (q (q (w 0x7ca55bcab7076e 0x25c4a683511152 0x308617f8945009e 0x30841918b310cd9) (w 0x8bc2888baf035e 0x63c55b854f0aaa 0xb5c17981bd117a 0x1d8c16182bd05da)) (q (w 0x306c4a484f70a26 0x252460e82d78906 0xb6a55bc4831836 0x2adc1918b318006) (w 0x120c60d894905ae 0xd8c21242d78a26 0x248c373852106ce 0x10141f386770ce2))) (q (q (w 0xe7c1e881030e46 0x13942a785b10372 0x2e7c28485690ee2 0x940178a0f0782) (w 0x1d9450e82db096a 0x1dac3b0876708c2 0x1d8c16184830a72 0x2a5427e87750a26)) (q (w 0x1d74507402585ae 0x9424182d7152a 0xdb429b8770804b 0x25c382894d069e) (w 0xb6e1078a98812f 0x25c0d78baf158e 0x1340f786110cc2 0x7843b182c3128a)))) (q (q (q (w 0xb5c27d81bf152a 0x22f417982f105da 0x940de818f0a26 0x120c5e940258906) (w 0x23a2012c2d7004a 0x285c5d785111122 0x158c45f8551041e 0x96012804d8906)) (q (w 0x73c0d282db175d 0x120c25981b30006 0x2c5404bc0251096 0x25c0c581d0839f) (w 0x77c0e785a6812f 0x12cc0d98097175e 0x25e012884b0906 0x8fc30e89230a45))) (q (q (w 0xb4081872304be 0x16c4259818f034a 0x83c114822d0ebe 0xbec2b585510402) (w 0x1dc42728b53175e 0x13428485110eea 0x212c25981b3096a 0x25c27b84fd004a)) (q (w 0xc6c1ac40258906 0x25e2cd8774809b 0xe9a0d9c29b0b55 0x13920e7c47b10d2) (w 0x1014399422d85ee 0xffc402425f87fa 0x1cba12fc25f0e7e 0x85a16bc7df0816))))) (q (q (q (q (w 0xbce117854b0162 0xd8e24d86a30a89 0xd9e15e82bf0735 0x97e12f82d70fd5) (w 0x2572033c33f00cd 0x1dca16bc385072e 0x143c2d3433f804a 0x1ecc1b487a48a27)) (q (w 0x19c604087a48a97 0x1a8e32480770b91 0x16942b8c5710581 0xcf44c6475d867a) (w 0x21a617a85a70b4a 0x28ca027c04f1701 0x343bd489188c6 0x25361c086ec8ef7))) (q (q (w 0x2d8a4c6c4671365 0x118437f49b388be 0x283e2348a3e8dff 0x2ae2440c4631101) (w 0x119c567446188c2 0x28fe17a8b669467 0x2d224fec46713f9 0x116c349445d88ba)) (q (w 0x2a660ba8be88d27 0xbaa505c5b71415 0x16ec1534ab78b62 0x21ae2d8886a9573) (w 0x1e72549c4651525 0x117c476479d8576 0x27ae23189ea91db 0x2f62567c5b70a45)))) (q (q (q (w 0x119c4834b1582de 0x1a462d98690920f 0x294a525c4671495 0x16d44ee4a5388b6) (w 0x3b400280ee9693 0x3be2db86d081db 0x282a368c45f16c9 0x16e45204a0b88b6)) (q (w 0x29de2328a769483 0x4ba52bc5b914ad 0x286a5b1c003000a 0x219250dc84b0906) (w 0x11ec24e4b6583b6 0x2e0618d844296cf 0x11fa5d7c2c9093d 0xbfc4764bd98d3e))) (q (q (w 0x126a5f4c3590586 0x27dc27a4c1b8a76 0x1ac426449f789ee 0x1ac616383a08993) (w 0x3076389836d0f9d 0x1b1a610c29d0b49 0x308e003800b001a 0x16fa5e3cbc70965)) (q (w 0x1f7a612c003063e 0x309e40187ed1366 0x14fa614c30509dd 0x340be4c2b874a) (w 0x5da616c0070016 0xdb43ec4c2f801a 0x11d45864c318e3a 0xbdc17a859a9867)))))) (q (q (q (q (q (w 0x30de0d08bc6986b 0x283261cc2c90ec5 0x943b74c3b8636 0x8241204c3d8ee6) (w 0x9b41388c2c987f 0x226644c82a49883 0x1c005800d0e4d 0x2c00386e48e4f)) (q (w 0x18241524c43801a 0x1c0bc460983e2 0x1c3bf4c45801a 0x1e923bfc00d0016) (w 0x169a623c7d30332 0x1d2a624c2c10a2a 0x5244408c4b820e 0x7245ea8884989b))) (q (q (w 0x313e2668ac697ab 0x1fb2628c5630b29 0x312a629c7cf060a 0x16342d14c4b8236) (w 0x36c063872e8b1b 0x315e0e487b098ab 0x1e2a62cc5b311c5 0x316e005800d000e)) (q (w 0x1d0262ec5b310b9 0x1e9a62fc1110236 0x315662a87290192 0x2fde3d88bf70f49) (w 0x31860f888791101 0x2c00680070d0d 0x1a36006868c98c7 0x22a60f888a90699)))) (q (q (q (w 0x13f4632c2ff09d9 0x31860388c6098cf 0x22025f1cbe30b5d 0x7246304c6980e2) (w 0x31b61c4853698d7 0x11da4eac46913a9 0x2041a84c6f85da 0x1145e54c718592)) (q (w 0x148a639c1f303de 0x254c55b4c75904a 0x2f9e5f382a492a7 0x26c63bc2070489) (w 0x6a4112817e98f3 0x15bc48142258922 0x31f604087ce98f7 0x2f7263fc0810295))) (q (q (w 0xc144084bdd874a 0x32061a7834d0592 0x320e2dc85b51041 0x2cf2642c25b14a1) (w 0x16ec02e87eb04be 0x52259ec72f0fbe 0x322608d8c8780e2 0xa92645c0710ec9)) (q (w 0x57c39748499092 0x27ce20489f2991b 0x672647c15d0e1d 0x32460f781f1002e) (w 0x2092649c1610e1d 0xa445cd4c9583b2 0x2e6e15482ab0526 0xb0264bc0690099))))) (q (q (q (q (w 0x18046484c99837a 0x26e43e546018b8a 0x324264dc35f06d2 0x191c30386c3192a) (w 0x130c20383350c92 0x14942398471098a 0x18ec49188a10a4e 0x21449444c38c72)) (q (w 0x12fe03484be8c0f 0x265231dc6b909d5 0xd7c5014c918636 0x327618d8a02992b) (w 0x1acc1458a7f09dd 0xc741ac4c9f90be 0x45c2de4ca18106 0x329626685949947))) (q (q (w 0x1d22653c4190b2d 0xc4c27c4ca982be 0x22aa656c50b1957 0x26b2657c8bd0636) (w 0x220c1dd49ad82ae 0x55c3a44cb18aaa 0x32d61bc879c9967 0x189265bc0d70b79)) (q (w 0x169265cc2990536 0x155c4984cbb8ac6 0x32f64ac84849263 0x110c3ee4cbf899a) (w 0x1f7a660c1050236 0x2342661c05d1812 0xf1c2b04cc58b76 0x257e115895e878f)))) (q (q (q (w 0x4f42d5815d00cd 0x2b4052818b045e 0x86610c82150012 0x4f40ae81eb00cd) (w 0x2f2400480ad014a 0x16942d3854905e6 0x237c46b40678432 0x47c4ff41eb84a6)) (q (w 0x81c63c86268433 0xb3a117c5af0c42 0x56439742f38692 0x155c0f2434984b2) (w 0x2be42c987e908f2 0x1e9c2668adb0492 0x9740c8823e8493 0x7d40a0824484bb))) (q (q (w 0x2be60898ca291bf 0x34465b4c798b8a 0x65c0c8803681a3 0x25ea651c1c1038e) (w 0x2f640ca497b8392 0x65610380370b92 0x1f7c02e88d71811 0x1f94100897a97b3)) (q (w 0x11e4604c8bf11ce 0x158c2ca84b5093a 0x1e9c37c89870332 0x331e00a81f2996f) (w 0x71c0e0817f0b8e 0x1fa41048287048a 0x94c12b8255196e 0x210430986211572))))))) (q (q (q (q (q (q (w 0x1bdc2d7822f115a 0x1743c087e10f76 0x1e9c0cc87df0b76 0x2f343f2422f97b2) (w 0x302465bc4831573 0xb02604c5af0c26 0x30243f14cc98a2a 0x1f9428788e89813)) (q (w 0x1cbc4bd81bf15ae 0x96411d828711ba 0x1bdc66188ad04a6 0x16ec3f18c090f4e) (w 0x250211dc05d0fbe 0xf1c2a24c098ada 0x1b8c23e83c78a82 0x17142e585fb1987))) (q (q (w 0x95c666c2551997 0xa1c0e082a5199f 0x16bc45689331082 0x1fa4104897b0dee) (w 0x1e9c3c087e10476 0x15d43ef85bb00ba 0x334624188be8477 0x8be117823b17b1)) (q (w 0x8ee445827f03dd 0x6642d786130c42 0x24c42554bd98b76 0x2212498c4830aa2) (w 0x24c43f284ef008e 0x1eec100827f006e 0x334e3c082930fc2 0x12d42c4806704bd)))) (q (q (q (w 0x16ec24189310956 0xa543a4828f0fbe 0x19e46b87eb045e 0x13bc4ff804b1611) (w 0x280403387e50392 0x17142fd818d19a6 0x63c0cb819102fe 0x184c31088470476)) (q (w 0x1bdc2d786f912e2 0xa4414985bb0a72 0x1fac46b8bd90fc6 0x1e9c02e87df045e) (w 0x19e3dd87e10f02 0xeb42e381c70431 0x15042a28559013e 0x86632586f71266))) (q (q (w 0x2cf45208b9709d9 0x3842e380f30096 0x7244ff8af90136 0x17ec362821908fa) (w 0x5fc2e285cb0bca 0x18845f2825d032e 0x16bc50089711082 0x19c3f482090dee)) (q (w 0x1e043f087bb17b2 0x1f7c2dd805d0f4e 0x1fac11782910526 0x266c445406791ae) (w 0x150a070c199156e 0x171c04f821992c6 0x7bc0f981c7002a 0x2f94122825702fe))))) (q (q (q (q (w 0x188465d87e90412 0x1bdc2d789330c26 0x1e043f087bb0332 0xa3c3ef85bb00ba) (w 0x333a11dc2910526 0x824149823f179a 0x1796025892084bb 0x17942e380a30431)) (q (w 0xf1c23e81c913fe 0x17142e585fb0dc6 0x9740cb819102fe 0x25c449986130c42) (w 0x1fa410486f70b5e 0x1f843dd823b1976 0x1f7c2dd805d0f02 0x15d41488293051e))) (q (q (w 0x19e3d3822f00ce 0x13f425a85230fcd 0x120c47484ab129e 0x11f42ad85408433) (w 0xda117c69d02fe 0xafc53d423b802a 0x1dc2e3425d857a 0x7040f7455b80fa)) (q (w 0x192e05882128bcb 0x32ea4b1c5690b49 0x1a7c661499b851e 0x290628485349403) (w 0x1a840ca8cc70485 0x71c0e0884d0c32 0x1eec1528be70c66 0x6642da87810fc2)))) (q (q (q (w 0x2c260e48be6832b 0x8240cc85b5032a 0x6560cc85b517d6 0x6642da827f1069) (w 0x3843f34b3d832a 0x2ae42d384fd0a12 0x2cf4445861d116e 0x3860cc8195051e)) (q (w 0x90c3f384c50475 0x1864423894f0b0a 0x6fc0e381c10aae 0x2f9c2a886330c6e) (w 0x1eec24182a51132 0x8042da87810fc2 0x1f920cac2090fd2 0x1f8c2da81951612))) (q (q (w 0x1e9c3f588d701c2 0x16d44248930832b 0x10c41a3830a8477 0x63460b84ef0a06) (w 0x171c2e4869d0cae 0x305442b828b006e 0x1824319885f0d66 0xd1e1038209054a)) (q (w 0x644651823b0fca 0x1fa40ca818f032e 0x1f843dd82010412 0x3843f185b50f02) (w 0x6563d387eb11ae 0x171c11782190fd1 0x26c0df81c70382 0x248c1208289050e)))))) (q (q (q (q (q (w 0x18e430c885f0daa 0x1eec3f282a50c66 0x3843f187810fc2 0x2fac0c88197031e) (w 0x72444a42198b6a 0x235c2da81950432 0x212a0cac7a70fd6 0xb0460c84d718de)) (q (w 0x1f8c577850f0c4a 0x169c3f588d701c2 0x1d242d2856b0ad2 0x6541478067052a) (w 0x8663d382090fd2 0x1af2117c5b51069 0x17ec0c68c171086 0x1f9411781910b8a))) (q (q (w 0x9fc2d384fd0432 0x16d43c087e10412 0x1e9c3f588d701c2 0x6541488293051e) (w 0x120c2b48c9881c3 0x86662a8764831b 0x2304120815702be 0x3843d387eb0b6a)) (q (w 0x235c0ca82950e92 0x156c0bf40e180ce 0x9640f5872e832b 0xa5465441eb8f4e) (w 0x8ee66887e4845f 0x65c0c887e3068e 0x1f843dd8be70332 0xbca1a3c7a70f02)))) (q (q (q (w 0x127425084c10c9e 0x32c3f180370b92 0x328c44c8243196e 0x11e41a381c70382) (w 0x1eec100820711ce 0x21343d387810fc2 0x18cc42b86a10c32 0x8ec3f140cb854a)) (q (w 0xa1c103c1990392 0x217c3d380cb17d6 0x32f2065c2a50c66 0x80a11dc563196e) (w 0x288405b898f0a2a 0x66465187e314ca 0x1eec10088e70476 0x1f9c2b187810fc2))) (q (q (w 0xa1c103823e8407 0x213430c885f0406 0x32c2dc82a30c66 0x266c0f581590e5e) (w 0x38403382a10f4e 0x157421783ac8197 0x19bc23e85410a8a 0x171c2e48ccb0d3a)) (q (w 0x26c0e481c70382 0x215c61f8969050e 0x64430c885f0daa 0x2fac3198199032e) (w 0x32ca0c8c209054a 0x9243f241eb852a 0xa1c0cc81c90fc6 0x186442f86d517ca))))) (q (q (q (q (w 0x16e43f382a30c66 0x1e043f087bb0322 0x7ac3d382090aea 0xa8406587e90692) (w 0x19e07080670f4e 0x110a065c87903e1 0x1892070c4fb00ae 0x13e20c8c26d04e2)) (q (w 0x2b42101c1dd03ce 0x81e29a85370a32 0x81c11dc38f15ed 0x8fe0e48286840f) (w 0x1c3c0fc81f70c49 0x168a124c6d700ea 0x1cba152c2330462 0x215c31987eb1692))) (q (q (w 0xbce02e87df0b76 0x16aa1a3caa51649 0x39444f4349851e 0x10be1338504875b) (w 0xa4415582eb06de 0x18cc36488870526 0xbae2dd885711a2 0x15bc27082f90b2d)) (q (w 0xbac3f1443195c6 0x2852175c7810fc2 0x17453944c18372 0x169c262c7df0b76) (w 0x77c60144d78a12 0x146624182da8a07 0x1fac3ef805d05d5 0xbae26b87e709ce)))) (q (q (q (w 0x1f2c4748b511529 0x130c291836909fa 0x18cc31c884d1246 0x19c11c87e10f76) (w 0x632261c49309ce 0xa3c2d385a50a1e 0x12ac25a84c30552 0x120c2dd86250342)) (q (w 0x23a20c6c0670a32 0x1fac0c68511165e 0xf14237418d8fce 0x11f42ac840715ce) (w 0xdbc1b8869f0c92 0x18cc34788871736 0x124c0c687e910ae 0x139c26b87e705d6))) (q (q (w 0x1743c087e10f76 0x6363f587df0b76 0x1d24647807110d9 0x16bc3098b8b110a) (w 0x2a2428342eb8b76 0x17417582f28987 0x141a175c7e50fbe 0xe5429b42f3865e)) (q (w 0x63417544d7899e 0xbae2848a24831b 0x16c1478c0303a1 0x121c4a784f511a2) (w 0xbae28485bb05d6 0x130a2aec38f1649 0x13bc0f7832f0326 0xe9c4b888b7182e)))))))) (q (q (q (q (q (q (q (w 0x32ec3f4847b0dee 0x234414782930522 0x72428f87810fc2 0x16ec3f182eb0fca) (w 0x166c41684f885d7 0x78c1248191037e 0x169c4a087cb051e 0x225c5fa85a10ada)) (q (w 0x133457185bb0a12 0x6ca124c06705d6 0x28f45478a1d1812 0x285c25486250a2e) (w 0xa543a48cbb0912 0x2b8c12488d1051e 0x16ec02e82eb099a 0x1d920d9c0670fbe))) (q (q (w 0x326c3ee4249853e 0x107c42d844705de 0x15b41f98ad70c92 0xdbc2ca859b0b96) (w 0x3bc29284b50976 0x27dc27e850f0a46 0x32ec24388570d92 0x64466282930522)) (q (w 0x1743c087e10f76 0x1f8c03387df0b76 0x17ee28885a685d7 0x6ce0d987e705d6) (w 0x68420f82ef0961 0x166c312856d15ae 0xbae0c88ae30b2a 0x134c304c9830581)))) (q (q (q (w 0x169c28782eb0dab 0x13140d985fb00ce 0x16ec53941b3831a 0x82c37183c685d7) (w 0x11c58a85cb098b 0x13bc44281ef0352 0x25c449988b70556 0x215c37b83a70c66)) (q (w 0x1f843dd87e908f6 0x32ec2fdc1c90f02 0x1f8c46882930522 0x189236bc7e50aea) (w 0x32ec2448a1716da 0x16ec03382eb0dae 0x183a41ac05d0fbe 0x6f4304460f8b76))) (q (q (w 0x146c30781ef031e 0x20d465d84890b4e 0x1f940e482eb0dae 0x16ec02e818d0366) (w 0x25c4277418d8fbe 0x22aa0d9c47b0dee 0x20444042eb853e 0x183e6448c928c13)) (q (w 0xe1c6608c870e1d 0x221236bc31b08ee 0x1d240b0870f00e2 0x213442f828b020e) (w 0x32343a448358392 0xaa4155829504d2 0x84457d48438b6a 0x1fac2da88ce9093))))) (q (q (q (q (w 0x21b60c687eb1086 0x1c3c1c3883f07d9 0x1a404080710f96 0x19c14f87651102) (w 0x26b414548798bd6 0x1d22445c76503d6 0x46c307828b052a 0x222c0e4885f0bd6)) (q (w 0x1f7443c87e50392 0x21e642f886d031a 0x143c0c8898f11b9 0x222e2b18a25139e) (w 0xd340a482ff1981 0x11dc3e5835f0102 0x222c55a898f0dae 0x1b5e033829f0eca))) (q (q (w 0x2aca41ac99b1069 0x169c2b684fd18ca 0x285c65c48958b4a 0x41c23d87490fc6) (w 0x2254147828b193e 0x72441a87e90912 0xa7c3b286d70fca 0x217c32c86b310f2)) (q (w 0x19c436818d0bd6 0xb0461a84768cb3 0x94c4c18513131e 0x144e15482ab051e) (w 0x1b5e2848b7515b5 0x23cc12981810545 0x16e43f385090dae 0x183a289c18d0a26)))) (q (q (q (w 0x7ac3a4876510a6 0x1f740c682a9052a 0x2c5a307c6590c66 0x14bc1ad87e3096a) (w 0x20416b87cb147a 0x1a9c2e8888100d2 0x46c145862b0c5a 0x23ca315c1c9027e)) (q (w 0x145428b898f0322 0x1f9431582488c5b 0x18b451287e90fba 0x144c2dc87e700ce) (w 0x31846494249831a 0xa540f587490eca 0x1f740e4860f0492 0x18cc28987e5031a))) (q (q (w 0x29520f5c86d0cb2 0xb9c26442498cb2 0x7bc29185250352 0x184c3f382ab0bf6) (w 0x169c35e84fd0c5a 0xa4c148899b112a 0x1e043f08249051e 0x7240c686c90aea)) (q (w 0x144c3f2806703d6 0x7ae43686590c66 0x15b460380b716fd 0x16e43f3862d0b42) (w 0x634033886d03d6 0x7ac175806683d7 0x2eb40db86248493 0x22f41c285350a5e)))))) (q (q (q (q (q (w 0x151c11a4513853e 0x32bc590886f09ea 0xa2a2fdc8bd0b42 0x1f940e488850286) (w 0x169c14787650bf6 0x18cc426885f053e 0x9242d3828f0552 0x50e0f585ad00ce)) (q (w 0x2d222fdca3f14d9 0x13b2307c6bd1082 0x21343598885097e 0x12fe0e488430c66) (w 0x19c14f88bd070a 0x63427e87eb03d6 0x18ae0a185090fca 0x2104397822f0551))) (q (q (w 0x2adc4a986d304d2 0x26e45878bb4845f 0x11dc25f87e50a1e 0x18e4491852506be) (w 0x16b411787e31086 0x50c27e87eb03d6 0x18ac3f3818d0492 0x8be14f88bc8287)) (q (w 0x50e0f580670286 0x12fe31689670a25 0x2c442b6898f16d1 0x2da2289ca250b42) (w 0x32d44c7862b9632 0x26544b985968c5b 0xc6c4378191131e 0x144c288850f1116)))) (q (q (q (w 0x266c41a8a548323 0x19665698a7a8a27 0x1f942898b110912 0x22f425f862d0322) (w 0x50c124829f0eca 0x63403381eb0b5a 0x72449e88848287 0x64603a81f0831b)) (q (w 0x31b20f5c25b0e89 0xac41f8424989a2 0x233436644bf855a 0x9542e2451381b6) (w 0x1b5e2a688be8c5b 0x1e060f481e31801 0x1c6a41ac0710e05 0x210e5f9870d06d2))) (q (q (w 0x11bc1ba83fd1041 0x19f4206485388e2 0x19f60ae8712881b 0xe2426d81f90a6d) (w 0x19c6338875e90db 0x21e649f8b8d0e51 0x222e62a80cf0e45 0x311244ac0c918fd)) (q (w 0x9d42cb48998016 0x158c37748c18ade 0x233e2878caa919b 0x235e26583dd086d) (w 0x2b1a498c32d13c5 0x1f4351493d835e 0x2ecc1d583c30656 0xb942fa84370872))))) (q (q (q (q (w 0x238c2d7885b11d6 0x1a8e084844b0dee 0x254e0fb81f90ef5 0x216c37e88d713d1) (w 0x19e421583ea91af 0x266e37e885b13d2 0x26b638f825b0e11 0x28563aa81090fe9)) (q (w 0x192252ac5bd0d7d 0x1f7a544c451089e 0x46c46b47df8b76 0x25a43148bdc9573) (w 0x124424685828c53 0x2b465488bc492d3 0x166a56dc28303e1 0x36c3d44af7899a))) (q (q (w 0xcac21c47dd8fba 0x112437b88e311d6 0xc00281328657 0x10e622488648267) (w 0x38a57dc1c91039 0xa6c5fc45e18bc2 0xabc4ea4b098a22 0x16d46424b17855a)) (q (w 0x9260fc8248967b 0x156c5ca80d313d1 0x13746364b5180fa 0x16e446844dd83f2) (w 0x2dfe072866c96eb 0x2e3624281a302f9 0x12825cac199175d 0x7ac3ac4b9b8592)))) (q (q (q (w 0x1e9412d87da83d7 0x2e6412d8c22975f 0x1c006869a979b 0xe942a24bd98016) (w 0x16ec5c54bdd8412 0x1e143de886497cf 0x47c2e348658fde 0x2bac4f64beb823a)) (q (w 0xe8c3204aeb8586 0x1724195864897e7 0x305603b807d0282 0x1ac61f586b107dd) (w 0x1b8432484bd0abd 0x216c5a885c9088e 0x1f403b86b101a6 0x19d442b86e707fa))) (q (q (w 0x112442d46b18df2 0x28a2358c3fd0d62 0xc2421d4a298392 0x77444c4b518232) (w 0x118440841dd836e 0x322438c4c458faa 0x32243864c618ede 0x1dec6584c658ec6)) (q (w 0x31fe0e4881898db 0x266a630cc610fe5 0x31b24cdc3ff0192 0x1e1a636c00d185a) (w 0x3216006800b000e 0x204a643c0c90e7d 0x18243fa4c898592 0x2dae1368b6a991b))))))) (q (q (q (q (q (q (w 0x323e5c881e11529 0x324e3968a711381 0x19fe0a4867f1585 0x239a561c31b17a5) (w 0x2e743774c998ef6 0x2e7426f841e9937 0x109226fcc5111ba 0xdc419888470796)) (q (w 0x216c37c84b710d6 0x14244fb442598ba 0x328e4a28c24993f 0x51c038811b0e21) (w 0x31943e64ca98296 0x7d4024814898cb 0x1bf42d785d10c26 0x1c6174cab80ee))) (q (q (w 0x46c3e64c2f8016 0x52c0a380811967 0x28be2b18a2e996f 0x1b1a65cc06910e5) (w 0x1bec4cb4cbd824e 0x330601881a68df7 0x2f8a661c55b0c2d 0x5e427d4cc5962a)) (q (w 0x223644681f0998f 0x1f9a1e8c3d10205 0x210a667c73b07fe 0x1f6a669c35f06b6) (w 0x89266ac71f00ea 0x8e4445422582de 0x25d623289749117 0x31c2231c46316a1)))) (q (q (q (w 0x16e41554b5188ca 0x116e22d89f298e3 0x2252264c48d0991 0x119c4f7489588ca) (w 0x130e24784c293df 0xda22fc45f1901 0x11a44d8403782e6 0x116622c885288d3)) (q (w 0x1a8a009c1710025 0x16cc22d445788ae 0x1a8e2b48a4488b7 0x81a429c5b51295) (w 0xa6c601420783ee 0xe615e80388537 0xab43e386d10f75 0x27ce0f088989363))) (q (q (w 0x32062d28abf0ae1 0x1c0261ccc390ed9 0x1eea66bc71f080a 0x5dc5e344bf897e) (w 0x3366003800b001a 0x1b2e55b86cb109d 0x2f8a32bc6570615 0x22dc4424495892a)) (q (w 0x7244ff4cdb8be2 0x337e442876e99bb 0x338608284411895 0x189461183fd18b5) (w 0x324e64987628c4b 0x20843f383fd1001 0x1b2e27e86ca99c7 0x317e62f8c4b0ecd))))) (q (q (q (q (w 0x336e0408cdb0c11 0x110a672c28f12dd 0x2ada673c31d025a 0x1b242ab828f15fa) (w 0x33a642b886b11a2 0x1d443f884571029 0x1e3c3e088070eda 0x39e0738b7e88af)) (q (w 0x2d92599c0831665 0x20ac1338263091e 0x31c455b836f1052 0x18cc3648887130e) (w 0x12dc42b86f916ea 0x2d9667484070812 0x1cda5bfc3fd0285 0x2184638826902ba))) (q (q (w 0x2dd462e8633121e 0x21865b28b7f10ae 0x87c04e82931989 0x206463f8a290516) (w 0x16bc2e9880b0f8a 0x57443b4b658236 0xd7c3748c591072 0x1f5c38d8b651666)) (q (w 0x1fd464689f518d2 0x215c347804108d6 0xd4241cc6fd0ba2 0x13bc04081f50932) (w 0xc7440c8c7f0fae 0x1d52599c2ff0642 0x2ccc2214c6997ce 0x25c414f87711072)))) (q (q (q (w 0x16bc37b86610c26 0x20e643088130dfa 0x2d92599c12318d1 0x27a464687d7184a) (w 0x1043fa8b330ee2 0x1bf42e88051020a 0x4a46344b339026 0x20e643088391666)) (q (w 0x27760a989dd0e75 0x277443b8b7f10b5 0x306a599c8570c66 0x31742c1855f05c2) (w 0x111c60a8b7f097a 0x139c4f188910876 0x156c1958b650dc2 0x290c08d807d00ee))) (q (q (w 0x2ccc3b88c8d13ea 0x202c3e287970fea 0x174442b86e70132 0x1be44c386fd0996) (w 0x18cc4ee8c6893c7 0x31fc0d949dd90ae 0xb0c3eb89b91032 0x50c40f83e716a2)) (q (w 0x110417f839f076e 0x198462e835f0886 0x1dc467186fd0cf2 0x1a6c23589e313ba) (w 0x4ac090887693bb 0x14ec1f380e293c7 0x160c2af849b04d2 0xadc25e82e110b2)))))) (q (q (q (q (q (w 0x1b8433285e306ee 0x1dc2ad85bd0002 0x524038808100fa 0xcc44f1877113d2) (w 0x1b9c2e88679130e 0x1bf437c8c5d10b6 0x2643e2879710ae 0x1a6c4ee8b7f020a)) (q (w 0x218440982391072 0x12ec25c84388003 0x21f429388e30792 0x215c364868f06ea) (w 0x99458a8c7281c7 0x1f40ae873f0186 0x1e7c3ba883d1102 0xa4c020880f0f92))) (q (q (w 0x1c7c0aa87f90522 0x1f243cf87f901c6 0x184c37e85d1101e 0x2dd414882930b5e) (w 0x18cc6388be70eb2 0x2f8a061c82110ae 0x2bec41384ef0932 0xc7419087db103a)) (q (w 0x25c4061844305fe 0x208437e86f70cc2 0x31d2061c001102e 0x5fc0f784bb0392) (w 0x1dc2ad8b150d86 0x1dd408d88810656 0x1e7c071871f02aa 0x1b2404c880f0f92)))) (q (q (q (w 0x184c37e85d110ae 0x2dd414882930b5e 0x6ca071cbe70eb2 0x1f6c18d881d15f6) (w 0xbfc41187eb1472 0x38c3fc899515ba 0x1bf45f386610eb2 0x205c41080c30d8e)) (q (w 0xa4c2e540c38002 0xdc41fd885c81c7 0x34c22386408873 0x1dd441e8ab901b2) (w 0x2f9c19587590246 0x203c3e4879f0ff2 0x1bf42e88041020a 0x2f9c3ac41238872))) (q (q (w 0x1fac09181290933 0x48e00088210186 0x83225ec8d70fd5 0x27fc1d2853b8522) (w 0x11c022843b0de2 0x191c32486170b92 0x12f444080d9088e 0x1d640908775107a)) (q (w 0xcac21c85d10996 0x1e7c3f586fd17ce 0x264082880f0f92 0x1b1c11c88210ff2) (w 0x48606180010246 0x1b1c09081270931 0x606180010246 0x30e0b981750a89))))) (q (q (q (q (w 0x34c16386490b92 0xe944d986d101b2 0x14e02d80528243 0x1dcc091c6b11101) (w 0x118409087628873 0x1f4c304876c8243 0xb0c51b81210933 0x1e6c21c44bd8da2)) (q (w 0xa7c55f84bd102a 0x25a4223844906be 0xff442d8c5d1362 0x19e42e880410286) (w 0x1be443a88470dfa 0x2bbc64f44398002 0x115a2afc757097b 0x2cac2af8121097a))) (q (q (w 0xd7c4d88969053e 0x21d4223844b0892 0x216c62e8679108e 0x121c02086fd0df2) (w 0x421c814307fa 0x115e13382aa8873 0x1e4c3e181230edd 0xa3c21689208247)) (q (w 0x12f60e4897b13fe 0x25c437e85d10246 0x1be442389690dee 0x48e14f83fd10b6) (w 0x48c4088a290ed9 0x174c14f8cb10402 0x14e400481430b5e 0x80425e455f890a)))) (q (q (q (w 0x178e3ca82c0897b 0x225a21cc55f0871 0x211c1af895913b2 0x2dfc2afc6f918ba) (w 0x10e621c86658002 0x1d8a41cc1530e79 0x1184622812108c6 0x18243ec4121874a)) (q (w 0x1dca090c1210ee6 0xb0c03486d11102 0x126242cca370b7e 0x50c4d888590242) (w 0xd7c14f8abf064e 0x11cc4b484470892 0x1b9c347800108de 0x132c33c85d110ae))) (q (q (w 0x10e437c88750dfa 0x12f4658412196fe 0x1ac452544998dca 0x125c3b1877d1956) (w 0xab437e85d10592 0x192451b86ad150e 0x160c15682c30572 0x155c1f382bb05be)) (q (w 0x220c2a8839f0bc6 0xa7c24c82110aaa 0x1214000851f0286 0x25a437b89710a72) (w 0x111c224847306be 0x1bf433c868f08de 0x10e409088570dce 0x140c4a7412196fe)))))))))) (q (q (w 0x253a24ccc9f0873 0x48225ec17d02f2 0xce427141218cca 0x140e51b83550576) (w 0x199615f837b0bc5 0x126c1aa82c90f99 0x1fc429784b500da 0x6cc27582ff09fa)) (q (w 0x25c41af81c908f6 0x1bdc42e87f3130e 0x1fdc3f8855f0df2 0x484000814307fa) (w 0xd63 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,614090803521052000414520320094),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,370243832365260900545469454195252017635342),(18,1094503917570736158),(26,14630510679),(27,247607957162471252242194317318),(28,1008923428546789520),(29,70124486732194071539032209),(38,1058466322915647630),(39,111611974123661),(41,114363102224523),(46,1835103),(48,16616688715103144019930474951534026758),(50,797222905616375946),(51,1491030),(54,128108541304966),(72,59822521210098784730603259450071048264),(75,8560262128886417915934),(83,1121528813870399654),(90,92918531571846),(91,132506252378321),(97,203417369329699),(101,19260588046),(104,117570471175457090184601610),(112,1058470171944501387),(113,15089887045795744907298),(115,6752197464743073595422),(118,100066162573463),(119,13577312604388663763017),(124,9187559539076864024783),(125,136905573728361),(144,41210733363338402373192634910674501723),(145,318534704124850026967418508631375367299122),(153,119857371897991),(161,86),(181,67706782567828864007012492),(182,80273610948643),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,14905419600110310195234),(192,1933373),(193,95117554827398),(194,99515601338502),(198,58827898830862),(200,166031557738513),(202,2028404384168011861222356397735951),(206,10847144912192706764806),(210,1040455772025569414),(211,126455112851590),(213,7302553858654636807934968194465862),(217,38689869460746878073782314),(222,127008761258150),(231,38689869460746878073749542),(232,11544125578),(235,1094498969366208720),(238,128105185681579),(242,1666395641519816759),(245,1116992773615460380),(254,16107577488),(255,111838994743435552883564642),(257,129206173704365),(259,1121528812594897041),(262,11289920813158069854226),(265,100067639189650),(266,133053122248883),(267,133052988022930),(268,819742003801276439),(274,1819518574713471015),(278,1117024664621293736),(279,13825925215),(282,136355684122836),(283,120410080534685),(285,132505379938449),(287,172630506700850),(292,1085494517682217105),(302,136905305702613),(303,136354475475033),(304,175930450812953),(309,2434136757675242939008448914014232),(317,136903694917816),(318,508966138500431886),(322,916185041101089603360561643547),(333,16174653597),(338,15839207605),(348,14499591248083033849922),(359,12027664488512367419398),(360,12027736546106405347334),(363,1085491219281461263),(365,133605830877365),(366,126458401448070),(373,14631231583),(377,1639371844329496620),(387,2028466291749516073564784185065478),(389,12175256455500821782538),(390,12175328513094859710474),(391,3724368744495445259213762556098501381221564482),(396,120410281820299),(405,4722803383716654194714),(415,1058472916629209118),(419,75264524664632913973436616),(420,16376496189),(433,34760454700612563551961138),(435,1080981022584717456),(446,116562259992721),(457,123709286916241),(464,2028466291749516060052333485178886),(467,28455207006),(470,6752197464743073595478),(471,12470512453668838203410),(483,112443752355270242096021554),(488,65289853522526062416937096),(502,136904298856652),(518,2434136769463561096469025445658648),(528,136354476007576),(530,21270102386405180730532719012604477506),(535,2454441465010640245104871706296354),(536,75264487744095128357609640),(540,132506923581613),(546,1058466323049865370),(555,175930451370025),(556,871584749912737490003192111121),(557,1585333595798102089),(558,28723388447),(559,827014676888993628745944915982),(560,103367400792108542938767439),(561,12765628834200420605963),(564,70374046031894),(574,194620672491619),(575,194621209395299),(576,136355885244595),(578,15705358563),(579,16242229475),(580,16242262243),(586,4722839417462012493866),(588,16175161570),(599,123155973406774),(606,1085496712611577990),(607,188022797131798),(608,1040455771153162409),(609,33853944681719847509622818),(610,123324084731801904668377107),(611,13282160193960348811304),(612,297137347494716228791800496162),(613,3514715),(619,1085494517279621265),(622,1085481323140030609),(623,75264598406567162405003416),(625,9150670557827942711496),(641,614091105900292572028834799814),(642,269902968788123804504984715298),(643,1639371844329504812),(649,3209985700644520189978),(652,1094503917570941109),(665,1085497266528452713),(669,11289920817006494769170),(677,8855364996965891448886),(685,14942159955973921456143),(686,9187564045973952462993),(687,72846451178023330532540504),(688,1675405039931916340),(696,134703866249397),(697,3039579),(700,111830102944390724457275474),(704,111225898316026437010325561),(710,1121526065225236665),(716,9187577554574280941721),(727,28992077918),(734,14351864145614343323654),(735,1035941727305842822),(736,14499438098204019736582),(737,14647012050793696149510),(738,14315123789751604543522),(739,14942159955973048975366),(740,15089733908562725388294),(741,15089887040847405711394),(742,3449143),(743,576522881958805564),(744,3514655),(745,3547451),(746,4243179009707813871642),(747,1121528809910419486),(749,1094495119666118810),(750,3547409),(751,3186967),(752,118477903405421912725274630),(753,9150670554528199868616),(754,20267245606),(755,4464621029226829242393),(757,3383583),(761,1117015865104793657),(762,3547423),(763,14499591230488700059682),(764,12212194965348715659298),(765,4888640139939716515792737502068939),(766,3187015),(767,120410416038027),(768,6125540270295956658545212006924322),(771,1040445877024596103),(772,157236270325791),(775,24361508889),(777,3547439),(778,282280554095039643588122443794),(780,3383607),(781,252231818252828686),(784,3547447),(785,614054529363309102598229131288),(786,9150593965844059193433),(787,576512433376870426),(788,35063091929836598136856602),(789,9187559539076864082127),(790,117269494108169190139822114),(791,1612345298024710199),(792,80273610948675),(797,1914089222441812010),(798,576522881690370104),(799,3219805),(800,2028448957264014187361744988487686),(801,14647165200672710262850),(802,3318091),(803,14942313105852063088706),(804,15052993570294320398402),(805,116010692018355),(808,3187019),(810,80273610948709),(811,15052948530999511834634),(812,75264487762135368276238540),(815,3481935),(816,3514703),(818,9150670554527864299720),(821,3187027),(822,711649014735487006),(824,927841589400092687),(826,3449175),(828,3514711),(830,1008892638462214160),(831,264947581558443103175456276494),(832,128457260727661745998151750),(833,11437373169657520209951),(835,1035908187906162790),(838,1089970077414260850),(840,36574286156395327020269648),(841,4169450606599229603919),(842,38689795660256485818695760),(843,120410818969754),(845,1080944184179867760),(848,3383655),(849,1094506666551582924),(850,1508763056686776390),(851,3481959),(856,41210976781974787044816421551749210206),(857,3383659),(858,2973999),(860,3481963),(864,166033168457770),(867,1116972981198831736),(869,8744301690272497852504),(870,1288077325875011610),(871,289712427268365160154757873716),(872,12618090910408166268998),(874,1121524415823708348),(875,9187573052623585460403),(876,35063092006408789468790858),(882,1053922586415644778),(884,1585320401054597151),(885,1657391190909968464),(886,1121528814205796553),(887,1099011914909565140),(888,576512433376804890),(889,4722911480553876996176),(890,101716705247376),(891,27918336094),(892,28186771550),(893,4722875446808451604497),(894,28723642462),(895,100949254004974105169363023),(899,1121530463808848081),(915,810742502202212376),(942,1067468024075223221),(956,819735405792378934),(957,98968060395688),(959,927840490828922958),(960,1121528813870096557),(961,14315123807345938333762),(963,981864992377716826),(965,1008886590141939808),(966,175930450837533),(968,16376537293),(970,9150670554527931408584),(972,172626681258013),(974,1035948324778795213),(976,136905506963666),(1006,981884780364947479),(1007,15033442390),(1042,1639370194860736556),(1043,12322934001327489499206),(1044,196819561537603),(1045,196819561537571),(1046,119311240405195),(1047,113813011112078),(1048,2629919),(1049,7674777888648294695046),(1050,702640708787601423),(1051,19261292604),(1052,1089958531535093784),(1053,157236269932566),(1054,86447346669378134168313878),(1055,1058459725644046478),(1056,3547457),(1057,1080977169931051089),(1058,4722789852023024173070),(1059,3449209),(1060,1094498968963309715),(1061,1094503917638443206),(1062,3383599),(1063,13872496542763753201752),(1064,38689205292379182997913622),(1065,21475827767),(1066,576512431430483982),(1067,27717009502),(1069,576514084926357592),(1070,576514084926324816),(1071,3383611),(1073,8855148803293056737310),(1074,539769061058762446553242501160),(1075,4722911482202540408888),(1076,14564335804),(1077,4464634545523806421080),(1078,1121528812259319953),(1079,129207314825423),(1080,9150666051479267770566),(1081,977397681265098894),(1082,3449203),(1083,8855419025868775497821),(1084,136351656902713),(1085,131951865233469),(1087,427889797047304217),(1088,157236269932558),(1089,133605831123122),(1090,20267753486),(1091,15200662114420499660880),(1092,1013423728900579470),(1093,711652309847171095),(1094,423361456797597710),(1095,101717040849042),(1096,1558296054712582175),(1097,70372771053594),(1098,1288077327485624345),(1099,132506923630800),(1100,98967590625448),(1101,136905506832562),(1102,1121530463808848073),(1103,80273610948694),(1104,3514721),(1105,2892097),(1106,123155906568222),(1107,123155503915032),(1108,3468348217263261040654),(1109,14631026783),(1110,3416379),(1111,123159933100122),(1112,120410416455834),(1113,16712040629),(1114,15839469781),(1115,3481903),(1116,4243179009156313194518),(1117,1013426478418354376),(1118,13825720415),(1119,1121529913650462902),(1120,136903694655641),(1121,576490991423528982),(1122,1292563883072208918),(1123,2810143),(1124,28413003779752411055472662),(1125,3088727),(1126,1121529913046417620),(1127,129206509478058),(1128,8590704700),(1129,23018651662),(1130,2810191),(1132,1117015865104736310),(1133,2892119),(1134,136905506881720),(1135,767614100285683726121861111835),(1136,1040445877024710791),(1137,576514084926357584),(1138,1121528813870252237),(1139,136905506963634),(1140,1094504467595583658),(1141,3416411),(1142,27506309415048039130251290),(1143,136350046101534),(1144,9187582063122851832024),(1145,1121528813467664568),(1146,16644055126),(1147,136905507012824),(1148,2744607),(1149,2951834874649078087697),(1150,1040450824827379878),(1151,136355549806721),(1152,132504909906065),(1153,16644833409),(1154,8892371088853662244999),(1155,3247018808625449869326),(1156,16309387477),(1157,120410617798795),(1158,8486484121853924925523),(1159,126454307012669),(1160,133051376877629),(1161,136350046027871),(1162,8633787858466026315806),(1163,8929278060856559296542),(1164,8634085096041432768608),(1165,8265123215508995563547),(1166,132505111175335),(1167,132505715417264),(1169,3481969),(1170,15772237997),(1171,1080987070167130256),(1172,1040445877024571527),(1173,172630506700826),(1174,120411087610058),(1175,2028404384168011861222355525255174),(1176,262471398731836522570574807046),(1177,3416435),(1178,166033436753934),(1179,936862532081139847),(1180,1085481323139809415),(1181,1630433364417462346),(1182,8560329705972183736487),(1183,136349642858551),(1184,132505379938511),(1185,1058466322848465038),(1186,129207784038539),(1187,1117027414004408500),(1188,129207784546474),(1189,175930451370039),(1190,1121528814205788361),(1191,132506923581610),(1192,1666461612217483346),(1193,1085466478256726161),(1194,1998909),(1195,11806492734453178892344),(1196,16376537323),(1197,1666395090623021111),(1198,113260302041103),(1199,1482931),(1200,1666395091361349714),(1201,16309199036),(1202,2974011),(1203,1933493),(1204,1693423836756484184),(1205,199018853261386),(1206,199565387317274),(1207,486447588594647066),(1208,3416427),(1209,134706416476306),(1210,12322888959833724805134),(1211,1540205),(1212,892989),(1213,576519582484234290),(1214,1085497268072218825),(1215,132506252411087),(1216,21475614776),(1217,16711852220),(1218,1040445877025054862),(1219,3449191),(1220,986402681496617099),(1221,120410617405587),(1222,12617969311018801094687),(1223,136904298930380),(1224,119311240364231),(1225,14698496159),(1226,14698496147),(1227,13577380161131920351249),(1228,113643749955257344492765209),(1229,38689205319406831834226713),(1230,136904768684149),(1231,136903694032953),(1232,833265998635532440),(1233,9187577558973267247304),(1234,123709286916303),(1235,28521611278),(1236,1085491219147604166),(1237,131955220676703),(1238,1116992772810154000),(1239,576512432168812558),(1240,1540364119575298115),(1241,12618090910408166268950),(1242,119310837670022),(1243,133605361361050),(1244,1058466322915647686),(1245,136905573990569),(1246,576491542320398358),(1247,819734300642762767),(1248,1288077324264357913),(1249,124807925784691),(1250,123709622419609),(1251,4722789871818260496410),(1252,2028466290842674116885172300431366),(1253,127007620407462),(1254,1099011915513651410),(1255,1999021),(1256,1053962723422486732),(1257,28411823044005510452027406),(1258,2914918868503522131982),(1259,8855450584058294812829),(1261,1121528813870252208),(1263,3579060201952221806617),(1264,7674777888648898789520),(1266,129207784661197),(1267,129207784562893),(1268,576512431430516758),(1269,34759975017706601956188174),(1270,13577312604388730871887),(1271,3247018808627060531226),(1272,1085494518957400233),(1273,130304208887976),(1274,576512435457089558),(1275,129758144512172),(1276,15101263953),(1277,9187577559523492823249),(1278,1288077325875011598),(1279,576512432705716250),(1280,1010270902122921207444747485234),(1281,114363102478471),(1282,1121530462130856089),(1283,1085491219147604103),(1284,1950088878576943126),(1285,1585329197751697487),(1286,1035942277397692616),(1287,1288072926217846801),(1288,13208413754460270772294),(1289,1121523315976634537),(1290,8855419025868774957083),(1291,1121523315976364201),(1292,1121529913046130869),(1293,8966176093294126809288),(1294,1044962122311254216),(1295,1040455772629557383),(1296,1121530463808970968),(1297,936862535235461255),(1298,16712098028),(1299,129207314825421),(1300,1414189112973738015),(1301,1058472370229600461),(1302,8671005666267071373512),(1303,9187573055373639614631),(1304,1121529911972389045),(1305,12618090908207934595091),(1306,8707921672962785788108),(1307,8634058125577939419334),(1308,100949475365906288218857546),(1309,103915862712458),(1310,1121528814205984976),(1311,1085487371528036553),(1312,132506923434160),(1314,134156526633164),(1315,14698561695),(1316,1012661248707141040212998701062),(1318,9187573055923462799573),(1319,16617114724944771795730637837180223498),(1320,8590704696),(1321,1585329197751664719),(1322,13466420430076284846086),(1323,544997684231733304),(1324,12507189738243388162054),(1325,2454453842596057850413397265711122),(1326,10551947485558790660121),(1327,13758980284),(1328,1085494517749620880),(1329,14698102867),(1330,9187573055923462873301),(1331,1508769654561849426),(1332,70375052902456),(1333,8486439136441965019275),(1334,579425459663903088503338655944),(1335,70730646931628794983317704),(1336,927828395126538267),(1337,12684623966),(1338,1544798451580813394),(1339,284758853980834210783664201807),(1340,2068998919981883390543564107759622),(1341,1121528264315732168),(1342,14698496027),(1343,14697455643),(1344,16712040661),(1345,14697521227),(1346,16175161525),(1347,7627077366491404415415201427030088),(1348,123314123386407213708361757),(1349,136355684122841),(1350,1085494518957547718),(1351,132506990485703),(1352,132506990485680),(1353,103375480398456633684475911),(1354,1094504467595583690),(1355,1044962120432017577),(1356,29922832695026112912244742),(1357,1085497817022742734),(1358,12322848430735546228806),(1359,6937420966373282454330931436748870),(1360,247616118703174372530829410332),(1361,4722875442960160981071),(1362,1085496717980950733),(1363,1080950782457413659),(1364,1630361895557636173),(1365,12684976266),(1366,129207314366603),(1367,132506990739537),(1368,132506923507913),(1369,133055605539018),(1370,133056679338189),(1371,1657391190910009447),(1372,38689205319407381858934815),(1373,14698102859),(1374,1090001416650129613),(1375,136355684163789),(1376,8929278094398979686604),(1377,1058470171944542346),(1378,1666395641519685651),(1379,1044962122311057576),(1380,1121530462130610327),(1381,136905572950073),(1382,136905574121529),(1383,1657386792527921249),(1384,596758433823993266230007300240),(1385,1121523315976560841),(1386,1044962122311344334),(1387,136903761952921),(1388,316941969755201819254670442521),(1389,166030349656078),(1390,133605360902291),(1391,1121528813870399704),(1392,9187564043226314383566),(1393,136904768413877),(1394,1089991520575693005),(1395,4722888963654916227154),(1396,8929278094398577017033),(1397,911193692718559914615343013959),(1398,1121529912375042229),(1399,15772000413),(1400,1121523865061089449),(1401,1121528814138753193),(1402,16376488141),(1403,1121528813870317752),(1404,14351864145615215878150),(1405,136355146301483),(1406,16376103021),(1407,12416606363),(1408,130306826453197),(1409,134156593365165),(1410,1121529914053001416),(1411,9187573055922657452232),(1412,1121529913650028701),(1413,1090000317138542799),(1414,1035947225267167434),(1415,1058466323519676623),(1416,133055605498061),(1417,1058462474557808840),(1418,255045873673483131460744527882),(1419,355821206282387470),(1420,1121528264047395029),(1421,134704336044232),(1422,112443752355270242096283730),(1423,136905641001160),(1424,1103511116020621519),(1425,9187523510829668040857),(1426,136905037021384),(1427,6937391252185562137352696987500616),(1428,1085496717376889039),(1429,1058470171206344843),(1430,1117025214511448281),(1431,15839109291),(1432,113263121064075),(1434,1121529913046376658),(1435,1058460275534569670),(1436,129756936372424),(1437,132506923507916),(1438,8120942647),(1439,1121528812326559913),(1440,136354476007629),(1441,1288079527045947423),(1442,1117020815726682324),(1443,103916064104594),(1444,21475827737),(1445,120410818691219),(1446,1044962121035997319),(1447,1044962120431968425),(1448,12322888959833657655327),(1449,9150666051479267909830),(1450,1121523315305160857),(1451,172626144370714),(1452,828760199112409238),(1453,100067437764751),(1454,130306356682952),(1455,1121530463137489065),(1456,936862535436583047),(1457,86871888846983),(1459,13208386729564038815782),(1460,123709555376335),(1461,136903694672053),(1462,16711647413),(1463,1121523865128444088),(1464,6774919088359350094984720541106190),(1465,9187564039927108378833),(1466,7584071740),(1467,1121528812930728141),(1468,8634062634125302005960),(1469,1121520016837714127),(1470,13761568335255637671942),(1471,8120967257),(1472,129207314800794),(1473,12765570287955625000989),(1474,74962367014719950362837190),(1475,116009685147786),(1476,819742553892372496),(1477,8590704669),(1478,8634098644228005576842),(1479,21475885085),(1480,1094503917571096746),(1481,15089733908563597942790),(1482,13208337187767973437495),(1483,1639371844329545772),(1484,819754099772031030),(1485,13208332681419566997542),(1486,133605831155925),(1487,1094503917571219669),(1488,119861331779730),(1489,1058460825156141226),(1490,1544788004408262687),(1491,262466865186225991416331493382),(1492,16376045725),(1493,70730204160228680669446282),(1494,1450157),(1495,1117005969499996217),(1496,1085497266528559277),(1497,1288079523287638030),(1498,1040448076048335047),(1499,8523382166934332694682),(1500,13356420107590024577098),(1501,15385570930462273921122),(1502,1085481323207401670),(1503,35063091988392191936053318),(1504,136355683967085),(1505,29058482190),(1506,8265082710607321956496),(1507,1040455772562309254),(1508,1094498968359321746),(1509,16616688737389691836617105506075492358),(1510,9150404814659709632569),(1511,1094503917571063974),(1512,8892339564757392293904),(1513,129207784521866),(1514,59380809154574),(1515,1040450824424702118),(1516,1080962878159519856),(1517,9187568547372878684306),(1518,13651108582384393183287),(1519,1094503917638443174),(1520,1878064824006098994),(1521,70375052754982),(1522,1396179110161997862),(1523,6510329885),(1524,4219253764885110406635521900691482),(1525,14942272563556993163270),(1526,9187577545776375971992),(1527,127008760782983),(1528,136353603281069),(1529,156546505898354161178027518096747805097990),(1530,132506923630768),(1531,6774904225824438227951665614864398),(1532,136905507045564),(1533,7600878270131204579382),(1534,8486321992267675230262),(1535,12064621012759039246370),(1536,1121528814205984944),(1537,16174776493),(1538,1085482420772519966),(1539,132506252411092),(1540,1121531013564604623),(1541,986403777719533714),(1542,16711622837),(1543,134156593750204),(1544,16711876789),(1545,131957033476281),(1547,199018853261410),(1548,1094503917571219657),(1550,8265069165717538734161),(1551,8043735295270669844679),(1552,134152499593372),(1553,1116991675178483832),(1554,1058472370161959051),(1555,103372086810108639601950742),(1556,13355924648408021327914),(1557,13651113095330339184727),(1558,124806650757288),(1559,98967590600871),(1560,8929151952371149840465),(1561,1035951623917658314),(1562,136903225057464),(1563,8523413688831578546310),(1564,8486430102296889712670),(1565,8671005662968268054728),(1566,1040418382992457758),(1567,1396179110161997846),(1568,1121521114201645228),(1569,1053941280395296874),(1571,1035941176207327271),(1572,132505379864764),(1573,119857236664347),(1574,10552519480648845746190),(1575,9187564043226314096808),(1576,136905507012792),(1577,8265123242997524987979),(1578,100065758928919),(1579,128655074705451),(1580,544988887534764112),(1581,1008905284121591904),(1582,544988887534731344),(1583,119857371906075),(1584,86446830160544071911555166),(1585,1035926881885814886),(1586,86446239810690517677359182),(1587,1630433370859986986),(1589,58829979246609),(1590,1094494568299462824),(1591,123709555286215),(1592,21475762232),(1593,50180385245267462592221979176201240582),(1595,1396146123604934675),(1596,2028404384168011861222356397809670),(1597,134705208270977),(1598,1008919572671356943),(1599,131957099724843),(1600,9150675064174335721653),(1601,16644964481),(1602,981883686357368922),(1603,9150269673679834308631),(1604,8855473044873370263623),(1605,86867190095887),(1607,1094503917571096749),(1608,129207314800787),(1609,86445796872658867559522382),(1610,113813010571345),(1611,1058466322915647503),(1612,9187573047673702678696),(1613,1099011914909565145),(1614,1058466322915647623),(1615,132506923581612),(1616,986402681496150155),(1617,1058472371437559947),(1618,1121530463808970936),(1619,1121530462734844057),(1620,10552519474051775979542),(1622,1085496716705767594),(1623,129206240657503),(1624,1094498968896159890),(1625,981897973699174427),(1626,1035951624051876045),(1627,10552519508136636440598),(1628,977397681265098767),(1629,16712097980),(1630,74961481197161656525832312),(1631,1121530463808987363),(1632,126457193234599),(1633,11326598117526849339407),(1635,8670987639219748421766),(1636,132507057684680),(1637,503637843795665278203456558679590902759458),(1638,4125801216374089959042716313193170709441216546),(1639,1080947480969617497),(1640,1121529913650503862),(1641,8855328947281171587153),(1642,1117005966950203407),(1643,9150269686874108518416),(1644,8523413688831377244328),(1645,58829979639839),(1646,576519582484152346),(1647,1360215740929785870),(1648,115459190153243),(1649,1117024664016519257),(1650,851239710382178330),(1651,120410416078987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398494,get4 s2398494 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398494 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f42c18495182d 0xa3c2d285a70aae 0x25c442b86e707fa 0x234424ac1c90dee) (w 0x50c1fe855f0fe6 0x18cc4ab455f8fe2 0x157c000485990ae 0x77c64f41218242)) (q (w 0x24740d34861929e 0x235e4af821690fb 0x1204490ca730b49 0x2164129887d04a2) (w 0x19e40a183eb0182 0xd7c220839f0dfa 0x4840a183fd10ba 0x25041aa41218002))) (q (q (w 0x72424a86f092af 0x248224ac6e50d0e 0x125402c843f12e6 0x1ac409081050286) (w 0x94c43e82508d63 0x2a405688590de3 0x484358885d06be 0x1442df46b18002)) (q (w 0x8c414e492180b2 0x12645bf86b093b3 0x2042358c001090e 0x32c4100812319ba) (w 0x157c08284850a72 0x2bc2aa41238286 0x1214091855f815a 0x48e35881210002)))) (q (q (q (w 0x9442408bf11841 0xfac060885904a6 0x164094843f073e 0x19d41af887d092a) (w 0xff408286f910ba 0x48c0a1848505b6 0x157c00081210d62 0x48e09086b1090a)) (q (w 0x2174433835f0de1 0x15c28484f88903 0x409084bd00b2 0x155c24041238246) (w 0x2a4057855316fe 0x4840008123015a 0x11ec61440a98d62 0x4861e682c0815f))) (q (q (w 0x3282091c3a917e5 0x81458a43a98712 0x11dc4c189a48903 0x32ec02e8b11131e) (w 0x308224acb630276 0x1ac62b184bd939e 0x1256117829f0929 0x18ae45e862b00b9)) (q (w 0x17409881570265 0x4c624a80050006 0x12563b784670fc9 0x18aa378c311131d) (w 0x22f465a898f12fe 0x29ea3f2c29f00ba 0x13345c088679162 0x68c16c84b109a6))))) (q (q (q (q (w 0xa7c45e81310fca 0x179c391413185d6 0x1f96233805d02be 0x250c5e982d9090d) (w 0x1b2a43ec0030636 0x1b2e2d285a70aae 0x2eec14a86350551 0x18d62d68b630e82)) (q (w 0x27764e28b490e45 0x278e35e897f1082 0xb02521c13b0b49 0x2d8a525c9a516c2) (w 0x18d2539c9b70fca 0x29cc3b989170fca 0x17465a876d1496 0x1dc424a8913117a))) (q (q (w 0x1a8c4d2463588ce 0x24a42448a4b86f2 0x18d40d182d90966 0x50c45e813100ba) (w 0x278c2764635853e 0xc4449484e309fa 0x281c1c2893905fe 0x244c45e805d0c6a)) (q (w 0xa7c24a81c90262 0x325231ac14308ce 0x12d4277852705fe 0x1db45f784b108f2) (w 0xa423385ad0fca 0xc444ee402b8056 0xac3b88a0712fe 0x18cc3648b8f0e82)))) (q (q (q (w 0x337c305884d12e2 0x12540e4863500d2 0x244c45e805d0b5a 0x50c233829f0262) (w 0x2c845218b628057 0xc6c50189a50886 0xa7c45e805d0056 0xa3c1ef86ca8057)) (q (w 0x210435082a91422 0xd7c37586d30d92 0x179c39189c508ee 0x4c6233805d0b5a) (w 0x14d427c820303a1 0xae01582ea87bf 0x26941ab82dd08ed 0x242c22183b100a2))) (q (q (w 0x119c336831d00ba 0x1214424802b0286 0x5f22f3c22f053e 0xc6c0158ac3132a) (w 0x2484221460b8bce 0xac18d860b0c6b 0x10fa2f3c22f0bce 0x11dc02e460b8642)) (q (w 0xbae2f382ea8d43 0x179e44f84670cd9 0x1b2e3f184670ed9 0x1b4e3f384670ee1) (w 0x22f458881311225 0x263c31541319156 0x50c23389170262 0x17417588bd1622)))))) (q (q (q (q (q (w 0x324436986cb1156 0x22f4455802b0bce 0x242c4b98a448263 0x2445588bd1622) (w 0x22ac18e863485d7 0x4c645e802b0262 0x62c0f489470b49 0x2c2c28e462b9516)) (q (w 0x18d65888a8b0c56 0x2af2095c12b1695 0x11943ed46eb857e 0xa7c09847e58fd6) (w 0xc74586897e8263 0x1741c2802b0bce 0x305a44fc8ab0262 0x119c39189170c1e))) (q (q (w 0x2a2c27e84950286 0x2cec48984851092 0x1b2c4bf898f138a 0x4c402e83850f3a) (w 0x4c614f889f1156 0x8ba18cc12d0631 0xc744c441318262 0x41414a896c845f)) (q (w 0x11e4220874109de 0x72442483b715ba 0xbfc0988025092a 0x18d4012c8ab132a) (w 0x50c233822f0bce 0x11dc45588bd0056 0x26542f3463580ba 0x18d44c78311045e)))) (q (q (q (w 0x22ac015805d08ee 0x183c2764635917a 0x7243918a8b09fa 0xc440128495138a) (w 0x119c4ca82ff195e 0x244c11781430bce 0x22f44bf88ab0056 0x232012c05d0c6a)) (q (w 0x14dc1ac8095045e 0x28f4266898f0672 0x22ac015897f004a 0x17431a8131117a) (w 0x182c4e84025853e 0x1741c288bc88cf 0xd4c4ca4495804a 0x29ec17588710bce))) (q (q (w 0x4c424a802b0912 0x9445e837906fe 0x173a015c8ab00ba 0x16942d0828f09fa) (w 0x1b4c4d2802b1642 0x12541af85ad1156 0xae02e8025117a 0x26941d8886f0d45)) (q (w 0x22f41bc802b1156 0xa7c012805d092a 0xae5e186de804b 0xa82098c0951065) (w 0x222c10c42eb804a 0x12561c28a4a8433 0x173e41185d50eb1 0x175615f83b113a1))))) (q (q (q (q (w 0xd6012803500cd 0xd22f3c003064d 0x56421183cd148e 0x182e350805d05d6) (w 0x183e24288e102f9 0x1d1a31ac12d1559 0x311a365c74908ca 0x1cb443f818f0962)) (q (w 0xbbc03384650f4a 0x1740ac86a105f2 0x1a8630582eb004a 0x1b4e3f484650fb1) (w 0x21ca3a4c1510099 0xaf423b82ef02a2 0x17417586a10c16 0x1e9c23287a48c17))) (q (q (w 0x119439746a1804a 0x26842a8472f8e5a 0x31423d3c5971376 0x248c1188523096a) (w 0x26ac15386390d62 0x13f428a828f04b2 0x32ec350872f131e 0x55c2d68477144a)) (q (w 0x182c02e82eb02b2 0x1ac411588e69067 0x339c37889950c1e 0x11dc65d80350e92) (w 0xbac0ab860b1066 0x33c45c474980ba 0x20ce350802500ce 0x21c6365872f0da6)))) (q (q (q (w 0xbac43fc15902ae 0x2aca445c74900ba 0x11dc207888b0de2 0xd43a4805d0c16) (w 0x158c5f68cba8c17 0x17424a860a8e93 0x1740ab82ea9117 0x22ae193835c913f)) (q (w 0x17405b85d510fd 0x21fe01a860b05d6 0x16842ab899900cd 0x211c491852509fa) (w 0x24fc4c086370c72 0x942d681590e5e 0x1f94350835f05d6 0x182c02e887f1356))) (q (q (w 0x1cf41f08c3e8fcb 0x16b44cc85870e52 0x173c3db43e1804a 0x18dc30c884707c2) (w 0x21e44c080670c66 0x11040ab8159020a 0x26944458557079e 0x1f941bc8385148a)) (q (w 0x182c175802500ba 0x1d2436943e1806a 0x55c23a86cb1066 0xf8430582eb004a) (w 0x29ea2e7c72f00ba 0x182c1bc838506fe 0x5642e7805d07c2 0x28d21f0c2eb00ba))))))) (q (q (q (q (q (q (w 0x15a405b45cf8a12 0x1741f0860b12b2 0x311c4e58a1a8c33 0x18f446184b5031e) (w 0x19c12c8465019e 0x1864350872f1356 0x182c1af80250b5a 0x174175815907c2)) (q (w 0x9444f8870804b 0x9602e82eb02b2 0x9401a831b1325 0x1bf4012c2eb07c2) (w 0x216a02ec8a1006b 0x159c51042eb804a 0x940cc89ae87c3 0x7e40fb8c8488cb))) (q (q (w 0x182e26d8af08b5b 0x238a30cc15d0e59 0xda43fa4637804a 0x18243b446a18f9a) (w 0x16d43ed46cb8fda 0x1bf62da87f88da7 0x51a397c02510ad 0x2a423f2c025118a)) (q (w 0x1acc60b48338a12 0x215e43c82aa8d67 0x2342237c02508dd 0x94534485b804a) (w 0x21fe0128b7490e3 0x294233fc0250cfd 0x6643d9488b804a 0x9462c489f9026)))) (q (q (q (w 0x1be601286f89173 0x2cf245ec15b0e11 0x2cf440248c3804a 0x944e348c5804a) (w 0x238e28485a691a3 0x14ba489cc2d1931 0x940a3491789b6 0x52e012814a828f)) (q (w 0x11ca1f3c02507cd 0x940a44473804a 0x51601281448293 0x10d221bc025086d) (w 0x942384435804a 0xfbe01283ee88e3 0xfaa1f8c02507e1 0x9421d43eb804a))) (q (q (w 0xfa601283e88877 0xd32443c025110d 0x941a7434d804a 0xd2e012834a869f) (w 0x21521a8c02506a1 0x944224855804a 0x16be01285ae908b 0xe9a37bc0250ded)) (q (w 0x944ff43a7804a 0x25b60128a9e928f 0x2a724c0c02513d1 0x941874989804a) (w 0x264e0128b26861f 0x21724d0c02516e1 0x945c1485d804a 0x73e01281ce9357))))) (q (q (q (q (w 0x1a424d7c02515cd 0x945c54691804a 0x21ae012886a938f 0x22a24eec02517ed) (w 0x9462648a9804a 0x189e012862693c7 0x25ea4f4c02518b9 0x940d9497b804a)) (q (w 0x27fe0128be28367 0xcaa50dc0251571 0x945f3432b804a 0x266e012899a9487) (w 0x10924e9c02513a5 0x946304425804a 0x2236012888c94a3 0x1bea534c02518c9))) (q (q (w 0x9465446fb804a 0x2a460128cb694e7 0x1a5225fc025097d 0x940544695804a) (w 0x601280008153 0x1bca54ec0251545 0x9446446f3804a 0x27d601289f49193)) (q (w 0x263a012c02510b1 0x324464485996ee 0x2a8e42c8476953f 0x2dca383c56d0e0d) (w 0x2a8e55180b7081e 0x1d7a556c67907dd 0x2c3210ccc550432 0x223a378c3850de2)))) (q (q (q (w 0x234c1f74ab9848e 0x2c12469c0cf0332 0xd4244ec563113a 0x14d2352c2c90d4a) (w 0xfc2101c50d0406 0x14a451a450d918e 0x322c3874abd8716 0x2b9e039814a8e1f)) (q (w 0x22a2585c23304f1 0x11ca593c3050392 0xe2c47248a39146 0x1cf6064873c9667) (w 0x41c5c788310291 0x20e041835a967b 0x1b2423883350a49 0x2c6a5a5c36f0d1e))) (q (q (w 0x2c6e2cd859709b2 0x11c25b2c081069d 0xd3a5b8c3610892 0x41c0a448f991f2) (w 0x32e065814a96e7 0x2dd6001800901d5 0x2e0e2f5868f08e5 0x2e2e1e280a30c81)) (q (w 0x2f2a5ddc1a903dd 0x26c024801b0352 0x52c0a481f303e2 0x6e11185f50c26) (w 0xea024c5171761 0xee0d084d104de 0x276a04dc56d1441 0xaaa137ca3d03ce)))))) (q (q (q (q (q (w 0x72441248a39146 0x13260d684c89763 0xaa25e1cbbb0c01 0x6e42082ab0036) (w 0x16ba5e5c5d1028d 0x5160a28be38bea 0x216a5f3c1c9128d 0x16d40124bef851e)) (q (w 0x6c45b782c0804b 0x2dbe26a84ab15a6 0x2ca62848b291479 0x2fc617a82ef1371) (w 0x10ea5d5cbab06b9 0x11822b9c5450ae6 0x9ba46ac97511aa 0xe944684bf3870a))) (q (q (w 0xe561ca855c91a3 0x1b422aec2090a25 0xe9421d4bf78cf2 0x306e0b1871a982b) (w 0xbfc18289251031 0x29542834c218876 0x198c2fa814894ab 0xd2c54183f09853)) (q (w 0x187430f865f0cf2 0x1cc47c8ae68c3b 0x311614f816491f3 0x16ec62d4c4d84e6) (w 0x1ffc635876898b3 0x25fc4814c5d8e26 0x164c63d8c5898c3 0x253426c8c658a2e)))) (q (q (q (w 0x31762dd8c5c98d3 0x200263ac1e318b1 0x2da4642c5bb0b72 0x32365f685a49917) (w 0x320a64ac5b51045 0x16ec3fe4c6198c2 0x32862dc881e9933 0x169a654c4771909)) (q (w 0x16ec3ff4c7598ea 0xe041bd8b249957 0xb042b689fb18c2 0x32be630838106f6) (w 0x14dc28a84d914dd 0x29be520853513b6 0x32de024823118b1 0x1636537852b0b19))) (q (q (w 0x32dc2c68c650a5d 0x25fc6308caf167e 0x31962dd88028b1b 0x72464c84eb08f6) (w 0x16ec3d54cc59956 0x14ae295859a99bb 0x169c4b3804918b1 0x14bc26d847719cf)) (q (w 0x32bc537858d0a56 0x16e45ec452b98c2 0x32a62958ca88b1b 0x31842b68c4d0b2d) (w 0x32a41bf83790582 0x3232626c52b190a 0xb04630856d02b2 0x3214654837f06f2))))) (q (q (q (q (w 0x14445ec4c8d8a56 0x29142d089bb1182 0x313464681650ada 0xdfc1bc82c118c2) (w 0x14ac2dc8c851952 0x15b45f68982989b 0x29ea5f6cc8502be 0x2fb4136858d15de)) (q (w 0x15b462689bb0b2e 0xdfc1bc82c118c2 0x14ae2958c851952 0xe9465089cd0d45) (w 0x8c42c64bed873e 0x1632626c9250b4a 0x273c1188c5912fe 0x15b42d289bb0b2e))) (q (q (w 0x32a659f859a991b 0xc4416084d918d2 0x25fc4a0889d1566 0x31a66468c8b191a) (w 0x9d663d82750b39 0x14ae6308c690a55 0x318664184151909 0x2f52634c5b51039)) (q (w 0x16d46114c8b80d2 0x10546458c68991b 0x26e427e82bd10e6 0xbe429782ff05de) (w 0x322e2958c6105ea 0x240c20d815102d1 0x322c17782bd10e6 0x2cfc65b41698a56)))) (q (q (q (w 0x5a451f4b3f9206 0xaf41778c6112ae 0xbfc4b741698a56 0x4ec0a6816492af) (w 0xf4c2d28903138a 0x103c4b78caa829b 0x11041478105029a 0x22d41e685a509fa)) (q (w 0x5a429582c107a6 0x53618d831105fe 0x183c14e895f0aa1 0x4ec28d81650632) (w 0x28942b18cbb15ea 0x26544d28ab30582 0x321420c840f0886 0x5340b4852b1906))) (q (q (w 0xf3458383bc8277 0x5a4295843f132a 0x323218cc13b029a 0x26540c180b5030a) (w 0x240c1c28a07045e 0x4ee0a6813b0632 0x241c0a6c5b50e7d 0x298447789c50286)) (q (w 0x1a429583f30112 0x1dd2117c903070a 0x104439f890702a2 0xc662da806907e6) (w 0xd040af80650a69 0x19616084230a2a 0x1942da83190fd5 0xb0c506852b045e)))))))) (q (q (q (q (q (q (q (w 0xe140b483591352 0x2ccc16040659206 0x8be1c2840f141a 0xb041e986f51949) (w 0x29bc51e826f0a2a 0x5a4032813b141a 0x8ac63643198a56 0x6c465d85530f02)) (q (w 0x133425484b10912 0x259411f4341994a 0x13f41008479182e 0x28942a9854f051e) (w 0x3372208ccab1976 0x146e129826d17ca 0x316428b87810b55 0x63c33d86210a36))) (q (q (w 0x31945b784ab0da2 0xd0416184110912 0x1f7c1f984cd194a 0xdec59d813b115e) (w 0x14ac4a083cd07a6 0x14ac28b88b48a37 0x1fae00e8b7c8c1f 0x2c7408e811f02e6)) (q (w 0x8fc4d986d11362 0x174c33a88750516 0x33140e486bd0d6e 0x319423d87df074a) (w 0xfaa08fcc991956 0x259c62c4965918e 0x26a62ca84db0a52 0x14c427e828f023d)))) (q (q (q (w 0x15d41188c59036a 0x183c4d485910b4a 0x2cec09d88af07e6 0x25041e983c106f6) (w 0x5a411783190a36 0x12142a780650a56 0x2cec1e983cd0a36 0x8bc18c837b1282)) (q (w 0x1960b4852b00ca 0x1dc208fc8bb1909 0xb0c034890702a2 0x1f9c39d835506b2) (w 0x103c20c811f0b72 0xfcc0328c83190a 0x2952032c1690a56 0x70c0e580c5003a))) (q (q (w 0x26cc3688435066a 0x19e426584e909de 0xe9436d86dd0d72 0x320c2078c84823f) (w 0x14ac1898b3b0582 0xc9a0a8c06502d2 0x29b20e1ca6b16ee 0x320c1c281510cca)) (q (w 0x19409d81691206 0x72c42c852a8397 0x1e5c08f8950845f 0x11ec1d288190f8a) (w 0x204c39d88191942 0x289411787e70fea 0xfcc0a8898f0672 0x16e403282ff0276))))) (q (q (q (q (w 0x22ec0e5852b0832 0x72c0b4852b081e 0x2c7406287ea823f 0x19d443a89b30da2) (w 0x1adc5dc422f874a 0x153c632847b045e 0x104c19387330082 0xdec1e083d3079a)) (q (w 0x16d417f83f3105a 0x22bc3ef8c850396 0x1e243df8c990276 0x1ffc242852b00ca) (w 0x70c08f85bb02a2 0x72c08f8c8502a2 0x19409d81690a56 0x329459f816a8083))) (q (q (w 0x2b5c02c83d307aa 0x145402783270582 0x146c5948a3d04de 0x5a42958903190a) (w 0x13e02080650276 0x55c02cc5b50eb1 0x47e088811b11de 0x5ae0a183a511da)) (q (w 0x31a40e1c11f12dd 0x1694147890909fa 0xd6c161816b192a 0xc9c641838500aa) (w 0x54409d86fd057e 0x103c1f9806505fe 0x15629583d3009e 0xe144e28a611905)))) (q (q (q (w 0x5a42958c830846 0x15602a804f0082 0x23b20b4c5b90ea9 0x1fd20b5c3a50222) (w 0x16e43b841cb8b72 0x5a408d8157045f 0x50c1d2816b11da 0x32842c584a90586)) (q (w 0x72c51285a10912 0x5444c78b330672 0xbfc020804f00aa 0x14ac1f9813b00ca) (w 0x13e2dc873a8083 0x41408488b10395 0x1962dc87e680ab 0x72c51289eb1941))) (q (q (w 0x21cc188833900d2 0x19454f82c306aa 0x5a4117804f00aa 0xfcc207898f1666) (w 0x58c0b0815b08ee 0xafc211413b8082 0x25f459c41518576 0xc6604a887282d7)) (q (w 0xf5616084d705de 0x104e27e8957087d 0x28dc1618a9f0299 0xa3c0a18ce10826) (w 0xf541e983cd0b4a 0x54459d8c6902d6 0xfcc09d8c8311de 0x58c0b0815b08ee)))))) (q (q (q (q (q (w 0x104c45a413b8082 0xf4c2d2828f18d2 0x29ac1938441020a 0xafc59d813b1866) (w 0x320c23b83cd057a 0xbbc18c891e82a3 0x11dc64181510846 0x32820a8c04102c6)) (q (w 0xce40e58a25074a 0x19d41f58c33196a 0x5a402a89c10bde 0x105420782c102c2) (w 0x8bc0b1804f0192 0xfcc032804102b6 0x11dc09d815110b2 0x1104082896e80ab))) (q (q (w 0x21c10c413b89fa 0xb0c17c887315c6 0xf341f383eb083e 0x17ea0a8c3f3073e) (w 0x1adc33a81510276 0x1f7c58682ff09d2 0xa3c28a84fd15ae 0x12144738c6508f6)) (q (w 0x32642848cab12be 0x31ec2d28b3f194a 0x21b4673851718b2 0x1544818041190a) (w 0x31ec2d28b3f0b2e 0x21b4673851718b2 0x10402a8903190a 0xe241c38c8480ab)))) (q (q (q (w 0x2541ad40418082 0x10602080548277 0x28dc16e85e71619 0x1042dd87ce80ab) (w 0x13f4340867682a3 0x11ec1648a7708c2 0xeac105857282d7 0x7340e28a548633)) (q (w 0xf562dd87fa8757 0x1f7a18cc11d0631 0x54464283f302d6 0x31942b18c9a82d7) (w 0x240c457816b0827 0x2ae417c859482d7 0x239c2a78b070162 0x2ddc5bc44d78ac6))) (q (q (w 0x146c15d8ae88a37 0x32ac242816b09ae 0x326464289030082 0x135e5bb8b3a82d7) (w 0x5ae642890302d6 0xfcc4578a770825 0x104e3ef81511206 0x169228dc5631581)) (q (w 0x158c62881b5196e 0x276c44b8ad50912 0x240c020816b099a 0x9c4447416b990a) (w 0x153c11480b118b2 0x1c4a114c90311ce 0x14ae0a880750b76 0xa7c51d84f918b9))))) (q (q (q (q (w 0x22bc0208bc50b4e 0x2405680b10882 0x22cc5128217042a 0xbd44818c850a5a) (w 0x13e465540ad82d6 0x30406581bf0392 0x229462c81af04a2 0x168414f81e30b1e)) (q (w 0x321429688b30b4e 0x1040b582f5178a 0x1502056c903015a 0x13e423c81bf0056) (w 0x22bc5938cab193e 0x155c14e82a1046e 0x8242d385a103c6 0x1045e280ad19ba))) (q (q (w 0x22cc17a835f02a2 0x32142968a2518ca 0x3162015c16b1206 0x22cc01581f903ee) (w 0x5ac64289030a5a 0x32141ca89028057 0x8565708c98815b 0x25c427484790826)) (q (w 0x22bc182834d0cb6 0x32ac1af81510082 0x2b427e838f1676 0x27440b58c851206) (w 0x8ec1c783cd1676 0x2b60b58c850082 0x14fc36f85d31255 0x414147855708f6)))) (q (q (q (w 0x169c2d08cab073e 0x2f14552843f0886 0x2c146328399067a 0x240c64280410072) (w 0xa2c0e48caa8827 0x14b6642828f10c2 0x104c45788d50fbd 0x31946008c99090e)) (q (w 0xe41cc8b05067a 0xfcc020802b015a 0xd7c0a88c851206 0x852015c16b05ea) (w 0x5441f984fd14ee 0x27444578cab0fbe 0x3194020838f1676 0x8ec1e683d30a9e))) (q (q (w 0x22d44818c8502d6 0x2b6642816b0476 0x2cec05684110911 0x8ec1c783d3079a) (w 0x3214481802b0a56 0x263c634402b82d6 0x263c36940ad8056 0x32520b5c02b0082)) (q (w 0x263c40b42159546 0xaa1c7c02b0b6a 0x47c144439988ea 0x11e427486bd0ba6) (w 0x274437e8305173a 0x13f4056816b0082 0x8042d2828f1212 0xafc59d83d30aa6))))))) (q (q (q (q (q (q (w 0x10461e6802b081e 0x16d439f80cf0f6d 0x13f414781c288eb 0xc141e98a8b0b4a) (w 0x1bf4208816b015a 0x1041e68b3b13a2 0x2b615f802b081e 0x5ae0ed81d90515)) (q (w 0x104616082f915a9 0x2b0437e8bc114ed 0x1b4c1f9838f11ea 0x1eda2b9cc690082) (w 0x1224208458f8b6a 0x10455f8b3b0ae6 0x10460158215015a 0xe645bb802b131e))) (q (q (w 0x124c2f144118822 0xac1cc8aa3015a 0x16d440b457385f2 0x13440248c8c8b23) (w 0x2a8c1cc85730b22 0x14bc2d389670056 0xb2446945738732 0x12c40c7861a8bcf)) (q (w 0x1b4c1f985e7071e 0xb0417782f90082 0x11d443c858f015a 0xac55189c511ea) (w 0x2040ad88ee85f3 0xe3e02086d319aa 0xe3c4e282f90e7d 0x32a17cc02b1546)))) (q (q (q (w 0x1cfc47a80c915f6 0x32e0158aa3138a 0xbe4065829f11dd 0x2a8c2b98515071e) (w 0x2262065c5b50056 0x2a1426885a703c6 0x142444b8a4111d2 0xe640658ab10bc6)) (q (w 0xac2088aa3015a 0x32e2dc8812815b 0x16e417cc29f0f65 0x13c06480cf045e) (w 0xac64180650832 0x64438d438f815a 0x16e444a822f02b6 0x19ec30985f50392))) (q (q (w 0xfcc1d2838f07d6 0x320c20c804f00ca 0x22121c7c02b015a 0x16e4056871b00ea) (w 0x17d444a822f02b6 0x11e427486bd0c26 0x328451288cd09fa 0x10640278065071e)) (q (w 0xac0568c83081e 0x6321c7c305084e 0x110c65d8105051e 0xac641840f1566) (w 0x2a4c2de4399815a 0x2e5c33a86610d7e 0x42c086860d0c22 0x2f5444288a903a6))))) (q (q (q (q (w 0xfcc63f829d031a 0x1f143cb84e700ca 0x169c14780ad02d2 0xbfc19c815712ce) (w 0xe3c0e580750732 0x3184160815b0e36 0x2b40158c83081e 0x43653a83e68217)) (q (w 0x51a085c5b90215 0xe7c08283eb118e 0x63619c8b010886 0x11ec1ccc4a90195) (w 0x19cc4da89330a7e 0xe7c1de83eb000a 0x28942448ca10082 0x16842c5855709ce))) (q (q (w 0x106402780c9031a 0xfcc032810b045e 0x103c160838f0396 0x2b4641802b18c2) (w 0xb0c16483988823 0x10442208105153e 0x28942d084890b16 0x42c11780c9031a)) (q (w 0x1064027806507e6 0x3184641840f0582 0xe3c0e584e70056 0x16e43eb410b815a) (w 0x2044f5418d8082 0xa8c12c82f8871f 0xe662dc867b1082 0xe644d980cf05f1)))) (q (q (q (w 0xa3c0e5838f045e 0x28942d38ca1156a 0xfcc2dc88190a1e 0xb0420c804f00ca) (w 0xac6308c83081e 0xae056818d0216 0x197c1f583070699 0x17c416582c50cea)) (q (w 0x1cc0a588f90bde 0x165c4dd8c4c815b 0x1a2422a84368217 0xc044e48643022a) (w 0xc06475865f069a 0x42e641802b0215 0x299a1c7c2090489 0xe661d286ff08f6))) (q (q (w 0xc1c5aa8c210b19 0xb2416582c50196 0x23ac32f834d00ca 0x2ecc47d85ed0be2) (w 0x1c6c0b48a1500e6 0x58c0af88c1045e 0x202c3cb8c8302b2 0xac23b835f0b72)) (q (w 0xc02183c1cb190a 0x17b42f883db07f2 0x1cc09a8ae7015a 0x16ec11781650192) (w 0xd7c40587c50f2e 0x72c642802b08ee 0xb141658307009e 0x3282056c5b90e36)))))) (q (q (q (q (q (w 0x1d242ab82950c52 0x206414f810b0f66 0x16e464182ff060a 0x55c0b483070396) (w 0xe82085cc850056 0x23c21d806300be 0x198c32d85dd11d6 0x1e5c0858075069a)) (q (w 0x72c23b835f1016 0x16e438d82c50596 0xac056815702d2 0x55c0b48111190a) (w 0x17e0e58c85015a 0xbfc1828c4d1031 0x26ec2f688eb0876 0x15b45f68a5d0b2e))) (q (q (w 0xe4c1178169142a 0x17c0ad8161071a 0x16e464182c90196 0x72c642802b08ee) (w 0x297202fc307009e 0x2c645f680c90a1a 0xe4c11781690ada 0x320c0ad8161071a)) (q (w 0x18e642802b08ee 0xd3a047c0c911f1 0x7a461640ad80ea 0x32ec3a48a310372) (w 0x237447b88cd144a 0x320c1cf83a51942 0x1902085c1cb0056 0x10ec21a810f089a)))) (q (q (q (w 0x33420183f91392 0x42c1f883e7018a 0x196c32e88eb0cea 0x8bc0ab8169015a) (w 0x18c38d8367011e 0x1f143cb804100be 0x11dc1af85b91016 0x13c0e58c850056)) (q (w 0x17e2dc87e7060e 0x8bc553855d0f65 0x3214641815904e6 0x311413c406384a6) (w 0xcdc5608aef00c6 0x158c65080651566 0x104606858d139e 0x11dc1c9805f1906))) (q (q (w 0x18e2dc8c850056 0x23e61a8ae50735 0x320c020806311ba 0xac23b839300be) (w 0x9dc0474063990a 0x158c64284770082 0x23e641802b1376 0xb2430e81990485)) (q (w 0x1ecc25880cf0196 0x30d457882530362 0xcdc16082ed05ee 0x23c02780651566) (w 0xe4c03189bb0ac6 0x11dc1af85b91906 0x13e02f8c850056 0x16944e789d90b2d))))) (q (q (q (q (w 0x10402789d70ada 0x13e6428c830056 0x153a02fc3a50285 0x319447b8563197e) (w 0x301a031c02b1546 0x257c05d40659212 0x15a41ec8553014a 0x32540ab8159180e)) (q (w 0x17c031802b1206 0x1bf202fc04f073e 0x1c1c23b408f948e 0x23c01580a5980e) (w 0x2b6027839f00be 0x1240f1820715a1 0x259c2d3856d053a 0x49454d80410b42))) (q (q (w 0x2ee020843f0882 0xac63d82a50b39 0x2b405d88ae8197 0x13c1cf805f011e) (w 0x240c05d804e80bf 0x23dc15e83bc815b 0xc9400489030056 0x2ee02085090a2a)) (q (w 0xb04066c56d0b25 0x240c01585150176 0x16944ec859c8177 0x240c01582c10ada) (w 0xac2c9410b846e 0x42c15e851b1206 0x145c48180410176 0xd8a05dc5090a2a)))) (q (q (q (w 0x33743ef82c90412 0x326414f8c6508f6 0x12d426c84cd160e 0x13c2848cab0176) (w 0x2ee056890300be 0x13bc050804b0901 0x1ae42968287093a 0x1b7c36d85d30d4e)) (q (w 0x2efc29f81c9055a 0x3164147847b03a6 0x169c63285571956 0x32643c88aa512ce) (w 0x13345928b07090e 0x240c25a84d909b6 0x78c29840a187aa 0x14ac1a6410b8b4e))) (q (q (w 0x197c297835f0476 0x150c11b86db05fe 0x169c2ab856d053a 0x182c66e82090b42) (w 0x3194065810b18b2 0x2b405d80a111ee 0x240c015804f00be 0x16842b683b88143)) (q (w 0x2b648180a1144a 0x240c015822911b9 0x10ec1668bea8177 0x1b8424d882b1052) (w 0x1aec2b089870996 0x11ec27486d90d6e 0x15b410d80bb18ca 0x316464c84850782))))))))) (q (q (q (q (q (q (q (q (w 0x136426d84cd0582 0x240c2ba804f096a 0x1b62065ccab060a 0x3194182847b133a) (w 0x43e481802b11ee 0x43c64c809b0771 0x142465580cb11ee 0x2b427e85170a2a)) (q (w 0x240c02f804f0056 0x2b7a056c0a1115e 0x31d2065c5090912 0x166c0658c01036a) (w 0xac51084cd0ade 0x240c05680630a72 0x245c67340cb809e 0x10427a85cf066e))) (q (q (w 0x14cc5df41259206 0x155c62c82c903c6 0x169c2d089670fbe 0x494655847b00be) (w 0x32c64c8539090e 0x28448180ad00c6 0x155c1cc4169809e 0xd7c0e5c5a10fbe)) (q (w 0x32ac64c88af02d2 0x14e40658487024a 0x28448180ad00c6 0x72c4574169809e) (w 0x121c0928cab1932 0x2b403185390196 0x2abc02780a11206 0x13c481816909b6)))) (q (q (q (w 0x126c16487de82d3 0x13a425a86b7130e 0x32ac182847b021e 0x32640b484fd0a12) (w 0x22bc05680630196 0x17c02789030142 0x286294847680c7 0x18c0158c07009d)) (q (w 0x13c03180a1019a 0x2a0460340a18056 0x2a0405b852e815b 0x32e02780630142) (w 0x1682066c0b71479 0x18c05080cb11e2 0x2872050c02b009e 0x2840e140cb8082))) (q (q (w 0x13f4147830500c6 0x25642d085a518d2 0x43e05086fd009e 0x197c1af86ff11e9) (w 0x11ec29f86db08ee 0x124c24385cf18d2 0x2afc02f802b0082 0x1bf402780630a72)) (q (w 0x5a608785570142 0x18a4050811f00c5 0x163c2ab85a7051e 0x43c05086fd053e) (w 0x70c29480ca8387 0x14e424481690b22 0x13c03183910142 0x30fa0b4c0a111ea))))) (q (q (q (q (w 0x1b7c31088f508ea 0x5a42e784790a7e 0xa7c2c7887908ee 0xac0ac805f0082) (w 0x18c0508539157e 0x43e0878557009e 0xae435386ad0355 0xba415783030db6)) (q (w 0x1b6429f848d0afe 0x11ec1648bbf021a 0x12840f684ea821b 0x197c35386b912ea) (w 0x3dc15141698592 0xfc41f385770e7e 0x4340b486390cee 0x17c28f82c908f6))) (q (q (w 0x18c02780a102b2 0x17c065859080bf 0x31a424484fd0a52 0x25642d088f5051e) (w 0xe441e083cf0b4a 0x23c23b8c0706be 0x28429c810f084e 0x17e031802b009e)) (q (w 0x169408f830519c9 0x24242b486fd09fa 0x325403180410baa 0x301c0508c6900be) (w 0x23e0158063009e 0x3254047850900c9 0xac02780a100be 0xe5c23b405f80c6)))) (q (q (q (w 0x1962da871e80c7 0xbfc0828c290699 0x1642047c43f0882 0x23ec16480a1943a) (w 0x19447a8041020a 0x25641d88489072e 0x23c1e785a10a52 0x17c477835f0722)) (q (w 0x32e0278903016e 0x24cc0ff847b0141 0xbfc1a6865b12e2 0x31a429480cb0886) (w 0x25642d082150912 0x10404783cf0762 0xe441af805f11de 0x286481804f016e))) (q (q (w 0x3240a6815f00b1 0x166481814b1766 0x155c23c8c2b0429 0x14244ac85cf1212) (w 0x197c1a6830518d2 0x1642f685f11266 0xe2c05b80a10dfa 0x17c477804106be)) (q (w 0x11dc47a804f1206 0x19202cc02b1206 0x23bc02c807300c6 0x17c027802b1206) (w 0x18e0278aa300b3 0x17c03180811149 0x19626c853680c7 0x2b0462c8bad1065)))))) (q (q (q (q (q (w 0xaf426c889d15c6 0x16430580410576 0x42a050c04f0056 0x182c5718c590a2e) (w 0x32e027802b00b2 0x326424383950825 0x2c1c06584cd0a52 0x16402780a1011e)) (q (w 0xd7c02f88a500c6 0x28842b18972811f 0xbfc64c8995087e 0x17c432f834d12ea) (w 0xd7c0478cdd13fa 0x18c02c804f0056 0x146a047c05f114a 0x133451e88970a2a))) (q (q (w 0xd42085ca210136 0x19d432f83f11506 0x27f406d85ef0be2 0xbfc08289d4821b) (w 0xd1a087c43f0882 0x4140a4411f8a12 0x1aa422185f5029b 0x11ec352849b05fe)) (q (w 0x3194243811f1956 0x32c25a810f160e 0xb240868cdd0142 0x104047810b1932) (w 0x18c02c804f0056 0x2943ef805f114a 0x23e02c804f0056 0x17c44ac865f08bd)))) (q (q (q (w 0x301c4fe835f0ada 0x1fc43f187af08ee 0x182c04780631932 0x17c0c385d70056) (w 0x1d12050c059009e 0x86466e810902be 0x52c4fe81490fba 0xac305808f00c6)) (q (w 0x13c02f81870bae 0xc1465540a580b2 0xd7c23b8897115e 0x17c432f897506a2) (w 0x18c01582c9014a 0x16402784db011e 0x284c5798488814b 0x282065c4db11ee))) (q (q (w 0x1640658143014a 0x3162050c02b009e 0x31ec5d440a58536 0x296050804f014a) (w 0x13bc554882b0755 0x261c166831909d2 0x19fc4ea847b12e2 0x31942f685ef162e)) (q (w 0xc1405d89e30236 0x31ec5428cab090a 0x2294031851f0316 0x29404788af00be) (w 0x13c2668c99096a 0x1a943ef40bb80b2 0x494655830508f6 0x145c5128c65090e))))) (q (q (q (q (w 0x133464c80bb18b2 0x18c02c804f096a 0x2ee04788af0142 0x1f7a085c5bb1235) (w 0x3194457843b074a 0x16401580bb11ee 0x42c0a485ed11d6 0x2294031808f014a)) (q (w 0x249465540a580be 0x22bc05282ff060a 0x8244e9408f811e 0x16744538cdd04a6) (w 0x316463d827515c6 0x2ec47b8c65011e 0x28403180590056 0x33202fc05f114a))) (q (q (w 0x2a8c02f40638136 0xd32027c04f00b2 0xac056405986be 0x63402086d302a2) (w 0x301c2b689fb009e 0x54402086d308ee 0xae015804f031a 0x1dfc28b87810b4d)) (q (w 0x106510856f0196 0x30b428a8ad30581 0x1044a0826f147a 0x288404d80cb0ade) (w 0x13e015888a8083 0x23e2cd805f84a6 0x26e2cb82531115 0xac28a82c10ada)))) (q (q (q (w 0x2212050c08f09b2 0x126c161835b00d2 0x16bc37c8613130e 0x1a3423d84b50056) (w 0x1b94616877b11ce 0x2264616894f000e 0x318c26d800b001a 0x522006c08f09b6)) (q (w 0x1242d3408f80e2 0x3660880a1001a 0x32050c94d1649 0x27ec050400d8082) (w 0x360068c0906f6 0x28d2050c0031155 0x21c2052c4f5066e 0x165c1298b03051e))) (q (q (w 0x2b63058b6b0efe 0xcbc261819313fd 0x25c40e48c1709de 0x21d42a082050dee) (w 0x1f6423d877d0df2 0x1f4c28f84390faa 0x182c5b5877f03a6 0x2b42b184870aae)) (q (w 0x2b6006802b0082 0x126c4de83e50f95 0x164c2cb84b504a6 0x15142ab86f9130e) (w 0x21d43e982090a82 0x10405687a50df2 0x343ec802b001a 0x1544460864a8177))))))) (q (q (q (q (q (q (w 0x2b42b187a70a9e 0x1f6423d80ba819b 0x1f4c2738485019a 0x169a020c041001a) (w 0x142405dc02b17de 0x3402087d5019b 0x287417684a88083 0x43649183a68217)) (q (w 0x1cb2087c2c70935 0x3241f5411f82c6 0x248c2c04125880a 0x187a0a8c3a71116) (w 0x19e41f841699796 0xd42e88148830f 0x1bda0e1c081031b 0x5d427741cb97c2))) (q (q (w 0xac42d41e382e2 0x81e32f83a683ff 0x16ba10ac3890a69 0x134429b421b8036) (w 0x164c585859a8453 0x90e35c83a6845f 0x9d624e86a7074d 0x222a13bcad711b9)) (q (w 0xc445da42a384b2 0xa961be835906b6 0x15b453d8b0f0b2d 0x222a162c2bf057a) (w 0xb3612982cb8b72 0xd6a180c8e30911 0xd6a183c4ad16b6 0xc1421d4087810e)))) (q (q (q (w 0x1ea43d287b1074a 0xf0c0238640860b 0xcac4d58891013e 0x17440a480150996) (w 0xb940838981006a 0x24ba172c63705d6 0xa2c0228015038a 0xd42e889810292)) (q (w 0x1922022c6f7115a 0x2d2218cc3f507f6 0xa540ff43258c66 0xb245568034868f) (w 0xd9e1d083e686c7 0x24c01081010079 0xbf4258835b0362 0x105426982d30b36))) (q (q (w 0xf601586f68043 0x1d9a049c24309dd 0x40636883ef0fba 0x16ba121c11b0fe9) (w 0x8244a342fd9412 0xe3659d80408717 0x2adc16089831045 0xa3c2d384fd0672)) (q (w 0xac1d3887f1246 0x208c4bb8ab68723 0xbbc14782530b36 0xe4443f8c7105e2) (w 0xe9c491835b06b2 0xe4640a85af1082 0xfbc1f883c3075d 0x169c0ef84f6872f))))) (q (q (q (q (w 0x1d5c12c883883bf 0xa7c3da89c71116 0x2c8440d43998056 0x2f0c38e81c9054a) (w 0xa4c14880710b4a 0x216c309801b051e 0xa8411c85af1116 0x1dcc3cd880d0f8e)) (q (w 0xee6249802b0732 0xee4034802b0435 0x1dcc3cd880d0f8e 0x58440143b98732) (w 0x13f429283691862 0x1b2414789110b4e 0xac3ec872f10b6 0x2b5c39e885487ab))) (q (q (w 0x12d41c8859b00d2 0x1494291882306be 0xa3c2d384fd156e 0x222c42d86c904a6) (w 0x2c441dc88150e5e 0xf5401583990ee6 0x6b40ca43918fd2 0x169c06984fd0a46)) (q (w 0xa4c14887e91102 0x216c36485f5051e 0x27d439785af1116 0x20343e383910fee) (w 0xac1cc87730f36 0xe46148817e832b 0x41408d8b810fed 0x22021dcc3990ee6)))) (q (q (q (w 0x34c148820d1986 0x27d444989470bea 0x46c01581c90b5e 0x126425184e287ab) (w 0x20fc44b8a8f071a 0x1fa41ea881b0a12 0xd0c3cd87c706b6 0x207c15082390712)) (q (w 0xf561cc8773032a 0x1a41eccbe31101 0xac1cc877307aa 0x121c251889687ab) (w 0xea41c48ac31372 0x16bc309888487cb 0x259c34643f98056 0x13f410a81f903ee))) (q (q (w 0x1a41ac82ff09da 0x72437b897107f2 0xf543fb83e51036 0x65440f802b0712) (w 0xf5603883f8832b 0x95c1498c790291 0x216c2fa80d704aa 0xac2d788551116)) (q (w 0xa2414885c481af 0x18b2144c14101a2 0xa244c089bd15f2 0xac2d785d3006e) (w 0x1dcc1ea881a806f 0xa260ca871d0732 0x6341cc80710ee5 0xac1cc87730772)))))) (q (q (q (q (q (w 0x6360ca871d0512 0x86a0cac28f11c5 0x1e6c40687c70102 0x1f6401583990ee6) (w 0x1e403f80368437 0xaac06b829304ae 0xac39786330552 0x6360c6821a81af)) (q (w 0x86e4a08b2112b1 0x27d2144c31b01c1 0x6dc44b40c7818e 0x3a41d643999482) (w 0x15b44c8859a875b 0xdf44c243b98b2a 0xf96040835087ab 0x79e0f386ed03f9))) (q (q (w 0x7f63b889970e09 0xfaa201c9190ff9 0x104637c867514c6 0x2e8a209c5c90631) (w 0x4342934415866e 0x10de56b80ea821b 0x200221cc02b0069 0x2ab421c444d999e)) (q (w 0x9ee207827a88ab 0x117e4218c1d1001 0x132223ac36d069d 0x159c652448185ce) (w 0x10642cd44a184da 0x2dc20f44ad84e6 0x2bdc4ed83d3123e 0x2d8451644f7994a)))) (q (q (q (w 0xc490451b934a 0xd7419b835a8a57 0x69c6608a22866f 0x1c466b870e834f) (w 0xb0448f8c068a5b 0x14ce1fe846e8a63 0x24e22aec3fd08e5 0xec42a94573810a)) (q (w 0x105c23b45778ad2 0x3a4073441785ee 0x861bf802081cf 0xaa22bfc2bf0d45) (w 0x7e401d45818b72 0x2a62d980a88077 0x2d2a233c90b08cd 0x16d422b458d8b6e))) (q (q (w 0x163e5358a0c88af 0xf522c8c5b70d29 0x4fc29643d5857a 0x16762dc863c8a5b) (w 0x2e2a2d8c5b10de5 0xac409145b58562 0x16e62dd888a8247 0x2ec21d5c1710755)) (q (w 0xac15441d983b2 0x2a62ba80a88553 0x2a72218c26d0861 0xe1455e45b78b6e) (w 0xd064ac83408b77 0x177603888370291 0x1d7a2f3c4d50909 0x292c23b45ed84b6))))) (q (q (q (q (w 0x2d741ac45fb92fe 0x100c13a460d905e 0x2c6a13ac7fd1006 0x309a21bc009086e) (w 0x183e33c88a108e6 0x1dea308c5d10871 0x774297461b92be 0x252428580a50a6a)) (q (w 0x7766598762814b 0x1fb43d580c70e65 0x7a43bd40c78ed2 0x14be4738cbb144a) (w 0x20822f6c5ed0ee9 0xb9230ec7b304b6 0x2942e742e58896 0x173e4618820814b))) (q (q (w 0x289230fc5b71041 0x5220f4ccbb03d2 0x31f43b446299706 0x1dc404087d68c5b) (w 0x176015805c8c7b 0xf9a320c56b1751 0x17f435546438592 0x27cc27d465b9326)) (q (w 0x32243eb44fb89ea 0x1ebc06d876c8cbb 0x19ce55584f88cc7 0xfac3d780cf0e6d) (w 0x36c0a146778c86 0x257c09085528cf7 0x220c16041218ad6 0x486090877b185a)))) (q (q (q (w 0xf9c4c68bfb0cc5 0x19fe1f38c3907d6 0x1a0639182690ee9 0x329a344c4fd09c5) (w 0x252c40e468d84e6 0x158c4dd46958f62 0x1a9614a87468d47 0x17443d28a0f0e11)) (q (w 0x1aa64c0803501b6 0x21fa35bc1c91125 0x58438846bb852a 0x1b6612c87308da7) (w 0x244a36dc11b0f51 0xac00d46dd8d46 0x1e5c40587c50de7 0xa9c2c0861c8def))) (q (q (w 0xdb429246fd8056 0x1dd4202872286db 0x1f6c30f88048dff 0x1ba41fd8a888c3f) (w 0x9a4390447188e2 0x95c2f285c48e0f 0x1ec23245e584aa 0x35463b407b838e)) (q (w 0x6b40d4849c81ab 0x77e28881de838f 0x196160894100c9 0x2c3c2a98aff0b2d) (w 0x250422185650762 0x8c448944658636 0x127665d88dd0d46 0x18ca2afc4830abd)))))))) (q (q (q (q (q (q (w 0xb6c35846a38d66 0x1ace5fe87b08d63 0x2cea387c1c90d81 0x2fc4160471d957e) (w 0xac2d7473d961e 0x81e01582068e93 0xe66520839903f5 0x4143abc6110291)) (q (w 0x12760f4849c8ee7 0x29c60081af189d 0x2e7c60c82c0835f 0x1e9e1fe89e88f37) (w 0x29123dac3b110dd 0x10ea3e3c389079e 0x1f7e1d287d98236 0xc2a0a6c14d0885))) (q (q (w 0x123c19781db0bf2 0x1fa6038801a8bf3 0x1f823f5c0771491 0x122c3f7880d1856) (w 0xff41f347e18922 0x1cdc0af87508fef 0x1c6c03887708ea3 0x183e30780349007)) (q (w 0x1f8c40b855d0ff9 0xcf419c8a028abb 0x85c13b85630b42 0x2f4a3f1c00512be) (w 0x1fa42d7480d8626 0x3a43f18250902b 0xf5c16047e384e6 0x2b5c0818c350b2e)))) (q (q (q (w 0x9cc07481a7066e 0xc40cf81a30052 0x2702011c7e30046 0x270439d419f95f2) (w 0x1da20d3c7710486 0xa4c2e2819f053e 0x2004130826510fe 0x1efc3fd87890e66)) (q (w 0x6a0cfc0110056 0x1c8c32489810fd6 0x163439a87250e56 0xfd41fd844d07fe) (w 0x94200dc72f0b5e 0x32ec01883d791ae 0xac42e835f06b6 0x2e4c18c4031800a))) (q (q (w 0x1cd4392872b0e46 0x11341ff801b0b1a 0x24dc018401b8e5e 0xc6015885d06be) (w 0x32ec013802907ad 0xac147801b0062 0x8c0a180050022 0x13c0cf885b053e)) (q (w 0x10e42e880230286 0x17c01585af1082 0xc62668b4c8037 0xb041d885650aa5) (w 0xb64013824d066e 0x1cea0cfcb4d09a6 0x9363b8880115b2 0x15942a982470589))))) (q (q (q (q (w 0x932123c2c10762 0x944129859d089a 0xde4082854d0046 0x280c221843f06be) (w 0x67c0a182470622 0xc42698a1f0056 0x2d3414f81a3096a 0x94c0648844833f)) (q (w 0x165c34687710e76 0x25cc39e839d021a 0xac00281431622 0x26e41af8069096a) (w 0x22c43780850062 0x2d3426982d91286 0x22e50f819f0912 0x28dc1ce808506b9))) (q (q (w 0x8c20f82bf064e 0x2d3426982d90006 0x4f20cfc0310116 0x94410780bd17de) (w 0x103c04581330056 0xc4609829f02ca 0x181c2c5868d000a 0x263c5bd8a030676)) (q (w 0xb640d18bcf033e 0x2dec4948027169a 0xb640d18bcf033e 0x1134121824c817b) (w 0x2f446e41338ee2 0x2004226885c827b 0x67e01880230056 0x12d409e82530b39)))) (q (q (q (w 0x1524128413d969a 0x68c4948597004e 0x3102107c0bd143e 0xd7c1078a1f03d2) (w 0x23843b8413d827a 0x1fd40cf899b06be 0x8c09e88010e76 0xc404581430056)) (q (w 0x26942b2809a827b 0xac05e813d08ee 0x177414789828137 0x4343b8871b0486) (w 0xac1c389a5096a 0xc4045829f169a 0x4cc0a140bd86be 0xd7c05e8023021a))) (q (q (w 0xa7c5a684b50056 0x148a05ec0310116 0x1cbc14786c912ee 0xac5a684b510fe) (w 0xe9406489648267 0x1fd43b8873b034e 0x8c099844d103e 0x22c0a1809b053e)) (q (w 0x2cdc1f640318062 0x26c24480bd0062 0x32018c2d9143e 0x22e1a1838510b2) (w 0x280c23b8a5f131d 0x22c42d80f9051e 0x2f6a045c0310056 0x7ec37a825109be)))))) (q (q (q (q (q (w 0x15cc0f389e1004e 0x19416a84d91272 0x22c01180050582 0x280c18d84850f3a) (w 0x136c00340658062 0x17c60585950532 0x342b68049079a 0x1941a180051306)) (q (w 0x26e013893680cb 0x152032c29f00c9 0x28fc20f82bf071a 0x8c0328343001a) (w 0x1652011c08b0062 0xa3c60485ab0a52 0x8c027825310b6 0x22c00d40238056))) (q (q (w 0x14c27c401b8046 0x5444f44023863e 0xbec0dd84e48063 0x1961fe8a5680a7) (w 0x1c0a045c3890135 0x30b405340bd82c6 0x80c0e84133985e 0x4f61bd8cad0626)) (q (w 0x2be20cfc4db1951 0x1be0a5814700de 0x13a0ddc2891585 0xac15141e784d2) (w 0x91e132888a841f 0x936134840b1145 0x4544c0809f0875 0x300a01ac0350996)))) (q (q (q (w 0x1412024c3990092 0xf8c1a742a38666 0x42a162c5b706d2 0x2ef217dc26f099a) (w 0x6dc5a7431385a6 0x21c414089bc836f 0x9219dc02b1302 0x1e521a7c269080a)) (q (w 0xbfc14243798576 0xa16220839f0886 0x1c021ccc8790049 0x2c721ebc72102c2) (w 0x21e443843ed8dc2 0x2f3c0c644058056 0x111c22487828817 0x136e65d818c881f))) (q (q (w 0x1e92272c8bf0319 0x1f6a294c70900e6 0x1da22a6c71f00e6 0x20122b9c77513d2) (w 0x116647f871f08b2 0x162e39d80cf0f65 0x26022cec5b308e5 0x16ae42a8835020e)) (q (w 0x16be034835b12b9 0x16ce62885e70f41 0x6323cac38506b1 0x17540c645558aaa) (w 0x1e7649e84aa8bab 0x6323f1c8751995 0x5843ac47eb9136 0x207e01588549037))))) (q (q (q (q (w 0x216a2f6c5ed009d 0x4ca411c02b10f6 0x70a1f0c26f07c2 0xac08641c38056) (w 0x8240f682fc821b 0x6320f6c02b0716 0x14e410b42fd91d2 0xe2e2b3818c842f)) (q (w 0x6322b3c56b0319 0x153c0c645518aa2 0x154e2a9818c8a9f 0x1222241c4830319) (w 0x15240c644898a72 0x151e2a3818c8a93 0x11ca155c02b0555 0xac23744738056))) (q (q (w 0x158e2b1818c88df 0x161a2b4c5690319 0xac2c4456b8056 0x160e01585828b0f) (w 0x6322c2c02b0b09 0xed40c643b18762 0xef629c83bc876b 0x6321dfc539077d)) (q (w 0xac29243b7876e 0x148601585208a4b 0x632291c02b0a45 0x8440c645658aca) (w 0xa9e01582a68423 0x2112293c02b0a4d 0x14e44b945898056 0x121e29c84869053)))) (q (w 0x632175c02b05d5 0xac4de482f936e 0x20d6512818c9067 0x63241bc02b10a1) (w 0x8399462 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962256289190918019350625),(3,98967590600839),(5,98967590600843),(6,1121528812863610958),(7,657604719695413264),(9,370243832365260900545469454195252017635342),(13,136903090692231),(16,1121523315909451977),(17,1062978718636040331),(18,8120893496),(21,129),(24,576527280341000272),(26,576510785048797203),(27,16616688722531993402845825259446288390),(28,1008923428546789520),(29,8892371075658583056529),(30,416),(32,136905372663886),(34,174242352316368503129206535781290673913874),(36,132506923434128),(38,1058466322915647630),(39,56),(41,136355549880457),(42,70730646931633742852776140),(44,1504317179809054734),(46,353),(47,185),(48,16616688715103144019930474951534026758),(49,9187564045975429062872),(50,4464621029226963460152),(51,1491030),(54,128108541304966),(55,117578587792389118288379921),(61,576517382454304779),(65,936862535235281035),(67,936862535235395729),(69,1085481319784390791),(71,157232243359761),(72,59822521210098784730603259450071048264),(73,576519582752784426),(75,8560262128886417915934),(77,114363102060679),(80,70730204160229230425260167),(82,8892389113699881304244),(83,1121528813870399654),(84,1035928528602734689),(86,1121528812863414350),(87,109412029908202684592807978),(90,92918531571846),(91,132506252378321),(93,236),(94,1013395688333213712),(97,203417369329699),(99,67707889498577374949671008),(101,1121528813870317737),(102,1974507),(104,117570471175457090184601610),(106,1396163716931960851),(107,3689704635400047575071),(112,1058470171944501387),(113,15089887045795744907298),(115,824242854582894622),(118,100066162573463),(119,13577312604388663763017),(124,9187559539076864024783),(125,136905573728361),(128,846816880043695580120248672326),(133,1044962122311278798),(134,7584153680),(135,13208337187768711700553),(143,1013423175587446808),(144,8966095013105590698152),(145,2332724718724998253256490438705158),(146,12618117929806504124441),(149,120410818732179),(152,62871780463817276441878662),(153,9187564043223227007144),(157,936862535235543185),(158,1085496716705767562),(161,86),(162,576477796478664718),(163,157232243359766),(164,157232243359758),(165,157232243326990),(166,1288149903507447822),(168,576527280340934736),(180,170976138706966),(181,172630640795674),(182,80273610948643),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,14905419600110310195234),(192,1933373),(193,95117554827398),(194,99515601338502),(195,1932092074401251350),(198,1982578),(200,166031557738513),(202,16175161405),(206,10847144912192706764806),(207,1121528812863619241),(210,1040455772025569414),(211,86447051521472956963094615),(213,7302553858654636807934968194465862),(215,9187564045975429071030),(217,4722884455657577725994),(219,127006882013353),(221,129207784661199),(222,127008761258150),(225,5301854234),(227,1612345298024603689),(229,576524531696025650),(231,4722884455657577693222),(232,11544125578),(235,1094498969366208720),(236,200118431744043),(238,981897979068268571),(239,15772434605),(241,199018785882147),(242,1666395641519816759),(243,991257),(244,16712097965),(245,1116992773615460380),(246,517944195462381583),(254,911196410293036476090521608222),(255,60),(257,1085496716772851885),(259,335),(262,11289920813158069854226),(263,450585),(264,100617327632498),(265,100067639189650),(266,1085497266461343889),(267,98968060182643),(268,100066162573335),(269,1085496717511106767),(274,1819518574713471015),(276,1085494517749383337),(278,1117024664621293736),(279,9187523502580377649304),(282,136355684122836),(283,120410080534685),(285,132505379938449),(287,172630506700850),(289,1080983764852793371),(291,8590270489),(292,1085494517682217105),(294,576527279267119129),(302,136905305702613),(303,136354475475033),(304,175930450812953),(309,2434136757675242939008448914014232),(311,1121528813870252205),(314,599233709661082659456545456166),(315,1121529911569744025),(317,136904298897592),(318,508966138500431886),(322,916185044938224049222161547291),(324,1058470171944542347),(333,16174653597),(337,269902968788146322503121567778),(338,8523382166934332252302),(339,21475328056),(340,2621500),(341,2621496),(348,14499591248083033849922),(354,100949475338879192359165966),(357,925752),(358,1515633),(359,12027664488512367419398),(360,12027736546106405347334),(363,1085491219281461263),(365,133605830877365),(366,126458401448070),(370,316942876781625930255452856349),(373,6510313560),(377,1639371844329496620),(380,131952066560054),(381,9187564043226314293421),(382,1062978720179241074),(384,133057082056892),(386,7018293144695921571928420030791706),(387,574474002033364376239985836209),(389,12175256455500821782538),(390,12175328513094859710474),(391,454634856505781752285016908601761049657410),(393,1085494517682487497),(396,123314123386405015691821122),(402,27649843225),(405,576514084724908058),(411,113813212414094),(413,30790016819222),(415,1058472916629209118),(416,75264635367613154807398598),(419,29),(420,16376496189),(421,1504246261309063238),(422,1504246261309063182),(423,8120885273),(424,1504245711217672206),(433,4722830402015615115286),(435,465522895143708307142464802077541291606022),(438,13577380161132188786705),(444,1117025214175772877),(446,116562259992721),(453,136905640812658),(454,1121528814138654798),(455,1396179110094749718),(456,14905419605058112520226),(457,123709286916241),(458,1121528814205804689),(459,846853145309220564801958363154),(460,1116992773347549272),(464,2028466291749516060052333485178886),(467,3473536),(468,1085487920612253835),(469,277331515976455221854708318214),(470,824242854582894678),(471,12470512453668838203410),(472,120410819158130),(474,117112149532786),(475,120410684416114),(476,1121523864255914168),(478,116562393710707),(479,119860928594035),(483,112443752355270242096021554),(488,65289853522526062416937096),(490,1040445326866129038),(491,1013393480921317392),(492,70374851338254),(495,8892393622246639878282),(496,75264598474125007254061224),(498,1504245711217672223),(499,1540279456911474758),(500,12617969311018801217558),(501,1540279456911474710),(502,122115158912187275493933138),(503,1540279456911376406),(504,1540278906820018198),(508,876558),(513,8634112177563386011744),(514,136351656902716),(517,1058472919313989746),(518,2434136769463561096469025445658648),(519,117269494288334069109948482),(520,8080367529002049134614),(521,16617317561422626556905373725637033990),(522,129206643695786),(523,128108205777049),(528,136354476007576),(530,2596448045215476163395107301294146),(535,2454441465010640245104871706296354),(536,9187559539074045223080),(538,1558296054712647754),(539,5050916742186565573858332400246918),(540,428),(541,1558295504352788506),(546,1058466323049865370),(550,1080987066072694873),(554,48384350666774),(555,21475827753),(556,871584749913169861407822020695),(557,1585333595798102089),(558,28723388447),(559,1080987069696835665),(560,103367400792108542938767439),(561,12765628834200420605963),(562,75264598474127206478651599),(563,120410617774219),(564,70374046031894),(567,193520556802136),(568,67797767510154071687691313062422503453),(569,193520556769360),(570,12322933991431280402446),(574,194620672491619),(575,194621209395299),(576,297137347494756763937762803746),(577,129208120270962),(578,15705358563),(579,15436898419),(580,15705333875),(586,1094503367412687055),(588,16175161570),(590,16712098008),(592,9187573055923462529205),(598,1121523865665069209),(599,123155973406774),(606,16376037532),(607,22951780374),(608,1040455771153162409),(609,33853944681719847509622818),(610,123324084731801904668377107),(611,13282160193960348811304),(612,297137347494716231541116469282),(613,3514715),(619,1121528814138761424),(621,16711647346),(622,1085481323140030609),(623,75264598406567162405003416),(625,9150670557827942711496),(626,1121525514999611506),(635,9187564043223495475352),(637,1058470170803470504),(641,614091105900292572028834799814),(642,269902968788123804504984715298),(643,1639371844329504812),(646,1292580927314640918),(649,3209985700644520189978),(652,1094503917570941109),(653,71032878418059848691335303),(656,1657386792527921232),(657,202317723697256),(658,202317723697232),(659,202317723664464),(660,7600878292668978028559),(661,126457729998987),(662,9150269686874108059663),(663,1121529913046106280),(664,1085491219483164848),(665,12987084355170791555159),(669,11289920817006494769170),(675,134705409843314),(676,134705409581170),(677,8855364996965891448886),(678,9150512881256066441231),(679,134155586912370),(680,134155586650226),(681,134154512908402),(682,124258908258418),(685,14942159955973921456143),(686,106394622747098995500040272),(687,1094503917570711699),(688,1675405039931916340),(689,16712114290),(690,136905641074802),(691,16443154546),(692,16443416690),(693,1693419988130136120),(696,134703866249397),(697,9150593953743793422366),(699,133605361361074),(700,111830102944390724457275474),(703,133606770819285),(704,21475762236),(705,1693419988130267224),(706,1693419988130267192),(707,1693419987324829752),(708,30788406132750),(709,8855256894083166822423),(710,226506979418189),(711,1035942277397676171),(712,508963939007791184),(716,9187577554574280941721),(718,1585333595798175824),(725,702640715297185814),(726,8892312527214696603738),(727,936857584748593167),(728,66528037625936),(729,9187573052073762554025),(730,2028471242300489109506482273075206),(731,62128917250127),(732,794680),(733,72846451650959024357851345),(734,14351864145614343323654),(735,1035941727305842822),(736,14499438098204019736582),(737,14647012050793696149510),(738,14315123789751604543522),(739,14942159955973048975366),(740,15089733908562725388294),(741,15089887040847405711394),(742,3449143),(743,136355548889143),(744,3514655),(745,3547451),(746,1053962723623813234),(747,1121528809910419486),(749,1094495119666118810),(750,576493739732844561),(751,3186967),(752,118477903405421912725274630),(753,9150670554528199868616),(754,117276946786430853025415202),(755,1121524965713928361),(757,3383583),(758,136351656951838),(761,1117015865104793657),(762,3547423),(763,14499591230488700059682),(764,2211005499581924213504224828604426),(765,1094503367412744399),(766,3187015),(767,120410416038027),(768,6125540270295956658545212006924322),(771,1040445877024596103),(772,157236270325791),(773,1121528812863414441),(774,1067469673812541582),(775,73148277209885180366028822),(776,287),(777,3547439),(778,282280554095039643588122443794),(780,927827844632526872),(781,12013895848),(782,1117024661197946937),(783,9150666047629634240600),(784,3547447),(785,614054529363309102598229131288),(786,9150593965844059193433),(787,70372771119130),(788,38689205292379182997913614),(789,136355683967149),(790,1008919576832638991),(791,1612345298024710199),(792,80273610948675),(794,129207314407563),(795,70375254491216),(797,1914089222441812010),(798,1080977170870697999),(799,3219805),(800,16308936861),(801,12618036865563303231567),(802,3318091),(803,14942313105852063088706),(804,15052993570294320398402),(805,116010692018355),(808,3187019),(810,80273610948709),(811,15052948530999511834634),(812,75264487762135368276238540),(813,893896075285153764909821575240),(814,8855473096552094556231),(815,3481935),(816,3514703),(817,8486322015906839584791),(818,9150670554527864299720),(821,3187027),(822,711649014735487006),(824,927841589400092687),(825,1062978718233239690),(826,3449175),(827,846820506821127387566534443087),(828,3514711),(829,3691241495),(830,1008892638462214160),(831,846820507706706249576388157522),(832,1116979579207491614),(833,11437373169657520209951),(835,1035908187906162790),(836,9150670554527931367533),(838,1121530462734835865),(840,4464634540575601393744),(841,4169450606599229603919),(842,11807033228536776228970),(843,120410818969754),(845,1080944184179867760),(848,8855419053355559501905),(849,176478864892002),(850,113260167282749),(851,3481959),(852,62266394973584953698410522),(856,1121529913046130844),(857,8634112154473641828406),(858,2973999),(859,70375925317658),(860,3481963),(861,925725),(864,166033168457770),(867,1116972981198831736),(869,10552546536335765930063),(870,1288077325875011610),(871,289712427268365160154757873716),(872,12618090910408166268998),(873,1013429773462618128),(874,1121524415823708348),(875,9187573052623585460403),(876,981868287690743863),(877,981884777949028379),(878,1121529912375017644),(882,1053922586415644778),(884,1585320401054597151),(885,133056813555917),(886,1121528814205796553),(887,1099011914909565140),(888,75264524637605818181296335),(889,15975330764081374421006),(890,101716705247376),(891,1950190587563204622),(892,3440768),(893,576522881690361873),(894,1441288236308021308),(895,9150296712869919252510),(899,702645112874147868),(903,166033437286455),(910,1117025764670005465),(915,810742502202212376),(919,3383424),(926,1058466323519627468),(932,432),(936,1035951616198672408),(939,2080587790),(942,1067468024075223221),(953,10402127886),(956,819735405792378934),(957,98968060395688),(959,927840490828922958),(960,1121528813870096557),(961,14315123807345938333762),(963,981864992377716826),(965,1008886590141939808),(966,175930450837533),(968,16376537293),(970,1085491219147604110),(972,172626681258013),(973,1094503917571219660),(974,1044962122311057585),(976,136905506963666),(979,66526963753040),(986,1094503916765880527),(995,70730019710805641222783121),(1004,1558295504352788511),(1006,981884780364947479),(1007,12765664862997775466527),(1008,203425893269605),(1009,573055446647536724749984978595671617896482),(1010,2066283055127776673814),(1012,130870942790162726709878801),(1013,136903291977842),(1019,12618117935304398225478),(1025,1080950781652107279),(1030,1058470171139219594),(1034,4722816879118547935249),(1037,1117016412377776156),(1039,2080555022),(1041,16107405424),(1042,1639370194860736556),(1043,12322934001327489499206),(1044,134704335569011),(1045,196819561537571),(1046,119311240405195),(1047,120410818691186),(1048,2629919),(1049,30790016974870),(1050,16712040562),(1051,3579064711049407315990),(1052,1121511768218574962),(1053,157236269932566),(1054,86447346669378134168313878),(1056,3547457),(1059,3449209),(1060,1094498968963309715),(1061,1094503917638443206),(1062,3383599),(1063,13872496542763753201752),(1065,21475827767),(1067,1441288232415461504),(1070,70375254458448),(1071,3383611),(1073,8855148803293056737310),(1074,539769061058762446553242501160),(1075,75264487762128769931346074),(1076,14564335804),(1077,544999334170386520),(1078,1121528812259319953),(1079,129207314825423),(1080,8590426168),(1082,3449203),(1083,8855419025868775497821),(1084,136351656902713),(1085,131951865233469),(1086,8929282597998270988423),(1087,925756),(1088,157236269932558),(1089,133605831123122),(1090,20267753486),(1091,1855549574514221136),(1092,1013423728900579470),(1094,23091824771086),(1096,1558296054712582175),(1097,70372771053594),(1099,132506923630800),(1103,1080990366620844071),(1104,3514721),(1110,3416379),(1115,3481903),(1116,66526963794000),(1118,1013409982387240976),(1120,136903694655641),(1121,991287),(1122,136354475016247),(1123,2810143),(1124,3247018808625449877526),(1125,3088727),(1126,1121529913046417620),(1127,129206509478058),(1128,4722884447410435317786),(1132,1117015865104736310),(1133,2892119),(1134,136905506881720),(1135,767614100285683726121861111835),(1136,1040445877024710791),(1137,16175161532),(1138,1121528813870252237),(1139,136905506963634),(1141,3416411),(1145,1121528813467664568),(1147,136905507012824),(1150,1040450824827379878),(1152,132504909906065),(1154,8892371088853662244999),(1156,16309387477),(1158,8486484121853924925523),(1159,126454307012669),(1161,1121529909959033000),(1162,8633787858466026315806),(1166,132505111175335),(1167,132505715417264),(1169,3481969),(1171,1080987070167130256),(1172,1040445877024571527),(1174,120411087610058),(1176,262471398731836522570574807046),(1177,3416435),(1178,166033436753934),(1180,1085481323139809415),(1181,1630433364417462346),(1183,136349642858551),(1184,132505379938511),(1185,1058466322848465038),(1186,129207784038539),(1187,70372099964954),(1188,129207784546474),(1190,1121528814205788361),(1191,132506923581610),(1193,1085466478256726161),(1194,1998909),(1196,16376537323),(1197,1666395090623021111),(1198,113260302041103),(1199,1482931),(1200,1666395091361349714),(1201,16309199036),(1203,1933493),(1204,1693423836756484184),(1205,199018853261386),(1206,846853145309220565352855535686),(1208,3416427),(1211,1540205),(1212,892989),(1213,70375925317682),(1215,132506252411087),(1216,70370824765462),(1217,16711852220),(1219,3449191),(1220,1504253408134668358),(1221,120410617405587),(1223,136904298930380),(1225,846849518089030855946956030024),(1226,14698496147),(1228,113643749955257344492765209),(1229,4722803382067117940761),(1231,136903694032953),(1232,827016490278240978391219650574),(1233,9187577558973267247304),(1234,123709286916303),(1235,28521611278),(1238,1116992772810154000),(1239,576524531696156754),(1241,12618090910408166268950),(1242,119310837670022),(1244,1058466322915647686),(1245,136905573990569),(1247,819734300642762767),(1248,1288077324264357913),(1249,124807925784691),(1250,123709622419609),(1252,2028466290842674116885172300431366),(1253,127007620407462),(1254,1099011915513651410),(1255,1999021),(1256,1053962723422486732),(1259,8855450584058294812829),(1261,1121528813870252208),(1262,827014676003959742973000204302),(1263,3579060201952221806617),(1264,7674777888648898789520),(1266,129207784661197),(1267,129207784562893),(1268,66526963761232),(1270,13577312604388730871887),(1271,3247018808627060531226),(1272,1085494518957400233),(1274,70374851338262),(1275,129758144512172),(1276,15101263953),(1278,1288077325875011598),(1279,8590278694),(1280,1010270902122921207444747485234),(1281,114363102478471),(1282,1121530462130856089),(1285,1585329197751697487),(1287,1288072926217846801),(1288,13208413754460270772294),(1289,1121523315976634537),(1291,1121523315976364201),(1292,1121529913046130869),(1293,4722803382617142648863),(1295,1040455772629557383),(1296,1121530463808970968),(1299,129207314825421),(1300,1414189112973738015),(1301,1058472370229600461),(1303,9187573055373639614631),(1305,12618090908207934595091),(1306,8707921672962785788108),(1307,8634058125577939419334),(1308,100949475365906288218857546),(1309,103915862712458),(1310,1121528814205984976),(1311,1085487371528036553),(1312,132506923434160),(1313,794653),(1314,134156526633164),(1318,9187573055923462799573),(1319,16617114724944771795730637837180223498),(1320,10552591572332040028266),(1321,1585329197751664719),(1324,12507189738243388162054),(1325,2454453842596057850413397265711122),(1327,13758980284),(1328,1085494517749620880),(1330,9187573055923462873301),(1332,10552519508140932333646),(1335,9187564036078280761520),(1336,927828395126538267),(1337,1288149349859319830),(1340,2068998919981883390543564107759622),(1341,1121528264315732168),(1342,14698496027),(1343,14697455643),(1346,16175161525),(1347,7627077366491404415415201427030088),(1348,123314123386407213708361757),(1349,136355684122841),(1350,1085494518957547718),(1351,132506990485703),(1352,1288149354020069398),(1354,1094504467595583690),(1355,1044962120432017577),(1356,29922832695026112912244742),(1360,247616118703174372530829410332),(1362,1085496717980950733),(1368,132506923507913),(1369,133055605539018),(1371,1657391190910009447),(1373,14698102859),(1375,136355684163789),(1376,8929278094398979686604),(1377,1058470171944542346),(1378,1666395641519685651),(1379,1044962122311057576),(1380,1121530462130610327),(1381,136905572950073),(1382,136905574121529),(1383,1657386792527921249),(1385,1121523315976560841),(1386,1044962122311344334),(1387,136903761952921),(1389,166030349656078),(1390,133605360902291),(1392,9187564043226314383566),(1393,136904768413877),(1397,911193692718559914615343013959),(1398,1121529912375042229),(1399,15772000413),(1402,16376488141),(1403,1121528813870317752),(1404,14351864145615215878150),(1405,136355146301483),(1406,16376103021),(1410,1121529914053001416),(1411,9187573055922657452232),(1412,1121529913650028701),(1414,1035947225267167434),(1416,133055605498061),(1417,1058462474557808840),(1418,255045873673483131460744527882),(1420,1121528264047395029),(1423,136905641001160),(1424,1103511116020621519),(1425,9187523510829668040857),(1426,136905037021384),(1429,1058470171206344843),(1430,1117025214511448281),(1431,15839109291),(1432,113263121064075),(1433,1121528813870391501),(1434,1121529913046376658),(1435,1058460275534569670),(1437,132506923507916),(1438,70370824790030),(1440,136354476007629),(1441,1288079527045947423),(1442,1117020815726682324),(1443,103916064104594),(1446,1044962121035997319),(1448,12322888959833657655327),(1449,9150666051479267909830),(1450,1121523315305160857),(1451,172626144370714),(1452,828760199112409238),(1455,1121530463137489065),(1456,936862535436583047),(1457,86871888846983),(1458,1504246261309030431),(1459,13208386729564038815782),(1460,123709555376335),(1462,16711647413),(1464,12987084341976249262157),(1465,157232243384334),(1466,86871620378763),(1467,1121528812930728141),(1469,1121520016837714127),(1471,8120967257),(1472,129207314800794),(1474,74962367014719950362837190),(1475,116009685147786),(1476,819742553892372496),(1478,8634098644228005576842),(1479,21475885085),(1480,1094503917571096746),(1481,15089733908563597942790),(1482,13208337187767973437495),(1484,819754099772031030),(1485,13208332681419566997542),(1486,133605831155925),(1487,1094503917571219669),(1488,119861331779730),(1490,1544788004408262687),(1491,262466865186225991416331493382),(1493,8634058125027579117706),(1495,1117005969499996217),(1499,8523382166934332694682),(1501,166030081343529),(1505,6125540270296067348021251699720226),(1507,1040455772562309254),(1508,1094498968359321746),(1510,9150404814659709632569),(1512,8892339564757392293904),(1513,129207784521866),(1515,1040450824424702118),(1516,1080962878159519856),(1518,13651108582384393183287),(1519,1094503917638443174),(1522,1396179110161997862),(1523,70375925235738),(1524,4219253764885110406635521900691482),(1525,14942272563556993163270),(1529,9187564043226247192749),(1530,132506923630768),(1531,15827824379233628250182),(1532,136905507045564),(1535,12064621012759039246370),(1537,16174776493),(1538,1085482420772519966),(1539,132506252411092),(1540,1121531013564604623),(1541,986403777719533714),(1543,134156593750204),(1544,16711876789),(1546,12765664862997775466522),(1547,199018853261410),(1548,1094503917571219657),(1549,1080987615895617552),(1551,8043735295270669844679),(1553,1116991675178483832),(1554,1058472370161959051),(1558,124806650757288),(1559,98967590600871),(1562,136903225057464),(1563,8523413688831578546310),(1564,8486430102296889712670),(1565,8671005662968268054728),(1566,1040418382992457758),(1568,1121521114201645228),(1569,1053941280395296874),(1571,1035941176207327271),(1572,132505379864764),(1573,119857236664347),(1575,9187564043226314096808),(1576,136905507012792),(1577,8265123242997524987979),(1578,100065758928919),(1579,128655074705451),(1581,1008905284121591904),(1583,119857371906075),(1587,1630433370859986986),(1589,58829979246609),(1590,1094494568299462824),(1591,123709555286215),(1592,21475762232),(1593,50180385245267462592221979176201240582),(1598,1008919572671356943),(1599,131957099724843),(1600,9150675064174335721653),(1603,9150269673679834308631),(1607,1094503917571096749),(1608,129207314800787),(1609,86445796872658867559522382),(1611,1058466322915647503),(1614,1058466322915647623),(1617,1058472371437559947),(1618,1121530463808970936),(1624,1094498968896159890),(1628,977397681265098767),(1630,74961481197161656525832312),(1635,8670987639219748421766),(1636,132507057684680),(1637,503637843795665278203456558679590902759458),(1638,4125801216374089959042716313193170709441216546),(1640,1121529913650503862),(1641,8855328947281171587153),(1644,8523413688831377244328),(1645,58829979639839),(1647,1360215740929785870),(1649,1117024664016519257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398494 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63241fc9090319 0x14e411a457f8afe 0x210e526818c846b 0x632422ca650319) (w 0xac397484b9096 0x21460158a868e5f 0xe9a37cc02b0df1 0xac4a343a78056)) (q (w 0x2166441818c90ab 0x63242dc02b1301 0x14e45604861952a 0x220e29c8ab290e7) (w 0x632445cb070319 0x2bb40c646ef8dde 0x225629c8a8a911f 0x63244cc539157d))) (q (q (w 0x2e740c6489b970a 0x228e5cf818c913b 0x632130c02b04c1 0xac42e48a595ba) (w 0x176e2ed818c90bb 0x73a453c02b171d 0xac4d741cf8056 0x75e0eb818c9153)) (q (w 0x632455cc190319 0xac31b48af91ce 0x22c65fc818c8c6f 0x632459c02b1331) (w 0x2f240c648b598a2 0x189e01586269177 0x63245fc02b12f5 0x14640c648d391ba)))) (q (q (q (w 0xb6e16d818c8a33 0x63246aca190319 0x33440c648d79962 0x239e29c8b1091bb) (w 0x6ca474cb910319 0xac4ff41b38056 0x23be0158a1a91db 0x11a2478c02b12d1)) (q (w 0xac19544698056 0x224e01588928657 0x63247ac02b1335 0xac21248f9991e) (w 0x1bee01586fa884b 0x320247dc9cd0319 0x137c0c648ff8a72 0x240e517818c89bf))) (q (q (w 0x632000c02b0001 0xac4fa48499092 0x1bae29c86ea920f 0x18aa43ec53910f9) (w 0xac42b462b8a72 0x2426584818c90af 0x2dc236bc6d70319 0xac468490b8056)) (q (w 0x2446636818c91a3 0x632466c8cd0319 0x23dc0c647a18f42 0x245e582818c91ef) (w 0x6323c6c02b0f19 0xac59e427784ee 0x11601580449233 0xd8a48dcbdf0319))))) (q (q (q (q (w 0xac04943638056 0xb9601582e48127 0x14ca180c5390601 0xac20845338056) (w 0x51601581448823 0x632250c4a10319 0xac0fe45fb8bf6 0xac29c827483fb)) (q (w 0x72e01581ca84eb 0x17722bbc5770319 0x2cd40c645dd8056 0x18a601586289243) (w 0x1aa20f4c1e90319 0x244c0c646a98056 0x1b7636e818c9227 0x632320c6410319))) (q (q (w 0xac438452f8a5e 0x546015815090e3 0x2f9a1b6c02b06d9 0xac1ec49258056) (w 0x11c6015847087b3 0x632063c02b018d 0x4840c6446588ca 0x1a5601586948243)) (q (w 0x63203dc02b00f5 0xac123492b92c6 0x20560158814848f 0x63235bc02b0d6d) (w 0x1e6c0c6455f8abe 0x936015824c8f37 0xc22aec02b0ab9 0x14e43f040318056)))) (q (q (q (w 0x127624e818c8fc3 0x6323f4c02b0fd1 0x1ac40c64495892a 0x1ed63da818c8d63) (w 0x183e01585390c1d 0xd229cc5390e39 0xac2d540358056 0x16ae2d9818c8057)) (q (w 0x21c20c6c3e10319 0x23ac01e43e1852a 0x1c7612c88708b67 0x20ca438c879009d) (w 0x14542b8492f8412 0x18ea2b8c5a70b4a 0x1fe231dc3a708f6 0x305a49bc7ed07fa))) (q (q (w 0x24f63b6876f122a 0x81411f82270395 0x2d9a11fc7490ba6 0x12042914947896e) (w 0x62421844818a4a 0x1ecc12c892e8863 0x824492494b8e76 0x255e1f982ea92a3)) (q (w 0x220a4b1c5b70f65 0xf34439492d925a 0xa3c154496593a2 0xf4e1e985a512d3) (w 0x247c27483070d65 0xb045a282ff05de 0x1ae44b283d31106 0x12243a483a71082)))))) (q (q (q (q (q (w 0x225459684fd0f62 0x112c3d4846b1682 0xfcc239835f0e8a 0x1bb4359893a860f) (w 0x220c16082ff15a6 0xf4e24487b111ce 0x1ae41e989691305 0x1cf439783a70c66)) (q (w 0x1acc04843d391ce 0x1bac4c38a3d0f5e 0x19c3d689650df2 0x1abc3d285750f66) (w 0xf4c3d283650c8e 0x113c22887a30f5a 0xd7c3d9830709ae 0x112c3d483f308e6))) (q (q (w 0xa3c0ff40918e8a 0x13a427e80ba860f 0x2b4c44186b305fe 0x239c28f8a7b057a) (w 0xe9c35c84890f62 0x172c14b81fe87a7 0x1edc2dc826704c6 0x2a24473873d07a6)) (q (w 0x24452983710f4a 0x1e8c3bb87ad08e6 0x1d1422587a907e6 0xf4e4bc85248123) (w 0x1764ab805d0121 0xce41b683550f49 0x22543d984fd067a 0x27140b187091132)))) (q (q (q (w 0xb0c39786c90832 0xfcc21c86790da2 0x1743d587a900ce 0x3d403081388123) (w 0x4443c6826104ca 0x1e8c3bb87ad052a 0x7439785e90c66 0x1ca406287450da2)) (q (w 0x10e433c89b30122 0x22f403383f30f52 0x19e44d980910432 0x1ea403383f30872) (w 0x1ca2030c05d0f56 0x22541a786eb138a 0x1743d580670f6e 0x25a42d3409180c2))) (q (q (w 0x184048898f0dd6 0x1cbc319805d0f56 0xd5c18a8baa80bb 0x14a44738b7b166e) (w 0x115440f82c300d2 0x5844c7875f07e6 0x1d7c62a806700ba 0x246082885a80c3)) (q (w 0x1843db83f30731 0x1be2030c05d02be 0x3d64d980c58cea 0x18602e815700c1) (w 0x524088c0471829 0xb8420785bd0232 0x34c06c89e905d6 0x10e426585d101ea))))) (q (q (q (q (w 0x192407182a88273 0xe7c2a7426586e2 0xcf610c881e862b 0x1cbc0ff86c907a5) (w 0x1843d9847706be 0x25fc294833c86ab 0x1840ab815f0ebe 0x136a19ec35502c2)) (q (w 0xd5e19e8355860e 0xd5e1ab815f10e1 0xe9a1ccc95f0425 0x96c15343d38d4e) (w 0x11462ab8584889f 0x2a3226bc2390541 0x1e041804585951e 0x2ee28b80ba8603))) (q (q (w 0x17a63d483d90ebd 0x512376c2ef17ad 0x248c291414583da 0x1c220f6c5810c72) (w 0x2624187463982c6 0xfec21c86370cc2 0x1e8c3d6885d07ea 0x139c1b48067084e)) (q (w 0x25b44638148861f 0x2e4c2e4866b00f2 0x34c06c86490f06 0x20fc2c282c08cd7) (w 0x16162418aa50a12 0x1e9c22d83610cd5 0x1ddc3d687b711b2 0x11ac03384270f46)))) (q (q (q (w 0x190a335c4391142 0x23643358533078a 0x19e423580670f6e 0x20d2335c4391142) (w 0x1ebc33588bd8a12 0xc3e18787b30b0a 0xd0c0b185291231 0xd5c3a2813f0432)) (q (w 0x16a2187c30f0f56 0x23ec2a883b7168e 0x1a4c34884fd0aae 0x226c20b87ab06d2) (w 0x8643d988dd0f6e 0x12d424183e3027e 0x19c16487af1096 0x69220bc30f0586))) (q (q (w 0xb041d888bb000a 0x212c20b8aa5099e 0xb0c16487af0906 0x2172187c067061e) (w 0x1843d583f306be 0x11841d18aa0882f 0x1e8c3d687af0cee 0x1ecc59d848915c2)) (q (w 0xfcc1a1836906ca 0x1843d5805d026a 0x11860338ad70662 0x276c26684890f39) (w 0x1962294c4171676 0xb0c04346598912 0x1ea447a86d10ebe 0x1c2432c80878e7a))))))) (q (q (q (q (q (q (w 0x105c29487b306ea 0x1e9456b872900ce 0x217437c867508c2 0xfcc03087ab05d6) (w 0x19c20b80868a53 0x11843d28ad70e52 0xbac42e86f90cea 0x21e1f980610f56)) (q (w 0x22a232cc42700a9 0xfb2335c3a30796 0x19ac5508647074a 0xdd438480870d66) (w 0x4d43d187ad06e2 0x2174175833100ba 0x21d403087ab07e6 0x14a403385750df2))) (q (q (w 0x43e173810e810f 0xfb6359866b1542 0x21c3d98b3b0cb2 0x11843d285290f5e) (w 0x4d43d187ad00ce 0xbac198841700ba 0x1843d583f310ba 0x21e37c89870cea)) (q (w 0x1e8c3d683ed0f5d 0xbac198805d026a 0x1843d583f310ba 0x264a1f6c6f9130e) (w 0x124c0338417874a 0xd7c5bb889888c3 0x1eac2db87b310ba 0x2142294c3f300c2)))) (q (q (q (w 0xf2e1e583c50cb6 0x2a843c185fd08c1 0x19d419880670796 0xbac37c885d108e) (w 0x1e8c3d6849307e6 0x1843d5805d026a 0x10821e5c7b70a3e 0x21741ba870902ba)) (q (w 0x1843d587b300ba 0x23fa230c08707e6 0x1c241248b990532 0xf2c16f83730536) (w 0x1e9442e808708c2 0x1843d5805d07e6 0x82c08e828c86e7 0x177c0bf80df038a))) (q (q (w 0xb843d8840f0c8e 0x3d43688b3b003a 0x98c13280670f66 0x1ddc3d6826904ce) (w 0x1124223885d0f46 0xf445686f90cea 0x4fc3db872f0c66 0x1843d582eb010e)) (q (w 0x1edc01287a907e6 0x402132c3f3010e 0x9943af80670272 0x1be404386750f6e) (w 0x1ddc3d683f30f52 0x40603087ab0f46 0x1e941b9873d07d9 0x10840ae870906d6))))) (q (q (q (q (w 0x404213805d00ce 0x1843d583f310ba 0x89c2b0405d810e 0x82c08e85430c4e) (w 0x16f403b8880810f 0x1b842ef808701be 0x7417086470f06 0x3d41d286d1088e)) (q (w 0x21d433a885d05d6 0x7621c85d10df2 0x1ea447385290f49 0x107c2ba80f3003a) (w 0x1eb41f980671682 0x1843d587a30eee 0x17419482bf0576 0x1e944b187aa803b))) (q (q (w 0x1861fd89c880bb 0x332a043c8750df1 0xffc02e40df8526 0x162a080c7ab0e52) (w 0x8ba113c8330596 0x310466c40cb8196 0x10e2117c27104da 0x96c2dc4187830e)) (q (w 0x1a44d383a684cb 0x7cc0c9826a84db 0x7fc0ea88b70446 0x9b407983a7009e) (w 0x1a43b680a901d6 0x9c3ad876b0472 0x6a45ff426b8156 0xfec00f82d103aa)))) (q (q (q (w 0xfac1f881f103e6 0x7fc33a88b70446 0xe7c37c83a7009e 0x1d94249875b0ed6) (w 0xd0c13580690182 0x39c00d86fe803f 0x57c5ba41d58cda 0x19d43a083eb03aa)) (q (w 0xe7c06086f9068e 0xdf2135c7650156 0xb0c04183891632 0x19d41f583f107e6) (w 0x20e3b2839f0df2 0x9b615f8437124d 0x2ac13683bd11a5 0xfc41f982c306b6))) (q (q (w 0x7c37c867507d6 0x2a43ba82730106 0x1d941cf80c10ed2 0x20e13580e701d2) (w 0x754136c0c507d5 0xe7c060808316ea 0x9b2041c7650156 0x9b63b2877507fa)) (q (w 0x2e841dd83cf140a 0x1da4055839f0182 0xfac46585868653 0x2d343ba8681096a) (w 0x2dd407581d50036 0x1d94055839f0182 0x7c1ae40838106 0x1be433a83f10586)))))) (q (q (q (q (q (w 0x9ac3b48329063a 0x39c3b2839f0182 0x30440f401f8106 0x20e1ae8069003e) (w 0x216a073c7c706f9 0xe1c12f41d59896 0x1be433a83eb0a5a 0x6c04d8143103e)) (q (w 0x2ac1cf80c101d6 0x13842cc40eb803e 0xe241c18625079e 0xd6c1f5838706fa) (w 0x20540348675001e 0x2d41cf881f0df2 0x60c318816d0caa 0xf3465c40b5830a))) (q (q (w 0x3a41d680b5103e 0x7c05580c101d6 0x97c1c38476816b 0x19d42e883eb14e6) (w 0x2e840a186f90872 0x12cc0be801b073e 0x272c1d882c081d7 0x250c04d83370912)) (q (w 0x3a407580270966 0x30405a84b302fa 0x2d65c3801f0156 0x7540ae861114e5) (w 0x7c05a8b750182 0x7c18e8082803f 0xe7c0c3401f816a 0x7c06081430586)))) (q (q (q (w 0xf3c1c28a44803f 0x250c04d8337134a 0x2ac0788027005e 0x2b240764083803e) (w 0xcdc41480ed15ae 0x2ac078802f004e 0x3f461a40b5803e 0x4dc55040eb81da)) (q (w 0xec407582c081fb 0xbc04d8337016a 0x7c05580f1004e 0x163407e81fe816b) (w 0x203c402845907ea 0xfac25f8ce302a2 0x17b433c88a110b6 0xb7c03384390e5e))) (q (q (w 0x3041d882c11282 0xd7c19b8427073e 0x3c4013802f0136 0x20c05a801f0156) (w 0x2d631982a88107 0x20c1de83070d2d 0x9c017835d087a 0x39c00f80ab01e2)) (q (w 0xbc04d83371286 0x7c05580f1004e 0x12dc25c840c8107 0x149c1f58435066a) (w 0x1b2433c84cb0a4a 0x1dc43b3872f0872 0xe7c3b587610eda 0x214c3ac40e788d6))))) (q (q (q (q (w 0x51c0a58109137e 0x102c06089a302be 0x17d4420802f005a 0x1fe40a887f481d7) (w 0xb420589a301d6 0x19e41f58749005e 0xd7c073839f0872 0xc9c016840b0136)) (q (w 0xc1ae82ff057e 0xf3c078802f004e 0xefc1dd82bd0782 0x3cc04180ab1742) (w 0x30400f806701da 0x39c1ce809a81cf 0xafc15e801f01e2 0x39e05580830776))) (q (q (w 0x2564013802f0141 0xafc00f80f101ce 0x2ac04183bb079e 0x1da424e826c8143) (w 0x2e941f540e78182 0x203c20940eb87fa 0x112408c81150f3e 0x12fc21a843b07fa)) (q (w 0x10e433c84cb07d6 0xbfc07380110182 0x58c013802f06ba 0x3c403380ed0142) (w 0xefc24e839f003e 0x3ce05580831742 0x3ae3fc80eb0fd9 0x20143fe85b11001)))) (q (q (q (w 0x30424e80eb01e6 0xc9c016840b01ce 0xd7400183bb057e 0x26c1af8027005e) (w 0x3b405081630116 0x19c0418ba1077e 0xe7c00f80ab01e2 0xb612d833a803f)) (q (w 0xfa2017c14f003d 0x7a041c47311b6 0x2d1c3ae401f853e 0x5e442c8b2b0426) (w 0xaf4474848310c2 0x28c52c83ae8117 0xb241b181870786 0x207c42d804300fe))) (q (q (w 0x2861f9849c8137 0x24a073c20707c9 0x3ae15982af0392 0x113a076c0db030d) (w 0xacc4ad40f1832a 0xabc3ec40f38562 0x21c07940fd8562 0xabc15680e681e7)) (q (w 0xac415680ec81cf 0x39c3dc40ed8f76 0xff406283e68213 0xac41568186826f) (w 0x5e61038350829f 0x9e20c2c4b508a1 0xab4317419595ae 0x3b43b041d58566)))))))) (q (q (q (q (q (q (q (w 0x81e1e98a1081db 0x4de15882ad026d 0x1caa109c4830375 0x1eec25f80cf02b2) (w 0x23743e040cf818a 0x8e437c898703aa 0x3ce07587c301e6 0x1eec15882ad0fed)) (q (w 0x1efc06280f30f92 0x3f2062c0ed019e 0x21c2a240cf8b66 0x6f42b482c081db) (w 0x289c23386310346 0x1e8c241884911f6 0xc5c5e940f3818a 0x18c40d181bd0582))) (q (q (w 0x3143d184831092 0x6f419080e0837b 0x38624180f30762 0x384079c0eb0f85) (w 0xacc156820681c3 0xa3c26d41bd8f82 0x6f43e481d590fe 0xe1461d41bd81c2)) (q (w 0x1f1414f87610212 0x38406287a3037a 0xaf45588c0681c3 0x3cc0de87c501c2) (w 0x3ac10987c281c3 0x6f60de87c4840f 0x9ae062829f0f45 0x3843df81370f75)))) (q (q (q (w 0x182c4478c2c81c3 0x81c58681bb0406 0x1f0c3dc84650636 0x9ac3b080eb01ce) (w 0x1f2406287a3037a 0xa7c3b040e181c2 0x1e8c07087bd01fa 0x38621c84cb018a)) (q (w 0x1e8c14f80cf0ec1 0xacc07640cf818a 0x942073c0e10562 0xe244e187c5059a) (w 0x1c402689430e16 0x9ac3b080e100d2 0x8040a680c50f46 0x1d8422e80e70ba2))) (q (q (w 0x1ef418d87bf04d6 0x24422240e7819e 0x1d8407380c1003e 0x1ef406287a304d6) (w 0x33c3de81bb019e 0x3cc13587610212 0x1f24346872a803f 0xf9c027857d01ee)) (q (w 0x10e445486790aae 0xac415982ad029e 0x3143d1801f01c2 0x3242c4401f8f76) (w 0x120c00288ba8123 0x226a062c40b0346 0x21640eb86d70b76 0xeec4258483057a))))) (q (q (q (q (w 0x102c0d18005018a 0x33e1da8920818b 0x38606284830349 0x102c241824b0aa9) (w 0x120c125885881cf 0x39c1dd80e10816 0x2cba073c00901c2 0x120c5e981d109e6)) (q (w 0x8440bb40eb81ce 0x1e6c5b440ed90b2 0x3ac47489490646 0x31407080e701da) (w 0xb02062c4830816 0x25243cd80e198de 0xa72073c0c50906 0x257c23b835313ae))) (q (q (w 0x253c28885690b4a 0x25243cd80e710b2 0x31424182fd11d2 0x5842b484bc81cf) (w 0x257c176839b0582 0x17ac05a40eb88ee 0x2d408681a6816b 0xa7c0af84ab096a)) (q (w 0xa3c045829d0496 0x23ec2d2835f076a 0x50c2b481d712be 0x3ac16c82d30582) (w 0x39c0f084f30906 0x314287879b0a12 0x22c42c80e08117 0x314241850f0f36)))) (q (q (q (w 0x28d415d8c1e8117 0x120c062808b107e 0x3861698b12816b 0x2d42d38a3b0aa9) (w 0x20fc430805b01c2 0x39c06284830116 0x1e408c814880b7 0x3d42ab8aca8117)) (q (w 0x1ada05ac1cb1066 0x27043e540c58302 0x20c415540e78e5a 0x265409740eb8292) (w 0x16d41f540ed8886 0x137c2f388b481e7 0x42644e88cc81fb 0x46616582270f65))) (q (q (w 0x7c22484470d9d 0x4de0c28550825f 0x53639786330df9 0x29e20a7c1610e35) (w 0xfec02181150032 0x3d440f885b030e 0x27b208ac01f074a 0x3ee27e859f01f6)) (q (w 0x5bc0ba8b9b0f1d 0x6061fe859c82eb 0x103a0c2c7a70fb5 0x17441b2808b01a2) (w 0x7c21c885d05d6 0x29654280a4834b 0x9020dec01f149d 0x55438d416982d2)))))) (q (q (q (q (q (w 0x75e093882283a3 0x10e42e886cd0fcd 0x80e42082a883c3 0xedc103c1d70881) (w 0x11541a2885c844f 0x9b614f877084d7 0x155c17f8afd09d9 0x81c1cf81cb0886)) (q (w 0x22fc1d3828f0d72 0x8240eb881918fe 0x9e63d98c91044e 0x206214ec803053e) (w 0xa740eb8b8107f2 0x63c02f8250853b 0x31fc05880ab11da 0x2edc243427984f2))) (q (q (w 0xdf413c8ac31372 0x75c00483b3053a 0x20620ebc207044e 0x18f437b420788f6) (w 0x1dc40eb874904f3 0x564521880083af 0x75c14ec1530eaa 0x75e14f81d6855b)) (q (w 0x75c4a5858b0fcd 0x1eca0ebc227055a 0xa7439d829f041e 0x1e5c40a814e841f) (w 0x83c3b8801f1016 0x1dc440180ea844f 0xa7600f881481d7 0xab6121820902d1)))) (q (q (q (w 0x22d2113c2271045 0x240c157c8af094a 0x84413982b184a2 0x22ac51b42b381ca) (w 0x10745a0886905de 0x18a41698cd2857b 0x574401808d007e 0x70c3eb82bd0206)) (q (w 0x24ac00081a119c6 0x1dc4108800904a2 0x3941138801041e 0x7fc14780050172) (w 0x3aa01fc1d70566 0xfc129820f02ba 0x4ba01fc1ff10f6 0x22cc4ef858705c6))) (q (q (w 0x211c405882104d2 0x17ac347846f0bde 0xac205cc7e71382 0x22bc05580e59882) (w 0x98405c87eb03d2 0x11344e085eb0c66 0x84401f873b0fce 0x83c3b881d70fea)) (q (w 0x1eca01fc2271002 0x83c3b8803f03c2 0x11bc110812e807f 0xb84423868f0ad6) (w 0x20dc28985ef0bd6 0x187406d86cd13de 0x2ae41087b31016 0x11bc11082e7025d))))) (q (q (q (q (w 0x211c347856b0b0e 0x20dc0b485ef0bd6 0x7c2e140b9828e 0x40e00f85c681d7) (w 0x2a82097c01f0b91 0x7c3234147803e 0x78600f878282d3 0xae2110c01f0c91)) (q (w 0x7c2de4261803e 0xace00f85c08563 0x2c5215cc01f1725 0x7c63942bd803e) (w 0xb3600f855a857f 0x2be2068c01f01a1 0x7c5f542e3803e 0xbbe00f842485db))) (q (q (w 0xeaa190c01f0de5 0x7c0224329803e 0xde00f8036808b 0xc6206bc01f01ad) (w 0x7c1724319803e 0xd1600f847085cb 0x1ba1a8c01f0fd1 0x7c207406f803e)) (q (w 0x4e600f813886e7 0xa9a00fc01f0135 0xe1407c409b8c66 0xe0e105892481f3) (w 0x6240dc821704a1 0x22c43114189845a 0x3dc0d6828f03b6 0xb2c43f81510446)))) (q (q (q (w 0xfc41f3810d0a4a 0xd6430682c306be 0xe7c11c831d06ba 0x1cbc36480510286) (w 0x4a441186f90cea 0x25041ac40f78762 0xec418e805101ee 0x1d3c3a1829c81ef)) (q (w 0x2b6c15441ad8e06 0x184c10bc1490373 0x10e43a485d11082 0xeae3838758873b) (w 0xeb63b785dd0e31 0xc742ff80f7087d 0xebe083889281ef 0x29141d4879502cd))) (q (q (w 0x8c412884a70376 0xa7c2d284bd0456 0x220c1e788e70252 0x10fc017852b06ba) (w 0x17fc028831d01ee 0x36c28686cc81ef 0xc7400185be8253 0x5220b3c5ff00a2)) (q (w 0x8c62e880db137e 0x15141d4c39f087d 0x1dbc1448479010e 0x1d7c08289510412) (w 0x17fc096831d01ee 0x15dc30685a6810f 0x1adc492828f0402 0x4b40828087187a))))))) (q (q (q (q (q (q (w 0xc742ff805102ce 0x10e4118885a810f 0x59c0338105054a 0x21c07b85ff00a2) (w 0x4b41d8843e825b 0x2554449412d863a 0xe7c414812918ae 0xb0c0828009087e)) (q (w 0xc74033808706ba 0x17fc09680f700a2 0x4141d48128825b 0x19c043835d0586) (w 0x17fc028831d01ee 0xe1c4df87568253 0x1e9c2c987b68463 0x2c8409482310f56))) (q (q (w 0x1054251860d0e7a 0x21c096828909f2 0xd741ac806706be 0x41402b805102ce) (w 0x14618e80f70bfe 0x5f40288c91198d 0x51a02bc99500a2 0x1ba44c483fb07ea)) (q (w 0x1a3c1d3865f0c6e 0xac40f040878e5e 0x142c011813c81ef 0xc843a4402386f6) (w 0xb8419885b48253 0x15ac29e8240825b 0x5844ae413d84b6 0x190c2ab831482cf)))) (q (q (q (w 0x54c39d4231909e 0x189c11e885a8483 0x8242898142847b 0x1e41bb42898486) (w 0x984158866700d6 0x986223844906e6 0x15a18ac2b10b89 0xdee64e831d8636)) (q (w 0x13ea1c3c4831175 0xb240bc43a9985a 0xed610487b282f3 0x25a1ddc3f310b9) (w 0x221c12983f3096a 0x1cbc02785b7021a 0x88c17484c8812f 0x1a3c15482ab14a6))) (q (q (w 0xa642b842e98c66 0xd341968636877b 0xcb621c866106c2 0xdca0fcc1f90451) (w 0xacc2f042298562 0x69420381e0869b 0x10e42e8808b01a2 0x346166817e8117)) (q (w 0xd620f0c6b70ffd 0x172c11043bf86fa 0xf2e28788348787 0x23b40dc80430579) (w 0x1d24309872f0c66 0x241c485808a87a7 0x241a045c72f0d1e 0x41420843e581b6))))) (q (q (q (q (w 0x5a435784c687d3 0x5c00c81ce87db 0xad615a830a839f 0xc2e3c2801f0fe1) (w 0x2f0a135c26b103d 0xa4c15443f98526 0x103624180a48817 0x17bc05c884711e1)) (q (w 0xfaa05cc83b0236 0x211c2e68675027a 0x117409c8bf6827b 0x7360e682b08273) (w 0x64021833101e5 0x207c175867905c2 0x1fb421c845510b6 0x3d43c287ef0c1e))) (q (q (w 0x1f443be812c81e7 0x6413582eb10ba 0xfac42d881f0086 0x1f3c1f784390cf2) (w 0x6621c83630cf2 0x643e9826b0ff9 0x105c2fe837281eb 0x217433c86d105c2)) (q (w 0x1152096c43905d6 0xac207ac0f51872 0x12c0bc426b88c6 0x190c09180790292) (w 0x19d432f898906ca 0xbac42e80d90bea 0xd8c3a486f9074e 0x46c3f6404b8592)))) (q (q (q (w 0x30545d3814886c7 0x10e426585d10656 0x103e082862886cb 0x1a6a1c7c0db071d) (w 0x36409741d783ae 0x454195831901a6 0x132c2314413825a 0x46c20ac4390826)) (q (w 0x1e3c3f8890d1022 0x1ddc02587a4882f 0x107606d87ad01b6 0x10863e985b71025) (w 0x1be44c381750095 0x105e20b876c884b 0xdcc06980d904d5 0x20743cf83a511de))) (q (q (w 0xff449b883d0eea 0x4e2135c14307f6 0x1fd21b9c7f30f26 0x251a09cc7970272) (w 0x4e4032886b044a 0x11ec335810f02d2 0xcc437c898706e6 0x1fc2032c2eb10ba)) (q (w 0x107407a4225825a 0x10de1b8885c886b 0x107607a841d0841 0x7d60b8816f03e9) (w 0x1b6c209811107b1 0x30c21c84cb0f56 0x4461d2803d1266 0x36c366811506c5)))))) (q (q (q (q (q (w 0x24cc3f080c30222 0xe9421c803d0ba2 0x1c5e3411180ce 0x4563668304800f) (w 0x1eda182c3fd05dd 0x10f63d787ad05de 0x11162b38299181d 0xc3e06d830f0f49)) (q (w 0x1ea2224c8f1101d 0x1eb43bb874505ca 0x4540a1444d8f56 0x113e04083d8822b) (w 0x184c04081b90385 0x31220dcc7491082 0xcea228c28f1256 0x11663d4825b0fba))) (q (q (w 0x11763a480810641 0x24c2230c4130285 0x23440698c150186 0x1dc03e8143074a) (w 0x241c1ec84cb1266 0x118e08d8439007a 0x13a232c1b909ce 0xb340bf846784ce)) (q (w 0x1adc10582050526 0x1d241ec85d31452 0x1df40ee87db0faa 0x11ae0dc813f0fa2) (w 0xbfc2098bd106b1 0x1f841d28c150186 0x1a403b80710286 0xf41ec88eb1266)))) (q (q (q (w 0x11ac0dc811b0926 0xbfc3ca446f88ca 0xf644758069182a 0x11bc08d8143007a) (w 0x442232c46508d6 0x80c36f41118926 0x11ae2ab828f0a7e 0x12425180951111)) (q (w 0xe1424c88971482 0x11c65f4835a88df 0xaa422b82930721 0x190461643918206) (w 0xb3430b44738536 0x34c10f820d841a 0x241c1ec89250d6e 0x1df411c84a58286))) (q (q (w 0x10343ea813f03ba 0xcea206c1b908ca 0x10343d28baf0cf6 0x134454b440d8372) (w 0x12e628a8966894f 0x1ada25ec4830931 0x23bc3ff874d052a 0x7dc48844bf8236)) (q (w 0x1454530853512ce 0x2a620fbc4a7146e 0x9410f829304ce 0x72449286b70126) (w 0x782253c7530eb2 0xf74253844b052a 0x34c1ac82ff0876 0x1a403b807d11d6))))) (q (q (q (q (w 0xf6401e8907097e 0x129a0f0c1430236 0x1dc1ac82ff068e 0x36408d83d900d2) (w 0x11dc1f988c901a6 0xb0c0a1811b03c2 0x119420684bd03ee 0x224c0e483ac83c3)) (q (w 0xb041d6c92b051e 0xa6c488824914c2 0x7dc16981e1077a 0x103425e813f0236) (w 0xeb44a041e188ca 0x4fc08d81e10712 0x786232840d097a 0x7841d6c13f0541))) (q (q (w 0x124251813a83c3 0x1a62024c8971482 0x238c0c0828f0406 0x1fe43f6804906be) (w 0x4ee24c846f0093 0xd6c0c780691269 0x1e6422942038966 0x94430182010c7e)) (q (w 0x99c476818f033a 0x10360e4823904a6 0xb0c1f383a3009e 0xcc406080d90406) (w 0x9ac17587a701e6 0xc9439881630fda 0x1c4433c84cb0712 0x10e430985f50ba6)))) (q (q (q (w 0x1fcc3978749053a 0x4fc0a1813b0912 0x1fe43f787850926 0x4ee0dc81e10f9a) (w 0x30406c83c50819 0x9416183ef07ce 0xbac3d3833103ee 0x1cc40b187ed126e)) (q (w 0x1c4433c8389064a 0xa7421c872f0ba6 0x12f40a187f30e92 0x1fbc3c284930276) (w 0x6e40f087cd0ff2 0xda4018413b875a 0x724186803483c3 0x2f0c1a6865103ef))) (q (q (w 0xa4c30984130b8a 0x1f4134826304ce 0x241c3a4832b00ee 0x1f6c09482cb10fe) (w 0x113c3eb87d10efa 0xc3608d82390926 0x1f3a1f7c26307f1 0x46c18684138386)) (q (w 0x1fd40f087ec861b 0x4ec18687cd0ff2 0x1e7c06b87b6861b 0x10240d2443b901e) (w 0x202c30e82ad0116 0x4ec21d87b30f2e 0x6963d381428117 0x22e21d81e10115))))))))) (q (q (q (q (q (q (q (q (w 0xc340458baf0b71 0xab646287aa8117 0x1ea2045c30d0116 0x22c232c7f91186) (w 0x59c352408b861a 0x1d241ec88410b02 0x4ec22787d7027e 0x1b4a251c08b061b)) (q (w 0x312c2d384fd06da 0x1fd42c081c3051e 0x1cbc36487491082 0x22c251836d8f9a) (w 0xdd4443408b8276 0xf6403b846086eb 0x118608d83430926 0x128e407879f100a))) (q (q (w 0x20043cb880b08c1 0x7240b98bc2894f 0x98c14987e1124a 0x24cc638858108c6) (w 0x1d2401e88410c26 0x46c11c83430926 0x4ec25184a708c7 0xf0407044a38116)) (q (w 0xd6443287f301c3 0xd7c1b881c906b6 0x1a41338bc30b1a 0xa4409482cb0062) (w 0x210430985810526 0x22c24987490e5e 0x1fe43f787850472 0x128c3f6813b0fea)))) (q (q (q (w 0x208c0b088028783 0x1c7a251c13f07b2 0x160403882951036 0x118c3a483d91082) (w 0x4ec04583c10946 0x57c0f3873088c7 0x21042c082950e96 0x79e3fa87f90e92)) (q (w 0xf0609d83c108c6 0xa263d9861d0511 0xf0404583430221 0x1fb413287a88117) (w 0xf0404581118ff2 0x2d0c19e87448117 0x7fc2fa82950286 0x119404583c10e92))) (q (q (w 0x19ec483408b8782 0x90c0e187d68783 0xba429344638276 0x111c0b442e986d2) (w 0x113c3ed416982fe 0x19140fb82cc88cb 0x99c149817f0c02 0xb2c43f807704c6)) (q (w 0xf643a4832b0c26 0x1f443be81dd0f9e 0x124c09f8465089e 0xc43fc41f78472) (w 0x7de0fb87ed0d42 0x694232c67b0f6d 0x7dc156890706d2 0x1e92156c13b08c6))))) (q (q (q (q (w 0x118c0fb82ad0782 0x4ec0fb81110276 0xdb4186811188c6 0x1c32088c1110276) (w 0x13f417e41f782c6 0xa445e18481037e 0x18cc2c08c710526 0x17c42f58923116e)) (q (w 0x1c7a156c2390926 0xa543ac816118d6 0x217c57d828a85fb 0xbf4186c5810c66) (w 0x1cea17ec11b103a 0x23ec02980c107a2 0x15a448d883713be 0x50c67182c31146))) (q (q (w 0xd7430681a10982 0x23e443083a906be 0x1a6c18f8b2b128a 0xfc2418519143e) (w 0x129440c436d9002 0x8e43cb824306da 0xcac35f81d886db 0x20142408bc30562)) (q (w 0xb2c111880f0f3e 0x1d24309887f0526 0xa321d4c72f0d92 0x11c430a83a102e2) (w 0xff41af83710892 0x1d242e9832b0302 0xe8639786e70d1e 0xe843c487fb0629)))) (q (q (q (w 0x50c06983a904ce 0xa4c034807d00ee 0x21fc1ec89070446 0x8e4249811b0596) (w 0x444045813b06da 0x24943c980d0862b 0x123c291436d8c2a 0x34c1b683a1891a)) (q (w 0x99c14986c90286 0xe74397890704c6 0x46c17e82cb10fe 0x4ec18a805b0946) (w 0x219217ec2390116 0xdc41ad835901c2 0xa4c034835f06de 0xe74018826304ce))) (q (q (w 0x1fd43fc82cb10fe 0xc560e48bc281c3 0x160414982910596 0xea63a488410c26) (w 0x124c07083d18fe6 0x1fbc3c281110472 0x38609d82fd0fea 0xbf407081e70fd9)) (q (w 0x338c05c40e18276 0x20043d9861d0cf6 0x16c070813b1042 0xf043db40b98116) (w 0x26b20f3c0e10223 0x1cbc226837502ba 0x16c2f9887904b6 0x22c0f380b901c2)))))) (q (q (q (q (q (w 0xbf62dc87aa8173 0x80448d8847026d 0x2d0c289818f0bde 0x120c17e867b0fca) (w 0x79c05c81430236 0x2e6070808b00b6 0x20040a18ce30155 0x46c070808b0276)) (q (w 0x88407180448117 0xcac223837101a6 0x1ec447787a7120e 0x98c13387ad0eee) (w 0x2ae08d825b0be6 0x50c05583e505f9 0x2e4070808b0222 0xa5406980448117))) (q (q (w 0xd5c3d88745120e 0x98c13387ad0eee 0x1d12071c11b04b6 0xf041ab813787c2) (w 0x22c088814301c6 0x1fe2045c0e10172 0x22e070808b08b2 0x1c7a05cc95d0739)) (q (w 0x203c3cf80e1853a 0x44636482e881c7 0x216c04f85591589 0x172c17182b10442) (w 0x1dc14989330b8a 0x99c1b7837100fa 0x4a443f803d04c6 0x1f6c04fc2cb0062)))) (q (q (q (w 0x6e43eb87d10efa 0x1e2422e413b819a 0x4ec0f3c7cf0ff6 0xbf62c2808a85d3) (w 0x446319840b0221 0x7fc13486190d49 0x1f6c018845f009e 0x6e417e87d70f9e)) (q (w 0x86c1ef42fd85d2 0x86e028831b0a12 0x103a1b7c2fd0116 0x32f21efc06906be) (w 0x1a43ac844310fa 0x14418d81291486 0x22c402879f101e 0xf7c43e43e185fa))) (q (q (w 0xc6c0eb8443193a 0xd7c64b43df80a2 0xff41ef8031073a 0xbf41b783e10286) (w 0x49c3c543df8116 0xa54221887d0e9a 0x2004094887f00d2 0xdbc1ef87890ff6)) (q (w 0x22c17e80510636 0x4f606d813c824f 0x22c17e81270425 0x11a40b18c86824f) (w 0x38e0a187db01c6 0x57c39682690121 0x4fc16b89190e8e 0x24429c84768123))))) (q (q (q (q (w 0x49c0a180e30372 0x1c340b086a48123 0x1df43eb829d10fe 0x49c04881b90fa2) (w 0xb606d802c8123 0x38e04580910b09 0xe6c61b816116c5 0x42c17b822d0bb6)) (q (w 0x120c4f2879b08ee 0x4fc045812701c6 0x157c1c340e38122 0x42a116c82f0762) (w 0x1e6c160847705ee 0x8b6116848313ca 0x22c093809101c6 0x1cf44bf81888123))) (q (q (w 0xbc1bd8c9111ce 0x15c0d18b4d10de 0x36c0a240e38636 0xe1444d80e3067a) (w 0x3b41bf82d9020a 0x50c1bd80570886 0x49c048831b00a2 0x169202bc13f0116)) (q (w 0x274443983cf060e 0x24602b808b1132 0x38e08382950619 0x204088884d03e1) (w 0x1f6c402882115f6 0x27c3eb41278f3e 0x6e40a2c7d10efa 0x1fec31681288313)))) (q (q (q (w 0x4fc09381890f12 0x24604880570926 0x62619a8aeb1311 0x68e246848f13d9) (w 0x7c62f980db125d 0x13b408284fd0189 0x26541d982ff0882 0xe2410182d30582)) (q (w 0x2bec1a8871f018b 0x20743cf880f11ce 0x287c36387490c26 0xf44b880510912) (w 0xa1a16bc0570116 0x95c01b8293038a 0x27f43418117002e 0x174c0a1838f0d9a))) (q (q (w 0x1d2410485d10b9a 0xb5c3db84390df2 0x15c407879f103a 0xc8414b80d0850f) (w 0x18140ce40d183fe 0x67603e82cd057e 0x160c13382e707d9 0xe740ce81fe852f)) (q (w 0xb5e3728099033b 0x1d2430984930f26 0x99c2448a1f0472 0xe8c20642e784c6) (w 0x11541f380c101b2 0x9417382030586 0x14424484270926 0x19e43a485d30c26))))))) (q (q (q (q (q (q (w 0x98c0ce40c18872 0xcc4060419d84ce 0x1e9c299844906be 0x1cbc373868f07fa) (w 0x15c0488143050e 0x31438940c18116 0x184c47381c906a2 0x287c3c587fb0f12)) (q (w 0x122406087ff00a2 0xf44b887490116 0x2142060c0570122 0x155c35683bd05be) (w 0x16942fb8745179a 0xa3c14982951806 0x99c3bb84490a3e 0x9240ff80c584c6))) (q (q (w 0x124c01283510e12 0x1cbc37384490e92 0x50c1fe813d0eee 0x7c43d542038df2) (w 0xa1c06081430406 0x2bec1fc40c18122 0x7c6111880f0f3e 0x51c16183a307cd)) (q (w 0xd7c1b8844906b6 0x1e9c29983fd0b1a 0x19e439786e70d1e 0x1fec18a42038872) (w 0x1a410187ff0f12 0x7c41ce8293052a 0x75c165887f0446 0x109c2498239143e)))) (q (q (q (w 0x184c0a1808b00a2 0x122404880c10e92 0xb441f841f180ae 0x1044327839f07f6) (w 0x5c08282b90882 0x36c1c786cd13fa 0x17443cf88050f6e 0x1be42e684390cf2)) (q (w 0x109c52182028493 0x80c03481288407 0x112409e87770f66 0x1cbc37386f907fa) (w 0x17cc1048682827b 0x7c4124813d0f56 0x3040a186f90b9a 0x2441a1808b0926))) (q (q (w 0x2bec55d84ee8123 0x70c01e810512e2 0x15c3ed881d08f2 0xa6c3ac40c18116) (w 0x70c16d81071846 0x1f6c04880c113e2 0x30602b8493024e 0x13bc03486b51269)) (q (w 0x12c417f835b031e 0xb4c26783130702 0x4f6034839c824f 0x1c7c17f838906b2) (w 0x11e457d829d0126 0x15c40e879f101e 0x212450f86c6831f 0x195c27741f180a2))))) (q (q (q (q (w 0x223435e81170572 0x97c2c842038642 0x24a4019835f01d2 0xce5a684b505b2) (w 0x1a413e84ff0405 0x2d3425a80530066 0x22943638b8d0022 0x2084071875915f6)) (q (w 0x1440f88479031e 0x22c21380c10686 0x20143cf880f0122 0x1e32019c057103a) (w 0x18cc0838295047a 0x36c23440538e5e 0x1f6c019843a8183 0x3a602987b681c7))) (q (q (w 0x19bc1fd82d1072d 0x44c15c84110c9e 0x36c3668011020a 0x19e445281430d8e) (w 0x3a43ac84390ba2 0x1edc071834300a2 0x124c3cf88050066 0xce0458091084e)) (q (w 0x29c4071c6a50d6d 0x15c09f81b90faa 0xd7c0fc870c81d3 0x1df40c2877f053a) (w 0x190414d81b90fa2 0x3a6048814301d2 0x316c399803b0e25 0x190414d834f053a)))) (q (q (q (w 0x1d3401dc7fb0f12 0x3a43e781c3020e 0x3a601980910286 0x72443f83ef0595) (w 0x1df43ea87d70c26 0x124c0dc87490fa2 0x3a4019823900ae 0xb40a140e9875a)) (q (w 0x61623c8550805b 0xa7438c860705ad 0x8e402884930f26 0x216a0c7c7490c26) (w 0x504492420387d2 0x63c0ce817303ea 0x124c012826704c6 0x34c3a486130472))) (q (q (w 0xd7c224820302e7 0xff439787a70dce 0x63e045814300ae 0x1d340e4810716ad) (w 0x50c3a485d30076 0x3a40c780570ffe 0x16e201dc0910066 0x1d243098793033a)) (q (w 0x184c0ce804e8123 0x5bc0f740e98e92 0x2440e480e9031f 0x1b9c30980d30892) (w 0xff439787490406 0x22c02b84930286 0x2002019c0330472 0x1ffc3c487fb0752)))))) (q (q (q (q (q (w 0x124c01d803301d3 0x2f32019c23900ae 0x169c2d285170ace 0xce01983ac8077) (w 0x203c3cf845d0fb5 0x11a408f895c833b 0x39a08fc13f0296 0x25740a0808102c6)) (q (w 0x50c1a7811f042e 0x17443978633027e 0x6743a486130872 0x25ac39c411f8066) (w 0xf41438971069e 0xbfc47389c50286 0x225427e8057125a 0x22c019811f12fe))) (q (q (w 0x7d60b087528297 0x1474292862b13f1 0x21fc14785a709fa 0x52c0eb872f0d92) (w 0x22c028803311ce 0x47c02b8489143e 0x14c404a82a48297 0x181c0be82110aee)) (q (w 0x3b418889c502ca 0x5f211ec38500a2 0x8f44528473120a 0x58c015423d80a2) (w 0xc94393817302be 0x50c39786e70892 0x27c40f883f3070a 0x212450f818305b6)))) (q (q (q (w 0xcc02b85fb047a 0x47c028814b027e 0x278447e402b8116 0x57c0b0842305a6) (w 0x151c3b980b282e7 0x93c125806902ee 0x23f41ea860716a6 0x159c0b280bf05a6)) (q (w 0xc4452289c50582 0x17ec2bf817301da 0x1440198057092a 0x22c0a5811f027e) (w 0xae09f82a10056 0x3052019c1c301c5 0x1d4a02bc7ed18a6 0x1fcc3ff879305ca))) (q (q (w 0x1fcc30487d48117 0x24da059c4390ba2 0x174409f80f51076 0x30c11440bf8872) (w 0x1b441d2807705c2 0x21d421c867907b2 0x38e42e82eb0df2 0x1e143f8804b0f99)) (q (w 0x174409f826b01c6 0x21d43f084390996 0x2fc06980d90df2 0x15a05fc02b0286) (w 0x132c05980bf06c6 0x207202bc1430872 0x29402b40b386e6 0xeba02bc02b090e))))) (q (q (q (q (w 0x121c24c40bf852a 0xca07ac02b01db 0xce09f87d514e2 0x72423d89610c75) (w 0x21d40dc87d50fa6 0x3d44e8839f0df2 0x15e01580571132 0x24c27480350651)) (q (w 0xd648383d9002a 0xd641af826b10b9 0x132c4b8803505fe 0xf419580690ba2) (w 0x46c1ec843908f6 0x203c3fc8817103a 0x47e28f802b027e 0xc9c1ac835f0349))) (q (q (w 0x52e00189390cca 0xac08f80a9027a 0xd209ec0f500ae 0x5962748891066a) (w 0xd641c48c6b0e25 0x1a44b8816505fe 0x10e41ec803d0996 0x147c20187ed0ffe)) (q (w 0x126c214857882cb 0xd7c16188b913d2 0xd417f835906ba 0xcac4c3887512e2) (w 0x17a403486f9007a 0x1ea436d87b10d66 0x59408f813d0f5e 0x15c28f802b027e)))) (q (q (q (w 0xb408f403581ea 0xb601a80f500ae 0xb41b189510ffd 0x24a016c0f5006a) (w 0x6aa01ac81d15f6 0x1aac32982c3056a 0x11c15880eb06ba 0x52406c80d300d2)) (q (w 0xbfc0a18a7d10b6 0x203c21383430a3e 0x261c21c85d10f3e 0x207423d80350df2) (w 0x302a01ac02b102e 0xf9c39c839f02ba 0x50c16183fd064a 0x1c641c4808506b6))) (q (q (w 0x1e4c0548005053a 0x1cbc09f87b11012 0xd32075c4390cf2 0x6cc168411f8416) (w 0x114c0e283e7056e 0x1a142e2864f073e 0x41c17182b90882 0x13b209ec427020a)) (q (w 0xa4c26185c5039a 0x364069813d008a 0x94101826304ce 0xff429983310892) (w 0x147c0f181430f4e 0x1cbc373868f0686 0x4f607584390cf2 0x280c4ca80a90ef1)))))))) (q (q (q (q (q (q (w 0xbfc0a187a706be 0x50a09ec051027a 0x82412d81658d06 0xf42e68971027a) (w 0xb401a802b0df2 0xa1201ac05701ea 0x1b0c2834057820a 0xb340498293065e)) (q (w 0x34c0e486b7182e 0x1e243ff851f0286 0x52442d803d12e2 0x25c402b84390ba2) (w 0x1ffc37c803d10ea 0x3d401680350806 0x784121402d8056 0x51201ac13f03ba))) (q (q (w 0xb40ce80350386 0xd436587ce806b 0x3d621c85d1027e 0x540a180d306c9) (w 0x1fe441e811b07b2 0x10e42e8813f0f3e 0x290c0a3413d8686 0xdc42ac82ff0fbe)) (q (w 0x4e4112884f1406 0xff4299835f0662 0x2a40a187e10f4e 0x132c39786e70d1e) (w 0xd0c37c88750872 0xa44149842e8273 0xcac0a682cb156e 0x1ddc3d486db0f66)))) (q (q (q (w 0x1cbc36487af0f5a 0x4f409c88c30056 0x25e455b41398056 0x1cbc364887f027b) (w 0x4e440287fd1002 0x139c016802b01ea 0x121c0dd819c81eb 0x1f443be809e8273)) (q (w 0xdea04fc03106d2 0x4ea0a2c52106be 0xac07a84870376 0x61c0a081788277) (w 0x1104221839f05fe 0x5120b9c2c9020a 0xba418d84f509fa 0x200439784b70d92))) (q (q (w 0x121c09c813b0ffa 0x3d607a802d0056 0x1fe43fa850100c9 0x34c23d80e3182e) (w 0x105c13580f30166 0x400881430fc2 0x21d421c84cb0ba2 0x4fc01e89710df2)) (q (w 0xd0c015802d01ea 0x46c4a84035806a 0x1963fc881d0f6e 0x1dc0558269023d) (w 0x241c0e782cb1452 0x1ebc3bb87a90bd2 0x1d242e9813f0f62 0x3d401a80650512))))) (q (q (q (q (w 0x194461802d0056 0xaf201ac0f5006a 0x1dc28082910416 0x251c55b887f1452) (w 0x20143fe880107b2 0xd43f687ff0ff6 0x1be44c3872f0d92 0xb407a87490ba6)) (q (w 0x10940a140358056 0x1f5c405881319c6 0xb4015819d013e 0xa440e385f880cb) (w 0xb2c04984eb00ee 0x2bec094847b10fe 0x1e7c40b881d1042 0x27e37c8987101e))) (q (q (w 0x8fc0b584670985 0x10fc221839f020a 0x24c27582ff065e 0x204c40c8c7f08f6) (w 0x25c43a485d30f2e 0x1e3c18a40ab807a 0x2152059c811100e 0xb8c15881d90416)) (q (w 0x123c2e585c50d8a 0x2cc25b8ab71056 0xe742c6826700ee 0x21fc16582910526) (w 0x4008809f0156 0x261c39786c90472 0x25c43a486130df2 0xd0c213802b007a)))) (q (q (q (w 0x10fc1888a448003 0x15042a28557073e 0x20743db847b0412 0x4637c8875102e) (w 0x1eca04fc8c30f5d 0x173430e83b502ca 0x1dc2fc40ab8df2 0x38e0c980930522)) (q (w 0x315c0a68129156e 0x1ec43d686b3128e 0x20ac39783430d92 0x1be44c3809f096e) (w 0x4405582650056 0xb407a80650002 0x601a84270056 0x2adc0e480e310fd))) (q (q (w 0x79c1a1872f0d92 0x200402b89470292 0x1ffc3c488050ffa 0xd421380010806) (w 0x17444c3887512e2 0x3d421c86f9007a 0x23b2000c02b005a 0x1643ed4011857a)) (q (w 0x5844bf84770a9a 0x10e405f86610eb2 0x13d40df8b3b05fe 0x121c284894f1132) (w 0x13ac1798092805b 0x1b1437183c704fe 0x21d414882930b96 0x1660ff80358df2)))))) (q (q (q (q (w 0x1e7c4078065838e 0x205c40e847b0a3e 0x13c01686f9130e 0xac000803d12e2) (w 0x50c064806e805b 0x17140b0873f0e3e 0x13f429184bb02be 0xa4414987590b4e)) (q (w 0x1e7c407828f052a 0x174439786c910fe 0x11c081406f8872 0x216c0a48093002a) (w 0xf1c105828104fe 0xa4c2e5817f0dc6 0x21d421c85d10522 0x1bc41040ab8df2))) (q (q (w 0x40158817005a 0xf5c0af80bc805b 0x4134839d00e2 0x7fc016804f052a) (w 0x149c0ed82a28003 0x12dc1318267156e 0x58c14e8702805b 0x112037c7430e9e)) (q (w 0x216c313809d040a 0x8541918672817b 0x1c442d6890111c6 0x1b6c0548003053a) (w 0x312c28480f1088a 0x1cbc31987ef0f0a 0xa74042871081c7 0x1fbc3c280a90296)))) (w 0x38c0dc81dd0ff2 0x1fe446186db027e 0x858236 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16643940383),(3,69823804938906642385535142),(5,98967590600843),(6,1121528812863610958),(7,657604719695413264),(8,31133529438102815856803850),(9,370243832365260900545469454195252017635342),(12,67707446420896748088320022),(13,136903090692231),(14,119309226369078),(15,282281462117727569246540783638),(16,1121523315909451977),(17,132506923425997),(18,8120893496),(21,16644890655),(22,7464226349789387355821755966365730),(23,14161666199),(24,66528037576784),(25,1053955572971978783),(26,60150000983179944355988461608275083298),(27,2028377147069148342651212485705734),(28,1008923428546789520),(29,74962292993527333614665785),(30,416),(31,1080944732324888602),(32,136905372663886),(34,2170465433734391747183117999489042),(36,41210956511948514418632399835005403223),(37,2332732150294759442171193404440607),(38,1058466322915647630),(39,56),(40,14698537099),(41,3691241501),(42,70730646931633742852776140),(43,111838994743414111869878299),(44,7342529416892083051268122754744354),(45,1058472921126355058),(46,8855446074959027961910),(47,185),(48,136129065503743931046839593349617379590150),(49,9187564045975429062872),(50,492788352688504182581385981631179382005794),(51,1491030),(54,128108541304966),(55,1013395688333238300),(61,56630150881291),(65,29319698144469983294963734),(66,614091105752664519061574770715),(67,2028481147936829441297443048382492),(69,70730425570671316387528735),(71,157232243359761),(72,4746383460784295747222184942362642),(73,58830449360938),(75,5829680087381794480158),(77,27649343544),(79,126456051998822),(80,16711041113),(82,1085496717980942542),(83,1121528813870399654),(84,1035928528602734689),(85,2434173910989691553229270558195743),(86,1121528812863414350),(87,109412029908202684592807978),(89,747786514374778814253882572844),(90,616528899539132577154924429334),(91,132506252378321),(92,113260302041119),(93,1974445),(94,284758551490931207269289025562),(95,2818826269),(96,47834057859103),(97,203417369329699),(98,511825890805472156874676873483406568529974),(99,8265123229806808465504),(101,75264524646616315769307288),(102,1974507),(103,1121520566324584562),(104,1072086299085271230136675704850),(106,1396163716931960851),(107,450403397137612831),(111,503637843795665278203456599213087463374882),(112,9150233644883687784479),(114,616566683488942320714270294130),(115,10552465435253220302874),(116,8855491120845537673270),(117,40047740026386459559502259099951087647),(118,132506923614323),(119,13577312604388663763017),(123,247613398103517339262421909510),(124,1121522766153654479),(125,911199133290918865422435229775),(126,75264266356144645139005554),(128,72543814246064361359204406),(132,1121520566660702322),(133,1044962122311278798),(134,7584153680),(135,13208332681419567013961),(136,124523787147847334783213602),(138,7018421895296153359916521843056666),(140,8855256894081488846898),(144,8006805772276635861106),(145,2332724718724998253256490438705158),(146,12618117929806504124441),(147,72846303959899092554629162),(148,54977863344142),(149,120410818732179),(150,284757040333823350210204196942),(151,1841990940500246534),(152,62871780463817276441878662),(153,9187564043223227007144),(155,100066027569206),(158,1657391190909968445),(161,86),(163,30226576990133590396829724),(164,157232243359758),(165,41210956509472331776488739321202810977),(166,136355549462588),(167,1080987616164053008),(168,66528037511248),(179,1013423176460509199),(180,16617317571327355797035062049118683170),(182,80273610948643),(185,8080137822880460431387),(186,1612415116274950179),(189,98416089710726),(190,124804368777350),(191,14905419600110310195234),(192,1585333595798167632),(194,134152364900451),(196,7464753747913861870062463093432397),(198,75264524642104469267742834),(199,20267221027),(200,166031557738513),(202,75263639076774697095299240),(206,136353267253279),(207,1121528812863619241),(209,1657386792058101839),(210,8120967248),(211,86447051521472956963094615),(214,85771570896924),(215,9187564045975429071030),(217,517972787932512298),(219,127006882013353),(220,647199),(221,129207784661199),(222,2028456387322359838346022978994186),(225,5301854234),(227,1612345298024603689),(229,63779392602162),(232,1080951332280336400),(234,16711041137),(235,1080984316354281584),(236,200118431744043),(238,981897979068268571),(239,15772434605),(242,1666395641519816759),(243,123159127523359),(244,16711524466),(245,1116992773615460380),(246,62129655578684),(250,1053966017594474524),(251,1013423176124317712),(252,1085494517749325969),(254,111230030553349177599451166),(255,60),(257,986336702744485910),(259,8855491060922825105507),(262,282266651374322586111426314255),(263,16107430000),(264,100617327632498),(265,1058472920723611762),(267,1441317926207741966),(268,100066162573335),(269,132506923524303),(272,1837523629186318408),(275,16107970672),(278,71032915311551844334354546),(279,9187518993483393589420),(280,62480652945560966867165760774480781391),(282,136355281272947),(283,120410080534685),(285,132505379938449),(287,63229099917365),(288,1080951332280336408),(289,1080983764852793371),(291,335897),(294,66526963695641),(302,136905305702613),(304,1248977860183259209626200691690060969461014534),(310,131953677172766),(311,1121528813870252205),(314,70730646958599258543751206),(315,1121508469750571122),(316,15975961345003342397471),(317,136904298897592),(331,511804786775564539325184919369362681987129),(333,16174653597),(334,54977863344145),(339,21475328056),(340,2621500),(341,2621496),(342,5821633457888711671972511274008610),(343,9187518981388295790706),(344,1751918947952836614),(345,1769933346462318598),(348,1841990941372801030),(350,31133529438102815655477258),(351,6125535306748698934758688518455302),(354,100949475338879192359165966),(357,925752),(358,1823976542863245327),(359,12027664488512367419398),(365,124257096343666),(366,126458401448070),(370,3689785713935826280477),(373,6510313560),(374,1824007879146037254),(375,36574212409954727766007896),(380,131952066560054),(381,9187564043226314293421),(384,9187564043226381131891),(386,36574212409954727766007895),(389,569518308734706944349917405206),(391,581898014753630906328421752855),(396,15052993577442018517068),(398,129207314800774),(405,53332421484570),(406,53331616178190),(411,113813212414094),(413,30790016819222),(415,1058472916629209118),(416,75264635367613154807398598),(418,1010265461218782103424949542941),(419,29),(420,16376496189),(421,1504246261309063238),(426,2039922),(427,123707273224246),(433,1008926169741123611),(434,156547503022194906266844687028191852904454),(435,465522895143708307142464802077541291606022),(438,318523238965313010459976523900853256601615),(442,1855549574514221073),(444,1117025214175772877),(446,116562259992721),(449,63229099458579),(453,136905640812658),(454,1121528814138654798),(455,11437499287489516716063),(456,96718530131614827330748422),(457,123709286916241),(458,1121528814205804689),(460,12215279762),(462,253966),(464,24696987749),(467,424),(468,4169446101900291653666),(469,1116978479695863836),(470,1490975),(472,120410819158130),(474,1080963973845483571),(475,120410684416114),(476,1121523864255914168),(477,14563418192),(479,954876934013198478),(480,6107357215),(481,247613398103517349159771635746),(485,136904969920626),(488,579421829012150548744783708194),(489,31133529438102815856877586),(492,6107160590),(499,1540279456911474758),(501,1540279456911474710),(508,6125540270296214935485740306743330),(513,8634112177563386011744),(514,136351656902716),(520,986372986695770134),(521,1008919572671356954),(522,1282438506718238419706582565438009349387837466),(526,326709292092749578782299840785132305440799),(528,8855473096551423549528),(536,1121528264047124661),(538,313097000129772400314103021027011087491103),(539,62128917250121),(540,428),(542,614087779435304772844225495094),(548,206724829847640),(551,6107553823),(552,132504573853757),(555,21475827753),(557,1585333595798102089),(558,54980883267615),(560,571990864304212294311541489695),(562,1116992771199328279),(565,1103485820272918610),(567,1085496718316544207),(570,12322933991431280402446),(574,194620672491619),(575,194621209395299),(576,7464223873909382567510261274869794),(577,129208120270962),(578,15705358563),(579,15436898419),(580,15705333875),(588,16175161570),(590,16711876722),(592,9187564043223428407410),(598,1121523865665069209),(599,123155973406774),(604,16174915765),(606,132506923622514),(609,33853944681719847509622818),(610,123324084731801904668377107),(613,3514715),(619,1294391),(621,16711647346),(622,1085481323140030609),(625,9150670557827942711496),(626,1121525514999611506),(635,9187564043223495475352),(637,1058470170803470504),(641,614091105900292572028834799814),(642,269902968788123804504984715298),(653,71032878418059848691335303),(657,202317723697256),(663,1121520564110164082),(665,1585333595798208599),(669,11289920817006494769170),(676,134705409581170),(677,8855364996965891448886),(678,9150512881256066441231),(679,134155586912370),(680,134155586650226),(681,134154512908402),(682,124258908258418),(686,12987624847057982636112),(689,16712114290),(690,136905641074802),(692,16443416690),(697,9150593953743793422366),(703,131957100552306),(704,21475762236),(709,8855256894083166822423),(710,226506979418189),(711,1035942277397676171),(725,9187532506481231732850),(727,936857584748593167),(728,66528037625936),(731,62128917250127),(735,1035941727305842822),(738,14315123789751604543522),(741,15089887040847405711394),(742,3449143),(743,136355548889143),(744,3514655),(745,3547451),(746,1053962723623813234),(747,1121528809910419486),(750,32987429421073),(753,9150670554528199868616),(754,117276946786430853025415202),(757,3383583),(758,136351656951838),(761,1117015865104793657),(768,6125540270295956658545212006924322),(772,157236270325791),(773,1121528812863414441),(774,1067469673812541582),(776,287),(777,3547439),(780,927827844632526872),(781,12013895848),(783,9150666047629634240600),(784,3547447),(787,4026941466),(791,1612345298024710199),(794,129207314407563),(796,1013409981984587792),(797,517973337956999210),(798,1080977170870697999),(800,12147990642),(801,12618036865563303231567),(805,116010692018355),(810,80273610948709),(814,8855473096552094556231),(815,3481935),(816,3514703),(817,8486322015906839584791),(822,711649014735487006),(824,927841589400092687),(825,1062978718233239690),(828,3514711),(829,3691241495),(830,1008892638462214160),(831,846820507706706249576388157522),(832,1116979579207491614),(835,1035908187906162790),(836,9150670554527931367533),(842,1441288235905368170),(848,8855419053355559501905),(849,176478864892002),(850,113260167282749),(851,3481959),(852,7600878292671192621082),(856,1121520564311392370),(857,8634112154473641828406),(859,7181139994),(860,3481963),(861,925725),(864,166033168457770),(870,1288077325875011610),(872,12618090910408166268998),(874,1121524415823708348),(876,981868287690743863),(878,1121515066552057970),(882,1053922586415644778),(885,130306826412147),(886,127008157278374),(887,1099002568523808882),(888,75264524637605818181296335),(890,101716705247376),(892,420),(893,62129386938385),(903,166033437286455),(910,4026982425),(919,413),(926,1058466323519627468),(932,432),(936,1035951616198672408),(956,819735405792378934),(957,98968060395688),(959,927840490828922958),(960,1121528813870096557),(963,981864992377716826),(965,1008886590141939808),(968,16376537293),(973,1058472920589369458),(974,1044962122311057585),(976,136904365981810),(979,66526963753040),(986,1058466323251191922),(1006,981884780364947479),(1007,12765664862997775466527),(1008,203424281813093),(1009,573055446647536724749984978595671617896482),(1013,136903291977842),(1030,1058470171139219594),(1039,2080555022),(1041,16107405424),(1042,1639370194860736556),(1043,12322934001327489499206),(1046,119311240405195),(1050,16712040562),(1052,1121511768218574962),(1055,15839436914),(1057,9187564043225643262066),(1058,9187564043226247241842),(1060,1017933924591100018),(1066,3355787290),(1067,175938504933528),(1069,2080587798),(1070,6510280784),(1073,8855148803293056737310),(1075,75264487762128769931346074),(1078,1121528812259319953),(1080,16644489368),(1081,8634062631376522936435),(1082,3449203),(1083,8855419025868775497821),(1084,136351656902713),(1087,925756),(1089,120410751975539),(1090,20267753486),(1093,9187564036628237844594),(1097,4026875930),(1099,132506923630800),(1102,124259378307186),(1103,1080990366620844071),(1104,3514721),(1107,2621469),(1110,3416379),(1111,136904365719666),(1112,136905036890226),(1114,136904768422002),(1115,3481903),(1116,66526963794000),(1118,136905372819570),(1119,7181140018),(1120,136903694655641),(1121,991287),(1126,1121520566660661362),(1127,129206509478058),(1130,1121520564311597170),(1131,1017933374499733618),(1132,1117015865104736310),(1134,1121525515335155826),(1135,767614100285683726121861111835),(1136,1040445877024710791),(1137,16175161532),(1138,1121528813870252237),(1139,120410416455795),(1141,3416411),(1142,344102),(1143,436899747497435167),(1145,1121528813467664568),(1146,436899197472727065),(1147,136904768684146),(1149,1099007517198532722),(1155,6107160598),(1156,1121525511442636914),(1159,126454307012669),(1161,1121495274805854322),(1162,8633787858466026315806),(1163,1121528812595118194),(1166,132505111175335),(1169,3481969),(1170,7181058074),(1177,3416435),(1180,1085481323139809415),(1182,109416420787265219813277726),(1183,136349642858551),(1184,132505379938511),(1185,1058466322848465038),(1190,1121528814205788361),(1192,63229099696154),(1193,1085466478256726161),(1196,16376537323),(1198,113260302041103),(1203,1933493),(1208,3416427),(1211,1540205),(1215,132506252411087),(1217,16711852220),(1219,3449191),(1221,120410617405587),(1223,136904298930380),(1226,14698496147),(1231,136903694032953),(1232,827016490278240978391219650574),(1234,123709286916303),(1242,119310837670022),(1245,136905573990569),(1255,1999021),(1259,8855450584058294812829),(1261,1121528813870252208),(1262,827014676003959742973000204302),(1266,129207784661197),(1267,129207784562893),(1268,66526963761232),(1272,1085494518957400233),(1275,129758144512172),(1278,1288077325875011598),(1280,1010270902122921207444747485234),(1281,114363102478471),(1285,1585329197751697487),(1287,1288072926217846801),(1289,1121523315976634537),(1291,1121523315976364201),(1296,1121530463808970968),(1301,1058472370229600461),(1305,12618090908207934595091),(1308,100949475365906288218857546),(1310,1121528814205984976),(1311,1085487371528036553),(1313,794653),(1314,134156526633164),(1320,10552591572332040028266),(1325,2454453842596057850413397265711122),(1327,13758980284),(1332,10552519508140932333646),(1335,9187564036078280761520),(1336,927828395126538267),(1341,1121528264315732168),(1342,14698496027),(1343,14697455643),(1352,1288149354020069398),(1356,29922832695026112912244742),(1371,1657391190910009447),(1379,1044962122311057576),(1382,136905574121529),(1383,1657386792527921249),(1385,1121523315976560841),(1386,1044962122311344334),(1387,136903761952921),(1392,9187564043226314383566),(1393,136904768413877),(1399,15772000413),(1402,16376488141),(1403,1121528813870317752),(1405,136355146301483),(1406,16376103021),(1414,1035947225267167434),(1423,136905641001160),(1425,9187523510829668040857),(1426,136905037021384),(1432,113263121064075),(1433,1121528813870391501),(1448,12322888959833657655327),(1450,1121523315305160857),(1452,828760199112409238),(1455,1121530463137489065),(1456,936862535436583047),(1458,1504246261309030431),(1462,16711647413),(1465,157232243384334),(1466,86871620378763),(1467,1121528812930728141),(1471,8120967257),(1476,819742553892372496),(1482,13208337187767973437495),(1484,819754099772031030),(1488,119861331779730),(1495,1117005969499996217),(1501,166030081343529),(1513,129207784521866),(1516,1080962878159519856),(1518,13651108582384393183287),(1522,1396179110161997862),(1529,9187564043226247192749),(1530,132506923630768),(1538,1085482420772519966),(1540,1121531013564604623),(1541,986403777719533714),(1544,16711876789),(1546,12765664862997775466522),(1547,199018853261410),(1549,1080987615895617552),(1553,1116991675178483832),(1554,1058472370161959051),(1558,124806650757288),(1559,98967590600871),(1562,136903225057464),(1566,1040418382992457758),(1569,1053941280395296874),(1571,1035941176207327271),(1573,119857236664347),(1575,9187564043226314096808),(1579,128655074705451),(1581,1008905284121591904),(1583,119857371906075),(1587,1630433370859986986),(1592,21475762232),(1598,1008919572671356943),(1599,131957099724843),(1609,86445796872658867559522382),(1617,1058472371437559947),(1618,1121530463808970936),(1636,132507057684680),(1637,503637843795665278203456558679590902759458),(1638,4125801216374089959042716313193170709441216546),(1645,58829979639839),(1647,1360215740929785870),(1649,1117024664016519257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398494 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2143fa8b7f05dd 0x46c3fc87f10fde 0x58414e8710810b 0x1e143f7808506c6) (w 0x40158c4b0236 0x38e26e85e2810b 0x2d4438f87db0476 0x205c3cf880f053a)) (q (w 0xa6c61184390cc2 0xa4c1e940f18c82 0x2bec43f80f38522 0x28e43ed831b101e) (w 0x10e433082ff0226 0x20140b080e081eb 0x50c078882101ea 0x1d6417f84410762))) (q (q (w 0x203c3cf881714fa 0x50a070c107020a 0x11040a0839f07d6 0x18cc0828b7f042e) (w 0x10e433c85d10e5e 0x1ff2078c7490c26 0x1bc39040f58ea2 0x38c389406f8e9a)) (q (w 0x1f3c62d829d1282 0xa72071c7890ff6 0x57c38087350e4a 0xa6c071810382c2) (w 0x19845a8806f0c82 0xcea071c0f50872 0x3d62f987ab01b6 0x49422182ff01c5)))) (q (q (q (w 0x11041cf83b10286 0x414000802b01e2 0x38421c8679020e 0x38e0158001010a) (w 0xff42088141042d 0x174439786330286 0x3843a486130872 0xac0008085020a)) (q (w 0x1be083806e81e3 0x1ffc43f81c901e5 0x1fec0b987cf0636 0x110c08988010ffa) (w 0xac0378103020a 0x11041cf8143024a 0x3c421c8679020a 0xac000808501c2))) (q (q (w 0x5743ac406f81c6 0x1cfc0b1880505ca 0x216c14e80c90e3e 0x1fe43cf880f0286) (w 0xafc23f81c6810b 0xa44149869d057a 0x21fc1658077059a 0x261c3cf880f09ce)) (q (w 0x3863a486130df2 0x212071c67b10b5 0x274008408580de 0x249403b82910526) (w 0x1f440a481c90d6e 0x70c2e887d30faa 0x982078c43910b6 0x1f3c4778181021e))))) (q (q (q (q (w 0x52453480e702c6 0x1f4c3e687d10efa 0x17444c380d901a6 0x1be442d81c30d1e) (w 0x11e40a1872f0872 0x147c09f80f1014a 0x24e41af84e281e7 0x1c5a081c0a90302)) (q (w 0x43e3fe873702c6 0x225c2f182f10b5d 0x14243898385107e 0x49617884e2823f) (w 0x47c1c4889706b6 0x40e03485090206 0x6b208fc14b0151 0x1c040af81c9017e))) (q (q (w 0x14da05fc7130e32 0x2403688d712a6 0xde41ac83270006 0x47c05f83890a06) (w 0x1a4081848505b6 0x17440648149011e 0x1cbc21c885b0d1e 0xe09f80f30286)) (q (w 0x2364195845b06cd 0x58c16480790f56 0x198c3d687770f4a 0x1f7410c86cd0d52) (w 0x1cbc347813f0286 0x17440a480150cf2 0x4001885b0872 0x1ac1c8406d8056)))) (q (q (q (w 0x1424092889680d7 0x163c16f826081e7 0xde419385330302 0xd641ad87ab01e6) (w 0x1ac384838902c6 0x1b3406987ad0eee 0x1b40a187dd0432 0x17440a48069002a)) (q (w 0x10e442d86330d1e 0x4fc28f80030e5e 0xb2001c0010056 0x31c43e987d10efa) (w 0x4fc31e81c30b02 0xb639786c90c66 0x3c427386110292 0x1bc04280030056))) (q (q (w 0x39c03581f680db 0x43a078c7d10efa 0xd243134103827a 0x154c2a7820109e2) (w 0xf9c160839f0ad2 0x280c1ad82c305aa 0xff40c0835f1456 0x19e4397868f0286)) (q (w 0x206208fc0a90872 0x1124492809105de 0x235c06983fd0402 0x1408f84850286) (w 0x1b9c42d82390152 0x17440a480690e5e 0x214001806d0872 0x1b6037802b0002)))))) (q (q (q (q (q (w 0x20040d3806b1835 0x24609f87971016 0x244047810310fd 0x5439786c90c66) (w 0x5240a180d30192 0x24642d84390ba2 0x40e148829314b5 0x2cc1b6848f156d)) (q (w 0xb2c148829304ce 0x1b4048411f90fe 0x1bc04280030056 0xff421e87b280db) (w 0xc00081430d9a 0x10e42e8806f010a 0x18e2001c02b00da 0x3d43d6877700d6))) (q (q (w 0x50c10c86cd01a6 0x17440a480150006 0x1cbc21c885b0c66 0x214037813f00da) (w 0x15a45b085e28007 0x34415b845280db 0xcc4131826706ee 0x2dfc3d38533004a)) (q (w 0x4bc3e786690d16 0x50c07380d302c6 0x23c00a807712ba 0x1f6c3e8877d0292) (w 0x216c0e1868f0ba2 0x109c39784390e92 0x14ea042c51f027e 0xb3449286b70c2e)))) (q (q (q (w 0x3463cf881d0123 0x112449281030d6d 0x1b9c5bf80eb004a 0x17440a480d10e5e) (w 0x50c42d80d30872 0x5ea073c2390436 0x1b62aa854f00da 0xfcc16a897f0f15)) (q (w 0xe7c1d883e70bc6 0xe241ad82c300da 0x23c03480e7017e 0x174433c80c90292) (w 0x21240a1843910b6 0x214028821b090a 0x139c016819c80db 0xb621c85d10292))) (q (q (w 0x187c18c83031471 0x1e40b1812f100a 0x2074410854d0e7e 0x203c3cf88170fb6) (w 0x1c541818220810b 0xd7c1c9834b0e32 0xfcc20083f708ee 0x43c09782c90c86)) (q (w 0x5240ba8a0f00f2 0x1124177863c811f 0x1cbc3738b7f0842 0x302c118814e817f) (w 0x23c087839f07ba 0x52400a813f141e 0x15fc24280d30192 0x21405f8c7d01e2))))) (q (q (q (q (w 0x18cc01684851092 0x19e4330872f0dce 0x52400a86f9130e 0x34c06484390ba2) (w 0x216c09f806d0286 0x338c0a880e0805b 0xe7c28d83e70aba 0xd7c21f82c30f6a)) (q (w 0xc6c02689430b7e 0x10e433c872f0d1e 0x342042c14300d2 0x24440c408f8472) (w 0x214047811f0f2e 0x540a180d3005a 0x1b242e886130292 0x1cbc21c874910b6))) (q (q (w 0x4015823900da 0x3da016c00300de 0x19fc03c845b078a 0x1b6299813f175e) (w 0xa3c22884dd0075 0x1b402687b1008a 0xd7c198826304ce 0x23643d38533004a)) (q (w 0x1ac38481630f56 0x1b3406987ad0eee 0x19e434781430432 0x17440a4801500d2) (w 0x18cc232813f0872 0xb4037885b0e5e 0xe01580010006 0xc1403586390f55)))) (q (q (q (w 0x34c3d687b30eee 0x50c10c86cd0cc6 0x409f84650006 0x52400a872f0c66) (w 0xb442d84390ba2 0x225a000c06f0056 0x2bda001c509072a 0xbec57089db0dea)) (q (w 0x7ea015c4cd0216 0xb613789db123a 0x406684890055 0x4cc5718c4e8057) (w 0x42c266826f03f2 0x334244802b099a 0x1bb4090402b8002 0x276c472802d036a))) (q (q (w 0x133445a88f704de 0x168417a8cc8805b 0x158c47b802d0072 0x67c0c6402d899a) (w 0xee2a48b588073 0xb6000802b0059 0x4cc1c5805f0b29 0xac266826f03f2)) (q (w 0x26d2022c02d0002 0xd041178399000a 0x13342ca89cf0fd6 0x8ec2b28843079a) (w 0x4015802d008a 0x1824236812c800b 0x1a8421c85d111de 0x1be443a87e10926))))))) (q (q (q (q (q (q (w 0x18243f6402d8286 0x10e42e8802d0f9e 0x10541b2402d800a 0x2d9406187cd03ba) (w 0x4fc42e83e307ba 0x1be443a87e10cc2 0x174454880d301b2 0x124c0f381430872)) (q (w 0x9c42d5402d805a 0x19045d0891311f6 0x23bc43b849d03d2 0x46c2b1803f0286) (w 0x1d1c3208912807f 0x116477844b03d2 0x182466d82ad0ffd 0x1fec3e787ed1002))) (q (q (w 0xfc3fa404d8f12 0x2d7c2278044807f 0x1cbc08840458ac6 0x50c02287850f9a) (w 0x124c2ba804d007e 0x152c1e086a0807f 0xd8c07187aa808b 0x1141dd849c809b)) (q (w 0xfe01f8045809a 0xfa026c2570555 0x160008005005a 0x13c0e380350179) (w 0xf423d898712e2 0x1f443be87d50df2 0xb600085750fa6 0x147c052811b0386)))) (q (q (q (w 0x1214084403f890e 0xfc2b1849d12b2 0x13a01fc001000a 0x2943f9847b00ca) (w 0x1fbc3c2851f0aea 0x1fc437c8987090e 0x14000803d12e2 0x1e4413b4065807e)) (q (w 0xc2c064873104e6 0x1ae3e685630286 0x1b608b81130579 0x1401f806500d5) (w 0xb1c368403f8002 0x4bc11083190842 0x111c023801501a6 0x1f7c48383d90656))) (q (q (w 0x1f84061811b11de 0x1be433c84cb10ea 0x140a183a50872 0x11743e64047807e) (w 0x11c032c7850fde 0x23d456b872c808f 0x50c22783cb093a 0x22d2035c0470002)) (q (w 0xa3c13881ed096a 0x20d426d852f09fa 0x121446a844f0fae 0x216084849c80df) (w 0x4002806b00dd 0xfe0328047007e 0xfe01f83630825 0x1ea2023c4870149))))) (q (q (q (q (w 0x1e143f787cd01ae 0x30c03087a480cb 0x305420e83f501a6 0x50c3f083a501b6) (w 0x241c1ec811b002a 0x132c43a804700ca 0x1409f84390df2 0x22f40004015807e)) (q (w 0x2842db4047802a 0x54023804480c3 0x45200ac03f0002 0x10e426585d10236) (w 0x11600a803f00ca 0x5402284850109 0x1d32002c0050002 0xf6402980730cfa))) (q (q (w 0x1f3c3f687ab018e 0x1609f803f000a 0x158c0f48b5f0265 0x285c3bf40158942) (w 0x1bac4398aef09e2 0x16942d388830ade 0x160414786a51306 0x6e43eb872f0c66)) (q (w 0xfe00280010056 0x13ec18b879b0939 0x1162418a1711aa 0x9cc15780ff04a1) (w 0x17540f4841f0c36 0x12742b18b5f008a 0xaec52240478002 0x40228563008e)))) (q (q (q (w 0x1401f8001002a 0x11618c804a807f 0x10e433082c5103d 0xae44058044808f) (w 0x207c0a4804701b2 0x12e21c85d1065a 0x11409a8361010d 0x116164880b1046)) (q (w 0xda40d18345010d 0x1cbc364868f008a 0x1fc03c812f0592 0x19e41648a330096) (w 0x186453840458872 0x4fc40f81490192 0xa7438684390ba2 0x62025c77d0fa2))) (q (q (w 0x12641f9802d0282 0x1f4c24380010082 0x660a1804b0a3e 0x14fc0e5820b1531) (w 0x3bc56781230976 0x169c2d284fd0aae 0x163414782910526 0x4a443f807d00ee)) (q (w 0x21d400c87d70286 0x1df439786f90d92 0xfc0dc87d30fa2 0x6f418c80828033) (w 0x1fc08981410572 0x29fc4d0402d80f2 0x19842e880470292 0x9c445a40538872)))))) (q (q (q (q (q (w 0x245c14c84d90a5e 0x169424285d50d62 0x50c0298563117a 0x6401f80010102) (w 0x9c407e4053800a 0xa6c44589130836 0x121401988d50f42 0x6400088bd0082)) (q (w 0xce01f8053000a 0xcc3eb81d50001 0x660f3801900a6 0x1f4c02083f30869) (w 0xac0a181b9027e 0xda015c0010032 0x21fc08b807d0526 0x18cc02689510252))) (q (q (w 0x11e40c440338e5e 0xf6c42d802d0a7e 0x220c17f882707c6 0x2e644e785570ada) (w 0x11c5058b551182 0x1ecc2a5810107ea 0x1eb43bb801d00ba 0x1cbc364868f0f4a)) (q (w 0x1be443a84390cc2 0xcc3eb402d8286 0x4bc0608a010fa2 0x44c0b7801704aa) (w 0x10c104838f0676 0xb406d89fd0d9a 0x1be42e885cd10ea 0x15d424981430872)))) (q (q (q (w 0xac00c80050002 0x1e943bb8044802f 0x304623402d8f5e 0x17340a1802d071e) (w 0x1421380170df2 0xeb200bc02b0032 0xedc1cc402b8032 0xc3c24287a1115e)) (q (w 0x1e943bb8143003e 0x72a00fc4270f5e 0x102421b402d8aae 0x87c10681488067) (w 0x1adc42d85d1013a 0x50a01bc439124a 0xfe21c88a10a66 0x72c276855715f9))) (q (q (w 0xf44b8842b085a 0x8fc219828c808b 0x11e3a485d3040a 0x5fc15e82ed0705) (w 0x13bc2808309008e 0x1ddc3d686b30c76 0x66c0c9803d12e2 0x6943ba40538f5e)) (q (w 0x22bc32587a080bb 0x1ae32e862e80cb 0x3092037c95d19bd 0xe9405a40738112) (w 0x134c58f859680f3 0x1e616800680ff 0x20623c8bdd0905 0x17b2041c3ff00cd))))) (q (q (q (q (w 0x1d62043c0010472 0x13c49f8153068e 0xd6a043c8c3010e 0x37415f408981e6) (w 0x1b0412280d502e2 0x24613f808f8332 0xa4c047878f1995 0x13416582230412)) (q (w 0x184c397863310fe 0x1be443a87490c42 0x19c3f0820f011f 0x139c11c84870376) (w 0x21c37c88750aea 0x2740ea820e813b 0x150204ec08709ae 0x1f42050c4910916))) (q (q (w 0x23c2468807172a 0x261c2ba823900ce 0x37415840a58df2 0x179403d806701aa) (w 0x1f5c1da8be5048a 0x1e5c4058813113e 0x18843098239014a 0x1ac409407b8e92)) (q (w 0x139423c806703aa 0x139c11c809d00f6 0x1ae04386f9130e 0x158c57a898f0939) (w 0x23e047806680f7 0x2761a189e70719 0x8e1a180230719 0x1b0411182570121)))) (q (q (q (w 0x188430981ff009e 0x3b403540918e92 0x1ae0358087117a 0x95c12a82930fc5) (w 0x296165887f0df2 0x230c3cf880f1042 0x824035849309ce 0xb2c41040b5819a)) (q (w 0x1ac05a84830932 0xa4c2828480817b 0x1cbc0a686c90b1a 0x954410880f0f3e) (w 0x230c40280bd04ae 0x120c24c849309ce 0x2f611c806b016a 0x2f402d82130459))) (q (q (w 0x2d605a823900d6 0x166a05ecad71181 0x19ca03fcad700fe 0x143c18b85a70c6a) (w 0xa3c38e873a817f 0xb045ec8983017a 0x2b1c25a84d3159e 0x30639786c90472)) (q (w 0x30e26a8ad51425 0x2c940ef84fd0181 0x6ec0618ac709a6 0x30603580b50472) (w 0x1cb439d80fb12cd 0x1b2412982590b4a 0x1cf4104872f0232 0x30b42b780bd1822)))))))) (q (q (q (q (q (q (q (w 0x2fc060823900ce 0x462061c0b509ae 0x26ec2ca8ad704a6 0x21d410485410aae) (w 0x2d426a82390df2 0x6542ca40c780d6 0x150426985570b26 0x62c2888209164a)) (q (w 0x1be406388750186 0x2fc03380c108f2 0x2d403584d70472 0x2f42c58078817f) (w 0x12d42918bd90fea 0x1cbc3648239158e 0x12a40d883b880f3 0x1e2060c4d50956))) (q (q (w 0x143c06084fd0412 0x19c03580b513ee 0x1e605f81df0472 0x1fd405e86d90595) (w 0x11e40638081185a 0x2fc03c806b00ce 0x2d437c88750472 0x155c56682ca817b)) (q (w 0x82404085410fea 0x143c4b38c2d09aa 0x11e437c8875017a 0x1e405a806b00ce) (w 0x333205ec239017e 0x1fd43c282cb009a 0x124c27382090102 0x1be431988750fc2)))) (q (q (q (w 0x2d42ba806b0e5e 0x2f40e9823900ce 0x29203cc0bf00f2 0x1e243fd88010412) (w 0x15d424984e700f2 0x19ca03cc0b500d6 0x6dc41688e31662 0x15b46048af7186a)) (q (w 0xc2d086f503f6 0x2ec2848bf5112e 0x1ac05a8079099a 0x1be443a81e48007) (w 0x13ec18d800680f3 0x263c0608c11185e 0x11da003c9e503be 0x13ec259832306a6))) (q (q (w 0x304608800b185e 0x143c4fb400b931e 0x1e0ef80070016 0x30444b3850f131d) (w 0x155c03c400b985a 0x11e44c789bb00f3 0x1ac05a8003000e 0x143c03c85a08103)) (q (w 0xc00384790102 0x1c00580b500d6 0x2e001806b016a 0x2c23c8079139d) (w 0x1ac05a8003000e 0x13412a80de8007 0x2d2003c2cb10fe 0xc11c806b11ba))))) (q (q (q (q (w 0x33c40682c08007 0x81c40940098012 0x8e404788188017 0x1be443a82090142) (w 0x1202035c0031186 0x204c04f82cb12ee 0xa3c14882930e1e 0x1ac0e488bf031e)) (q (w 0x1cbc36482390412 0x29ea035c7490c26 0x5c40c7407991ce 0x215c0a981ea8103) (w 0xa54397863318e2 0x23e2e78239029a 0x1cbc31980071031 0x1be443a82090142))) (q (q (w 0x1e3a486130102 0xac4051802d0b45 0x12040cb804309fa 0x31c40f788850b8a) (w 0x1cbc3648633009a 0x20437c88750142 0x25440e487490c26 0x22fc1498291051e)) (q (w 0x20c120402d8412 0x219c3fa804505d6 0x10e082848915a6 0x10c3eb819103a1) (w 0xa5401688010eaa 0x7244a888bf051e 0x8e40478575000e 0x8243a486130926)))) (q (q (q (w 0xb6461802c8087 0x18cc11c86950b9e 0x55c3aa40458e5e 0x22fc016804d852a) (w 0x10c0228575000e 0x135c001806b0926 0x8ac5b640078412 0x8e4016c8af00ca)) (q (w 0x13f441a4043800e 0x25c40ea8819182e 0x10c23c8007007a 0x18cc0ac8856800f) (w 0x23c26b40438e5e 0x92003c003000e 0x8040c2404587fa 0xa3c27e88bf182e))) (q (q (w 0x13da032c5a50b42 0x1e7428a81b100fe 0x133425581af189e 0x122402f88b480d7) (w 0x19a035c4cd00d6 0x188411c8199071e 0x2a6401a40838e92 0x237c14981970f1e)) (q (w 0x249445f8113022e 0x15d404188110392 0x25c43a486210c26 0x21d410480a1007a) (w 0x24403340838df2 0x21d410480a10472 0x54c48740678df2 0x19c4088737117e)))))) (q (q (q (q (q (w 0x96412b80830bae 0xc104804f04aa 0x21c00380bb0a3e 0xc11c8485005a) (w 0xc11c806b010e 0x1e2001c087000e 0x11da003c48915a6 0xdd45c4406781f2)) (q (w 0x21e43a281590f56 0x534165872f052a 0xc3d987b70ebe 0x574431406b8002) (w 0x1a043a0815f0ed2 0x1db416585b1068e 0x1e600087710eea 0x13a035c06b053e))) (q (q (w 0x21e0af80838d02 0x229c3a0408f8002 0x43978633011e 0x1e9c1af8088811f) (w 0x23c3b487750286 0x168a044c00100d6 0x142414784870076 0x13c12981ff0932)) (q (w 0x2a404480270052 0x1dd4035808f0ed2 0x9e00080030ebe 0x280c17f868909d9) (w 0x24e40a187a706be 0x1da4054803d12e2 0x1d7c3ba806b011e 0x9c3b781c90006)))) (q (q (q (w 0x1a466f40298002 0x1d2430980270052 0x54c43840278002 0xa445387448053) (w 0x9c39786330006 0x762013c027053e 0x15ec291810d0666 0x1a7c362847d0a82)) (q (w 0x21d430085cb04fe 0xa4c13386c90c26 0x1cbc3a486f90522 0x2562014c87f0596) (w 0x1241d285a708d6 0x1264284821b08f2 0xcfc01487710286 0x124c3ad876b09ce))) (q (q (w 0x401387750006 0x1dc423780268093 0x1dac273833f0052 0x9c24987750eb6) (w 0x12602480010006 0xb2c309829107f1 0x7fa035c74910fe 0x124c022826307f2)) (q (w 0x184c0e4876b0eb6 0x1240a1876f0e92 0x43ba80270006 0x12404787688093) (w 0x1ddc01440498002 0x5a2044c0030f5a 0x70414882670662 0xb2c0198031007e))))) (q (q (q (q (w 0x84c3d4806b10fe 0x1ddc27384930112 0x1edc3d580030f5a 0xce01380030f66) (w 0xcc044c29f0091 0x238c23c846a8067 0x1ea41d2849912b2 0x12f400181430436)) (q (w 0xce0448033004e 0x4ac4ca8c670469 0x23843d480510ef2 0x50c4b8835f025a) (w 0x124c1a1803d10ba 0x9c5bf80490f5a 0x262a047c0030f6e 0x2460288779076e))) (q (q (w 0x1940128557052d 0x238404887a9088e 0x1b9c4b8835f0662 0xfc397803d10ba) (w 0x1eb43bb849300d6 0xc3db8b7f0092 0x315c3d88027011e 0x22401980030f56)) (q (w 0x9e00180e8804b 0xa7c01280430091 0x124c03540258092 0xd5c35d87448067) (w 0x12ec4128522807f 0x1dc15885c50d7e 0x1634148829300fa 0x1e1c43f81290132)))) (q (q (q (w 0x1b243ef87f10fea 0x1d2430980810e5e 0xa4c14183d28087 0x21fc60a80990522) (w 0x1dc43b687670cda 0x1f7c02187ec8093 0x24cc17f87e10092 0x328c01e8bd311d6)) (q (w 0x94150801b0286 0x10e24381bb09ce 0x2c32024c1d50049 0xc7441a808509e2) (w 0x1b741f9885d06be 0x12440088231212 0xa8421880430036 0x1f7c3984043804a))) (q (q (w 0x1fc12382ff0e46 0x13f44678ccb09f2 0x1ac24081bf04fe 0x1b2430987e10102) (w 0xa4c12988eb1266 0xf439787490522 0x15d4001887f0596 0x50c18e849309ce)) (q (w 0x1fe01282a10036 0x2004042c4610fe9 0x1fc3cb880b0ee2 0x94150801b063a) (w 0x5ec46b40898086 0x235400484fb063e 0x120c1098a1715a6 0xa8400d80430112))))))) (q (q (q (q (q (q (w 0x263c0334009804a 0x121c012800913ce 0x9403d80088087 0x1fc11340438086) (w 0xc72033c0090086 0x1ee01282a10036 0x10c03d806700b5 0xbc41dc40098012)) (q (w 0xefc1ad83110582 0x264008404386fa 0x1c6400787150392 0x1c403b80b30086) (w 0xa44149825300d2 0x21fc165839d0c26 0x6c0eb80030e92 0x2412e82a100a2))) (q (q (w 0x25dc49e400f804a 0x21fc0078971051e 0x6c0eb8009007a 0x3e02882a1004a) (w 0x1fcc1b282e1059d 0xa0c13a849f021a 0x5fc47684bb0392 0x193437c8987057a)) (q (w 0x1dc03e82cd0566 0x4639786c90742 0x44c42d80d30285 0xa4c00880b28087) (w 0x21fc165839d0446 0x1d2430983430006 0x2eec055828a8023 0x20640058243009e)))) (q (q (q (w 0x10c008880b18fe 0x1d2445686130102 0x240128575007a 0x131415e400b801e) (w 0x64c49983090b96 0xf404982230526 0x72402781ff11da 0x1db448a87670ede)) (q (w 0x15d4005875b0ed6 0x2e0078009004a 0x23b4148829300d9 0x195443f81c9006e) (w 0x75c372868702da 0x6c00180511092 0x2152008c485004a 0x8040ea8c7f0486))) (q (q (w 0x940088485115e 0x4600580090542 0x2c00881d50ee1 0x1c012400b804a) (w 0xe8423083d0800f 0x1cbc36484930006 0x4440580848023 0x2042498027000e)) (q (w 0x75a003c7490c26 0x206401b824300a2 0x184c04080070092 0x9400d80030e92) (w 0x1e15080090016 0x1faa008cba10939 0x1542013c211076e 0x144013817d02f6))))) (q (q (q (q (w 0x1dea013c5630036 0x2d7c3f5883903d2 0xea43b740378ac6 0x1c3ad876b0ee2) (w 0x24001800b0926 0x240fa8a50800f 0x2eec055400b800e 0x1d2430981c908f6)) (q (w 0x204059800b0087 0xa5414882930fc2 0xb2c49985d10c26 0xf421c874910fe) (w 0x942ba8003001e 0x297c1ac400b8012 0x4a403489a50582 0x94c1d0808104f6))) (q (q (w 0xb2c3648613051e 0x84397874910fe 0x2e00380250016 0x1e0058227000d) (w 0x158c2bf84850ddd 0x2c40f480e48017 0xdc466802f0022 0x2e2bf80270016)) (q (w 0x241508025000e 0x1ac249800e800f 0x1dc43b5875b0006 0x1c004876f0392) (w 0xaf41058544801f 0xc2402383a51266 0x50c01e88ed0a02 0x1db448a863b0366)))) (q (q (q (w 0x1dbc0e487710ed6 0x1c00787670012 0x1dac3ad8032801f 0x7243b88003001e) (w 0x2c00380090ede 0x1e00482a1004a 0x260128487013a 0x50c39c80c90405)) (q (w 0x21741af8b7715ae 0x1cda005c3f30ffe 0x80c17f80c90366 0x2ddc56b8143161a) (w 0x341f9885d06be 0x3e1a18025000e 0x13c02b80431125 0x1fec3c487fd0806))) (q (q (w 0x24cc00581c9001e 0x242ba803d12e2 0xd0c0128007001a 0x15425c8c428017) (w 0x22c1c4886d0536 0x34005880914a2 0x10e42e880070686 0x152007c009004a)) (q (w 0xfcc42e835f16ee 0xd0c0128007001a 0x13c02186b68023 0x1fec3c487fd06c6) (w 0x242ba800f0022 0x16a2005c00b004a 0x145c13787811812 0x12240538a17185e)))))) (q (q (q (q (q (w 0x3e2668ae30046 0x1c15080250016 0x9401180068017 0x121444e89168043) (w 0x340138a3f0042 0x1c01282a10686 0xa82013c00b0043 0x940038027002a)) (q (w 0x24010400b8016 0x25344738b248013 0x1c31d84fd0022 0x7243b68769004a) (w 0x8400580090ede 0x2400780148013 0x2600382a1004a 0x3c1a186f10159))) (q (q (w 0xb7409883368017 0xd0c0068a6f131e 0x1c004800b070a 0x3c01282a10036) (w 0x2e00380250542 0x2dd401d400d8042 0x9c40d08b5f011a 0x1834099809513e2)) (q (w 0x1284256898f0672 0xe451e89db108a 0x2c00684cd17e6 0xe1401282a10036) (w 0xf4a003c0070012 0xbfc60a8283023a 0xa4c0a1807317a6 0x10e40ff84cb0522)))) (q (q (q (w 0xc3d687af0f52 0xa7c24381bb000e 0x8dc3d44009800e 0x24c3a2805305fe) (w 0x315c3d8834711da 0x1c00187b30d66 0x3614f80068017 0xbe2004c0090016)) (q (w 0x2400380030092 0x233c36a859a8013 0x21fc0df8253051e 0x124c00e806b0596) (w 0x1ecc3d68777004a 0x2401288dd0006 0x1aa005c007053e 0x1ddc3d687b318ae))) (q (q (w 0x2c00484930006 0x92003c007053e 0x13f435140098046 0x94c41a8451054e) (w 0x11e42428127194a 0x10400e8563005a 0x1ec462b80250686 0x3400380090006)) (q (w 0xc01f87b2800f 0x1d7c00b87aa8013 0x1d7a005c0070006 0x3600380030056) (w 0x25a007c3c9028d 0x1d8c3b8876906d2 0x2e003800b0032 0x3600680070031))))) (q (q (q (q (w 0x1c3b1836900b9 0x4600687710ed2 0x1da400880610ee1 0x2c003800d0ec6) (w 0xb2c4cf810c8017 0x152c01887b7003a 0xa7c00187b3000e 0xa7c005400d8016)) (q (w 0xc00684ae8023 0xc43db400d8016 0x4400380030a96 0xc03087a4802b) (w 0xa7c00a800d000e 0x443d9400d8016 0x2c2578003001a 0x58c390400b8006))) (q (q (w 0x1c35281fe801b 0x26004800a8023 0x11dc160805f1869 0x1c4f2898f13ae) (w 0x25741ce806f0016 0x22dc243800b02c2 0x560038079074e 0x1a9414a845d0e81)) (q (w 0x208c040887f0742 0xe9c49188b7002a 0xd5403c4015800e 0x1c05c4015802a) (w 0x70c352887e8037 0x6c0b08c5f1046 0x5600a80070016 0x7f40f9849708e9)))) (q (q (q (w 0x1d040b0895d0e0a 0x1d8c3b8887f052a 0x22dc32f80150eda 0x1c00583a71246) (w 0x6e005815b002b 0x21fc16582950755 0x125c37d402182ae 0x1d423a81f3121e)) (q (w 0xa540ab87030022 0x197c0ff80150016 0x13400d83a7116e 0x4600a800b03fe) (w 0x1ac0e480291879 0x1dd43b5875b0926 0x8200ac0010006 0x4400a800b02b2))) (q (q (w 0x56004800104da 0x7cc4ae81610019 0x22dc00382470352 0x22c2006c2cb074e) (w 0x120427e800d1996 0xa5414981c904fe 0xe84035828f0522 0xc040887f0596)) (q (w 0x15d400884930016 0x21d41d388b71246 0x2414f80150df2 0x1d2413c87708017) (w 0x24005829f000e 0x40ae80828013 0x102420383c28017 0x15cc13182670526))))))))) (q (q (q (q (q (w 0x1dd4027832d03fe 0x1da41b5876b0eb6 0x1c382895d0ec6 0x400580870002) (w 0x2c1a387408017 0x5c00f40018002 0xc00c80050f56 0x177431c4005800e)) (q (w 0xc3a28295020e 0x9cc479400b82be 0x400284190016 0x14000400b8012) (w 0x324c0b3804a800b 0x6e421c85d1000e 0x50c002800b001b 0x22fc10e84c2800b))) (q (q (w 0x71c27780350606 0x245449e81c9009e 0x175c24c81d30ede 0x1d6c2ba80090a3e) (w 0x25c43b687630ed6 0x1c1d386a7007a 0x2e0028001090e 0x400481e90bad)) (q (w 0xaa002c0050016 0x94c04d400b800e 0xa545b98af70bd6 0xd5c3388745003a) (w 0x4600480070006 0x182c03185170265 0x13345718b33131e 0x14004800b0022)))) (q (q (q (w 0x340a140118002 0x211405b80390832 0x14000800b0022 0x3014137400b8012) (w 0x400280090bae 0x290c3a240018016 0x2bc17f87a9046e 0x1acc3d88c5709de)) (q (w 0x1ebc1d386b90932 0x2400187ab0f4a 0x414f8007090e 0x2e0668008800b) (w 0xd7c0fc80c50551 0x50c46c87a7008a 0x18cc37380050926 0xc3db87ab0e5e))) (q (q (w 0x16000829f0012 0x27a445c845b001d 0x18cc347832d114e 0x1c24397807506d6) (w 0x1eb43d587a50f6e 0x1414f80070006 0x2772002c001084e 0x1d41b5828f11c6)) (q (w 0x1d140aa87090552 0xe9c52186330cbe 0x1eac3d287a90e5e 0x2400080070006) (w 0x16000829f000a 0xc1ab8879026d 0x40028159053e 0x360a98000800b))))) (q (q (q (w 0x126435980590f61 0x1ae40068729048e 0x15d428f8487074e 0x2400287ad0eee) (w 0xc04099400d8006 0x8cc2668b551646 0xc00e8af71442 0x3426680cb0012)) (q (w 0xc00e8009000a 0x1d12002c001053e 0xa7c0028003068e 0x4c4f440058002) (w 0x64414881f3049a 0xaa403a845706d6 0x18cc3db87ad0e12 0x1d24309872f0bb2))) (q (q (w 0x1eac00387a502aa 0x1eaa003c0010006 0xc00387451486 0x40ac8404800f) (w 0x1c1ab8745052a 0xa7c00040078006 0x158c0324007800e 0x2c3d883a70d72)) (q (w 0xa7c0018005000e 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h24 h29 h32 h55 h59 h61 h80 h95 h96 h97 h107 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2398494 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4137,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1235,Z2231,Z3498⟩,⟨(R u23 Z320 23),(R u29 Z1453 29),Z2513,Z3737⟩,⟨(R u80 Z608 80),Z1854,Z2757,Z3895⟩,⟨(R u82 Z901 82),Z2043,Z3091,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4163,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1297 18),(R Z2272 u107 107),Z3579⟩,⟨(R u1 Z423 1),(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨Z645,Z1898,(R Z2880 u55 55),Z3918⟩,⟨Z952,Z2065,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4014⟩⟩,⟨⟨Z194,(R (R Z1364 u31 31) u59 59),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3632⟩,⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2657,Z3813⟩,⟨Z735,(R Z1955 u110 110),(R (R Z2934 u59 59) u61 61),Z3940⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2117,Z3319,Z4091⟩⟩,⟨⟨Z261,(R u32 Z1406 32),(R u63 Z2396 63),Z3686⟩,⟨Z534,(R u34 Z1800 34),(R Z2696 u114 114),Z3848⟩,⟨(R u80 Z818 80),Z2013,(R Z2991 u62 62),Z3967⟩,⟨(R u82 Z1109 82),Z2177,Z3424,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4143,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1248 29),Z2240,Z3536⟩,⟨Z341,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3745⟩,⟨Z622,Z1872,(R u126 Z2781 126),Z3901⟩,⟨(R u82 Z907 82),Z2047,(R Z3096 u59 59),Z3999⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1316 82),Z2281,Z3593⟩,⟨(R u65 Z443 65),(R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32),(R (R Z2641 u119 119) u123 123),Z3792⟩,⟨Z653,Z1905,Z2897,Z3923⟩,⟨(R u18 Z972 18),Z2080,(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4040⟩⟩,⟨⟨(R u1 Z211 1),(R u95 Z1372 95),Z2331,Z3641⟩,⟨Z519,Z1763,Z2671,Z3826⟩,⟨(R (R Z748 u16 16) u31 31),Z1976,Z2947,(R Z3950 u107 107)⟩,⟨(R u29 (R u23 Z1038 23) 29),(R u34 Z2128 34),Z3327,Z4099⟩⟩,⟨⟨Z300,(R u32 Z1413 32),(R u63 Z2402 63),Z3696⟩,⟨Z546,(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R (R u80 Z828 80) u96 96),Z2019,(R u126 Z2997 126),Z3972⟩,⟨(R u82 Z1120 82),Z2192,Z3451,(R Z4121 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4153,Z88,Z88⟩,Z1277,Z2262,Z3542⟩,⟨(R (R Z378 u16 16) u24 24),(R u32 (R u29 Z1501 29) 32),(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨(R u29 Z628 29),Z1880,(R u126 Z2788 126),Z3908⟩,⟨(R u23 Z922 23),Z2054,Z3117,Z4006⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1325 82),Z2291,Z3613⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨(R Z669 u93 93),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3930⟩,⟨(R u82 Z998 82),Z2096,(R u63 Z3269 63),Z4045⟩⟩,⟨⟨(R u65 Z231 65),(R Z1391 u123 123),Z2344,Z3661⟩,⟨Z524,Z1769,Z2680,Z3831⟩,⟨(R u95 (R u80 Z758 80) 95),(R Z1984 u55 55),(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨(R (R Z1070 u87 87) u93 93),(R u98 Z2152 98),Z3337,Z4106⟩⟩,⟨⟨(R u23 Z308 23),Z1429,(R Z2459 u16 16),Z3716⟩,⟨(R Z564 u107 107),(R u98 Z1828 98),Z2732,Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),Z2028,(R u126 Z3010 126),Z3977⟩,⟨(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R Z2196 u59 59),Z3464,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4158,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1287 u93 93),Z2268,Z3572⟩,⟨Z406,(R u126 Z1545 126),Z2610,Z3764⟩,⟨Z633,Z1887,Z2795,Z3913⟩,⟨(R u23 Z935 23),Z2059,(R Z3121 u123 123),Z4010⟩⟩,⟨⟨(R Z165 u2 2),Z1341,(R Z2300 u61 61),Z3617⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),Z2653,Z3806⟩,⟨(R Z692 u16 16),(R u98 Z1937 98),Z2912,Z3935⟩,⟨(R u82 Z1011 82),(R (R Z2111 u97 97) u107 107),(R u63 (R u32 Z3273 32) 63),Z4079⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1400 32),(R u63 Z2388 63),Z3680⟩,⟨Z530,Z1791,Z2690,Z3837⟩,⟨(R u80 Z810 80),(R (R Z2008 u111 111) u119 119),Z2968,Z3959⟩,⟨(R u18 Z1083 18),(R Z2166 u110 110),Z3392,Z4111⟩⟩,⟨⟨Z315,(R Z1441 u96 96),Z2488,Z3722⟩,⟨(R Z588 u16 16),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3883⟩,⟨(R u82 (R u65 Z862 65) 82),Z2039,Z3085,Z3984⟩,⟨Z1227,Z2227,Z3489,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u29 Z1236 29),Z2232,Z3500⟩,⟨Z330,(R u29 Z1455 29),Z2525,Z3739⟩,⟨Z615,Z1855,Z2763,Z3896⟩,⟨(R u82 Z902 82),Z2044,(R Z3092 u59 59),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4165,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1299 18),(R Z2273 u107 107),Z3582⟩,⟨(R u1 Z424 1),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),Z2623,Z3786⟩,⟨Z646,(R Z1900 u97 97),(R (R Z2881 u24 24) u55 55),Z3919⟩,⟨Z963,Z2067,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4036⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1366 u31 31) u59 59),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3633⟩,⟨Z513,Z1746,Z2664,Z3816⟩,⟨Z739,Z1958,(R (R Z2935 u59 59) u61 61),Z3941⟩,⟨(R u23 Z1027 23),(R u34 Z2119 34),Z3321,Z4093⟩⟩,⟨⟨Z262,(R u32 Z1407 32),(R u63 Z2398 63),Z3688⟩,⟨Z536,(R u34 Z1802 34),(R Z2697 u114 114),Z3849⟩,⟨(R u80 Z821 80),Z2014,(R u126 Z2992 126),Z3969⟩,⟨(R u82 Z1113 82),Z2179,Z3427,(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4145,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1254 29),Z2242,Z3538⟩,⟨Z344,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3749⟩,⟨(R u29 Z624 29),Z1874,Z2782,Z3904⟩,⟨(R u82 Z910 82),Z2051,Z3111,Z4000⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1319 82),Z2283,Z3594⟩,⟨(R u65 Z447 65),(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),(R (R Z2642 u119 119) u123 123),Z3793⟩,⟨Z657,(R u34 Z1906 34),Z2898,Z3926⟩,⟨(R u18 Z974 18),Z2083,(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4041⟩⟩,⟨⟨(R u1 Z212 1),(R u95 Z1378 95),Z2333,Z3642⟩,⟨Z520,Z1764,Z2673,Z3828⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1979 u55 55),Z2948,Z3951⟩,⟨(R u23 Z1039 23),(R u34 Z2134 34),Z3328,(R Z4103 u107 107)⟩⟩,⟨⟨Z302,Z1418,Z2435,Z3697⟩,⟨(R Z560 u107 107),(R u34 Z1814 34),(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R (R u80 Z829 80) u96 96),Z2020,(R u126 Z2998 126),Z3973⟩,⟨(R u82 Z1121 82),(R Z2193 u59 59),Z3460,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4154,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1282 u93 93),Z2265,Z3543⟩,⟨(R u80 Z384 80),(R u32 (R u29 Z1502 29) 32),Z2594,Z3761⟩,⟨(R u29 Z630 29),Z1881,Z2789,Z3909⟩,⟨(R u23 Z924 23),Z2055,(R (R Z3118 u123 123) u128 128),Z4007⟩⟩,⟨⟨Z139,(R u82 Z1329 82),Z2294,Z3614⟩,⟨Z455,(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨(R Z670 u93 93),(R u34 Z1917 34),(R Z2908 u119 119),Z3931⟩,⟨(R u82 Z1000 82),Z2097,(R u63 Z3270 63),Z4046⟩⟩,⟨⟨(R u65 Z232 65),Z1394,(R Z2354 u62 62),Z3665⟩,⟨Z525,Z1778,Z2681,Z3832⟩,⟨(R u80 Z804 80),Z1985,(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨Z1076,(R u98 Z2157 98),Z3339,Z4108⟩⟩,⟨⟨Z309,Z1430,(R Z2460 u16 16),Z3718⟩,⟨Z565,(R u98 Z1829 98),Z2736,Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),Z2029,(R Z3015 u114 114),Z3978⟩,⟨(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),Z2223,Z3465,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4159,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1288,Z2269,Z3575⟩,⟨(R u1 Z417 1),(R u126 Z1546 126),(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨(R u29 Z634 29),Z1892,(R u126 Z2799 126),Z3914⟩,⟨(R u23 Z936 23),Z2060,(R (R Z3122 u123 123) u128 128),Z4011⟩⟩,⟨⟨Z184,Z1343,(R Z2302 u61 61),Z3618⟩,⟨(R Z506 u66 66),(R u98 Z1735 98),Z2654,Z3808⟩,⟨(R u80 Z700 80),(R u98 Z1938 98),Z2920,Z3936⟩,⟨(R u82 Z1012 82),(R (R Z2112 u97 97) u107 107),(R u63 (R u32 Z3274 32) 63),(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1401 32),(R u63 Z2390 63),Z3682⟩,⟨Z531,(R (R Z1794 u97 97) u107 107),Z2691,Z3839⟩,⟨(R u80 Z812 80),(R (R Z2009 u111 111) u119 119),Z2969,Z3961⟩,⟨(R u18 Z1094 18),Z2172,Z3397,Z4112⟩⟩,⟨⟨(R u23 Z316 23),(R Z1443 u96 96),Z2499,Z3724⟩,⟨(R Z590 u16 16),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3884⟩,⟨(R u82 (R u65 Z864 65) 82),Z2040,Z3086,Z3991⟩,⟨(R (R Z1229 u87 87) u96 96),Z2228,Z3491,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4139,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1242 29),Z2233,Z3505⟩,⟨Z333,(R u29 Z1464 29),(R (R Z2537 u97 97) u114 114),Z3742⟩,⟨Z618,Z1866,(R Z2778 u62 62),Z3897⟩,⟨(R u82 Z903 82),Z2045,(R Z3093 u59 59),Z3997⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1303 18),(R Z2274 u107 107),Z3589⟩,⟨(R u65 Z440 65),(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2624,Z3787⟩,⟨Z648,(R Z1901 u97 97),(R (R Z2883 u24 24) u55 55),Z3920⟩,⟨(R Z964 u87 87),Z2076,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4038⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z516,Z1751,Z2665,Z3817⟩,⟨(R Z746 u16 16),Z1965,(R (R Z2938 u59 59) u61 61),Z3944⟩,⟨(R u29 Z1032 29),(R u34 Z2122 34),Z3323,Z4095⟩⟩,⟨⟨(R Z294 u66 66),(R u32 Z1411 32),(R u63 Z2399 63),Z3689⟩,⟨Z541,(R u34 Z1810 34),(R Z2699 u114 114),Z3854⟩,⟨(R (R u80 Z824 80) u96 96),Z2016,Z2994,(R Z3970 u107 107)⟩,⟨(R u82 Z1114 82),Z2185,Z3428,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1259,Z2249,Z3539⟩,⟨(R Z347 u87 87),(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨(R u29 Z626 29),Z1875,Z2783,Z3906⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2052,Z3112,Z4003⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1322 82),Z2285,Z3595⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R Z2643 u119 119),Z3794⟩,⟨Z659,(R u34 Z1910 34),Z2901,Z3928⟩,⟨(R u18 Z985 18),Z2086,(R u63 Z3235 63),Z4042⟩⟩,⟨⟨(R u65 Z226 65),(R u95 Z1379 95),Z2338,Z3644⟩,⟨Z521,Z1765,Z2678,Z3829⟩,⟨(R u95 (R u80 Z753 80) 95),(R Z1982 u55 55),Z2958,Z3952⟩,⟨(R u29 Z1043 29),(R u98 Z2145 98),Z3333,Z4104⟩⟩,⟨⟨(R u23 Z303 23),Z1424,Z2446,Z3704⟩,⟨(R Z561 u107 107),(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z3866⟩,⟨Z830,Z2021,(R u126 Z3003 126),Z3975⟩,⟨(R u23 Z1141 23),(R Z2194 u59 59),Z3462,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4155,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1283 u93 93),Z2266,Z3553⟩,⟨(R u80 Z387 80),(R u32 (R u29 Z1503 29) 32),Z2598,Z3762⟩,⟨Z631,Z1882,(R u126 Z2793 126),Z3910⟩,⟨Z926,Z2056,(R (R Z3119 u123 123) u128 128),Z4008⟩⟩,⟨⟨Z146,(R u82 Z1332 82),(R Z2297 u61 61),Z3615⟩,⟨Z460,(R u34 Z1719 34),Z2647,Z3803⟩,⟨Z671,(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),Z3932⟩,⟨(R u82 Z1007 82),Z2100,(R u63 (R u32 Z3271 32) 63),Z4047⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1395 32),(R Z2355 u62 62),Z3668⟩,⟨Z528,Z1779,Z2682,Z3833⟩,⟨(R u80 Z805 80),(R (R Z2005 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z3957⟩,⟨(R u18 Z1081 18),(R u98 Z2158 98),Z3341,Z4109⟩⟩,⟨⟨(R u23 Z310 23),Z1436,(R u80 Z2479 80),Z3719⟩,⟨Z568,(R u98 Z1836 98),(R (R Z2747 u119 119) u125 125),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,Z3071,Z3979⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2224,Z3467,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4160,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1290 18),(R Z2270 u107 107),Z3577⟩,⟨(R u1 Z420 1),(R (R Z1547 u93 93) u96 96),(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨(R u29 Z637 29),Z1893,(R Z2802 u114 114),Z3915⟩,⟨Z941,Z2063,(R Z3123 u128 128),Z4012⟩⟩,⟨⟨(R Z188 u66 66),Z1344,Z2320,Z3619⟩,⟨(R Z509 u66 66),(R u98 Z1736 98),Z2655,Z3809⟩,⟨(R Z722 u110 110),(R u98 Z1943 98),Z2922,Z3937⟩,⟨Z1021,(R (R Z2114 u97 97) u107 107),Z3317,Z4083⟩⟩,⟨⟨Z247,Z1403,(R u63 Z2392 63),Z3683⟩,⟨Z532,(R (R Z1796 u97 97) u107 107),Z2692,Z3840⟩,⟨(R u80 Z814 80),(R (R Z2010 u111 111) u119 119),Z2975,Z3962⟩,⟨(R u82 Z1103 82),Z2174,Z3399,(R Z4114 u107 107)⟩⟩,⟨⟨(R u23 Z317 23),(R Z1445 u96 96),Z2511,Z3726⟩,⟨(R u80 Z597 80),Z1850,Z2753,Z3885⟩,⟨(R u82 (R u65 Z866 65) 82),Z2041,Z3087,Z3993⟩,⟨(R (R Z1232 u87 87) u96 96),Z2229,Z3495,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u29 Z1247 29),Z2235,Z3506⟩,⟨Z335,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3743⟩,⟨(R u29 Z621 29),Z1867,(R Z2779 u62 62),Z3899⟩,⟨(R u82 Z906 82),Z2046,(R Z3094 u59 59),Z3998⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1306 18),Z2276,Z3591⟩,⟨(R u65 Z441 65),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2636,Z3789⟩,⟨Z651,(R Z1903 u97 97),(R (R Z2884 u24 24) u55 55),Z3921⟩,⟨(R Z966 u87 87),Z2077,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),(R Z4039 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1368 95),Z2330,Z3639⟩,⟨Z518,Z1754,Z2670,Z3823⟩,⟨(R (R Z747 u16 16) u31 31),Z1973,Z2946,Z3949⟩,⟨(R u29 (R u23 Z1037 23) 29),(R u34 Z2125 34),Z3325,Z4097⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1412 32),(R u63 Z2401 63),Z3690⟩,⟨Z544,(R u34 Z1811 34),Z2700,Z3858⟩,⟨(R (R u80 Z827 80) u96 96),Z2017,Z2995,Z3971⟩,⟨(R u82 Z1115 82),(R Z2191 u59 59),Z3434,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4149,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1265,Z2261,Z3540⟩,⟨(R (R Z377 u16 16) u24 24),Z1500,(R u34 (R u18 Z2560 18) 34),Z3758⟩,⟨Z627,Z1877,(R u126 Z2787 126),(R Z3907 u107 107)⟩,⟨Z917,Z2053,Z3113,Z4005⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1323 82),Z2289,Z3596⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3799⟩,⟨(R Z665 u93 93),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),(R Z3929 u107 107)⟩,⟨(R u82 Z997 82),Z2089,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4044⟩⟩,⟨⟨(R u65 Z227 65),(R u95 Z1384 95),Z2342,Z3651⟩,⟨Z522,Z1768,Z2679,Z3830⟩,⟨(R u95 (R u80 Z756 80) 95),(R Z1983 u55 55),(R (R Z2959 u123 123) u125 125),Z3953⟩,⟨Z1059,(R u98 Z2151 98),Z3335,Z4105⟩⟩,⟨⟨Z305,Z1428,(R Z2458 u16 16),Z3706⟩,⟨(R Z563 u107 107),(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,(R u126 Z3004 126),Z3976⟩,⟨(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R Z2195 u59 59),Z3463,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4156,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1286 u93 93),Z2267,Z3560⟩,⟨Z402,(R u32 Z1514 32),Z2604,Z3763⟩,⟨(R u29 Z632 29),Z1886,(R u126 Z2794 126),Z3912⟩,⟨(R u23 Z934 23),Z2057,(R (R Z3120 u123 123) u128 128),Z4009⟩⟩,⟨⟨Z159,(R u82 Z1334 82),(R Z2299 u61 61),Z3616⟩,⟨Z472,(R u34 Z1720 34),Z2652,Z3805⟩,⟨Z681,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z3934⟩,⟨(R u82 Z1009 82),Z2109,(R u63 Z3272 63),Z4048⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1399 32),(R u63 Z2385 63),Z3670⟩,⟨Z529,Z1782,Z2683,Z3835⟩,⟨(R u80 Z807 80),(R Z2006 u111 111),Z2965,Z3958⟩,⟨(R u18 Z1082 18),(R u98 Z2163 98),Z3357,Z4110⟩⟩,⟨⟨(R u23 Z314 23),Z1440,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3721⟩,⟨Z575,(R u98 Z1837 98),(R (R Z2748 u119 119) u125 125),Z3882⟩,⟨(R u82 (R u65 Z859 65) 82),Z2034,Z3083,Z3983⟩,⟨Z1224,Z2226,Z3488,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4162,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1293 18),(R Z2271 u107 107),Z3578⟩,⟨(R u1 Z421 1),(R u127 (R u95 Z1598 95) 127),(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R u29 Z638 29),Z1894,Z2859,Z3916⟩,⟨Z951,Z2064,(R u126 Z3221 126),Z4013⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1363 u31 31) u59 59),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3620⟩,⟨(R Z511 u66 66),(R u98 Z1739 98),Z2656,Z3810⟩,⟨Z724,(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61),Z3938⟩,⟨Z1023,(R (R Z2116 u97 97) u107 107),Z3318,Z4085⟩⟩,⟨⟨Z249,Z1404,(R u63 Z2394 63),Z3684⟩,⟨Z533,Z1799,Z2693,Z3841⟩,⟨(R u80 Z816 80),Z2011,(R Z2990 u62 62),Z3964⟩,⟨(R u82 Z1107 82),Z2175,Z3422,(R Z4115 u107 107)⟩⟩,⟨⟨Z318,(R u29 Z1452 29),Z2512,Z3735⟩,⟨(R u80 Z598 80),Z1852,Z2756,Z3886⟩,⟨(R u18 (R Z900 u2 2) 18),Z2042,Z3088,Z3994⟩,⟨(R (R Z1233 u87 87) u96 96),Z2230,Z3496,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
