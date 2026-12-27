import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2088325 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751783081) (lf 57731273252903) (lf 105562780467216)) (node (lf 114908697059465) (lf 100617327796375) (lf 13577380161131920359472) (lf 114908697059465)) (node (lf 85772310036618) (lf 35737953509409) (lf 16980549869) (lf 85772310036618)) (node (lf 1400875) (lf 16174948553) (lf 3342661) (lf 1400875))) (node (node (lf 13356032135) (lf 8855301943827497320592) (lf 136905372803303) (lf 131951865233436)) (node (lf 12013723795) (lf 66524816023577) (lf 1666395641519685682) (lf 12013723795)) (node (lf 1297054836503805968) (lf 1630279) (lf 3350935) (lf 1297054836503805968)) (node (lf 129205167055019) (lf 16443416787) (lf 3490139) (lf 129205167055019))) (node (node (lf 11476770955) (lf 133602810945683) (lf 1630362445917470794) (lf 102266795671606)) (node (lf 1237015) (lf 7084382990303170461848) (lf 13724936103172250435636) (lf 1237015)) (node (lf 1368103) (lf 15638012041) (lf 3309861) (lf 1368103)) (node (lf 15906250925) (lf 66526426865689) (lf 3285391) (lf 15906250925))) (node (node (lf 1171471) (lf 16443154611) (lf 139104127639757) (lf 136352327729216)) (node (lf 48932092911641) (lf 12550840477) (lf 13872528070710125199448) (lf 48932092911641)) (node (lf 819750800968704134) (lf 15906513101) (lf 3359035) (lf 819750800968704134)) (node (lf 1450033) (lf 16980353181) (lf 3187075) (lf 1450033)))) (node (node (node (lf 9799024774) (lf 132504104607919) (lf 1612345298024710182) (lf 136349106503696)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 132506789224625) (lf 7674566190327676371080)) (node (lf 10478164982626875818004) (lf 11806492703664302850080) (lf 3129472) (lf 10478164982626875818004)) (node (lf 32438747488267) (lf 1080978823225868432) (lf 3457359) (lf 32438747488267))) (node (node (lf 84122371432583) (lf 32439284441139) (lf 136904835915945) (lf 1425454)) (node (lf 14161436819) (lf 106115288719529) (lf 134156727894226) (lf 14161436819)) (node (lf 10805813401) (lf 6912794631) (lf 3547567) (lf 10805813401)) (node (lf 1053937981860438154) (lf 1098999269653364884) (lf 3514795) (lf 1053937981860438154))) (node (node (lf 13624270987) (lf 133603213598867) (lf 130307900137643) (lf 131953610063926)) (node (lf 3691175955) (lf 172627285393450) (lf 139104664576213) (lf 3691175955)) (node (lf 56628003266567) (lf 876619) (lf 3408175) (lf 56628003266567)) (node (lf 1433647) (lf 190221686226970) (lf 3482023) (lf 1433647))) (node (node (lf 3154255887) (lf 1482901) (lf 139104396091565) (lf 133056342933606)) (node (lf 828746454143238280) (lf 16980074653) (lf 136905641238713) (lf 828746454143238280)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 3506491) (lf 3825606697)) (node (lf 62125695688745) (lf 1712289) (lf 3359103) (lf 62125695688745)))) (node (node (node (lf 10134560903) (lf 132503030833297) (lf 127558852821158) (lf 102264782405656)) (node (lf 7674638256168252833928) (lf 35737953558553) (lf 132506722107568) (lf 7674638256168252833928)) (node (lf 10537361549) (lf 106115288670369) (lf 8658034801) (lf 10537361549)) (node (lf 10994736874783114616842) (lf 679955) (lf 3408215) (lf 10994736874783114616842))) (node (node (lf 110512261177481) (lf 63225878470707) (lf 132506789159081) (lf 1884262)) (node (lf 86321931657363) (lf 136901614297257) (lf 2007157) (lf 86321931657363)) (node (lf 10805780625) (lf 15436669062) (lf 3244315) (lf 10805780625)) (node (lf 7315234859) (lf 188022394601494) (lf 3359079) (lf 7315234859))) (node (node (lf 15944059559947) (lf 1089973376486105234) (lf 129207784521898) (lf 128655343566906)) (node (lf 83573018345606) (lf 12550824107) (lf 139104933028021) (lf 83573018345606)) (node (lf 127005338443943) (lf 1679437) (lf 3522863) (lf 127005338443943)) (node (lf 1360113478899384334) (lf 8389369933) (lf 3539315) (lf 1360113478899384334))) (node (node (lf 79174434898054) (lf 30239992635415) (lf 1135037413930401964) (lf 136355146301546)) (node (lf 1946378259) (lf 16980123821) (lf 16712007864) (lf 1946378259)) (node (lf 15637749927) (lf 183623408467982) (lf 3408193) (lf 15637749927)) (node (lf 35737416605713) (lf 194620672491619) (lf 3473791) (lf 35737416605713)))) (node (node (node (lf 11208351879) (lf 132504104607889) (lf 66528037642343) (lf 1277980)) (node (lf 10403094675) (lf 35737953542169) (lf 64329148424243) (lf 10403094675)) (node (lf 1318945) (lf 1679561) (lf 3187075) (lf 1318945)) (node (lf 102815948431499) (lf 1744981) (lf 3539287) (lf 102815948431499))) (node (node (lf 1812062219) (lf 102816619602099) (lf 1117020816129196200) (lf 2031736)) (node (lf 117108525703317) (lf 106115288604825) (lf 68727597867093) (lf 117108525703317)) (node (lf 1417385) (lf 15638012103) (lf 3293473) (lf 1417385)) (node (lf 11611234445) (lf 5973385241) (lf 3539303) (lf 11611234445))) (node (node (lf 95118293082253) (lf 7852204085) (lf 68727060930605) (lf 126456722931776)) (node (lf 1253401) (lf 12953542837) (lf 1135043461982617780) (lf 1253401)) (node (lf 100617059360903) (lf 14027432139) (lf 3424567) (lf 100617059360903)) (node (lf 96768768688294) (lf 16980353237) (lf 3252619) (lf 96768768688294))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 62129722499121) (lf 138554572243056)) (node (lf 3959644171) (lf 864793395117523100) (lf 1711438235534524524) (lf 3959644171)) (node (lf 12416524425) (lf 7583965201) (lf 3547567) (lf 12416524425)) (node (lf 62126769446929) (lf 15705358563) (lf 1179664) (lf 62126769446929))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 1612345848116297798) (lf 126453501706256)) (node (lf 114908697043081) (lf 101167352135846) (lf 132507057856721) (lf 114908697043081)) (node (lf 102264984453258) (lf 1441222253865271344) (lf 16980549853) (lf 102264984453258)) (node (lf 32438747504683) (lf 14027399313) (lf 3359055) (lf 32438747504683))) (node (node (lf 7305658333200028598407) (lf 8855301943827497287824) (lf 132506789404873) (lf 133051376877596)) (node (lf 14161207443) (lf 106115288719541) (lf 1666395090623021106) (lf 14161207443)) (node (lf 1297071879269613592) (lf 598087) (lf 3449251) (lf 1297071879269613592)) (node (lf 129204361715851) (lf 14295916693) (lf 3539291) (lf 129204361715851))) (node (node (lf 13624254603) (lf 102816619585683) (lf 1630362445917274154) (lf 105565330604086)) (node (lf 1677910035) (lf 9150449853405299277976) (lf 139104933028083) (lf 1677910035)) (node (lf 56628003282983) (lf 1044949476249747592) (lf 3326245) (lf 56628003282983)) (node (lf 1417357) (lf 6241738779) (lf 3375473) (lf 1417357))) (node (node (lf 1140973579) (lf 1515701) (lf 139104127639725) (lf 138551351017536)) (node (lf 6789122479188201341064) (lf 16980074677) (lf 13872528070710125199416) (lf 6789122479188201341064)) (node (lf 1035923583082487942) (lf 14027432077) (lf 3391803) (lf 1035923583082487942)) (node (lf 35737416622125) (lf 1135028616360984732) (lf 3375485) (lf 35737416622125)))) (node (node (node (lf 1543626759) (lf 132503030849681) (lf 128108608643239) (lf 138548129792016)) (node (lf 7674638247921714299016) (lf 1515577) (lf 132506990739664) (lf 7674638247921714299016)) (node (lf 10478164982626875817996) (lf 12953526449) (lf 8658067577) (lf 10478164982626875817996)) (node (lf 58827831894059) (lf 1728595) (lf 3490127) (lf 58827831894059))) (node (node (lf 110511187370119) (lf 63225610018867) (lf 128108608430249) (lf 1490998)) (node (lf 1220629) (lf 106115288719513) (lf 134156727894194) (lf 1220629)) (node (lf 10805813393) (lf 127007083520135) (lf 3383707) (lf 10805813393)) (node (lf 1053944578930204810) (lf 5973270551) (lf 3162467) (lf 1053944578930204810))) (node (node (lf 11476885643) (lf 837769598330101906) (lf 129758144512202) (lf 136351656640566)) (node (lf 3691175943) (lf 172627285393434) (lf 139104664576181) (lf 3691175943)) (node (lf 56628540137479) (lf 614411) (lf 3440943) (lf 56628540137479)) (node (lf 26941189316623) (lf 190221015138330) (lf 3539313) (lf 26941189316623))) (node (node (lf 3154239495) (lf 2007221) (lf 132507057627309) (lf 136354877866086)) (node (lf 828750302635278472) (lf 12953493661) (lf 16712106216) (lf 828750302635278472)) (node (lf 11879653543) (lf 183623811153990) (lf 3522875) (lf 11879653543)) (node (lf 35737416622097) (lf 14765654176) (lf 3383707) (lf 35737416622097)))) (node (node (node (lf 11208302727) (lf 106114751733905) (lf 127558852591782) (lf 105563317338136)) (node (lf 1204243) (lf 66524816023607) (lf 1085497268139327664) (lf 1204243)) (node (lf 121506572181645) (lf 106115221553312) (lf 8658034753) (lf 121506572181645)) (node (lf 102816082665643) (lf 133604958691475) (lf 3424599) (lf 102816082665643))) (node (node (lf 110512261243017) (lf 63225610002451) (lf 136904835670185) (lf 1917034)) (node (lf 99516071190675) (lf 136901614297241) (lf 68727597867123) (lf 99516071190675)) (node (lf 12953329817) (lf 1646665) (lf 3375389) (lf 12953329817)) (node (lf 7315267629) (lf 188022394503190) (lf 3424615) (lf 7315267629))) (node (node (lf 42333143965709) (lf 1482805) (lf 1941613) (lf 131953878499386)) (node (lf 100065759912082) (lf 12550824091) (lf 136905641074869) (lf 100065759912082)) (node (lf 100616656707719) (lf 6241755211) (lf 3162419) (lf 100616656707719)) (node (lf 1360112928808026126) (lf 6241755165) (lf 3277173) (lf 1360112928808026126))) (node (node (lf 95667176464522) (lf 1396146674501828646) (lf 1135039063399170220) (lf 138554169589866)) (node (lf 1946378251) (lf 16980123805) (lf 2072701) (lf 1946378251)) (node (lf 12416589993) (lf 1712209) (lf 3440961) (lf 12416589993)) (node (lf 62126769446957) (lf 194621209362531) (lf 3506559) (lf 62126769446957)))) (node (node (node (lf 13355835527) (lf 7084346957107568115856) (lf 66528037642313) (lf 100066027552796)) (node (lf 12013707411) (lf 66524816023605) (lf 63228563054643) (lf 12013707411)) (node (lf 35736342732825) (lf 1745097) (lf 3227907) (lf 35736342732825)) (node (lf 129205167038635) (lf 7852466261) (lf 3359067) (lf 129205167038635))) (node (node (lf 2885902347) (lf 100617462112403) (lf 1117024664621220008) (lf 2064508)) (node (lf 810733705035423890) (lf 136902151184553) (lf 68727597867061) (lf 810733705035423890)) (node (lf 1482921) (lf 13490512009) (lf 3326241) (lf 1482921)) (node (lf 15906218155) (lf 8120901705) (lf 3178857) (lf 15906218155))) (node (node (lf 112710479126669) (lf 12416622771) (lf 139104396091627) (lf 128655746220096)) (node (lf 31338296188951) (lf 12953542829) (lf 2039929) (lf 31338296188951)) (node (lf 127005875364007) (lf 14832738507) (lf 3473719) (lf 127005875364007)) (node (lf 96768768688270) (lf 14832803997) (lf 3375481) (lf 96768768688270))) (node (node (lf 26940249612303) (lf 101717107957927) (lf 13577380161132188991568) (lf 136355683172466)) (node (lf 10404224881745549475850) (lf 1135012671697354924) (lf 1711438235534524508) (lf 10404224881745549475850)) (node (lf 15637881001) (lf 16174948557) (lf 3178821) (lf 15637881001)) (node (lf 106114751783085) (lf 16242229475) (lf 95667175669776) (lf 106114751783085))))) (node (node (node (node (lf 1204359) (lf 132503030849705) (lf 1612345848116297766) (lf 131951059927056)) (node (lf 114910844559497) (lf 101167352135830) (lf 132507057856689) (lf 114910844559497)) (node (lf 1286173) (lf 1441222253865271328) (lf 16980484317) (lf 1286173)) (node (lf 58827026571307) (lf 132505178546321) (lf 3408207) (lf 58827026571307))) (node (node (lf 1122313) (lf 8855301943827363070096) (lf 132506789404841) (lf 136349911810076)) (node (lf 12013756563) (lf 101717107974297) (lf 134706483716275) (lf 12013756563)) (node (lf 88521223381137) (lf 843847) (lf 3482023) (lf 88521223381137)) (node (lf 129205167022219) (lf 16443482325) (lf 3178845) (lf 129205167022219))) (node (node (lf 10403045515) (lf 133603213631667) (lf 1630361895557480490) (lf 126456051843126)) (node (lf 1677910023) (lf 1531963) (lf 136905641320661) (lf 1677910023)) (node (lf 56628540153895) (lf 1663051) (lf 3244331) (lf 56628540153895)) (node (lf 1941677) (lf 190221686292554) (lf 3408241) (lf 1941677))) (node (node (lf 25839664226311) (lf 12416622741) (lf 130307900154029) (lf 128658296356966)) (node (lf 720660063086346376) (lf 12550774941) (lf 13872528070710125068344) (lf 720660063086346376)) (node (lf 1035927981128999046) (lf 15906611405) (lf 3440955) (lf 1035927981128999046)) (node (lf 62125695688749) (lf 1810641) (lf 3391869) (lf 62125695688749)))) (node (node (node (lf 79187223900077411688054791) (lf 106114751766673) (lf 128108608413863) (lf 1245208)) (node (lf 7674638256168252850316) (lf 35737953558581) (lf 132506990739632) (lf 7674638256168252850316)) (node (lf 10805813403) (lf 12953526433) (lf 8658067569) (lf 10805813403)) (node (lf 58827026554891) (lf 696403) (lf 3539279) (lf 58827026554891))) (node (node (lf 92919001391241) (lf 63225878454323) (lf 136905372803273) (lf 1523770)) (node (lf 15944596496403) (lf 136902151184567) (lf 134156727763122) (lf 15944596496403)) (node (lf 12953329821) (lf 15436677319) (lf 3522823) (lf 12953329821)) (node (lf 1417261) (lf 5570617367) (lf 3309923) (lf 1417261))) (node (node (lf 13624369291) (lf 1089973376620331187) (lf 129758144512170) (lf 138550679928886)) (node (lf 100615582834835) (lf 172627285327898) (lf 134706483601589) (lf 100615582834835)) (node (lf 100617059377319) (lf 129206375243915) (lf 3457327) (lf 100617059377319)) (node (lf 1360113478899417126) (lf 1810525) (lf 3391859) (lf 1360113478899417126))) (node (node (lf 96216999387275) (lf 16443154581) (lf 1135039063399416012) (lf 138553901154406)) (node (lf 828750302635262088) (lf 16980123829) (lf 136905574121656) (lf 828750302635262088)) (node (lf 12416524455) (lf 183623811153934) (lf 3350935) (lf 12416524455)) (node (lf 62126769446959) (lf 1859683) (lf 3408255) (lf 62126769446959)))) (node (node (node (lf 13355786375) (lf 132504104607913) (lf 127008761233574) (lf 128653061865496)) (node (lf 3422773267) (lf 31339772715033) (lf 1990771) (lf 3422773267)) (node (lf 14832345229) (lf 696397) (lf 8657969217) (lf 14832345229)) (node (lf 96218878664843) (lf 14228807826) (lf 3473751) (lf 96218878664843))) (node (node (lf 900812294115631238) (lf 63225878437907) (lf 1117024664621465800) (lf 1966192)) (node (lf 117108257235091) (lf 136902151184565) (lf 66528306159701) (lf 117108257235091)) (node (lf 12953329809) (lf 5973286983) (lf 3522845) (lf 12953329809)) (node (lf 11879686315) (lf 188021991850006) (lf 3457383) (lf 11879686315))) (node (node (lf 86321394720907) (lf 3825639475) (lf 68727060930667) (lf 136351925076026)) (node (lf 100065759912070) (lf 12550758555) (lf 1117027414004367540) (lf 100065759912070)) (node (lf 127005875314855) (lf 6241787981) (lf 3359031) (lf 127005875314855)) (node (lf 96218744414351) (lf 8389369885) (lf 3309941) (lf 96218744414351))) (node (node (lf 95667176464518) (lf 1396146674501828630) (lf 1974385) (lf 133057014022256)) (node (lf 3959660571) (lf 16980025501) (lf 68727329366109) (lf 3959660571)) (node (lf 11879653513) (lf 7583965261) (lf 3473729) (lf 11879653513)) (node (lf 35737416572945) (lf 194621209395299) (lf 3539327) (lf 35737416572945)))) (node (node (node (lf 11208417415) (lf 8855301943827497320616) (lf 66528037642281) (lf 105563585773596)) (node (lf 14161191059) (lf 35737953443865) (lf 1666395641519816786) (lf 14161191059)) (node (lf 35736342732817) (lf 1745101) (lf 3293443) (lf 35736342732817)) (node (lf 129204227498123) (lf 7852499029) (lf 3391835) (lf 129204227498123))) (node (node (lf 5033517067) (lf 133602945179827) (lf 1925227) (lf 105564793733166)) (node (lf 954862087250813074) (lf 136902151184537) (lf 13724918087124272185396) (lf 954862087250813074)) (node (lf 1482925) (lf 15638077641) (lf 3178789) (lf 1482925)) (node (lf 1450157) (lf 5973286937) (lf 3391851) (lf 1450157))) (node (node (lf 918828891648401546) (lf 1482931) (lf 132507057873101) (lf 131954281152576)) (node (lf 48930482233367) (lf 12953542813) (lf 66528306077753) (lf 48930482233367)) (node (lf 127005338427527) (lf 15906480331) (lf 3506487) (lf 127005338427527)) (node (lf 96768768655502) (lf 16980353229) (lf 3424633) (lf 96768768655502))) (node (node (lf 44532435656719) (lf 101717107957911) (lf 13577380161132188991536) (lf 138555109113976)) (node (lf 102814874558611) (lf 1135009372759752860) (lf 1711438235534458972) (lf 102814874558611)) (node (lf 15637749897) (lf 14027432081) (lf 3260741) (lf 15637749897)) (node (lf 97318524526737) (lf 16242262243) (lf 100065222246416) (lf 97318524526737))))) (node (node (node (node (lf 1204363) (lf 106114751783057) (lf 1612345848116068390) (lf 133050571571216)) (node (lf 6493974569610265067656) (lf 101167352037526) (lf 132507057660081) (lf 6493974569610265067656)) (node (lf 51129505521691) (lf 1441222253865205792) (lf 139104597410012) (lf 51129505521691)) (node (lf 58827831877675) (lf 16174948497) (lf 3440975) (lf 58827831877675))) (node (node (lf 13745036271623) (lf 1466419) (lf 136904835915977) (lf 138548935098396)) (node (lf 14161240211) (lf 136901614297269) (lf 134706483585203) (lf 14161240211)) (node (lf 106113677893785) (lf 581639) (lf 3514795) (lf 106113677893785)) (node (lf 837765199746654346) (lf 16443416725) (lf 3318163) (lf 837765199746654346))) (node (node (lf 11476787339) (lf 133602945163411) (lf 130307900334251) (lf 128655075131446)) (node (lf 3691192343) (lf 32439015923739) (lf 136905641320629) (lf 3691192343)) (node (lf 56628540203047) (lf 630859) (lf 3359023) (lf 56628540203047)) (node (lf 15906218125) (lf 190221686292506) (lf 3457393) (lf 15906218125))) (node (node (lf 1140973575) (lf 16443187381) (lf 139104396091597) (lf 131956831289446)) (node (lf 828750302635278484) (lf 16980074669) (lf 13872528070709319761976) (lf 828750302635278484)) (node (lf 1384489) (lf 15906480269) (lf 3473723) (lf 1384489)) (node (lf 35737416622121) (lf 1810593) (lf 3416479) (lf 35737416622121)))) (node (node (node (lf 9597689991) (lf 132504104607917) (lf 127558852821190) (lf 100065759117336)) (node (lf 7674638256168252850312) (lf 31339772813337) (lf 132506990543024) (lf 7674638256168252850312)) (node (lf 10537361557) (lf 12953460897) (lf 8658067521) (lf 10537361557)) (node (lf 58827831861259) (lf 942163) (lf 3359063) (lf 58827831861259))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 136905372803241) (lf 1572928)) (node (lf 46731190542357) (lf 101717107875993) (lf 133605831098546) (lf 46731190542357)) (node (lf 106113677861009) (lf 13423403142) (lf 3457297) (lf 106113677861009)) (node (lf 3288703019) (lf 188022394601542) (lf 3342691) (lf 3288703019))) (node (node (lf 13624500363) (lf 1089971177462849682) (lf 129758144315562) (lf 126456320278586)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 139104933028053) (lf 100615582834823)) (node (lf 96218610196615) (lf 13691871370) (lf 3506479) (lf 96218610196615)) (node (lf 1360113478899417102) (lf 8389369941) (lf 3424627) (lf 1360113478899417102))) (node (node (lf 96216999387271) (lf 1499191) (lf 1080994218401956012) (lf 131957099724906)) (node (lf 1269787) (lf 12953428125) (lf 16712106168) (lf 1269787)) (node (lf 11342766217) (lf 183623811121166) (lf 3375425) (lf 11342766217)) (node (lf 62125695688721) (lf 63229100089443) (lf 3441023) (lf 62125695688721)))) (node (node (node (lf 10134610055) (lf 132503030800529) (lf 1908841) (lf 136349643374616)) (node (lf 10134659219) (lf 66524279136281) (lf 64329148555347) (lf 10134659219)) (node (lf 8117288054694580748428) (lf 178126521466952) (lf 3162371) (lf 8117288054694580748428)) (node (lf 129204361732267) (lf 16242073746) (lf 3490135) (lf 129204361732267))) (node (node (lf 900812294652502150) (lf 11289920813158069854226) (lf 1080992019110232232) (lf 1982578)) (node (lf 99516339658901) (lf 136901614280857) (lf 68727329415253) (lf 99516339658901)) (node (lf 160532187676712) (lf 14027399367) (lf 3178785) (lf 160532187676712)) (node (lf 1417387) (lf 8120901717) (lf 3506535) (lf 1417387))) (node (node (lf 95117487743115) (lf 7852171315) (lf 68727060930637) (lf 138550948364346)) (node (lf 100065692762246) (lf 102816283967642) (lf 1135041812513849524) (lf 100065692762246)) (node (lf 127004935774343) (lf 7315628109) (lf 3408183) (lf 127004935774343)) (node (lf 792729753094504590) (lf 12839492372788570325020) (lf 3342709) (lf 792729753094504590))) (node (node (lf 95667109314694) (lf 1396146674501730326) (lf 62129722695729) (lf 136355548954736)) (node (lf 3959644179) (lf 16979959965) (lf 14020102025498824900700) (lf 3959644179)) (node (lf 15637815465) (lf 7583965257) (lf 3522881) (lf 15637815465)) (node (lf 62126769446953) (lf 133606435250403) (lf 85771570872336) (lf 62126769446953)))) (node (node (node (lf 13355901063) (lf 8855234388183685070992) (lf 13282160193960348811304) (lf 126454307012636)) (node (lf 10403111059) (lf 66524816023593) (lf 1666395641519816754) (lf 10403111059)) (node (lf 35736342700049) (lf 14228750536) (lf 3326211) (lf 35736342700049)) (node (lf 102816082649227) (lf 14832804051) (lf 3440987) (lf 102816082649227))) (node (node (lf 9597722763) (lf 133603213615283) (lf 59930564976683) (lf 131953073193006)) (node (lf 954862087519248530) (lf 136901614182553) (lf 13724936101522781667380) (lf 954862087519248530)) (node (lf 12081004712) (lf 14027399305) (lf 3227941) (lf 12081004712)) (node (lf 11879686285) (lf 8120901657) (lf 3457387) (lf 11879686285))) (node (node (lf 918828892453707914) (lf 12148170901) (lf 132507057873069) (lf 133053792796736)) (node (lf 48932092846103) (lf 16980123835) (lf 66527500640313) (lf 48932092846103)) (node (lf 127005875298439) (lf 14832771277) (lf 3522871) (lf 127005875298439)) (node (lf 96218677297294) (lf 14832738461) (lf 3449251) (lf 96218677297294))) (node (node (lf 82209907429036952849072136) (lf 101717107859607) (lf 13577380161132188794928) (lf 82209907429036952849072136)) (node (lf 102814874558603) (lf 1581121) (lf 139104664527069) (lf 102814874558603)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 3293509) (lf 8560118009301034123400)) (node (lf 132503030849709) (lf 1892455) (lf 102264245534736) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18f60f781f90c79 0x18f42fd81ed0c01 0x16c62f585b08bf7 0x152e2d985df0a95) (w 0x15da31ec5eb0add 0x177c2ee45778a52 0x103a33fc5730bbb 0x17ac2a3468187ee)) (q (w 0x1a1620c84e08d07 0x14ae29585e90a11 0x1582343c5eb0bd1 0x14942da45618bd6) (w 0xa12345c4090d13 0x176a346c28902da 0x1a3e28486878d0e 0x10ea2a3c63d0a8d))) (q (q (w 0x17ac2e1469182e2 0x1a4e28484810bd2 0x73234ac1a103bd 0x5641434697828e) (w 0x17cc2844699819e 0x142429485f48d37 0x18b40c581ce8d3b 0x924004469f8c52)) (q (w 0x14f42f085528d43 0x136211bc137046e 0x107423e455384ce 0x4c01b41e983d2) (w 0x76c024844e8d47 0x65c0ff845f0d4b 0x1aa612d824a8d4f 0x12b2355c45b0915)))) (q (q (q (w 0x10b427546ad8986 0x1ac614580ec8d5f 0xc4a359c5c90b11 0x16a42c546b5842a) (w 0x156235bc54f0b17 0x179c2b845238a46 0x3fc00445598bca 0x17ac2cd457181fa)) (q (w 0x15a629385688b37 0x168235cc5e70ac5 0x6f417e45698ad2 0x14842c046bb8626) (w 0x142235ec543062e 0x1a742af45ef8bde 0xf741ec831e8d3b 0x1b060ad81d88d7f))) (q (q (w 0x744361c5250a99 0x17ac2aa46c58aea 0x149e293855c8aab 0x163a2aec5df0b25) (w 0x164e2ed858f8bd6 0x14242a685c90be1 0x1542363c1d10a9b 0x6540ed45518a52)) (q (w 0x1b2e0ad82888d93 0x4fa366c5e70bc9 0x7ec09f46cf82e2 0x1b4e15c813e8da3) (w 0x148609b85210a85 0x1b422a1c4c309dd 0x131c36746d18402 0x762367c4ef09e2))))) (q (q (q (q (w 0x68422746d58342 0x1b661fb844c8daf 0x160a362c6c5060d 0x179c2ce45838bd6) (w 0x18e236dc5910bd7 0x1b7e31786dd8a26 0x13aa370c2bd01d9 0x109420946e38986)) (q (w 0xbc409f46e582a2 0x9ac0bb813e8dcf 0xc4c0de84ef09e2 0xa0a374c2ab0266) (w 0x177c2c346eb84ba 0x56c37586d08b0f 0x1bb60ad84128dd7 0x17a2377c15b03bd))) (q (q (w 0x17a628483070c7a 0x18ca31ec419080d 0x1bce31b86f187de 0x76a37ac25f017d) (w 0xcf421c46f7833e 0x77237cc48f091a 0x17ca37dc14d0402 0x14942e345f38b52)) (q (w 0xff237fc4810dfb 0x113a380c04d089e 0x11ca381c1b7038a 0x62c166470586c2) (w 0x1c260f583088e0f 0x21a2e7c5df0b9d 0x11c2385c041008e 0x1c36248848d06c2)))) (q (q (q (w 0x156427d470f82f6 0x155e2f385568ab3 0x4fa388c26305f9 0x15bc1824713836a) (w 0x1c5e2f085168e2b 0x1c6609b80010a7a 0x18e20c2c185031a 0x179c2e6418d8966)) (q (w 0x1c6e2b783068b9b 0x20c6c18d0c75 0x171228bc5190a2e 0x12cc25045198d9a) (w 0x1c760da81aa8b8b 0x185e14882930c2d 0x13f2294c5290ad5 0x51c204456b88a6))) (q (q (w 0x1c862b085e28e3f 0x1142391c5250ab5 0x1142392c04b009a 0x139a393c0470092) (w 0x14942ba47298832 0x116c28345258b8e 0x1cb6149862e8e57 0x159c2dfc5c90b7d)) (q (w 0x6dc0de81da8e5f 0x1cce0b581da8e63 0x13522dac7230b69 0xb2a391c50704d6) (w 0x62c22147358462 0x110c39782cc8e6f 0x1ce622985068e5f 0xb222dec5e70b79)))))) (q (q (q (q (q (w 0x105c201473b8a52 0x1ca61df87288e7b 0x18fe31f81eb0c09 0x18fa39fc1c903da) (w 0x115427e463f8bf6 0x1d0e14b86608e83 0x16ca3a2c45508fd 0x5dc21c45df8bbe)) (q (w 0x16723a3c48b091e 0x4e416145578aae 0x1d26227865a8b3b 0x13ac278826709ad) (w 0x1d361df84e48e97 0x88611181390441 0x88e20385b504ed 0x10da2dac4b109d5))) (q (q (w 0x1d3e27584ef02f6 0x5cc3a8c17709e1 0x110e2df84428ea7 0x58a3aac1c50e09) (w 0x1d5e144828502da 0x15ea3acc2630625 0x1c5e18b80010e2e 0x1c623adc25d0495)) (q (w 0x1362117c229045e 0xb741f1475d84d6 0xe0418f42dd85be 0x1d8612282888ebf) (w 0x4da3b1c24505ad 0x6f418946bd8d7a 0x1d9e29482ca8ecb 0x12a23b4c031063d)))) (q (q (q (w 0x5ec277476b874a 0x914257476d89d6 0x8ee11d82848edf 0x1a1e284868709c9) (w 0x17ac2f647718966 0x1dd628483c50ee7 0x8c41e3855704e9 0xd2c38b4557871e)) (q (w 0xcdc2094777868e 0x71409f4779867a 0x1df628783048ef7 0x128a3bfc36508e1) (w 0x1102163c445058e 0x1084248478188aa 0x17c62f885088f07 0x105c24847858b92))) (q (q (w 0xc24273878783c2 0xdec3af47898542 0x122c0e0877e8ebf 0x3c01b478b8922) (w 0x77a3c6c091011a 0x91425547338e66 0x4fc23184d88f1f 0x1a7634e82748f23)) (q (w 0x1622293c5270b2d 0x1e4e1b885898f0a 0x10423cac2bb027d 0x1e660aa8797884a) (w 0x14223cdc2130625 0x1e7e2f3879d8bda 0x17cc2cb47a18bca 0x6ec0d345f38a12))))) (q (q (q (q (w 0x54c15782868f47 0x17942f385ec8f4b 0x179e3d084f68bcb 0x13e22c0c581062d) (w 0xc741a745ed8bc6 0x11cc0ab87968f4f 0x120c2754797827e 0x165e2d485968f53)) (q (w 0x179628485e509f9 0x157a3d5c1a50d41 0xdcc23d455f8af2 0x1ebe15984ee8f5b) (w 0xa1a3d8c28b0625 0x13c23d9c021003e 0x1e142e347b58562 0x1a123c2c47b0b8f))) (q (q (w 0x740b147b78d1e 0xeba3dcc283050a 0x1a3c27347bb864a 0x16ac2f0857a8d1f) (w 0x1064201457b862e 0x1efe0b982868f7b 0xa123e0c2a90505 0xd1422847c38146)) (q (w 0x10440b684f08f8b 0x55420847c78852 0x8f425547c98852 0x146427b47cb898e) (w 0x84197451988f6 0x1f3e20787cd8822 0x1a4620786910829 0xb342b1c79f0ac5)))) (q (q (q (w 0x1f4621084ea8f3f 0x10da3e9c4c30a0d 0x1f5e27887d582e2 0x45a3ecc4b109f5) (w 0x15fc18b47db817a 0x12bc13084d88aff 0x10bc09f47dd8952 0x16862d485a08fbf)) (q (w 0x1134225804f069d 0x158e2b182ca8b53 0x141a2c3c5870b65 0x1f8626485b387b2) (w 0x1dce2848773078d 0xdaa3f1c6bf0a0d 0x6dc0d347e5864a 0x28400447e785a2))) (q (q (w 0x1fae210848a8fd3 0x1fb6142801d0505 0x1a8a3f7c2ad09dd 0x26c37a46a382de) (w 0x18fe17f863e8deb 0x1b82342c5110d09 0x33c3d246e18266 0x7a628881e88f4b)) (q (w 0x17a2375c30b0dd5 0x147400047f18a1e 0x147e28f80008a3b 0x32000c51b0001) (w 0x14f409b400d8a5a 0x14b629f81368a37 0xc5a09bc541026d 0x17d428443178afa))))))) (q (q (q (q (q (q (w 0x14be2e4852e8a13 0x3229ac5790a69 0x17842d5400d8af2 0x62ec80008a7b) (w 0xc5a296c5d90a59 0x169c29c43178b82 0x14762d3851c8a73 0x14ea29fc5a70afd)) (q (w 0x15b428f453b8ada 0x150628783028a3f 0x14fa025c04b0e01 0x92a2b6c3bb076e) (w 0x2a41ca457982be 0x15fe0db813e8afb 0x16122d3c3490fc9 0x3d416545858bd6))) (q (q (w 0x170600981628b57 0x1e722e4c3490795 0xd243ba45d98bd6 0x17d61b2848e8bc3) (w 0x1c061ca80a90955 0x1d5e00280a30ead 0x1dd616b81b70351 0x15ba3f2c007014e)) (q (w 0x178c27d47f38a56 0x171c23f47f58a56 0x1fe610a813e8fef 0x139627285930761) (w 0x1d1a2c9c20f0ff1 0xe7c3b547f988ce 0x12ac1d084ae8ed7 0x12440e084708ff7)))) (q (q (q (w 0x71423747fd8916 0x45a2d9c5b30fff 0x17641e448018082 0x1f42401c0f50bb3) (w 0x4ac1f54805898a 0x20260af8286900f 0x202e143817b0875 0xc22406c58906d9)) (q (w 0x19fc273480f8fe6 0xe2c256467f8612 0x11fa409c2271023 0x11542f2481586f2) (w 0x20662058282902f 0x10843c5481b89da 0x207622a87f68f17 0x139240fc16b0505))) (q (q (w 0xad43ca44e5818e 0x20863f983048f2b 0xf1a3d8c1e10f61 0x126627d85ab0932) (w 0x11ca411c4530895 0x209e22888258376 0x1392414c0190011 0xc8c3bb44e5852e)) (q (w 0x15661ea85589057 0x1af2416c2eb027d 0x87a22cc45908ae 0x4fa35ec313037a) (w 0x1ffc283482f84c6 0x20c626785068fff 0x13ba419c4210f9d 0x20de14588358962))))) (q (q (q (q (w 0x3d424c483989f6 0x1494240449987aa 0x2a43ab43098612 0x20ee2e7859e8eaf) (w 0x20f62d4835b0895 0x4fa41fc1bd027d 0x210e10b88418422 0x1074240816909c5)) (q (w 0x211e18c85a8908b 0xc9c1d9800b06e1 0x21261fb844a8017 0x13842738259097d) (w 0x213626584aa9097 0xd4e1aa835306d5 0xc4a1aac213027d 0xb40bf484f8432))) (q (q (w 0x105419c841090a3 0x21241ad85a890a7 0x974127485587ee 0x150242cc2d710af) (w 0xe5242dc1f7053e 0x1f9242ec34f000e 0x7dc18147e58152 0x12ec25c8459053e)) (q (w 0x11ca42fc4fd09f6 0x2186228844b0336 0x218e1ba845708f5 0x1ff618c84230ff9) (w 0xa0a432c4670e45 0x21a60a08867848a 0x3ac0768097017d 0x11441b28824812f)))) (q (q (q (w 0x15140c848258896 0x840b041918a5a 0x942296c411081e 0x1516144828704b6) (w 0xc4a435c42d063d 0xe943a5486d857a 0x1d2a437c4210fa2 0x122a438c31b085a)) (q (w 0x5cc09f487388ba 0x21de15f813e90eb 0x1d2a43cc2bd09e1 0x127243dc31b067a) (w 0x208a43ec5ef0b9e 0xa9c2774823868a 0x220613584d690ff 0x1f1a441c7c7027d))) (q (q (w 0xac409f488587da 0x222621487b4910f 0x135a445c17309e1 0x1aaa446c4370276) (w 0xbdc09f488f8ebe 0x224e1c787ba9123 0x224a439c75f10e5 0x131c43f45f38be6)) (q (w 0x2026067880890ff 0x224e263823f0959 0x1f4a44ac6890805 0x12a244bc31f08ce) (w 0x9143dc47018e02 0x226e26984ee9133 0x127425182570981 0x117c108848e84af)))))) (q (q (q (q (q (w 0x20c6418831e8983 0x227618f84610e45 0x4fa44fc4b309f5 0x228e17888a185da) (w 0x7ce0f981f70a41 0x12420fbc255046d 0x4c01a48a582e6 0x83c0e2848e914f)) (q (w 0x22ae29f85d49153 0x13c2432c31d10c9 0xec2456c429057e 0xe3c1d748af871e) (w 0x22ce20c84809163 0x1b6e1e286db0769 0x227245ac5690599 0x1344277489d8d7e))) (q (q (w 0x22e618884f0916f 0x13c211ac2350a2d 0xe9444048bb8576 0x9ac276488189de) (w 0x12ec25c8458917b 0x22fe07a83c68973 0x1a42460c83509f5 0x28c00448c387ee)) (q (w 0xa8432548c5803a 0x23260d082d6918f 0x114237fc4190dfd 0xd241e448cb87ee) (w 0x106c20e8458919b 0x23462928744919f 0x234e182825909f5 0x23560f181e70a35)))) (q (q (q (w 0x235e1ef83db063d 0x4da46cc2990609 0x7720f3c1e303ce 0xfb420748db80de) (w 0x1b5c24381da91bb 0x7fc0ed48df8342 0x77438e81de91c3 0x238e1a484448e3b)) (q (w 0x1144226835d069d 0x212e455884a91cb 0x22ae10982b90625 0x19fa473c2ef1059) (w 0x1e3233fc1ed0832 0x23a6048817d0682 0x209a475c17102c9 0x12aa413c84907ee))) (q (q (w 0x762476c23f098e 0xb6409f48ef82a2 0x123a479c2db11e3 0x70c02e48f5837a) (w 0x3d4383405d822e 0x1c1c390874091ef 0x1c860a081d08e0f 0x22363a5888d0e9d)) (q (w 0x23e609c81ff0df1 0x12bc25482610495 0x23f60cf885891f7 0x23460fc88d1060d) (w 0x123247fc15b050d 0x5c40b049018376 0xc1a481c40f082a 0x1e8c2254905823a))))) (q (q (q (q (w 0x50c38c47a388a2 0x8c425041438292 0x1c66229844e8293 0x732250c5cd0941) (w 0x8c413949078aa2 0x151e2a381cc9213 0x1db4131830d0581 0x714239490b89de)) (q (w 0x6400d8414921b 0x24460f58306921f 0x13aa38cc1810e31 0x2b408449138e7a) (w 0xfbc24f40ad81e2 0x2456216848a81e3 0x96c48bc2e7027d 0x2a4277876d0d52))) (q (q (w 0x246626184ab0952 0xd76226835d08a1 0x18ba48dc0690bf1 0xc941b7491d83da) (w 0x24861968022923f 0x74a491c3790901 0x51c363454d8a9a 0x249e22f844c924b)) (q (w 0xd3c001832f1205 0x24ae0e2844c9253 0x96c09f86a90336 0x12a4054876d09de) (w 0x2434226492d8956 0x1cec284492f86ba 0x7640db81aa8e77 0x76402288289263)))) (q (q (q (w 0xc94318482983b6 0x24d61bc85f89267 0x154a49bc193027d 0xb5a49cc4ab0ff6) (w 0x214c197493b836e 0x24fe1928658927b 0x7624a0c3f70821 0x10524a1c17302da)) (q (w 0x71428349458642 0x77c0cb871c928f 0x65c231844c9293 0x5cc0b681d69297) (w 0x25363af849083af 0xfca4a7c45b0919 0xdaa2d7c5210b5e 0x93c16b49518692))) (q (q (w 0x25561f7864492a7 0x21c047836300bd 0x25660b681dc92af 0x11424adc1a111c9) (w 0x12c4408495d8342 0xb644a1813e9023 0xc6c1f1495f85b6 0xaec18949618632)) (q (w 0x259622a863292c7 0x259e0ec81a10e19 0x25a6487815d03b9 0x220a7c14f11b5) (w 0xc7a037c06f00da 0x7724b5c37d0706 0x4fa4b6c017003a 0x25b43f4496f8376)))))))) (q (q (q (q (q (q (q (w 0x25c614382830fd3 0x8144b9c1ff027d 0x135c18d87d692eb 0xc8446e47d789de) (w 0x6ec0e081d891bb 0x77402381aa92ef 0x5b409c894312f3 0x106423e497b82e6)) (q (w 0xbc072497d83da 0xc6c3af87fc92ff 0x260e135872a9303 0x24124c2c4210919) (w 0x141c26786df0fe6 0x17e40f586bf0ebe 0xbc431782f70c32 0x7623f9c4690702))) (q (q (w 0x12340db89270816 0x1d7c26788f9037a 0x18a41c086bf0a0e 0x20324c3c4690fe6) (w 0x1840ed49898692 0x261c4c5c6331312 0x1d7c28384cf0dbe 0xbc40db83730d7e)) (q (w 0xe040de87f30c52 0x1db236fc38708d2 0x10bc0b9894d099e 0x13ba3f9c42f09e2) (w 0x4fc4c3c4d104c6 0x18c23f9c7f3131b 0xe1418f498f8de6 0x161e2c38402870b)))) (q (q (q (w 0x1e1628684550f09 0x4fc0d381511279 0x9040db804f07ee 0x20fc2474991800a) (w 0x132c125880b084a 0xd642be87dd0e02 0x84224834f063a 0x2419587cf003e)) (q (w 0xb441fb804f1322 0xcbc00283948afb 0x12bc3fd88471017 0x15f61fb84490afa) (w 0x1f7235bc6b703a1 0xc6c42e84a90a02 0xfdc2be835d089a 0x264e001832e9323))) (q (q (w 0x15f41ae8991069e 0x11843ee457d87ee 0x26461fb831f1016 0x121411f81dd034d) (w 0x21240dd88270f2e 0x1fec18e890f08a2 0xdd4425479787ee 0x1bf42ed847b06ee)) (q (w 0xefc1d785950b1e 0xe2c1d180e90c1a 0x10ec254851102f6 0x13cc22d84c90c6a) (w 0x7c4c883990f2e 0xcbc20b840d002a 0xfdc24a89930f9e 0x212422986390642))))) (q (q (q (q (w 0x784045440d8afa 0x74e0e981cd1236 0xdbc1bc84910c69 0x163e04585f91236) (w 0x132c31d850b0be1 0x4fc296823d0956 0x1b0c2c5858f02d6 0x10431481d30a9e)) (q (w 0x18e419087270346 0x11440c088490376 0xcec19c83370afa 0xfdc20688530282) (w 0x74e1df84e48083 0x231404e80e90c1a 0x1e8c12484af0716 0x5b40aa81510c56))) (q (q (w 0x132c31a813f0a22 0x114442481bb08b6 0x18aa19cc4b107ee 0x18341df84e5050a) (w 0x2a4462809d01d2 0x1f742a9850b0716 0x1c0425883390c76 0xcec42980410012)) (q (w 0x15f4206831b0656 0x220a020c3f70c72 0x217442484510376 0x131c26283f70632) (w 0x104262880b0082 0x5443d581a68673 0x4fc21484110042 0x2219dc04107ee)))) (q (q (q (w 0x10442968021048e 0xd740db833a881b 0x10426384c5063e 0x24aa19dc3f7095e) (w 0x4e420684e5832e 0xcec213888307ee 0xfdc2638339095e 0x8f449643398082)) (q (w 0x202a19dc3f70956 0x12a44a487a30f4e 0x914496440d87ee 0x10a419d813f081a) (w 0xcac48780210f9e 0x12a425580a90012 0xcae02083f70672 0x4fc23181b70db1))) (q (q (w 0x2464255823d0f92 0xcba19cc3f70986 0xcac00184eb084e 0x9ec278433b8082) (w 0xc7c206c42710a6 0x6741ae833b098a 0xcac11e87c9027e 0x1dea19dc3f70082)) (q (w 0x92c3d5844d0f8e 0x1c00183f7098e 0x24b419d80410656 0xcee02083f70676) (w 0x12bc228835d10b9 0x15f61fb833b0ff6 0x131c2be819d1105 0x104195833b0956)))))) (q (q (q (q (q (w 0x108c18f404187ee 0xc64413432b88ba 0xcee265832b0876 0x8f425587fb098e) (w 0x6744248903027e 0x5c4001804f0346 0x10434083f7082a 0x2a40ae8008833b)) (q (w 0x23b425484ab034e 0x5740d34423898e 0x12ac054823f0012 0x133419d423f8952) (w 0x112409f8423047e 0xfdc20a81710376 0xcee0ce80410d02 0x105409e826b047d))) (q (q (w 0x8fe0ce804107ee 0x1427482851205 0xe84253839509b2 0x5c411f813f032e) (w 0x10420a88c50d02 0x221d0c19d07ee 0x112605484238af2 0x67422483a10955)) (q (w 0x8fc09f84f30336 0x1a041fb841502e2 0x91c48143a18082 0x108e20a8423000a) (w 0x130c19d88470875 0x12bc25583a10c76 0x66c0ce81970846 0x10540b8823f027e)))) (q (q (q (w 0x1126020868107ee 0x1124253c6df091d 0x108c25783a10c76 0x4fc0da81970336) (w 0x5c40ce833b047e 0x10434083f7082a 0xf042eb84be833b 0x139c27181e50a42)) (q (w 0x1bf42ed847d03d2 0xa5c139855b0aaa 0x240c00e80e90c1a 0x144420a81410392) (w 0x22c2fc41e58c56 0x11f423d81e106f2 0x1c9c021852b0b86 0x794314815d0012))) (q (q (w 0x89c11e825b04be 0xd0412984cb0956 0x10ec09f8511067a 0x116c23186390c6a) (w 0x105c24a84f30672 0x104340841502e2 0x674226845308a2 0xd7448641e587ee)) (q (w 0xfdc0ce844d03ca 0x4fc12e87fa83cb 0x5c40f289270656 0x11340208681082a) (w 0x1fea0f2c3f7033a 0x249c195813f0482 0x104340841502e2 0x7941fb819d089a))))) (q (q (q (q (w 0xc6c26288c283d3 0x1f74213831e847f 0x12a409f8463047e 0x10540b880a90482) (w 0xd7422680410d02 0x7a40f283f7033a 0x4f4265847283cb 0x1fec18f84270f22)) (q (w 0xd740f481e50956 0x10540b8819d089a 0x1061fb80410d02 0x17c20cec2ad0505) (w 0x1b6a0f2c3ef0d16 0xcf421d41e9871e 0x90615684f0847f 0x80412fc2a90625))) (q (q (w 0xce619284068657 0xcee18d831d0711 0x11ea1d0c2610505 0x11c0ec43c18b86) (w 0xa0c05082508847 0x68c3524449850e 0x108e21181dc88c7 0x18da266c3871235)) (q (w 0x5c40ee44e78082 0x10bc386455582ee 0x15f60a8813e8af3 0x8341aa458f87f2) (w 0x1a2e00880348b2b 0x22aa352c0b701d9 0x143c18346d9825e 0x1b7e28687448db7)))) (q (q (q (w 0x1d023a2c50b113d 0x14444be47418a1a 0x1c1e28687068ef7 0x15e23c8c51511a1) (w 0x14443db45798272 0x1dc628587708f2f 0x211228cc50d0a31 0x143c46947a78a22)) (q (w 0x1e2628987888f57 0x1ce039800300e9 0x1d6069800501a9 0x2442069c50d10c5) (w 0x1c47e40d58a1e 0x1cee287873a8f6f 0x12aa33fc5150cfd 0x1512405c7fb09b2))) (q (q (w 0xad445e482782b2 0x1a041fb87cc908b 0x1f361f784048d03 0x76421181bb0355) (w 0x11c618c84708377 0x1be2423c359069d 0x772425c15b029a 0xa1a42ec42300e2)) (q (w 0x11c421c4863802e 0x220e05384ae88e3 0x227e20888530875 0xde4455c1350bf1) (w 0x23460cb86329187 0x234e33684190cf9 0x1134225804f034d 0x23b60b58448834f))))))) (q (q (q (q (q (q (w 0xa1247ec42109d9 0x18e2481c4ed04c2 0xd74239490d89da 0x106433d4473889a) (w 0x24f420a46698cd2 0xd141a487489223 0x129e23484a68e93 0x17a48cc19703b1)) (q (w 0x5541fc492b86ce 0x24f612288671016 0x181a4bec239027d 0x12cc33a499186f2) (w 0x106427149938cf2 0xb6c16c8354932b 0x1a6400443558626 0xb5c172897c932f))) (q (q (w 0x219c00e82849333 0x25f4142499b848a 0x22ba4cec01d02a6 0x98c48b499f877e) (w 0x263e4c7849e9343 0x13c2431c01910c5 0x8e426b49a3867a 0x11439849a5848a)) (q (w 0x5640ef49a785ae 0x26ae0de84229353 0xb5c4d6c09f0509 0x26c63938694935f) (w 0x26ce23981c10899 0x12024dac1ef0bf1 0x11c438649b7926a 0x26e60ad828288e3)))) (q (q (q (w 0xa14143815512f9 0x26f60aa89109377 0x1e8628587a10e89 0x178c1e3881109f5) (w 0x26fe34d852b0b42 0x23ba4e0c42f0481 0x10431949c38402 0x13c24e3c637138b)) (q (w 0x270a4e4c2bb0852 0xeec27049c38342 0x233e2858459119e 0xae44e5c1330625) (w 0x273e0ad8910939b 0x221a4e8c23104e9 0x1f9425649d3854e 0x27562a581d08fcb))) (q (q (w 0x13b24ebc2f10fe5 0x62c39744ed8986 0x14b6210852c8e5f 0x191a111c1470445) (w 0x18624ecc6410316 0x241c28449db81ea 0x27760b581de920f 0x5224efc1ed060d)) (q (w 0x20401a4149871e 0xd2433249e1867e 0x278e1b7836d064a 0x17ee39f85fb0cb9) (w 0x12b210ec1730439 0x4f42ce473f848a 0x22d645a83c88b3b 0xe522ebc1f30bad))))) (q (q (q (q (w 0x80c09f47578eae 0x175c25e49e583fa 0x1254224425984b2 0x12cc25d85ae897b) (w 0x103c19b87ce8b5f 0x279e0a6813e8baf 0x13e24d3c19f134d 0x76a4f4c47d09ba)) (q (w 0x243c19749eb8346 0x1bda4f6c853082a 0x5640ee46f780da 0x27c61c3848e93df) (w 0xe524f9c1f91245 0x9e24fac4af0ff6 0x10fc1e449f78282 0x20143af443f89fa))) (q (q (w 0x27ee177813e93f3 0xbac18982ef0da5 0x25e44774127824e 0x27f617586d08da7) (w 0xad42774127824e 0x10944a749ff898e 0xd0419f84909403 0x3b405880d69407)) (q (w 0x644754a0581d6 0x281e216894c91d7 0x133c504c96b07d5 0x283611885629417) (w 0x253e0bd894f12f5 0x92a4bdc1ed0fe1 0x116c2474a0f8152 0x284e15e84ee9423)))) (q (q (q (w 0x28560da81c1089d 0x123c248846b10d5 0x21ac1bf838490d7 0x285e0c582c8870b) (w 0xb34164809503ed 0x7de02c808c812b 0x23fc14184230fd1 0x9843eb47e982b6)) (q (w 0x8144a74a1989de 0x25c62118970929f 0x2250dc3ef0945 0x7c1974a1d819a) (w 0x28860a08406943f 0x1a4a511c1ed0bd1 0x98c1414a258832 0x10c418f4a2784ba))) (q (q (w 0x1cde1a487368863 0x189a514c14d0891 0x1712311c6230966 0x77431445c5871e) (w 0x78403081410396 0x189e21784908397 0x113a515c2e5027d 0xc9438f446588ca)) (q (w 0x7140de89848e3f 0xe161088384945b 0x1c22517c26b027d 0x76a384c52b0ade) (w 0x231c3074a3183fa 0x1d0c309460f8c2e 0x31c30646178c2e 0x231e0cd89268e87)))))) (q (q (q (q (q (w 0x28ce0a687bf03b9 0x134626882b709dd 0x130c51ac76d027d 0xb9c171813e946f) (w 0xabc152813e9473 0x182414985fc9477 0xc1c18281eb147b 0x29061498820947f)) (q (w 0x21da521c3a70de9 0xcc0744877856e 0x18ac5208638948b 0x51c35b891e9483) (w 0x291e11385628d6f 0x219a524c42109e1 0x21045084a4b82aa 0x7de10881f69083))) (q (q (w 0x222526c99b0011 0x140804a4f80b2 0x133c2774a518006 0x295621784f094a7) (w 0x45a52bc03501d9 0x5bc1434a598172 0xa1406689f494b7 0x288e28a8a2294bb)) (q (w 0x104252fc9a509dd 0x3ea530c17b02da 0x2872000c0010a62 0xafc52a40fb819e) (w 0x295626384ee8a63 0x51c19c4a63856e 0x299e39e84f094cb 0x29a617282e1027d)))) (q (q (q (w 0x128a535c18b11c5 0x29be1188a6d871e 0x45a2e0c16f0b81 0x1aa2538c2fb0386) (w 0x1aa625484ab0152 0x283e2548a0f0955 0x23f2539c2310c6d 0x3e428e4a75898e)) (q (w 0x296e52d80ea94ef 0x3dc53b4a79855e 0x10164ea840481ef 0x12324a2c1411289) (w 0x5dc38949d5838a 0x29ee0a387cc94ef 0xc4c0bb816b0821 0x740724a7d8572))) (q (q (w 0x26d64da863494ff 0x12ae12e826b0955 0x2a062a8869f0c65 0x87a541c21511e5) (w 0x213a10fc13b027a 0x129416b4a85825e 0x1fb450e447388e6 0x16ac3164a1d850a)) (q (w 0x10a427684488b57 0xc943334a8782aa 0x2a2e15388b69513 0x18c2313c2150c4d) (w 0x5dc1204a8d938a 0x1ad615486b4951f 0x19d2548c0170ec1 0x19ca549c6790ee2))))) (q (q (q (q (w 0x19da339c6570316 0x6942284a939526 0x2a5e20c868e952b 0x239a54cc26104a1) (w 0x10943864a9b8552 0xb2a54ec139042a 0x246c0e84a9f93b6 0x8ee066823a9543)) (q (w 0x248a551c4210481 0xbf22e3c1ef0b8e 0x1f5c2244aa58272 0x2aa612e87b8954f) (w 0x3c2555c91b039d 0x3c633a866f1326 0x1e6a4c9c4550bcd 0x296c01a412f825e))) (q (q (w 0x83c4ea479b81d6 0x23419f803693ab 0x126433d4037810e 0x189632a867d0c4a) (w 0x27820e3c1c71255 0x7242fd467b801e 0x24ae28a89f28bf7 0x1f92481c2a71205)) (q (w 0xc6c50347e58492 0x27ce1588a8693c3 0x217a49ec13b1279 0x13242d9485f8a2a) (w 0x27ce09d89f28b67 0x199a40ec50d1039 0x23b2078c67701e2 0xc841a1421f843e)))) (q (q (q (w 0x6d60da81a891db 0x183212fc21304bd 0x87c35e4a07877e 0x1dc4469421f8626) (w 0x2a3c09f48d38d1e 0x1fba52dc1bd05b2 0x5045504a8784d6 0x2a861bc891e951f)) (q (w 0x1852383c0f50e0d 0x53436a4615877e 0x2abe1218008955b 0x19a2558c15b113d) (w 0x18a2334c68f11a6 0x11c437c48d38fd2 0x280e501803488e3 0x13f427c83d50c45))) (q (q (w 0x19a63348a928c47 0x824549c759027d 0xc4a559c6b50c52 0x239a4feca9b13fa) (w 0x108c4984a9b84be 0x279a375c6eb02b6 0xb6c14282870472 0x28a609d8a289263)) (q (w 0x18cc30c83d50e0d 0x18ec383c6350c5a 0x18ec3838628956b 0x1c860f087208e0f) (w 0x76240fc81f0f71 0x281c31c497992f2 0x2ade1008312940f 0x2ae6178832b027d))))))))) (q (q (q (q (q (q (q (q (w 0x27aa55dc25f1145 0x24740e649eb80da 0x5340eb8866957b 0xb8c1738045027e) (w 0x75e122819f05ae 0x19fe33f82a10c19 0x286a2a3c547060d 0x17843194a1b871e)) (q (w 0x1fe63fc831e957f 0x762560c35b069d 0xb0a561c205029a 0x2a43e14ac582da) (w 0x29605288828f87 0x18d2441c8cd0c65 0x5cc49b467f8cfe 0x4fa49bc1dd03be))) (q (q (w 0x11843f1446b88d6 0x10cc3da47e38632 0x1b44364813e958f 0x2b260f081d88d93) (w 0x192240ac1f91029 0x1942565c5fd1256 0x5ac2bc4acd88aa 0x14b629684210822)) (q (w 0x108426982c109e1 0x242a567c7d10f8e 0x1494181490b8986 0x3ac13280be8a4b) (w 0x116c2d4426581ca 0x2b4e30b864295a3 0x2b56288850b0cf1 0x18a20ddc1bb091d)))) (q (q (q (w 0x143433b4ad79236 0x1d643644ad98a16 0x18426686290412 0x16162c288cc8d93) (w 0x22d61a480f51169 0x26fa40bc50d102d 0x131c3e848cd948e 0x291e10a8962937f)) (q (w 0x17d22a6c1470a99 0x15ac3a3435f86be 0xc4452a813e8ad7 0x10bc3da45f5841e) (w 0x233607a88cc94ab 0x1d3a56dc8170c69 0x259431a47d98fb2 0xaec3a8896292cb))) (q (q (w 0x19f656a867c8ea3 0x1cda56ec20112c5 0xae455b4adf88aa 0x1e061a48780956f) (w 0xc0a570c9db0ee5 0x144431a4ae383da 0x1ef43184ae58c72 0x2ba627f84ac95cf)) (q (w 0x1862575c3ed0f01 0x46e317860d0236 0x2bae1c58aeb0951 0x2bb631d850b0c71) (w 0x18ba33ecad90cf9 0x18d2577c63b0a1e 0x57446d4af18a1a 0x1dd6350877491b7))))) (q (q (q (q (w 0x18ec31987810c69 0x1dd62b8877495e7 0xd6e1b2835b0dad 0xd961cf83a50e7d) (w 0xe7e30c811d0bf1 0xa121d2c3490c65 0x2bd609f897d04c6 0x2bd40a68943050d)) (q (w 0x26a600b89a895ef 0x18a257cc9370c51 0x1840348afb83b6 0x22ee21788ba95fb) (w 0xeca15ac2b51135 0x1d0c3154aff8b2e 0x193428786429603 0x19b428786589607))) (q (q (w 0x2c1e3af83ea960b 0x22e64f0842d1171 0xc7c22e85f5091d 0x22ec58383e91172) (w 0x22e6107886a8beb 0x2c1e38084c7027d 0xfe44dfc9bf027d 0x22ec3af88b9160e)) (q (w 0x1abc44b45f58bea 0x131c43a46af8986 0x10b40e084eb09e2 0x11aa43ac9e1122a) (w 0x2534278848b02e6 0x1012235c875063e 0x207c48d8b03028e 0x21ac0f081ff0c52)))) (q (q (q (w 0xfe409f84a50982 0x101658284c707da 0x101458381bd10d5 0x105c217842109d2) (w 0x1d7c35784c708d6 0x161c1b844058bea 0xe2c1da446b864a 0x96c15b84ad1602)) (q (w 0x11aa2c3c13f13a6 0x285431483451236 0x165c2c3838503fe 0x123c19284030b6e) (w 0x105c1f683f908ba 0x1db42778701160a 0xc7c20287d109d6 0x17d4357875f10ea))) (q (q (w 0x11a41318a36880b 0xc3457745878fa6 0x131427783eb0b0e 0x11ac3184587880a) (w 0x113c1a2834f0d92 0x283c0db83ed07f2 0xc741f4813f05b6 0x276c1ea858488d7)) (q (w 0x24cc316861912a2 0x11aa2c2c63b0c66 0x1db440282b50fde 0x161c3d484eb082e) (w 0x1f4c5778405098a 0x101426285870f52 0x1dfc24942b58c6e 0x1afa202c13902e6)))))) (q (q (q (q (q (w 0x10b626184eb085a 0xfe422f83e5091d 0x4fc10788050ed6 0x10b457788bb13fe) (w 0xf8a235c2b50c6e 0x83c1af846b05de 0x2bbc4ff88bb027e 0xad631b82b5085a)) (q (w 0x21721afc01902c9 0x120c2d443e382ca 0x9ac277442d86f6 0x76447581da88d7) (w 0x12341fd842c8b0f 0x147a216c48f130a 0x2a8c2c086310652 0x3041d883b5066a))) (q (q (w 0x89c31582ad050a 0x1cd40288053015e 0x42c05681090596 0x167c29a85290aba) (w 0x276c1ea88bf0b46 0x18ec306862d071e 0x4644eb85f90c32 0xad409a8133025a)) (q (w 0x14e051839680a3 0x2b616d89c111e1 0x14602888bb11e5 0x18ea057caf10c75) (w 0x99c160410b8a1a 0xa2c0f088d28a6b 0x7840f788d28b6f 0x277c2db83048beb)))) (q (q (q (w 0xe8427745b7860e 0x65c1fe46af854e 0x7f446d81d91222 0x7ee0fd89188d93) (w 0x3423bfc1731451 0x23d242ec003000e 0xabc428446988d2 0x1e0a428c155084a)) (q (w 0x217a3f5c7eb0382 0x142429585770bc6 0xd14412486b8a1e 0x1cce0d0873290eb) (w 0xfaa44bc5131041 0x2b1c35f48b98262 0x90c04f82d69177 0x23c612189ae91d7))) (q (q (w 0x23d64d5827b134d 0x1d3248ac15b0829 0xe3c3b949858966 0x26be1528284934f) (w 0x157413c89450769 0x103c49f49458a46 0x10943fc440f8642 0xc6418e837b10e6)) (q (w 0x21ce218888e8ff3 0x242447c38f0795 0x18e24e0c1bd0386 0x222c24649e18fe6) (w 0x7144f0448d885e 0x20c2289c62f0a26 0x11a41f2837b0702 0x18bc36e848d131a))))) (q (q (q (q (w 0x18bc28a86350a26 0x11a6317850f0c76 0x12360ff890111c1 0x13bc131876d0afd) (w 0x15fe39786288a27 0xb32133c2670741 0x183c56941b18362 0x1c02789528743)) (q (w 0x20c64ac813e8dbb 0xed2445c38f078d 0xe3c43e4901871e 0x1c2608f870892a7) (w 0x256622583590b51 0x25c24c6c80f0c5d 0x2b4e1588ac7829a 0x24401788d707d5))) (q (q (w 0x4d41894aef80b2 0xf6427f870095e3 0x22c227fc3f710aa 0x137426f887d11ba) (w 0x165c37e8481082e 0x21561c7869b0be2 0x237635f802f012d 0x23322a9c5530e7d)) (q (w 0x12ac2be48cd87aa 0x239402489b10e62 0x15f60d083f71196 0x227c4f685550821) (w 0x227e0c088e48823 0x772465c1971461 0x84c57849b18da2 0x28c62cb83b48427)))) (q (q (q (w 0x26b612289ad1499 0x12b2250c4a10f39 0x1c2526c26b04ba 0x1bee37d814d0846) (w 0x17a23b2c1330ec9 0x257c1894af188d2 0x4fa4afc1a10412 0xa2c4104b0382f6)) (q (w 0x110e22185f0960b 0x1242583c4690d35 0xdfc0484b09884a 0x98c45e437f80b6) (w 0x2c2e00d832e917b 0x14d6275853509e1 0x17b2586c5bf0be1 0x17b622a850d0a56))) (q (q (w 0xd7e0ed835f03b1 0x14aa127c0a9049d 0x23745054b0f88d2 0x4c426884ef099e) (w 0x237652388f289a3 0x2c2a221c3490885 0x163c37281dd0ef2 0x2b2c3214b11827e)) (q (w 0x18dc1c785c88c87 0x16242d345c98c66 0x15bc2ed87888b4f 0xddc1ba85808f13) (w 0xbfc08e8af086eb 0xc9457f869a823b 0x2bc625985e69597 0x19f257fc3bf0d0d))))))) (q (q (q (q (q (q (w 0x299a589c469055a 0xc941f785ef0bbe 0x2c56234879c94cf 0x2632222cb0d0889) (w 0x504363498d88d2 0x2c36344871e8d8f 0x73e2a889b5039d 0x296e1568a5b0625)) (q (w 0x274258bc50d0d35 0xefc06383b30a4e 0x25fe092897e8a4f 0x1aae50881770d55) (w 0x256a049c0930a3d 0x80c03688ef07f6 0x211a58cc7330342 0x10641114b1b8092))) (q (q (w 0x13c40bb8ad28447 0xc6c52f4b1d84fa 0x76252fc4f1086e 0x25ce11c8ac312e6) (w 0xa0411c89ab027d 0xb444d44ac3963a 0x17344c749a9955e 0x245a4c7c637162a)) (q (w 0x13bc27889a50866 0x245e13e82390636 0x18dc3188a670c65 0xff43e48a6788d2) (w 0xfec21484128f93 0xc7c23082d1089a 0xb7c3e484ef099e 0xa0411c82e7027e)))) (q (q (q (w 0x133e122827d003e 0x25623e4c5fb1555 0xc7402f4aab8e0a 0x22c277812b134a) (w 0x15443e48aab011e 0xfec47285090302 0x4e40bb8429085e 0x18a4234824509e2)) (q (w 0x254e4a98636963b 0xfb423484ef0962 0x2c7409f819b11ca 0x245c26788630022) (w 0x2abc122827d0472 0x26dc31a4b1d9352 0x2c7e2f886fd136f 0x2182590c5fb08d2))) (q (q (w 0x4fc1a7842907f6 0x13bc4d282db063a 0x133c2788b1d015a 0x9f41228aaf122e) (w 0x42c2e348618472 0x4d431485f90c6a 0x105453380ad14b6 0x13c420b886107fa)) (q (w 0x7c1408245099e 0x245c4d4827d155e 0x42e0f686de815b 0x18641ea89650a31) (w 0x11f2267c6350c76 0x146631a863b12ca 0x6a236fc3251201 0x26da430c08b0372))))) (q (q (q (q (w 0x18d248bc4690bf6 0x20d424f49a98d26 0x173431b89270de6 0x4fc0cc82db162a) (w 0x292421783fb0c62 0x2b411c822709e2 0x25ca0ccc24504fa 0x2b0c0564927833e)) (q (w 0x7b433149738c52 0xd3422746798cf2 0x18bc5118634869b 0xfb424f863694b7) (w 0x2c5452f85cd1222 0x46406880ed02fa 0x13c40cc8281044e 0x13bc4d283a70962))) (q (q (w 0x91412180ad0006 0x15644ef449f84fa 0x18d431786190c76 0x156623484ef0962) (w 0x10a41fd892f14cd 0x127c27885591332 0x9f40cc897305a2 0x3420ccc2d3048a)) (q (w 0x2b400181990dd2 0xd3453341998486 0x13c44448433063e 0x28e452984ef0a02) (w 0x914168819905be 0x1462056c0ad04fa 0x24ba0ccc52b0b86 0x15c01b4243834a)))) (q (q (q (w 0x29240b140578006 0x208431742d3850e 0x156608d8469093f 0xacc14582ad1456) (w 0x2b40018a5505a6 0x12c44c742d38472 0x9ec16d86a709de 0x67c4938af702b6)) (q (w 0x2b4122822705a6 0x23d40ad87d685a7 0x9140cf8af71356 0xa1a0cfc0ad0472) (w 0x1f5e0568239110e 0x9ec443c9bb1431 0x1f5e05682450fae 0x11a431a81ed0a31))) (q (q (w 0x14ac2e1862f0c52 0xb6c2788469082e 0x58c278840b0486 0x1f5c09c800304f6) (w 0x127a0b1c2d3033e 0xb9408d8b130516 0x58c14382b3055a 0x58e05682d30fae)) (q (w 0xac452a8887050d 0x2b411c8245027e 0x8e616c89e6833f 0x25c2121c76b0e01) (w 0xb4e100814d0552 0x196a24fc3fb034d 0x11ec33c81ed08aa 0x264a28cc4690902)))))) (q (q (q (q (q (w 0x198c32d861d07aa 0x27e43f5461d88d2 0x198e1bc836e8cb7 0x20ba33cc12b011d) (w 0xa9c53a47d782da 0x221e15984f0905f 0x2444001890f1291 0x81c18948f582b6)) (q (w 0x31c1d9490f826a 0x4fc0a68978924f 0x25e609a8aba92e7 0x1af6189816b0d79) (w 0xa0a4bcc9790cf9 0xb6c49880ad0472 0x2b41434239855a 0x8400f8760815b))) (q (q (w 0x24c600c8a908043 0x18ea4c7c3bf0765 0x1f5a4ccc9c5103a 0xa141448763036e) (w 0x10c44a649a5848a 0x2b605682828863 0x18ba4d5c1530562 0x130c2544a19873e)) (q (w 0x146028846894a7 0x16ca4bcc97908d1 0xa9411d45b3863a 0x277e28a89de8477) (w 0x22d2428c21710a1 0x142c4c248b587aa 0x15e09c8056930b 0x1012355c6ab1081)))) (q (q (q (w 0x13436e440582f6 0x149e14b85268dbb 0xc22420c50d1325 0x144451243098a2a) (w 0x145628a85b69327 0x19a22dbc50b0c45 0x11a4183462395aa 0x23cc234466985fe)) (q (w 0x29562888a96944b 0x179252fc50b15e1 0x4c45054a678a1e 0x1bee10086fa9417) (w 0x188a092c12515dd 0xef42c0462389b6 0x10a41fc4a758772 0x1cb6396862a9523))) (q (q (w 0x181254bcaa90d75 0x2842288c6090a22 0x2aa61768a118b26 0xa0c16c82270b55) (w 0x154429481d10282 0x164c31480690a12 0xc460f083110412 0x123c22983d50bc9)) (q (w 0xc46576863b0622 0x4b430c88ab1552 0xc4445545ab87d2 0xc461f4812d0c32) (w 0x18a431680f50e5d 0x4fc22982d305be 0xd2417684a7091e 0x16ac3198311061e))))) (q (q (q (q (w 0xc3e096861907d2 0xb4c31489b50fed 0x18d422982f1027e 0x5543e0431185da) (w 0x1e5c2b18631044e 0xbc425880f5027e 0xc4416f85070c5a 0x4b430c813505da)) (q (w 0xefc1f386351186 0x183431c830f15ca 0x215431b43118266 0x12e431886871332) (w 0x248c20e84190836 0x17c437e863908fe 0x1e04468441d8c76 0xa8c1f6813f03b2))) (q (q (w 0x18d42fa8ab102b6 0xb4c0f0879d0b7a 0x72c31e42d395ca 0xb4c31889331542) (w 0x1a2420e89b50c52 0xc4431d85f10d66 0x2b9431a88c3077e 0x18e4455860d061e)) (q (w 0x1822169c1350266 0x4fa187c60b0a16 0x86404687590386 0x25e412f8219870e) (w 0x2284187431185a6 0x1841888ab300d2 0x18a220ec2d30d6a 0xc3c03481b711c2)))) (q (q (q (w 0x184188841d05e2 0xbb455c8628861f 0xc3c288867d00d2 0xc3e03082d30622) (w 0x18d431889330c79 0x17c434483118c72 0x4fc513814102b6 0xc3c48d86290656)) (q (w 0x18a43988ab305a6 0x107603082d31236 0x2a4a25cc3bf14a9 0x97c03082070e62) (w 0x18da288c2d3083a 0x18ec1ea80410f42 0xd5430c8ab5152e 0x97c15182eb05da))) (q (q (w 0x18a431c82d3083a 0xd1440142a38a22 0x18b431d83d50e06 0xb6c1788619156a) (w 0x97c151813f05de 0x144431482d3083a 0x107412f8219061e 0x195a10cc2d300c2)) (q (w 0x1a3a151c6550a16 0xd2438186710c2a 0x2bb42c4836d068a 0x22a41b989d5082e) (w 0xb6c35d828b0556 0x86409e82ef05e2 0x784363430f85a6 0x1c4417e8313144e)))))))) (q (q (q (q (q (q (q (w 0xb4c1878ab30432 0x2bb416986b511e6 0xb4c18786b51142 0xc3c16986b5105a) (w 0xd562e28638861f 0x1e742e6863b0c6e 0x219c33e8283044e 0x97c19586bd05be)) (q (w 0xb6416d813f0552 0x87a20ec30f05a6 0x87e20e830f05a6 0x183431c818d0e99) (w 0x2b6427985ef0bba 0x87c155828b061e 0x18c2288c6370392 0x26d41bc89931332))) (q (q (w 0x14442fc86390c6a 0x27f2288c4f3061e 0x233430c45ab85a6 0x187a2e2cad90c5a) (w 0x179631085f71542 0x16ac20e830f0b89 0x198a2e2c5110c52 0x181a2fbc6351266)) (q (w 0x17942fb85ff0932 0x1ae42f586cd0d66 0x4fa24cc79d0be2 0x1bac0ad8a2703f6) (w 0xcac2d585c50932 0x86416985110c52 0x7ee1878ad9083a 0x16dc31184550c29)))) (q (q (q (w 0x1ae41fd862509ca 0x2b643ce86cd0bd6 0xc643c6445589e6 0xfe43818b1b069e) (w 0x9ec31a84551016 0x1cc40ec806d02b6 0x70c14582ab036e 0x243c2d5875905fa)) (q (w 0x1074279830f040e 0x81e16981fb04be 0x234007804900ed 0xd141b683731382) (w 0x23610681c30e06 0x9ee1698a9b03f5 0xb4c3ac8721144d 0x23455a42ab8432))) (q (q (w 0x1b0c35982ab027e 0x81c314827b0be2 0x13cc56c81fb04be 0x1074187821905a6) (w 0x97c10f41fb8c76 0x7ea103c2d30552 0x72410381fb9146 0x1a7c23c8736840f)) (q (w 0xd241b6862d0c6a 0x107418782190392 0x1acc361879d0b7a 0xc3c57286330be2) (w 0x9ee0c087c4843f 0x26d41bc89930c61 0xc3c31c8635138a 0x17e410f843d040e))))) (q (q (q (q (w 0x234155813e840f 0x1a6c284858b0aa2 0xc3c4bc81c90432 0x87c10382d304be) (w 0x18a419581fa811b 0x1122046c2d3011a 0x18ea0fdc2ad0a86 0x7ea103c50d05be)) (q (w 0x1ed20fdc08d05da 0x4fc0fd821982e2 0x81c17681fb85e2 0x18d4286863b011a) (w 0x6f4543813e840f 0x1d4404682ad0626 0xce4318421f811a 0x1abc2f881410d12))) (q (q (w 0x13c420b8207154e 0x1e8a12fc08d055a 0x218c46185851362 0x91c42e80d1069e) (w 0x5041f6819d050e 0x17c434484070806 0x23437482ad064a 0x10dc18c8631025a)) (q (w 0x81c12f89ff154a 0x13c420b821f025a 0x67631a808d055a 0x81c4d484170481) (w 0x23415685f5011a 0x22ac31a8379033a 0x66c472419d843e 0x2b410c88f2840f)))) (q (q (q (w 0x67604682ad033a 0x67417682df03f5 0x1624550419d811a 0x8662c489e283f7) (w 0x207a11cc2390119 0x67404682ad1546 0x1d7c26287ee84bf 0x94409f81c5091e)) (q (w 0x674104823904ba 0x3441424239811a 0x1bec03880070472 0xab443186e9121e) (w 0x4d44274239811a 0x674104825e84a3 0x23414086ae84bf 0x67410a820f027e))) (q (q (w 0x1b1c143425f84be 0x824314891b04be 0x144156825103c2 0x97e0ce821f011a) (w 0x6dc0ce823911c1 0x275c16d819e8473 0x123a0cfc08d033a 0x67c17e81c507d2)) (q (w 0x2344eb825d025a 0x67e0ce821f04be 0x4fa10fc2410119 0x67410f842f08d6) (w 0x1ee210fc08d055a 0x292410f81390472 0x234156819d033e 0x35606a85f8811b)))))) (q (q (q (q (q (w 0x162c4f1419d8c76 0x18a40cfc91b160e 0x8e62c5891e843f 0x9064ad87270e65) (w 0x7fc2478847089d 0x97e22f81970d4e 0xaa639389b303b5 0x25642478a770915)) (q (w 0xd7a155c35d08ba 0x4fa156c13f032e 0xaa447242d39356 0xc3e0b587be8553) (w 0x294195c0450205 0x140038070814b 0x29c420ec0bd06bb 0x18a40c981de8893))) (q (q (w 0x18ba0efc0611236 0x265431a44558bd2 0x18e439685ef0bba 0x1cb431c445d8c62) (w 0x197414986768933 0x265431c42938c92 0x126431a84e58c62 0x16164ed879e8a23)) (q (w 0x20a22d5c2ab15a1 0xb5c080804513ba 0x17160e287d28b6f 0x17963168a6b1389) (w 0x17e22fac1fd13d5 0x18bc2fbc63503f2 0x53e101814e8c17 0x123c24884470b0d)))) (q (q (q (w 0x2ab40b988668b0f 0x5dc2454615829a 0x11a45204621891e 0x163c36946238c5e) (w 0x8042c7c13907f2 0x4c00781dc8c4b 0x112c4b784508027 0x195641e83ea8897)) (q (w 0xfec25182270d95 0x265a338c49507da 0x25a11dc2a50476 0x1f1c22546778066) (w 0x105c510467d87ee 0x199e35b86668d3f 0x1962353c63f0bd1 0x146a35ac4691596))) (q (q (w 0x5a427e87ab0366 0x6420d9c307060a 0xb2c164803b035e 0x18341508638835f) (w 0x1b1e1028ac68d7b 0xed420383910285 0x1574565832509be 0x17920a1c5ef0bbe)) (q (w 0xe4624a863107e6 0x137e16f82e90235 0x26407182d51285 0x2afa071c02d013e) (w 0xefc56546d3871e 0x2adc47946e99602 0xf343d086388dd7 0x1ba430646fb8c6e))))) (q (q (q (q (w 0x22e41ed84308dd3 0xdfe016838706fe 0x2bb2388c5f70bd1 0x46c3be4721856a) (w 0x1b3458a472f8c5e 0x18ec1e686350e82 0x1ed409f478d8d7e 0x1e3441784210cb6)) (q (w 0x46a3cbc08d138a 0x13ec28a84b10f5e 0x2c5429586cd0ade 0x18d4046862f08d2) (w 0x235c1e6879710de 0x18ea3cbc6bf0c76 0x25d23d0c6390f42 0x1e8e3f489b9047a))) (q (q (w 0x1f9439f83650729 0x13ec47b84b10c5a 0x14ac58a85e30d72 0x11a414587a30c52) (w 0x1e34020863b0c32 0x1e5c3d08637138a 0x2341e686bf11ae 0x7844f8839e8f57)) (q (w 0x13f4181830508a6 0x2c5429586cd0ade 0x18ec31787b988d2 0x1e8431b89c50f1a) (w 0xf3435f88d70f2e 0x23f23cbc7ab011a 0xa2c24c84fb0962 0x1e3458a87b90d9a)))) (q (q (q (w 0x18ec1e682ff0a1e 0x27143cb88d70d7e 0x178c2f5843e8a1f 0x276c295879d0b0a) (w 0x1c8454e88f30c5a 0x235c35f863b079a 0x18bc02089c5092a 0x2bac55f443f8a1e)) (q (w 0x21043ce84b10b7a 0x10421f86350a1a 0x1afc31d83cd138a 0x2afc24b8780887f) (w 0x1e742de86330a1a 0x18dc1e686331082 0x18ec31a850d087e 0x276c2ab44978d7e))) (q (q (w 0x22fc2b487348a1f 0x1bec31d455793b6 0x1cd621f85698d7e 0xf141a28513089d) (w 0x13ec258879d0bd6 0x178c39a84fd08a6 0x18d428684970a56 0xe3c1e686bf0c76)) (q (w 0x1bea24bc43f0c6e 0x18ec24b843f10de 0x2a0c189443f8d7e 0x126414b860d0266) (w 0x125e31c862b0516 0x4fa0e9c38f03a5 0xb6c16c8593139a 0x1cd625887f48df7))))))) (q (q (q (q (q (q (w 0x18ec234878d879a 0x2c1427747978d7e 0x15a43cb87af0236 0x235c046862f08d2) (w 0x14ac2f187d88f2f 0x18ec1e686350a1a 0x1e862b4843f0d7e 0x1b4e31b83cd0da5)) (q (w 0x18a40c0891b0a99 0x1eae318895d08a2 0x1eac1a2893303d1 0x1e541288b01079a) (w 0xfec31b86fb118e 0x1e5c3158569087e 0x28320f4c7a10da6 0x235c0f4862d13b6))) (q (q (w 0x7a63cb862b0c6e 0xe3c2ab88dd0c59 0x18641e681e900a2 0x18ac2b4863711ae) (w 0xf120f4c7a10f2e 0x178c2f584fd1046 0xe3c295879d157e 0x10fc1fd8637079a)) (q (w 0x1afc31d81e908d2 0xfb444a85f083d3 0x13ac4998243082e 0x125435f87210c62) (w 0x25622abc43f03d2 0x1cd42ab456987da 0x1afc390863b079a 0x13f22abc1e9092a)))) (q (q (q (w 0x237c31685850e32 0x18403483450c52 0x247c1b585f90c66 0x15ac1b983870b4e) (w 0x178c2f886b31266 0x125439085570a56 0x18ec21f863103d2 0x155e1e688d70d7e)) (q (w 0x18b22b5c3f90485 0x14343c646d3919a 0x155c35f863b0c6a 0x18e41f6892c8df7) (w 0x51c31ec63d0812 0xd943ab471984de 0x1c6431586d30e7e 0x18c446b86190392))) (q (q (w 0x14342f88689087e 0x155c35f863b0c6a 0xc7a369c1e90df6 0x2334316835b06ca) (w 0xd2c049806e86cb 0xdbc1b885f906ea 0xc7c030839903f6 0x8ba037c35b0d2a)) (q (w 0x13f40d883c9007a 0x18b44ed8585153e 0x5040a2814b00de 0x18a41b2862b0c7a) (w 0x18641e689330da6 0x2c5c2d0858b11ae 0x14ac2f1843f0c62 0x17c434485090a52))))) (q (q (q (q (w 0x1afc31d86350a1a 0x15ac37d81e90aae 0xf637d81e9087e 0x100c1a283ed1049) (w 0x1be359868906d6 0x169c20185690c65 0x18c42788933082e 0x37c1da409386e6)) (q (w 0x20820a2c38f1162 0x18b20d8c2ff08d2 0x1ba431c41e995c2 0x19dc35f41fb95ca) (w 0xf641f0813b0572 0x17f435b860286b7 0x17e41bc863486cb 0x1a40f786b686eb))) (q (q (w 0x1964459866083df 0x128221fc4690cba 0x10fa2abc38f0462 0x10fe32e860106f2) (w 0x4fa2b4c34906d9 0x94476456b8cee 0x24ac03f8663082e 0xde437e852f0d66)) (q (w 0x2ba4227402583f2 0x89c1a286370302 0xe2c1c78883059a 0x22fc07a8a9f0792) (w 0x15841e686190c5a 0x270402f407f8b36 0xb360478091007e 0xb8c09f81730ad5)))) (q (q (q (w 0xf641f082cd037a 0xf41f383e507ba 0x12b44d38636859b 0x9b437a80b3072a) (w 0x220a059c0ed012e 0x1a6c0dc85a1089e 0xfc560805f038e 0xc0c0f0808f0122)) (q (w 0x18b407a80b30516 0xf3430c862f059a 0xf941ee83d907c2 0x2c3c2b7846907ce) (w 0x11a43a485d8807f 0x1fc2b789048167 0x6e6317861908d2 0x71e0768269012d))) (q (q (w 0x6e40e381731341 0xf641f081e10bf2 0x92134c03f07ce 0x15d431a81dd15ae) (w 0x2684182848f02da 0x11a40e3828b0a0a 0x9631785f91432 0x42418280ab0d61)) (q (w 0x1fc07a856f0a66 0xf431780250c5a 0xf941ec83cd0c32 0xfc50c846907ce) (w 0xb5a012c26907c2 0x7a2055c1c704fa 0x1bd42568637071e 0xf34076809704da)))))) (q (q (q (q (q (w 0x11c055839508d2 0x5c06b8071008a 0xfc012835d04ca 0x4261f083d907ce) (w 0x18b44ed880f0165 0x28ec0ec81c103c2 0x2ac084828b04fe 0x35c0388045008e)) (q (w 0x1cc1ae8265002e 0xf3401f8a19004a 0x11a41f383d907c2 0x18bc03f8714804b) (w 0x280c2fb403f88d2 0xac2fc81b903c2 0x941f08033005e 0x28e2015c62f0d7e))) (q (q (w 0x94015803d0066 0xbb41ad86e6804b 0x18da012c3e7004a 0x143c2b187731026) (w 0x18843168ae513b6 0xa5c281850505ba 0xf3409f87510c72 0xbb4046862b0c1a)) (q (w 0xf84178808d1602 0xf9c1f283dd07b2 0xb9c316402b804a 0x4fc31b89a701ea) (w 0x11a41f083cd0c32 0x22ec31540458056 0x6c415082910c72 0x46c022860d0c5e)))) (q (q (q (w 0x1161f080250056 0x13fc314867f0c61 0xf741ec88730c2a 0x18e4150803f077e) (w 0x46c306862f1176 0x11e1f0802b004a 0x11c55f88110d0d 0xefc150803f048a)) (q (w 0x11a41e688bb0c72 0x9430683e10236 0x12b2023c02b0c5e 0x1a741c582270a06) (w 0x1b8a03fc3cd157e 0x1ba431840ab8866 0x18ac03f84ff0167 0x18e4023872d1602))) (q (q (w 0x9401584690156 0xb9c01f4047807a 0xf8408d82a100ff 0xac31780250c1a) (w 0x150c145807e8157 0x11c09f80ab0c72 0xf84012802b0236 0x130c3b64045808a)) (q (w 0x1a6c2d085c8808f 0x2ae171804480ff 0x46c45b828b007d 0x1141f080250056) (w 0xa8401f40458156 0x46c306862f0c72 0x9401580ab008a 0xfb443e402587c2))))) (q (q (q (q (w 0x25ac45c402b8962 0x1161c388b8807f 0x2ae2fc81eb0239 0x7643f9815b1481) (w 0x7842fb8181094e 0x2ac31485e90f3e 0x276c50c84690c5a 0x3d630c862f0c5a)) (q (w 0xdc41a583490321 0xc1457e89e10536 0x162c2bb8181094e 0x7842fb81f103ea) (w 0x47434d85090f3e 0x17e405580f51266 0x18b44ed84691432 0x1e22055c62f0c32))) (q (q (w 0x183429580f5877e 0x129c4f080450236 0xe1c3178469004a 0x62c3cf41098156) (w 0x210c31489830c66 0x11a401281090416 0x426055862d13b6 0xe4403582350c6d)) (q (w 0x50429e814303a2 0xa14141851b0182 0x134431c8499053e 0x60c181828b04aa) (w 0x15442df82270312 0x158c3cf811b0aee 0x11a451185090be2 0x7b4055862d13b6)))) (q (q (q (w 0x1ae08486350c5e 0x12641b883ad04ed 0x5040ad80610c56 0x132c4f281d903b6) (w 0xf2c1c586ad095a 0x16842c589c50692 0x11a4284855f0d36 0x76442689e4823b)) (q (w 0xc443de814107da 0x50e31886350c72 0x50c2e2898705f1 0x424055811d1266) (w 0x158c11385ef0bbe 0x18b44ed879f0302 0x94035862908d2 0x46c03680fa823b))) (q (q (w 0xfec33885150dde 0xf2c315834508a2 0x18dc2e4838f141a 0x173c0c08629023a) (w 0x1e7c03585a10aee 0x18d434d85090bde 0x18b44ed84690212 0x168a035c0ab0c5e)) (q (w 0x18dc11885c90ece 0x2ae046862b0c5a 0xbb41788a7d027d 0x9ec1e540fb8266) (w 0x25142b2859f059e 0xe3c04680fb1602 0x1d9c2e840fb8462 0x2ac07d83ed14de)))))))))) (q (q (q (q (w 0x18ac31686370462 0x20dc0a440ab811a 0x16442af85cd04ea 0x149c1da86390b32) (w 0x8c41c7860d1602 0x25a07dc62b0c5a 0xae44e681750676 0xbc41f5813f0db2)) (q (w 0x9407d813305da 0x2ac4998637011a 0x25e035862d13b6 0x18cc2e4883b1435) (w 0xbb42d540fb8c6e 0x18c41fd80fb012e 0x18ac31b82310156 0x18b44ed806b011a))) (q (q (w 0x1f843af8a10812f 0x2ae012845b1306 0x177c55b8a650c51 0x2b9420c85ef0dd2) (w 0xbc409f87510c72 0x18d4046862b07d2 0x9409983ea81f7 0xfac48581fa8213)) (q (w 0x23401280fb0212 0x2ae05580410c62 0x114c09f86250afd 0x2342838947141e) (w 0x3ee31982ed0c5a 0x2a084c75f0c41 0x4dc11783d30ada 0x8a40c781871106)))) (q (q (q (w 0x1e7c2c585970b42 0x424572869b0ac6 0xbc4280813f02ce 0xd24046862b0c5a) (w 0x130c26486390c66 0x2ac319834901f6 0x18b44ed809705da 0x2e03580250c32)) (q (w 0xfdc0d381510821 0x25e1f8887c80d7 0xf5c1ce83b90be6 0x145c28e85a50b5a) (w 0xf2c1e383470696 0x2ae06280c3071e 0xa1413189f3027d 0x160425a82270c72))) (w 0xfc4191849d0946 0xe3c2f988b10c62 0x3ee53a808d08d2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,16980066460),(6,130868802688602808906743815),(9,96768768417927),(16,1094484123408851079),(18,2072797),(21,1103506711866400850),(27,435805674616520401644369838214),(30,1810632),(31,120960507388049),(32,16309379303),(34,132505916350609),(35,139104933011625),(37,1090000867430719627),(40,136905372213377),(41,16242073751),(43,53199119357152700186869899),(46,544755278406032920444406988938),(53,5030639293108964058505979192770729),(55,8620648075875979903781224093188166),(57,11678122127),(58,12215058583),(63,133056611483674),(70,1581239),(73,108208048397033988416798848),(74,777460801234050365134383431720),(75,106994657924858337414660178),(82,1094498966748487823),(85,7018030672994478660623536142622743),(86,1121499123901980838),(87,16913399937),(89,1035927980054937721),(105,1657393389933232205),(106,11806564794244293582880),(113,463042471433060520915293593745),(120,7505115550093248009750285254524978),(122,124528251687765580307496985),(123,222655064268806),(125,37272417871696413768254015493040120478046674845721),(132,132506990575785),(133,111225787599529898595065903),(141,105563586494497),(146,7674638263315883827345),(147,106114617417881),(151,869295894494912657),(155,222104838832168),(162,1540294299177394201),(164,1666395641519497271),(167,96218610016391),(177,9298280512273448853643),(194,32340684347767820887670790),(198,138555109056627),(204,9298240005711634169904),(206,11807051193449410060320),(207,8634112159973145968687),(215,777458383382388615679209488424),(216,4362534944),(217,960756330244811219745385226272),(218,1053939631262097546),(221,72846414644858892733243558),(229,3288653839),(231,15975961310911032279054),(233,4722911482203949424665),(235,9335146978823103701131),(239,842268249215336463),(242,4722884455657577693222),(243,1819489987075645487),(247,4169428075404134309905),(249,1842034374364004401),(251,72845455256526777952116878),(259,1058470169796780170),(265,106115221495953),(268,1053968765232480270),(270,8855301948225745174700),(271,8634112159975159758928),(272,1080969475564880016),(273,299615645461810701747874029590),(283,34456378341592113233592338),(284,235852157026318),(285,824258249356419210),(287,1117024664621293736),(288,1058470169796796585),(289,134156727894237),(295,1089987120515678387),(296,132504104665233),(299,921139219441970303187357958226),(300,297140974715081595626671513649),(303,132506923163821),(307,134702456807590),(329,9150666030035837517881),(337,1135043458022514746),(340,9298240006267967234218),(341,1085496717980836020),(342,71032878224387470448255144),(346,136905371951218),(355,7505387856700126030729720984199195),(361,9187320822455069933703),(388,34155991687204313848217632),(391,100617193595030),(392,1612425022148493350),(395,220457719136328),(405,102264984453263),(412,196819561537574),(413,131955691233424),(422,1062978718434410635),(425,183624683593798),(426,1666468209958477874),(430,9866182799),(431,8486322025807343861928),(434,569507429509089999671020093454),(442,16107307089),(447,72844274646891662031397009),(450,1121528812594897041),(463,85771571175457),(464,1116998272919207993),(466,1917003),(480,15200693639618629533776),(497,69519950035413760782499974),(514,76171219020328988810092713),(518,9187519004479583609011),(519,1044959371249377344),(520,9150666051479267565734),(526,7822230218758660685967),(529,96768768655499),(534,9187568552324171129008),(536,1085484072120484009),(543,911198831170329078192247668784),(545,70375992811562),(546,576519582752784426),(548,2810193378726185513193622204389892451942400143),(549,1058470170803470504),(554,105561706594336),(556,37783101318056363772248104),(558,74962256289195869042901108),(561,1062978716488294539),(562,1058458625931321514),(564,1572993),(565,16711614645),(568,623996742093032377854448730280),(569,5111773884190569820362239156502682),(582,1085495065290580110),(587,1117025211289878585),(588,136352328237113),(591,73148720008360224731021484),(592,576524531696025650),(597,16309305525),(604,544997684231471129),(606,6863017558368784269427),(608,1085496716772614289),(614,132505177284623),(615,76171182126805101088407632),(623,139100771516449),(626,113648177664733993184927800),(627,15772475506),(630,1139547611231748280),(644,3539072),(648,931005871798895162593184317556),(649,16712106155),(650,11806956639300933394464),(651,213856219643910),(652,7464550728467797665528642026471471),(654,222652312666118),(655,224851335921670),(656,224853617901608),(657,3449143),(658,1661898635606425648),(660,3547451),(661,3383424),(662,623997044324487282064853745838),(664,136905372278937),(666,9187523489386238115992),(668,3318049),(669,3350817),(670,3187043),(671,222656742391880),(672,1441220604597829680),(674,8929061901822569136274),(675,38688024520596339288227872),(677,2941231),(678,4722830383870988599310),(680,3547439),(681,623996742166720263963106812087),(682,128104850071694),(683,576524531695837239),(684,105563586494520),(686,3449175),(687,3547447),(689,70372704010266),(692,183625623142414),(694,222659225526348),(696,102814874558598),(699,3547457),(700,9298280541963685331113),(701,195168951697480),(702,1094503917570973871),(704,224306009833544),(705,3383631),(706,85770497384490),(707,596758131813980357348623253679),(708,2744448),(709,3514703),(711,70730536107033769406750889),(713,132504104632497),(714,106114953126033),(715,3514711),(718,1116998273120706712),(720,3514715),(723,70375925669968),(724,129758144512204),(725,1139543212648317108),(727,37783396502000237560561704),(728,3383655),(729,1139544312495554773),(730,16712007797),(731,56523849896097559138762898),(734,3416427),(735,3481963),(736,126455515504777),(738,1139547611231649965),(739,576522881690099729),(740,190231753867290),(742,3416435),(743,3449203),(747,127558852821201),(750,3449209),(751,3449191),(752,70375925579858),(754,13356537211081242460207),(755,576529479565672540),(756,70373106647072),(757,3416411),(758,68727262290027),(759,3440768),(760,3473536),(761,70376462540888),(762,1058442131310518411),(763,131951059542065),(765,1080969473349263407),(773,131954281414705),(775,1116992773347090489),(778,8966176068551893704873),(779,1116998270905163831),(782,76170960576725032224301120),(784,132506990543017),(785,136352328237088),(787,1121528812326625449),(799,1080959577744744497),(801,111230030706492458335535158),(810,1062978719844008096),(813,1121529914053157037),(817,1504264402646474766),(819,594280736224041363850045808654),(820,175926222913568),(825,9298212957725321977899),(828,7674638254518985408648),(829,114910240563337),(830,9187573052624927801524),(832,1094503917638443208),(833,3383599),(834,13872496542763753201752),(835,576527280542253112),(836,3481959),(837,900812294585450633),(838,100617260703894),(839,576527279736946744),(840,9150666051479267770566),(841,576522881690370096),(842,1058448728514674830),(843,11142297321521979711530),(844,828762948495417479),(845,3506304),(846,576491542320398358),(847,1612416770911297606),(848,1094477525801844870),(849,109962371203209),(850,6789217058629136621704),(851,8855220860889174908960),(852,9003105606937009922230),(853,9335137998013805789329),(855,136901480063142),(857,3481935),(858,1035933473317584918),(859,3800389597394148646926),(860,3416379),(861,76169447916704787734986908),(862,136349642924089),(864,1040432131049119914),(865,3481903),(866,38688024520596339019743246),(867,1085468677548400809),(868,8929264559408224190609),(869,1040432131183337622),(870,3416445),(871,1121529910227468455),(872,106114953126063),(874,1058448728581857446),(875,1062978718233223343),(877,1441220604597764128),(878,8929138465216331677835),(879,188024206712854),(880,1121502420356202632),(882,1085494517078286505),(885,869297544165064857),(886,1044962120432017583),(888,128650578813027),(889,133056611278947),(891,842269899086766219),(892,9150670557827942449320),(894,3481969),(895,128453091245534903689412656),(896,134156727894228),(897,15772237997),(898,1135039063399211180),(899,9298240005715527057564),(900,4722659247634904195089),(901,6494024117452704669832),(902,9298244509318241452204),(903,76171219020309195453202601),(904,1080943083996586016),(905,98967926169768),(907,3099395317538511470598),(909,1855553419583291424),(910,8633913992245169733770),(911,1612345298024587311),(913,9335169527061367455956),(914,129207784136843),(915,129207784038539),(916,113643749955255696299065369),(917,1139544862318485724),(918,105565331071033),(919,11806780984074676707384),(920,11745468558),(921,1058448728514699406),(923,1630362445917151279),(924,139104597278829),(925,562985691509047338),(926,1612416766616289350),(927,1099011913835569335),(928,1711436585461702748),(929,10200997911),(930,1711436585998639196),(931,9150670557827942711496),(932,1062955076584824896),(933,1135044011537268948),(934,13872528070710124806169),(935,1121530463741853896),(936,136902151053472),(937,16711557289),(938,138554573168849),(940,106115020226720),(941,102266796662930),(942,138555110105300),(943,16174973137),(944,1094477526070509718),(945,1094477526070542490),(946,106115221528729),(948,954875282531164297),(949,133605831188693),(950,16712106153),(951,1094498968359362743),(952,563016481593032760),(954,73450877460084016800678022),(955,378343605217148934),(956,127007620407462),(957,111225640025577860217970735),(958,1441220604597829664),(959,8929061901823307538601),(960,1630371792169033826),(961,1121528813870252208),(962,563012083009781840),(963,132505110650929),(965,76171514199766513923891408),(967,1099011914909311159),(968,37783101309046965024325649),(969,70373710807054),(970,136902151184556),(972,1085494518957400233),(973,495231633054083373942468378758),(974,3408000),(975,70372703944730),(977,8966203114338980913327),(978,100616656593031),(979,113652604392412726822567977),(980,1121530463809020113),(982,13577744960948678787176),(983,136905573720217),(984,106113609965617),(985,109413756493959),(986,136904768413865),(987,8929066404873044705419),(988,72844864884135979764949048),(989,188023401283666),(993,116010826260627),(995,136904701657257),(996,11142914389993918423082),(997,1121529913046130869),(998,13208386729564038815782),(999,127558852821192),(1000,136905574195431),(1002,1080992019110232231),(1003,12416549031),(1005,4462655053787590042416666524139660),(1006,9298276039463033012434),(1007,1121528814004240556),(1008,139104530301141),(1009,139104597401805),(1011,98417969029258),(1013,1121528813870252205),(1014,101167352135815),(1016,68723839205408),(1020,9335169526511544410281),(1021,133605831123122),(1022,9298244509318174605513),(1023,9335151511563212128460),(1024,66497229585940075653529739),(1026,1121529914053157077),(1027,120960238985361),(1028,1040432681274515591),(1030,70374113493006),(1031,576496490189815840),(1034,13577380161132188672017),(1035,68727060914268),(1036,8597223194669492920498),(1037,75264635322574957228515506),(1038,563012083009585200),(1040,70373106712608),(1043,73146875099735434166681735),(1045,378343605150040070),(1048,6826106051974229491854),(1049,1121528813870399688),(1050,16711614581),(1051,16711065657),(1052,14020646962703608021049),(1055,12081045672),(1058,136904768495797),(1059,14027415690),(1060,1094504467595583690),(1061,74962293209700666021634215),(1064,8892371075658583056529),(1065,127008761258150),(1067,133053122240658),(1068,8929066404872709161106),(1069,11806479223655571660841),(1070,10201784459),(1071,940931148534689195368192213057),(1072,4746598883509989897574609851596936),(1073,101167351849095),(1074,9335169527061703000269),(1075,1094477526137757862),(1076,1094477526137757735),(1077,4612231016110881308737),(1078,1121502421899804825),(1079,9298280542513911357661),(1080,1135044011537342665),(1081,9335137998014074421417),(1082,9298240006267967610955),(1083,136901614207129),(1084,136904768495769),(1085,1135044011537080521),(1086,576524531696156754),(1087,136905506611381),(1088,1135044011537178808),(1090,136904701190243),(1091,136904768413849),(1092,136904701305001),(1093,190223229878298),(1094,76171514204273412018962632),(1095,190223229730842),(1096,139100301885597),(1097,1121529911972421813),(1099,66524816015392),(1100,73450729886136926427529384),(1101,136903493353653),(1102,9335169527061300281544),(1103,129207783997483),(1106,1085495067505270953),(1107,900812295659192457),(1108,132505111371949),(1110,136904701190297),(1111,188024206589974),(1112,188024206590022),(1114,563008781253165085),(1116,120960238952593),(1118,16712007861),(1120,14020646993490135195740),(1121,106113677533265),(1122,116009685147786),(1124,1058448728716075162),(1125,1058442131310518414),(1126,1094445086584299549),(1127,7626495532557135621407211329585192),(1129,1040432681274703918),(1130,1747432393037717551),(1131,14832697501),(1132,11806492703664101392409),(1133,1040428282691068039),(1134,1121528811319943328),(1135,72846451542859436610936974),(1136,1085463729074946190),(1137,199018786078762),(1138,129207784259722),(1139,12953387165),(1140,70427603630808318149271692),(1141,842273747041968275),(1143,1040428282691272873),(1144,842274297670353043),(1145,12953542824),(1146,8523413677836462317741),(1148,9150670557827942441133),(1149,8966135548799832473746),(1151,1040432681274695830),(1152,188024206442518),(1153,1121523862846480534),(1155,576487143736950822),(1156,11437499272096421175334),(1158,134155989352568),(1160,127008760971398),(1161,13208990287230585815110),(1162,1040455772025577647),(1163,13577884607723579703343),(1164,1058442681200779430),(1165,9664061455),(1166,105560699969583),(1167,183625354706958),(1168,69520614073150672412409991),(1170,4722830383871055749134),(1171,1540279455770402841),(1172,69823804929912089393676462),(1173,1657386792259166225),(1175,1135039063265132714),(1176,1094477526070321287),(1177,1884231),(1178,9664602193),(1179,6899915548466227757198),(1180,9298276039463032791218),(1181,102816283992218),(1182,623996742166819330510323900585),(1183,126456722677824),(1184,1094503917638443174),(1185,101716571013289),(1187,139104597278893),(1188,6862977020473640075402),(1189,1139539913509036205),(1190,132506722140336),(1191,9335137971074227364009),(1192,183625623142470),(1193,133049497845858),(1194,8486321992267675230262),(1195,435806883542358030672054009992),(1196,129758144512209),(1197,1058470169796796554),(1198,1058470170803527855),(1199,8892389095555858817184),(1200,138553297805468),(1201,1121502421899878560),(1202,131957099831405),(1203,623994626140594960057253593254),(1204,1040455770549117063),(1205,14228791441),(1206,96768768532615),(1207,130304208887976),(1208,828762948562706598),(1209,70729023460508926341406892),(1210,132503232192687),(1211,130303873360038),(1213,563012080190742560),(1214,842273747646120104),(1215,7416298266895443984529),(1216,1135039612953878729),(1217,1139543212648267957),(1218,13872514559911175585817),(1220,70375925481486),(1221,8633868956249164349520),(1222,105556874756128),(1223,1540297597712015382),(1224,1089950282312196177),(1228,9298253514860242010160),(1229,1094477526137757831),(1230,6899911046515666509959),(1231,1540297600731914262),(1233,136903225057464),(1234,1094477526070411414),(1238,8965959894120512315530),(1239,824258249557745814),(1241,9298240006267967250602),(1243,13577884581334226894896),(1245,8523238036351483216022),(1246,1040455771018829958),(1247,9187573055923462439080),(1248,936843840987472008),(1249,8671010152272834715817),(1250,16309346410),(1251,15503081578),(1252,136904701386921),(1253,106115221553305),(1254,106114684625049),(1255,1040455771018879110),(1256,11437499272096421175318),(1257,136901614297260),(1260,8633913996085943459883),(1261,10469466139),(1263,1441214007527989280),(1265,1504330933837889550),(1266,98967926202513),(1267,824257699600760999),(1268,7708226811946787259666526789640240),(1269,1058442681200550027),(1270,127008760971407),(1271,824255500577259655),(1272,132506990280849),(1273,9335174024610325127337),(1274,133605830836370),(1275,1396207697397170198),(1276,1121529914053157073),(1277,106114953052317),(1279,136905506693301),(1280,9335137998015349260457),(1282,55617303037778034624102534),(1283,16644243545),(1284,120960507445393),(1285,9335174032309187977361),(1287,9003105606937009897652),(1289,136905573802137),(1290,129206173704365),(1291,1414189110826254383),(1292,105563586428961),(1293,1666395091227172914),(1294,828762948696744074),(1295,13423403159),(1297,62126769430560),(1298,12550733953),(1299,12282405030),(1300,8929061902373466005673),(1301,102816418168989),(1302,136905372786861),(1303,16443080872),(1304,235850747658262),(1305,824254950418858126),(1306,136905573695660),(1307,1139547611231322284),(1310,9150404794861318774800),(1311,792356585258722914493996064800),(1312,1116992771736477728),(1313,134702188167317),(1314,7416419872881677353108),(1315,1121528811319795872),(1316,136905372786872),(1317,8966158054153451397289),(1318,16309174453),(1319,62870525914072482363588744),(1320,10470252679),(1321,1139547611231699154),(1322,544997684231733304),(1323,495231632500681051731047612550),(1324,66498779112442267255906444),(1325,131954280620064),(1326,8966135534505979953305),(1327,563016481593196636),(1328,127008761127081),(1329,136905506594969),(1330,1612345848115945519),(1331,68726725247041),(1332,12550733981),(1334,203417369460786),(1336,5111711971772808855189187672096916),(1337,133044866834483),(1340,824251651280019606),(1341,108203104088588605979025455),(1342,8523413681683813367961),(1343,6161933180681942270087),(1344,15975934312411535114254),(1346,1085473625417654417),(1348,131956831289415),(1349,139104932520117),(1350,16308322406),(1351,1360178906350878767),(1352,1121524965713928361),(1354,1058470170803527819),(1356,1103514962096447634),(1358,9298244509318174482601),(1359,172633795026994),(1360,1504264404861067278),(1365,9298240006267967512748),(1367,842273747645841542),(1370,9298240005715526909999),(1371,869290946692645017),(1374,11142698173774585741350),(1375,128651451138130),(1378,9150449853405299269784),(1380,96218677297201),(1381,70375657111574),(1382,8633913964753821999162),(1383,616566985868164850988013240472),(1384,1139543212648317132),(1385,1121496924341788841),(1389,131949784817756),(1390,1121502421832769696),(1391,13356005721448724783151),(1393,11806492730053185962031),(1394,16644964481),(1395,13208904651218371756102),(1398,16913465473),(1401,1630441619681263714),(1402,842273747176325270),(1403,6899906538517992652950),(1404,6899915548465623580718),(1405,96768432914478),(1407,576527280541990937),(1408,12215058455),(1409,128105521250476),(1410,101713416036384),(1411,3506368),(1412,1085494517749383337),(1413,13423403151),(1414,1914086473058410543),(1416,4888640140242279976045529305309356),(1418,3408064),(1420,8929282580403937681553),(1421,14027415695),(1423,1080943083996905520),(1424,1080969473349713967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088325,get4 s2088325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1414482631589 0x128c12b822709b6 0xf141a9832507e2 0x175407d8315068e) (w 0x3e407b851f0b5a 0x41427982f70156 0x304234838f0016 0x162c30680c50186)) (q (w 0x2c542e685a10b2e 0x245431440ab811a 0xd5c190873701f7 0x79c181411d86a6) (w 0xa14365828b0c52 0xe742508227045a 0x18c42d2811d07ae 0x3e407b83ef0a2e))) (q (q (w 0x17842e483fd058e 0x15dc055843d0692 0x2c5428485bd0b9a 0xe3c005810509e6) (w 0x23431784690c6e 0x183406280c30182 0x2242055c5a10b16 0x18e449989f31516)) (q (w 0x2ac2cb899f076a 0xe3c04684690d36 0x2c315860d0c6e 0x18e41508afe8157) (w 0x251c2e284b101f3 0x12c426180f8823b 0x1e6449983b481f3 0x1c0425485b30716)))) (q (q (q (w 0x18cc1a4844107da 0x114c0468b150b7a 0x18e20a1c0250a0e 0x1040238933131e) (w 0xa8439441438286 0x18c431a80470c72 0x5d601280410e56 0x18cc4b987370c51)) (q (w 0x50c060830f02ea 0x4fc07c850708a6 0x17bc2cb85dd023a 0x11a431785bd0d36) (w 0x18ac306808d162a 0x9400580ab05ea 0x3e617b800a8157 0x1774306874d0c71))) (q (q (w 0x47623486170bde 0x174c3ff8351062d 0xe6c20984bf084a 0xed41d88321066a) (w 0x283c25683f90716 0x8a40a0811d0962 0x185c34e8277044e 0x157c24a826f09e6)) (q (w 0x11a434d85970a12 0x21ca08ec0470e86 0x2ca0a1c45b0fc2 0x9bc023863908d2) (w 0xbcc17a80f9027e 0x47402080ab0016 0xbd417980f9027e 0x11e055800b004a))))) (q (q (q (q (w 0x2ce2348a730d39 0x11c05587430c2e 0x2ca07cc00b05e6 0x18da059c7430516) (w 0x2ac58a85cd0292 0x12c400582f3008e 0x47405984ee823b 0x2ac02380f905e6)) (q (w 0x2a023c62d0016 0x50418840ab85e6 0x5ac58584128167 0x22404883f902ee) (w 0xc741b083670e02 0x11423740f98632 0x4a4012850101f2 0x11c016800b05ee))) (q (q (w 0x3e43f0803e81f3 0x117207cc047004a 0x12410180770f4a 0x12c41b480910112) (w 0x118402d837d00d6 0x4a401287f90fc6 0xb405584690016 0x24cc111405b808e)) (q (w 0x18ac31c86350c62 0x25b434086290286 0xabc0b9817b01ae 0x3b406080a30516) (w 0x132405c80e50752 0x3e402d803f0636 0x11c0948025005a 0x1bfa02dc00b05ee)))) (q (q (q (w 0x18c42fb85f106f2 0x18bc31c86350bf2 0x1bb4314406b88d2 0xc84034872d082e) (w 0xdac1b68303136e 0xd242c585770dfa 0x1a6c28485f106f2 0x18d42fc89c50bee)) (q (w 0x11a4035862f0c72 0x1ec18140f98156 0x1b1c24c8a4100f7 0x11a40348629129e) (w 0x247c546411d8c5e 0x941f541758ad2 0x60e00580470252 0x162c2bb811d06d9))) (q (q (w 0x18cc34d85090692 0x50c08ec4690bf2 0x3e40c1837306f6 0xbdc055813f00b6) (w 0xac2d5405b8016 0x18dc08e838f0e56 0x16c0558469004a 0x2c2403082188057)) (q (w 0xe1c10b86ab011e 0x11c094802b005a 0xae05584690016 0x4fc01583730305) (w 0x104a015c00b05ee 0x3940bd816d143e 0x3e618d80b901da 0x5b40aa81571409)))))) (q (q (q (q (q (w 0xfac07c889d0ef2 0x2c0238129004a 0xb419d889c823b 0x14c1d44157867e) (w 0x1aa029c0b901ca 0x2564280805312d6 0xfac0ab811d07f6 0x2c0238129004a)) (q (w 0x14e02d80ab0056 0x1c8c3ff836107d5 0x11c094802509aa 0x16c029802b0016) (w 0xabc530845c80d7 0x12c41c4802d01da 0xc7405c87ff07d6 0x14c1fe806b0636))) (q (q (w 0x2c0238129004a 0xac02d80ab08d2 0xae00582f7027e 0x28d2029c2f50015) (w 0x22b4049405b8a02 0x177c09f83eb057e 0x2ac234805b0bde 0x4a401280530056)) (q (w 0x2e00582f7008e 0x24fc544892b0c05 0x24ac303402b864a 0x18c2023c65f0cea) (w 0x12841da8271080e 0x190c0158047071e 0x165c2ef86fd1416 0x1a6c2f785f1015a)))) (q (q (q (w 0x12c4234841702e2 0x14c43b682df09e2 0x9400582bf115a 0x11e174800a8057) (w 0x18bc49981450609 0x165c2bb860d0c6e 0x11a4214869b0a12 0x24cc48040538236)) (q (w 0x1272035c63700b7 0x18dc035838f110a 0x2c5434d85cd0b2e 0x2c04234876d0962) (w 0x4fc01580530f6a 0x11c00582e3146e 0x18a42fd898c8057 0x2c16f802a808f))) (q (q (w 0x18d433185f88057 0x1a6c209858b0642 0x544477846902ee 0x1ccc1fd80611386) (w 0x14e0d08b190482 0x137c055c9df0c5d 0xdcc45c811d8c52 0x2c1c2c5802506de)) (q (w 0x184234852b0ade 0x516005805300e6 0x23940bd841307f5 0x546001886302a6) (w 0x47420b87ad1171 0xfec22981550826 0x1dc0248727089e 0x1cc0a2832102a2))))) (q (q (q (q (w 0x15bc0058053004a 0x126234852b0b86 0x3e423d8a430e71 0x22e4098837301da) (w 0x227442e8917004a 0x10ac0be89bb0506 0x11a4005841702f6 0x2aa03bc1550056)) (q (w 0xcbc19b83eb0232 0x11a4295856f004a 0x1dc478800881f3 0x2c0aa841302f6) (w 0xcf404585fa80ef 0x5dc0be843508fa 0xd0a08ec469082e 0x17a421f40318062))) (q (q (w 0x14ac2e185fb1432 0xe0c018414588d2 0x22e405d83a88063 0xdac0f6893e8177) (w 0x227405d837308fe 0x140408e81450062 0xd14021839705d2 0x23942288453000e)) (q (w 0x3e403b83fb089a 0x14c3148b070b16 0xac234852b0b86 0x94005813f0092) (w 0x11a448e847e80ef 0x23c095805e823b 0x29b44c8405f8116 0x1a34187822700be)))) (q (q (q (w 0xdcc0018015003e 0x11f402f85fa802b 0x104c20b817702fa 0x114c08e8373002a) (w 0x1734234834f089e 0xfec1f68153162a 0x227200ac00311ca 0x1dc00a8319063a)) (q (w 0x4fc02986290092 0x11a429585c30016 0x294442c40158056 0x17ec5474049800a) (w 0x17e21580310826 0x47203bca190155 0x227403b80bb06e6 0xfec229850100be))) (q (q (w 0x216408087250096 0x14ac2e1856f072e 0x3e423485090aa2 0x18a400a82e90092) (w 0x2c012813f00a6 0x14041d4404b8056 0x9418e834f089e 0x2274215803080bf)) (q (w 0x264053807700be 0x14ac2b780530c52 0x2c174802b08d2 0x17e00388e507f6) (w 0xb5c1138a6d0c6d 0x1c47283ed00be 0xba402480f90096 0x18a458a85cd002a))))))) (q (q (q (q (q (q (w 0x18d4005813f00a6 0x18c200ac00b05be 0xa0c24c40498ef6 0x11a40f683030516) (w 0x18d455e81410c5e 0x18a42b7855105a2 0x14c234852b0a12 0x604005802b027e)) (q (w 0xb8c00582df002a 0x145431840158016 0x15bc31a8a410de6 0x2984318404b8a56) (w 0xb41b980ed0b4e 0x46408d8a1907d6 0x12c317405388d2 0x11a41fe80530097))) (q (q (w 0x16f431988e30c66 0x11a403f4053962a 0x60416b805f81de 0x12c471405380a6) (w 0x1fc07782d70302 0x12e58a85bd08d2 0x25ac1be83a70ffd 0x464012805307d6)) (q (w 0xba4319804b1432 0x2c171813f0016 0x18ba025c02b002a 0x2864029c4690e22) (w 0x290428a806a80ef 0x14ac2b7862f0c6a 0x1fe234869b0b2e 0x2bdc04cca5b0c51)))) (q (q (q (w 0x1fc06080ab9602 0x2aa05dc1190262 0x392055c0c109be 0x2ae06080ab005a) (w 0x3b405082af10ad 0x1fa07cc02d01ca 0xe9c05580f909be 0xfac4b5837d0ffe)) (q (w 0x12c16880770176 0x2c17182e9027e 0xb7c012802b002a 0x11450c40158016) (w 0x72c0f240458236 0x1e64499863106e2 0x1141a48a410bd2 0xff431b862f0c66))) (q (q (w 0x4fc234869b0b16 0x2c17182df05d2 0x12e0158025002a 0x11450081e108a9) (w 0x11a409f83fb05d2 0x12c16f8ad11306 0x2c012801510ca 0x1e3c52040158056)) (q (w 0x17a40f084310992 0xb8c09f804508d2 0xb7c174802b002a 0xb7c31780250016) (w 0x292c51f404b8016 0xa2c1c38b110c52 0x15dc0f083051612 0x18bc1fc85090bd2))))) (q (q (q (q (w 0xac0a180450096 0xb8c09f82e9002a 0x2c16f8469004a 0xc742338108808b) (w 0x2c171813f008a 0x12e010832e808b 0x554433817b0825 0x1fe2d8831080ef)) (q (w 0x1fc2b789df0c69 0xa0c0a0814d0c52 0x9140258077160a 0x38c16b404b8632) (w 0x255c00486a103aa 0x18a409886f7029e 0xe840fc89df147a 0xac18283070526))) (q (q (w 0xb7c23482e9002a 0x4fc0b5816f008a 0xa4a03bc00b05c6 0x2ae234830513be) (w 0x2ac2b985dd0a21 0x12c52040bb88d2 0x4fc16f8469008a 0x2c015801505c6)) (q (w 0x4645048a188097 0xb7c174804b01c7 0x18bc012831d0016 0x1c6a025c00b05be) (w 0x464098807f0c7e 0x219c0a0816f01da 0x29441d180d1055e 0x111c0518763072a)))) (q (q (q (w 0x1854346873f07ee 0x12203fc2450f1e 0x1bf431c8635138a 0x2b9a024c0ab0aea) (w 0x18d431c80ab9266 0x2b22080c5b101f3 0x4042b7830700ee 0x15f40d0824107da)) (q (w 0x10f422980490c52 0x1404025846f00fe 0x4fc16f8469008a 0xac00a82e905c6) (w 0x231425640498016 0x250c0ec86a101d6 0xb40d086f7029e 0x476292847e8213))) (q (q (w 0x7840f681090c51 0xdcc31a8499023a 0x46408d8a191172 0x1404237807f0092) (w 0xba400a802b08a6 0x11a401282e3027e 0x12c022800b05be 0x1f0c52283a08093)) (q (w 0x1fe14580a3013a 0xcc50e807702fd 0xa2c2f481e1063e 0x4fc2848577060a) (w 0x1f84071846905c6 0xba402580150092 0x1de012800b05be 0x10ac03b8a4b0c1d)))))) (q (q (q (q (q (w 0x2403f84af07f2 0xc14145831f0d42 0xb8c09f85090aee 0x1f8407184690056) (w 0xba402580150092 0x1de012800b05be 0x183c42e82450d19 0x3a40eb80d680ff)) (q (w 0x1fc01f80330d4e 0xc7c03b8007017e 0x14242bb83050516 0x11401582e3027e) (w 0x1243f080e308d2 0xb7c174804b002a 0x2902019c0250016 0xc1414580331336))) (q (q (w 0x38c23485090aee 0x9416f80490fc2 0xac00a800b05d2 0x5ec01886a68067) (w 0x18a405d899b0042 0x862348a511192 0xc42b786830f91 0x11a4145817b060a)) (q (w 0x151c018863e80ef 0x1dc433814102e2 0x18a406888eb0302 0xc623486150d1a) (w 0xe8418281010add 0x8419884690062 0x1ccc1ae85b68043 0x21a436240318342)))) (q (q (q (w 0x18fc05d891b055e 0x8401f80310c52 0x16a41f683f7094a 0x12c4071831f0066) (w 0xac02485070fc2 0xb8c09f82e9002a 0x2c16f8469004a 0xb7c317804b008a)) (q (w 0x2e00582e70016 0x88200ac1ed08fd 0x2022010c1bf0112 0x52c20440258566) (w 0x1254438402b8652 0x19441f7864e8063 0x1164aa86468067 0x12634783ab04ed))) (q (q (w 0x15a2025c8750789 0xdcc34940778b16 0x11a42e3407f87d6 0x27620b865d0c02) (w 0xde431886b70c55 0x180c49285fc8177 0x2fc05d8634817f 0x109c07580cf1236)) (q (w 0x3462fd84690682 0x105c08c88d700fd 0x246c05d80be80ff 0x1fc21380d10566) (w 0x17ec50c811908d2 0xa453f407f8c6a 0x34642581dc817f 0x1392071c1b510c1))))) (q (q (q (q (w 0x286c31940e9831a 0xec2084c6310203 0x158c31641438b2e 0x52e0028826828b) (w 0x27d405380a31349 0x6320a7c2450ede 0x15bc18141518f5e 0xf442c041558a56)) (q (w 0x18ec3c2863482af 0x18d43c8862e82d7 0x10bc45284f082df 0x16b425b809682e3) (w 0xd2c1a4851d0eee 0x1d6416d8b02812f 0x61c2d7417f8626 0xf3c1c685e08307))) (q (q (w 0x6260d0892e830f 0x1a520c7c11301d9 0x9da0c8c01d002e 0xefc49341a7852e) (w 0x6fe12d86ca8373 0x20820e3c2a1112d 0x75617f846909ba 0x16720ebc08d0c5d)) (q (w 0x2340d58009019a 0x41e08387448357 0x1df20f2c58912a1 0x148c4e841e99072) (w 0x18cc0c5862c83e3 0x156a0fac46905be 0x1a433341f9961a 0xc4a0fdc6490c0a)))) (q (q (q (w 0x289423482150e1e 0x2bc23482db03ea 0x342dc421783ea 0x194013802b0652) (w 0x8cc12881850bfe 0x9e4145828f052a 0x11a406381f904ee 0x1ada006c1470316)) (q (w 0x17fc1f5806906e6 0xaf454281e11102 0x11a4006861110da 0x193c15182b5092a) (w 0xff429680330316 0x143432982b5092a 0x85c4ec86730546 0x724234808d03ea))) (q (q (w 0x11a2006c6330316 0x62c31680af05be 0xb7c57640278c66 0x9c23480510c5a) (w 0x36319818b001a 0x9e34b854b14f5 0xae326850b0c95 0x294a019c05115d9)) (q (w 0x19657284ed1522 0x2a412e824d061a 0x11a404682df0eb6 0x6144b18ae4830b) (w 0x11a405782f1027e 0x19409f418584ba 0xb7c3ad824d0152 0x11a4185825d011a)))))))) (q (q (q (q (q (q (q (w 0x1960578185037a 0x932054c00b015d 0x14415a849511ba 0x19412e8469011a) (w 0x234015406595da 0x2c032402b88d2 0x1a5c3d8890880cb 0x159c2b286c30a46)) (q (w 0x51c23482310592 0x7d649c8636830b 0x194006802b030a 0x186a015c3ff07f2) (w 0x19344738065916a 0xad415d8633030a 0xc34006808d0056 0x11a4189862d08d2))) (q (q (w 0xaec479402b8066 0x11a4019802b0626 0x142c335402b95da 0x11a45128a9d0cda) (w 0x144523813e8067 0x11a416d82d90066 0x1443ac84688067 0xbbc3ef8492830b)) (q (w 0x15a430f845306e6 0x61403488b50e6e 0xb242b386b30b7e 0x193c32286650462) (w 0xff4296866d0c06 0x11a404682b5092a 0x7240158033001a 0x10141f5402b95da)))) (q (q (q (w 0x616454813e8067 0x1d6418984690066 0xac1c38469026a 0xbac45a861e8057) (w 0x4fc33686650c9e 0x34015820f042a 0xad424a83fd0a5a 0xb640e48469011a)) (q (w 0xac1078215027e 0x194320403388d2 0x164c32682d905d6 0xac01981470c8e) (w 0x196234808d001a 0x234323804511c5 0x11a2022c2b508d2 0x9c20b813f108a))) (q (q (w 0x1143198033056a 0x1940e685490b7a 0xad424a83fd0a5a 0x83c10a81c9011a) (w 0x34234802b03c2 0x9e2578636801b 0x36005800d15d9 0xe2c1f6849b004d)) (q (w 0x3600680a88057 0x10da019c3f71365 0x117c216404587ee 0x121424f4065841e) (w 0x1d6416c88bd0842 0x340e48065027e 0xad424a8469148e 0x144054400d8152))))) (q (q (q (q (w 0x2c576400d801a 0x50a006c00d00cb 0x8544e641358716 0x7364fb84148287) (w 0x2ba0fcc93306d5 0x11a400686290412 0x28b41af40af8016 0x2341898a470f2a)) (q (w 0x2a4057806508d2 0x2a4028800d0c52 0x6dc3ca40af80ca 0x82405780650626) (w 0x144006862908d2 0x2b2c006c0650152 0x1961bc81ee80a3 0x11042f084f510f9))) (q (q (w 0x341a485f10b7e 0x18bc2fb898c8153 0x7be3f589be815f 0x1d3c18d8961007d) (w 0x1d0427d89c50962 0x18ec1ea852b0bc6 0x46c30c86350016 0x175a01fc00d1432)) (q (w 0xc04347420f847e 0xeec10ac3770902 0x170c2f1885f0836 0x18ec1ea852b0ade) (w 0x18bc31a86390016 0xfe006803f0c32 0x14ac2e1841b0429 0x11644f44215801a)))) (q (q (q (w 0x34181829b053e 0x22620f9c58103e6 0x82c0a788670816 0x122c316828b0932) (w 0x188446687b913e2 0x14ac2f184fd08a6 0x2c31d83d5070e 0x3450c803f0c32)) (q (w 0xa2c2f188c08417 0xf543dc852b0416 0xfc30c800b0c76 0x290201fc62f001a) (w 0x12a439f83f913f2 0x18d422984b1091e 0xe2c3a084fd09f6 0x178431685e303c2))) (q (q (w 0xf54466852b0bd2 0xfc30c863b0c66 0x82e006800b0c5e 0x100c20b81d51219) (w 0x13ec29e84b107ea 0x15bc2f1828b0366 0x17bc29588210bbe 0x1041ea86311266)) (q (w 0xfc24a86190c76 0x82c21e800b0c5e 0x65c154403f801a 0x1cc44b1813e8083) (w 0xd2433741d58da2 0xe2c20b83cb0a32 0x25ac26283a909d6 0xe1c1f28373021e)))))) (q (q (q (q (q (w 0x21b458a85eb01de 0x43e006852b0b86 0x1d3c10bc4c512d5 0x8861c183870cfa) (w 0x10c4b5804d14b1 0x18a2026c37d069e 0x6f43988035021e 0xb9405c8a7101ca)) (q (w 0x284c06b813f0416 0x131453187af0eda 0xc00583e907ca 0x45a087c31b000e) (w 0xf9402a80b900be 0x18ea02ac3e910da 0x12c4319861d0216 0x170c28c841709d6))) (q (q (w 0x2c1b9852b0c6a 0x134c09f405f801a 0x1c2c43b802d09de 0x17c31481db032a) (w 0xe1c1f4886d00aa 0xadc44d410b92d6 0xe1c2ca805e8447 0x872114c9e50c52)) (q (w 0x2e437080ed037a 0xfa404289e50452 0x18a2114c223070e 0x154085805f00da) (w 0xe1c4b5822910da 0x1cc4314405587d2 0x278c03084cd027e 0x3434d858b06e6)))) (q (q (q (w 0x5c15980d680db 0xd7433d80e501da 0x8b6398813e8217 0xc6c1fe883300d9) (w 0x8be19d85310446 0x2e4085822d043d 0xdcc11788050416 0x21b419d85310446)) (q (w 0x162c0ba420b87d2 0x8b6006821f8d36 0x18a4216822f9236 0x82c09f825f08be) (w 0xcec298822306e6 0xfec4ac819e8417 0x584209419f86e6 0x28541a78003065e))) (q (q (w 0x86c0cf883307fa 0x67e24484870c52 0x42c0cf88e1027d 0x21e427584c5074e) (w 0x82c2448713110e 0xc74111833b0a62 0x18ea085c3e90636 0x15bc0cfc62f0a82)) (q (w 0x20fa105c00d0a56 0x1d2c2788a63057e 0x87a11ac10b0016 0x12b4205824b03be) (w 0x77e00683950e02 0xaf410fc1bd0449 0x42c3af823502ee 0x87e0bb821e844b))))) (q (q (q (q (w 0x13bc10f8765145d 0x8d40bb810b0ebe 0x129440c421f844a 0x12bc1408414844b) (w 0x1e6c0668395044a 0xcf41f48809065e 0x278c540858c844b 0x129448d85fb12b2)) (q (w 0x2b4c43382830c52 0x135c11284370faa 0x21b408583730016 0xacc3d783e9043e) (w 0x221c19e838906c2 0x9b43f68a56844b 0x89211ac13b04c2 0xacc19e82350ebe))) (q (q (w 0x42c1f488870f5e 0x8be1178628844b 0x3ac05880d712da 0x10dc01f817d01da) (w 0x21b41b9800b111a 0x1d7c4d183e9043e 0x2c6085822509e2 0x25b431485fb0331)) (q (w 0x35e006800b082e 0x5f631485fb163d 0x21b406b80eb0026 0x1d7c20b83e9043e) (w 0x4e006810b09e2 0x212400980351409 0xfa410f886d007e 0x1d7c1c4835906c2)))) (q (q (q (w 0x22b44d1810b044a 0x1a2c07640138162 0x4c26b826d01ce 0x13bc4d180b1115a) (w 0x4e08583e90016 0x1fc2fd880f0139 0xd6006828b0c52 0x25a40ae891907f9)) (q (w 0x87c436813f006a 0x4c15f82b707d2 0x42c005874b0ebe 0x1fe1d2836c806b) (w 0x340ca834d1315 0x8c40c9862c813b 0x170c291864304e6 0x76c0a0852b0bde))) (q (q (w 0x4fc04e807103ba 0xd40be800d0c6e 0x105c3af838906c2 0xdcc005887b0e96) (w 0xfa410f886d0216 0xafc15b828b044a 0x77201ac00d0026 0x2c8431481df06ba)) (q (w 0x105c27487010816 0x8b204ec65b06e6 0xdcc39880b180c2 0x1de419740d7827e) (w 0x35e06b81610826 0x18a448d858906dd 0x104c190801b03ba 0x574117417d801a))))))) (q (q (q (q (q (q (w 0x4fc04e80d702fa 0x21b40858373006a 0xadc11283e9043e 0x23ea01ac013057e) (w 0xd7c0028193072a 0x278c48d862907c6 0x341fc869b0b16 0xd9405d81fa813b)) (q (w 0x2ee314891b0bf6 0x4fc3af809d055a 0x1d7c446409d86e6 0xafc01a809d10f6) (w 0x21b41128013056e 0xfa4005810b043e 0xd605f81648027 0xab40ee806113c5))) (q (q (w 0x2c6c22589e2813b 0x7e205fc37300c2 0x35e1b9844b068a 0x18ec31a89650029) (w 0x18a200ac00d0c5e 0x35c00a8229013a 0xdcc15f82bd006a 0xe9c11183fb07d2)) (q (w 0x170c1c1888d0e9e 0xe1c34d858b0a56 0x56006800b0026 0x13c4076802d086d) (w 0xd41598014806b 0x2c446874f074e 0x4c1c1838707d2 0xfb40068952802b)))) (q (q (q (w 0x13a404ec5d7006b 0x1a4a06bc0150962 0x105c3148635123a 0x2b3432b410b801a) (w 0x3431a858508f6 0x76c0c0852b0b86 0x214040810b1196 0x4fc49d80e514e2)) (q (w 0xe5c12780a70146 0x35c27583a9082e 0xfa41f283730016 0x544568013070e) (w 0x3415982bd056e 0x18a44b480088103 0xff402a822900be 0x20405a80b9057a))) (q (q (w 0xdf41c38015063e 0x27aa02fc0130706 0x256442389290382 0x4fc1be83830896) (w 0x102c364810a810b 0x13ac02f813f010a 0xaf418f8081074e 0xe0c1b982b3056e)) (q (w 0x22b4009838706fa 0xf0431a4015802a 0xd44ac84530a56 0x105c258838706e6) (w 0x4c00a84ef09e2 0x45c267405f801a 0x17c02a8009013e 0x39c07680290106))))) (q (q (q (q (w 0xdcc00584d7074e 0x4c1c383e907ca 0x13c420b84ef0962 0x134c4b54055802a) (w 0x4c00a84ef00aa 0x4c10b84ee802b 0x43c0814055802a 0x45c1c982e50656)) (q (w 0x25ac26280b90752 0xfc02680590442 0x15415f82bd027e 0xf94009801514c6) (w 0x764383401387d2 0xb6c50785130816 0x4c160820d05de 0xe0c3a784eb0016))) (q (q (w 0x563b6813f070e 0x1d24026c00d15c5 0x170c2bb858306da 0x15600585190b96) (w 0x18d44b281ed0239 0x1b04314862f0c76 0xdcc00581bd0a26 0xe0c3a7800d011a)) (q (w 0x1db409f8015070e 0x564b5828b098a 0x1db43a78033006d 0xc7c001804f098a) (w 0x8844238b1b0086 0xe1c1c1837d002a 0x5600983e90016 0xdcc19d825f045d)))) (q (q (q (w 0xce3b6813f002a 0xcc380875f0089 0xce275876d067a 0x118c314891b1019) (w 0x1c0c0e28345108e 0x10e0068373037a 0x11617282db007d 0xd744a686950175)) (q (w 0x5b44a0817306e6 0x113c3af8704809f 0x2c423805d05aa 0x11ca02ec3e907ca) (w 0x2c0d280ff129a 0x13c05e805c80bf 0x4c17d805f0f6a 0xfa43a8803f0016))) (q (q (w 0x54021813f02e6 0x13e01984c509d2 0x246c31882390a9d 0x1b5c0c086290f92) (w 0x13c1bd8361089e 0x250417d805f108e 0x1d440b68173007e 0x13142748043027e)) (q (w 0xfa41b9800b0066 0x107408b4033802a 0xfa40d482d503ba 0x5f4490404387ca) (w 0x10c4a180730eea 0xfc0bc816d06e6 0xc6403a817302f6 0x3fc3ed404386c6)))))) (q (q (q (q (q (w 0xf941b18043000e 0x2be2021c03f07d2 0x162c4f180611236 0x10c1c487790d36) (w 0x1db43da870d098a 0x1d440bd816d02e6 0x4c1f48373027e 0x340058033002a)) (q (w 0x2c40ea4043808a 0x1d7c1778ab50c52 0x13e00583e906e6 0x131440283f90d51) (w 0x54046804f0676 0x512027c0430066 0x89c1d18a7101de 0x20141fc87fb0952))) (q (q (w 0xfa41f2833b098a 0x10c0058033002a 0x176006804f007e 0x18ec2fc811f02dd) (w 0x1d7c319860d0c5e 0x4c1b9804f00ba 0x560058033002a 0x5409f875105f5)) (q (w 0x561f4800b0086 0x18a434d891b00ed 0xdcc4ac88f50c66 0x65c0854033801a) (w 0x4fc01983fd08ca 0xb041c4836106b2 0x135c0bd875f0e9e 0x21ec00983730e96)))) (q (q (q (w 0x1b2019c0150016 0x1ea42448043885a 0xcec00a84eb0fa2 0x18a2027c1390066) (w 0x2fc4f1848d099a 0x4e41b9869b0b16 0x176006801507f6 0xfec02e845f12b1)) (q (w 0x12c4274809d002a 0xcc19d8015009e 0x254a019c00b05f6 0x1b7454a404f87da) (w 0x2b3c19680230012 0x1d43b684b1006a 0xcbc209806a8047 0x17bc2ae8023000a))) (q (q (w 0xcec4b3857900e6 0x5e43da874b1602 0x4e40bd816d02e6 0x2c00a887b0026) (w 0x1562011c00d0066 0x4fc009805d85ca 0x8e14580330046 0x17bc31581f10c59)) (q (w 0x18dc14582db001a 0x8c04680131602 0x8c3a8813f002a 0x2c6c02b402387d2) (w 0x7543834033908e 0x18403f40578016 0x162c019844f00ae 0x6dc10682ef0d36))))) (q (q (q (q (w 0x1d443aa813f05b6 0x2c00983e906e6 0x15e0068023070e 0x18a420b80550c69) (w 0x162c05f86c10bae 0x4e4160828b06e6 0xe1c1be800b08da 0x15603081b7037a)) (q (w 0x151202fc00d0d35 0x14351801100ba 0x17c02a8037010e 0xa2c1f481c3037a) (w 0x21ec1fe81390582 0x15c011800b002a 0xcc38140378026 0xdc1f48013037a))) (q (q (w 0x157403540238046 0x2c0401a87c70bde 0x5ec3b687b50962 0x4c00a8023027e) (w 0x10a00ac263001a 0x13bc3af84d3098a 0x122421784831492 0x2562011c01509e2)) (q (w 0x259431d403388a6 0xdcc23d845312b2 0x8c00a84f1082e 0x34005852b0b86) (w 0x12c402780230c6a 0xd6006801509de 0xfa41898751107d 0x542778035098e)))) (q (q (q (w 0x2944b58448806f 0x42c0ec81db0816 0x4fc0de82e5036e 0xf941b9800b086e) (w 0x268c278801307d2 0x13bc26284c70046 0xd401b803f002a 0x17bc2ef80928027)) (q (w 0x10a400581390e0a 0x8c00a84f10026 0x26640554013801a 0x177c31786390bee) (w 0xfb41b986350bde 0x2c26c87010ebe 0x39a00ac00d0026 0x1a9405b833f0d16))) (q (q (w 0x47c30640238276 0xde01180358bf2 0x1d7c13180530c5e 0x5601f83e9002a) (w 0x18cc366803309f1 0x21f440e8b1507da 0x18bc31d86350bee 0x2c1b9838f031a)) (q (w 0x1d7c00680130c6e 0x1e044e24015802a 0x18e431d86350156 0x17c42ef85bf0067) (w 0x1d7c38083ed0bde 0x3400580130eba 0x18b42ab862a8087 0x2340218637031a))))))))) (q (q (q (q (q (q (q (q (w 0x340058013002a 0x133419080fa802b 0x1bcc4c481e50c62 0x13e422989590c66) (w 0x5244a9862b07da 0x18ec1b98495031a 0x17bc2e7852b0bc6 0x10e006800b0026)) (q (w 0x25d43f88263006d 0xf0c1b5403783c2 0x56c3cf8a671266 0x3440ee818108a6) (w 0x234317803703b6 0x18ec466861907d2 0x5d4266862900c2 0x162c31680430c6e))) (q (q (w 0xcec1b980130d36 0xde006800b002a 0x18bc24c807b0ef9 0x1d64418404f801a) (w 0x13c17782090626 0x1842668629006e 0x18dc46681750c32 0x1a6c2b7858b0086)) (q (w 0xcec1f483730a56 0x17e4005863b002a 0x5600680130c5a 0x29e407288a70511) (w 0x8240bf870c806f 0xdaa021c2db12be 0x271434d89330b16 0xf54000404f801a)))) (q (q (q (w 0x223c1e2806700c6 0x162c2d0823306da 0x341c7869b0942 0xdcc0278637031a) (w 0x2c31d8013058a 0x15343184001887a 0x18a40c085d7099a 0x25742288aab0906)) (q (w 0x6344a983ed12b2 0x2c00986370e06 0xca027c00d0c56 0x18a446f895d07da) (w 0x16fc48f80611236 0x17c431885df0b16 0x13c4e285ef0d36 0xdcc21e8001068a))) (q (q (w 0x2c2fc8013002a 0x175a000c00d0c56 0x5ac3c0841707da 0x2c31d83730c6a) (w 0x105c0a08048809f 0x17bc29185d7082a 0xfa024c00d0642 0x1b9402483fd14d2)) (q (w 0x18a402784970086 0x18c4190836d1236 0x169c0f2858b0b7e 0x18cc1d2869b0be2) (w 0x2c31c862b0002 0x4c00a83e906e6 0x20043b14001801a 0x33c06680090ae2))))) (q (q (q (q (w 0xe043af80b9006e 0x23401f83e907ca 0xde0008015048a 0x3343ae83950e7d) (w 0x154a021c00b134a 0x3f407f89ad072a 0xfc01b833b0086 0x23400a80130016)) (q (w 0xd441040378002 0x34046862f0d7a 0x17a40f586288087 0xa0c060806b02b6) (w 0x18bc0d8828b050a 0x89c2f7855d011a 0x3431b838f0942 0x28ac4de806a8093))) (q (q (w 0x1fb414280230182 0xfb42f7855d07d2 0xe3c250822712a6 0x18dc0c68049073e) (w 0x17e402180370016 0x23431780150026 0x29a2011c00d0002 0x1241cf8023055e)) (q (w 0x10c01b8637031a 0x404685f90c5e 0x6009800b002a 0xa2c157820f01d1) (w 0xfb429585db0c6a 0x4c31b818d12a6 0x340058001070e 0x304348806a802b)))) (q (q (q (w 0x543f68285065e 0xd54113855d0706 0xfb431d85ef0b9e 0x4c31b818d12a6) (w 0x340058001070e 0x8ac46784f8802b 0xd543d380150c56 0x18e41b98637031a)) (q (w 0x25ac1cc86350c76 0x14ac2f185db0b86 0x41c385ef0b9e 0x56006800b0026) (w 0xe1c229895912c9 0x8e005863b0002 0x1af40468417081d 0x18ac1f683af09c2))) (q (q (w 0x74c4a983bf0e9a 0x540c6838f0c1a 0x14ac2ed86390c6e 0x2c00985ef0aba) (w 0x175c1884015801a 0x11fc23d81cb082e 0xcc0ba83ed0046 0x177c2c585bf002a)) (q (w 0x17bc34d85f10b86 0xdcc00586350a56 0x3400083870026 0xe3c259887c8003) (w 0x115c2f34013801a 0x6ba00ac00d07a2 0x8e0b48231051a 0x18da019c23d0c6d)))))) (q (q (q (q (q (w 0x12a431b4037898e 0x12625686368087 0x138a027c49507f9 0x3427b4055801a) (w 0x17600684f880af 0x18da031c00d09f5 0x131431b4067848a 0x1b6124863680d7)) (q (w 0xc1203ac2470c6d 0x1b3c31b4077801a 0x1fe24a83fa80f7 0x18da040c4950e95) (w 0x3434e40858fba 0x2763b086368127 0x1a1a04fc00d0a55 0x3428440a3801a))) (q (q (w 0x29e00685ee814b 0x17c2058c00d0f39 0x342f040b5801a 0x2ee3b58636816f) (w 0x18da05ec49510dd 0x21fc31b40bf8e02 0x34600685f2819b 0x151206bc00d11b1)) (q (w 0x12543db40e7892a 0x3ee006887c81db 0x18da07ec99b0c6d 0x24f431b40ff90ce) (w 0x42e44986368207 0x1e4a087c8fb0c6d 0x342f44117801a 0x47e3e58636823b)))) (q (q (q (w 0x1e7a0a2c00d120d 0x297431b415d801a 0x5ae255863682cb 0x1a3a078c49501e1) (w 0x1254514416f801a 0x5f60068abe82f7 0x5fe31b800d1199 0x1dfa0cac7630c6d)) (q (w 0x344074197892a 0x6be4ff86368333 0x11120dbc00d0e11 0x3422141c1801a) (w 0x72e5268636838b 0x169a0e9c4950b91 0x90c31b41d5801a 0x77e32d863683b7))) (q (q (w 0x12820f2c00d136d 0x24c431b41f1801a 0x7ee006821883f3 0x2052104c5e50c6d) (w 0x5d431b420d801a 0x6ce00681b282eb 0x3a20a5c4950295 0x340aa40e9801a)) (q (w 0x25e006809682ab 0x18da107c4951531 0x340c3414f829e 0x85e3d18636830f) (w 0x18da006c00d03d1 0x298c31b41e983de 0xfe01f863683df 0x1c3a022c0450c6d))))) (q (q (q (q (w 0xa440d842198272 0x8862588062843f 0x88e457859700bd 0xfaa112c0011171) (w 0x44c504418f831e 0x20c1f540b98172 0x63a017c02f11ae 0xb4044808f02e6)) (q (w 0x20e05c80e4805b 0x10a05cc2270091 0x1a2405a40438716 0x44e1c781f081cb) (w 0x63e09c819306bd 0x64e10880590121 0x244a05cc4b10171 0x155409f421187da))) (q (q (w 0x8ae06382228453 0x298447781a1009d 0x13c4f6422d82e6 0x6860ec81dd0342) (w 0x20618d84270101 0x222a117c26b0d75 0x28c402f423587aa 0x22e0e1808a8473)) (q (w 0x69a0e1c0510c61 0x86423841a7818e 0x4741ce82588433 0x8f62f688170362) (w 0x100420b84130c61 0x6e40b781410642 0x157c3068297034e 0x69e02f8597014a)))) (q (q (q (w 0x6e6317860b0cd1 0x69e26d8a07034d 0x4f4153899d0159 0x1df401186da827b) (w 0x4f609e82d28047 0xfa0b0c7c702c1 0x109c29a423f91ae 0x5f2120c075063e)) (q (w 0x13a43e74243879a 0xfc4b0822f0eba 0x90a117c1db07ce 0x1c2121c4e70716) (w 0x235c120873112fe 0x58411782ef07be 0x28403a806d1222 0x4fc00280070136))) (q (q (w 0x1f1c0ed802704c2 0x1e05d8243010a 0x43c022c045027d 0x1f1c0ed802704c2) (w 0x1c05d8243010a 0x234206823e800f 0x90c0138085000e 0x20dc04940078176)) (q (w 0xd40d8406d83e2 0x5cc0bc808703ae 0x3f409f828b055e 0xb84172857103f2) (w 0x5c2038c10d0222 0x10cc46b40858002 0xafc01f84f107d6 0x26e08c8750810f))))))) (q (q (q (q (q (q (w 0x24201ac0350c5d 0xd41ef8769022a 0x401f83eb0ea6 0x26c3b6806b0232) (w 0x1d44000808680d7 0x21a035c06b0232 0x5dc4e5803f0252 0x21e15f800109e2)) (q (w 0x4ac048c60b03c9 0x105c21988d707d6 0x170c01f800109e2 0x24cc11c409b813e) (w 0x9d411380270716 0xa2c1588b010c56 0x26c053852307f2 0x16f45794027810e))) (q (q (w 0x15e404d40878162 0xfb4579409b8016 0x2c42de809b14c2 0x9e0058579004e) (w 0x105c31a88c3099d 0x4b427784f10962 0x15e401382bb0626 0x11a013c7530016)) (q (w 0xcc400d81dd011e 0xa2c0b681790686 0xfac46b843309e2 0x1d4c01f800102e2) (w 0x11e035802709ce 0x27c2e184170121 0x13c414580ae8123 0x11c09581710122)))) (q (q (q (w 0x11e035803f0002 0x18c431a8aa10bf1 0x1ae48d80b50d66 0x4b417e807b0da9) (w 0x4e409d820115ba 0x1aa03dc2bb0016 0x84c03d86290c4e 0x9c27380470576)) (q (w 0x25bc24740278002 0x1c5a023c1ff11c2 0xf141e5803906a6 0xeec1db8777022e) (w 0x15dc0064039871e 0x1c94076406b8d9a 0x4a41f5407b92b6 0x1dc0b480948123))) (q (q (w 0x2562bb85290cd2 0x6ca017c02f0105 0x1c40ca40838a2e 0x28c05c809280e3) (w 0x28609d858e8137 0x39a05cc58707f1 0x7ac3f840bb82be 0x3b631485f90c76)) (q (w 0x18ba072c0e50f99 0xa2c09281e102aa 0x18ec435860881fb 0x18d404f85c31256) (w 0xccc1e680fd03ae 0x4005843b07d6 0x4a400d8413082e 0x4e4144825b0586))))) (q (q (q (q (w 0x64073803f10c6 0x3f60468005002e 0x64c03981ff0375 0x4161812901fa) (w 0x218c144825b001e 0x5c00c80e7007e 0x3f609c808d000a 0xc22086c3490381)) (q (w 0x6040ec81e1126a 0x18cc0eb8635021a 0xfac08c812b00e6 0x3f4210842711ae) (w 0xfb41fc8413082e 0x218c145801b0002 0x5c00c80e7007e 0x2ba07ec08d000a))) (q (q (w 0x4ac4e040af806a 0x7840dd80ae821b 0x1cc01a862f0332 0x7ea057c001021a) (w 0x1cc4bb88f906ea 0x2bc09482b31382 0x18400080fd082a 0x218c145800f0036)) (q (w 0x5c00c80e7007e 0x5d200dc08d000a 0x97c02f858b06ea 0x400d810d00e6) (w 0x39c01f800f00c2 0x23400280170032 0x218c144825b05f6 0x2c0468019002e)))) (q (q (q (w 0x18c45038a54801f 0x22200dc6350c72 0x82017c12b005e 0x4c4047813f03fa) (w 0x23401487a5054a 0x27bc31440218002 0x23410581e103da 0x184c25c86608053)) (q (w 0x23431a80290cb2 0x84305819e8053 0x3c046828b0052 0x86005809f0ade) (w 0xa606780b3050d 0x1a2401486bd0035 0x2343178021016a 0xfb400984e68037))) (q (q (w 0x1af2010c4110e3a 0x18a4026828b1012 0x18d404f80210ade 0x57c0eb863b0c72) (w 0x3c00580030036 0x11c50b86288037 0xa2409f89c7044e 0x202406782a50176)) (q (w 0x3c00080050f4a 0x1e1c2a0402182be 0xa650386bd02de 0x2c42b786b90042) (w 0x6c0008639013e 0x18b400581d70c76 0x15bc01486388043 0xfb405f4029813e)))))) (q (q (q (q (q (w 0x100c18d84b10966 0x114c20b843900ba 0x27c2f186f90922 0x246a023c0b50d12) (w 0x18a454f81d1005e 0x1a6411381410b82 0x67c14587ed050e 0x1e94067804703c2)) (q (w 0x15bc36186b90052 0x18c404f80b50162 0x18ec31789330c72 0x3c0058001011a) (w 0x6e31680210036 0x170401f812901d5 0x1fb41438699041e 0xacc01287af019e))) (q (q (w 0x8600d8005011a 0x4fc086803501a9 0x18c420384171206 0x6c000863b1266) (w 0x2d4344809f0ade 0x2c046814102a6 0x227c0ae402f8042 0xfc4ed807f03a6)) (q (w 0x2c1c31685a10006 0x1704017405d811a 0xd2017c62900ba 0x1df431a811903ee) (w 0x4fc026c63b009a 0xa1c14582b1054e 0x27c2b7805d005e 0x2c000808d0c52)))) (q (q (q (w 0xbe010801b001e 0x52c1448033027d 0xc0ac89491466 0x27c2b7804c80e7) (w 0xa1c01f828b13a6 0x18a4017815f0176 0x4002808d00e6 0x8400d800f0016)) (q (w 0x1fc40708222805f 0x18ec3068209033e 0x15bc2df863503da 0x234314809f016a) (w 0xfb406080210016 0x7c2098421082a 0x13600d802f003a 0x1344a486af0451))) (q (q (w 0x6c00780030826 0x136017801d003e 0x289c09f8197004d 0x3c001894912da) (w 0x12f2007c01d0036 0x6c09f80270562 0x43401a80ec8037 0x3c02e8a270036)) (q (w 0xbc008801d009a 0x840058001011a 0x44a007c08d0c5e 0x89c005801b831a) (w 0x57c01280cf0512 0x4f40958a4e8043 0x6dc39786390bf2 0xa2c0088017130a))))) (q (q (q (q (w 0x404682830512 0x75c31d815f001e 0x27c2ed856f0016 0x201c2fc40258c1a) (w 0x214c0db872f11ae 0x128c05683ed0516 0x183401282270036 0x27c053856f0b9e)) (q (w 0x57c0078001011a 0x75c010863b071e 0x13c20a401b8016 0x23fc3d980218322) (w 0x7c010402582be 0x6f44be401f82be 0x94116801f0512 0x3c00d86290342))) (q (q (w 0x289c49b401b82be 0x3c0af80ff03f2 0xd40cc401f8036 0x38c2ce87830c7e) (w 0xa2c00f81a9036a 0x139c0388011019e 0x27407f81f9007e 0x2340af81d70036)) (q (w 0x6e00780010006 0x7e02f859700b5 0x7a010c3f9029e 0xe54024401f8182) (w 0x1c4c3a382670636 0x4046821d02e6 0x246c0e780a4804b 0x4f4012848f0cf2)))) (q (q (q (w 0x1c40c0819b088e 0x3fc033814f007e 0x7400b8021003e 0x1404680c10022) (w 0x6c0e4800f0002 0x2af42478634800b 0x2940a2855103c2 0x5041fc8181088e)) (q (w 0x2740a7803f00e2 0x6c0078001011a 0x1f9c1444011800a 0x5e00281c90006) (w 0x239400b87d71339 0x4403f800f0006 0x3a407840178036 0xa1c113828b0432))) (q (q (w 0x2bd418781530d1a 0x14007800b002e 0x29c2e7809f0bb6 0x42200bc0110036) (w 0x173c0028289044e 0x6c0088005814e 0x744045891a803b 0x7e05285510002)) (q (w 0x18ca010c0010115 0x17ec248841701ca 0x640de801f0042 0x18c400e81410b82) (w 0x440e48001011a 0x5c10380170036 0x4403f800f0006 0x81c00240178036)))))))) (q (q (q (q (q (w 0x4403f8017027a 0x16001800f0036 0x17ec24884170671 0x640de801f0042) (w 0x18c400281410b82 0x2d43448017027a 0x3c000808d0392 0x89c08040058036)) (q (w 0x56436f80c10512 0x165c31880050c52 0x53c05385cf00be 0x46007801b07f2) (w 0x256c34a807f03f1 0x1431481590022 0xe001800f0036 0x1a143dd84b10085))) (q (q (w 0xb2401d82ca800b 0x461928116801f 0x10200bc1bf11fd 0x3bc49d40199296) (w 0x7840f388d28037 0x7e1188112803b 0x55a010c163155d 0xa7414c800d0a42)) (q (w 0x27c0d8856f0bc6 0xbe1f6873c804b 0xf4402d853f0039 0x35c006828b01be) (w 0x18ec31787f10efa 0x165c0468a070016 0x27c2f1856f00be 0x3630683b9077a)))) (q (q (q (w 0x18ac1c7823100d9 0x345808a070c5a 0x106131846a8077 0x1b419382331055) (w 0x18ac1c7888f0472 0x18ba021c05f0b42 0x24ec09f89c9043e 0x16c1c7806d044e)) (q (w 0x10c07780410c56 0x2c0450383b90076 0x1834006805f0b2e 0x16c040803c801b) (w 0x4641f5800b01ba 0x3402f85970002 0x92006c60d140e 0x334317813f035a))) (q (q (w 0x2c31d8027011a 0xfcc1e8857a804b 0x271c31a8af3102e 0x18ec1ff81e909ce) (w 0x18bc0d789fa8077 0x18ac0bf8619043e 0x2c31d862d004a 0x281c01383b9077a)) (q (w 0x15c449d4025801a 0x334033803f027e 0x106013808d0006 0x2bcc1f6816b0089) (w 0x9c00081e909ce 0x89c01540438016 0xe2c08580448057 0x16f402189330472))))) (q (q (q (w 0x940208b010162 0x18340068a07004e 0x18c4499806e804b 0x18cc4e3847908ee) (w 0x205c05a8a6702aa 0xd409f83850c6a 0xf3404680cd0c5e 0x281c006802701c2)) (q (w 0xf418d800b0c76 0x4012811907d6 0xe2c11080488083 0x16f401d89330472) (w 0x27c05882270bc6 0x18ec020862b0126 0x4641f583cd0016 0xef407080dd0002))) (w 0x281c01380250772 0x6c60d001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,209),(1,1499271),(2,931034281038656337069954883672),(3,1135034114858786930),(5,253),(6,1245273),(7,172627285393419),(8,6912819214),(9,68727597850722),(10,68727262289997),(11,1040432131384664214),(12,1080993118353219757),(13,102816283992091),(14,122110031005602541570785329),(15,63779392413751),(16,9298280512273448853638),(17,53175488817531951890326901203159859232),(19,16711491698),(20,9150670542429544751169),(21,6644457523),(22,62870378340119893224071310),(23,1612416774937829446),(24,1135044011469906035),(25,100617462112370),(26,105563317993505),(27,136905640812658),(28,856755456956051000494106230790),(30,1810632),(31,12886179954),(35,41210956499562160820495664737690640454),(37,856730678367614497420863045714),(39,15705333875),(40,6912933910),(41,131954281414688),(42,1693419988130267192),(43,1711436585663037532),(45,188031924330518),(47,428),(49,208915598835804),(50,508963386433069073),(51,102816619585650),(53,130881605679306114794528800),(56,842273747042017394),(58,100617327632498),(59,175926222979104),(61,8670987630975827435635),(63,15436898419),(64,1135044010798817395),(65,7708107968795103761094184368422918),(66,16712081577),(67,138554573144162),(70,1581239),(72,120960238985369),(74,1072090530805340806644144357408),(75,309519770202164116756264796166),(76,131954281660448),(77,63473070155292609173970966),(79,413),(80,8634098645877877235881),(81,66528238829624),(82,432),(83,420),(84,563013182521360466),(85,1612415118556930146),(88,416),(91,7181402194),(92,72846267156486791007436975),(94,9298280541963484373107),(95,134155586928754),(102,136901480063090),(104,7718363224),(105,1657393389933232205),(107,1441187618443493401),(118,1135002773273190432),(122,124528251687765580307496985),(123,222655064268806),(124,1612425022148493410),(125,63779392733266),(129,623996741834566266351730892914),(131,114852565094406978030247963),(141,105563586494497),(142,4362469408),(143,1121520564311597170),(147,106114617417881),(151,869295894494912657),(154,235859404849174),(155,222104838832168),(161,132504104542361),(164,1666395641519497271),(167,124257364795506),(168,9298257992074274971763),(178,8338757084265414074482),(181,15168086130),(189,6863017558368448749683),(190,15704227922),(191,68727127629853),(193,2535600817310994151401200980156456),(194,1085481872359063720),(195,8389484629),(196,9298240006267967332527),(198,138555109056627),(199,8486344547104082747565),(206,11807051193449410060320),(207,1441290432109019184),(211,10201538615),(213,5030616993865876554747850454548614),(216,4362534944),(220,1441283835039973408),(225,15435759638),(226,7248633898),(227,66524815818777),(229,14094344306),(230,93700274433818185980854294),(234,7181492304),(235,1499200),(237,134155587002482),(239,1121528813869965426),(244,9187564043225106022514),(247,136901345615986),(249,517290348698313165347014245000251636719668),(250,9298276030114432434290),(251,72845455256526777952116878),(262,1657386792527601681),(264,13208990287238907355206),(266,4464621020979015458849),(267,8892371076209278574706),(271,35737819152409),(273,7718240278),(274,14765203601),(277,63227824627737),(282,1558314198264684570),(283,34456378341592113233592338),(285,824258249356419210),(286,37783359595007339110342688),(340,9298240006267967234218),(341,1085496717980836020),(392,1612425022148493350),(426,1666468209958477874),(447,72844274646891662031397009),(466,1917003),(529,96768768655499),(568,623996742093032377854448730280),(588,136352328237113),(608,1085496716772614289),(627,15772475506),(654,222652312666118),(668,3318049),(669,3350817),(670,3187043),(680,3547439),(686,3449175),(687,3547447),(694,222659225526348),(696,102814874558598),(699,3547457),(704,224306009833544),(709,3514703),(713,132504104632497),(715,3514711),(720,3514715),(724,129758144512204),(730,16712007797),(734,3416427),(742,3416435),(751,3449191),(757,3416411),(758,68727262290027),(762,1058442131310518411),(785,136352328237088),(810,1062978719844008096),(838,100617260703894),(844,828762948495417479),(847,1612416770911297606),(855,136901480063142),(858,1035933473317584918),(860,3416379),(862,136349642924089),(864,1040432131049119914),(869,1040432131183337622),(870,3416445),(877,1441220604597764128),(885,869297544165064857),(888,128650578813027),(911,1612345298024587311),(925,562985691509047338),(946,106115221528729),(952,563016481593032760),(958,1441220604597829664),(965,76171514199766513923891408),(1013,1121528813870252205),(1016,68723839205408),(1022,9298244509318174605513),(1037,75264635322574957228515506),(1050,16711614581),(1064,8892371075658583056529),(1069,11806479223655571660841),(1084,136904768495769),(1092,136904701305001),(1095,190223229730842),(1112,188024206590022),(1130,1747432393037717551),(1133,1040428282691068039),(1140,70427603630808318149271692),(1153,1121523862846480534),(1160,127008760971398),(1173,1657386792259166225),(1177,1884231),(1181,102816283992218),(1202,131957099831405),(1208,828762948562706598),(1213,563012080190742560),(1216,1135039612953878729),(1239,824258249557745814),(1251,15503081578),(1255,1040455771018879110),(1257,136901614297260),(1267,824257699600760999),(1269,1058442681200550027),(1289,136905573802137),(1294,828762948696744074),(1297,62126769430560),(1316,136905372786872),(1322,544997684231733304),(1325,131954280620064),(1327,563016481593196636),(1330,1612345848115945519),(1331,68726725247041),(1332,12550733981),(1342,8523413681683813367961),(1371,869290946692645017),(1389,131949784817756),(1391,13356005721448724783151),(1401,1630441619681263714),(1405,96768432914478),(1408,12215058455),(1418,3408064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xa5c02f81350135 0x1dc201dc639004b 0x23431d862f0d7a 0x3400586390c56) (w 0x10e02886448083 0x139c04681c70d69 0x139c0068043001a 0xa8452a86348087)) (q (w 0x23404f862f01ea 0x18e40218b010c62 0x34000804109ce 0xec006822b0083) (w 0xee0068041018e 0x18ec11180db0ee1 0x10631c800b001a 0x18bc52a80290c69))) (q (q (w 0x18ec0e180db0c62 0x139c31c8001011a 0x34005803b0082 0x2c0400681c28087) (w 0x2c04012862a808b 0xec02086390086 0xf440f94025801a 0x259431a8a67042a)) (q (w 0x18cc0c380010052 0x27c2f185c30ade 0xa840d880a30976 0x3431c863b0c5e) (w 0x18aa012c00b004a 0x18e4012808d034e 0x33409f40258c1a 0xcc40d4029804e)))) (q (q (q (w 0x274c09f8037023e 0x18a44bd8634806f 0x18ec48180170842 0x88c00580c11602) (w 0x223a00bc025001a 0xa2c00e809701ee 0x30c58080c50646 0x22c406b877d0db6)) (q (w 0xe3c111800b0c76 0x27c2cb85a10ade 0xffc006862d00be 0x4fc00d888e803b) (w 0xc44480970042 0x2c04062863b0646 0x165c2d083af0186 0x17c1c782230016))) (q (q (w 0x6e1ff8025001a 0x72010c21f0c55 0x5e31780170036 0x5c00dc0d10c61) (w 0x3340104017801a 0x8f431a401d804a 0x18ec00e813f03be 0x136c4e3862f0016)) (q (w 0x760128017004e 0x4dc11b800f0a39 0x15bc35c80d7053a 0x18b406180c50362) (w 0x29a4028809f0162 0x343178631007e 0x4fc0d6826f003a 0x5c0128027019a))))) (q (q (q (q (w 0x3c00e8044801f 0x5e1e683ea801f 0x22c41918097078a 0x2c2f5855d0c76) (w 0x29c06180c50002 0x341c782230162 0x7600783ff0232 0x15741d8838b0395)) (q (w 0x4fc01b8b01014e 0x860128027001a 0x2c31d8adb138d 0x843f583eb079a) (w 0x7400781190002 0x16d4031401d804a 0xfac0f083cd11d2 0x15dc09f819f00b2))) (q (q (w 0x29401380cd0d9a 0x70c06d801b0162 0x11431d811b006a 0x9400680010016) (w 0x3e00e800f0232 0x21c1f6802b0399 0x72c09f81df0c56 0xecc1d883210716)) (q (w 0x294053855f0aba 0x2c04005800d09ce 0x76013800f011a 0x18ac063800d0445) (w 0x9400e800f011a 0x1834007808d008a 0x34157817a801b 0x13c434f86ae801f)))) (q (q (q (w 0x63a00ec00d0566 0x12c40a8402183fe 0xfb4005800d01f6 0xe3c001815b1222) (w 0x2c0ce862e804b 0x94314809f0ade 0x14f446a811c8057 0x6341c780fb07e2)) (q (w 0x94c1528a490c5e 0xac2608851027e 0x10f40058001001a 0x296c012862907fe) (w 0xd52012c0250c52 0x26bc00e802b844e 0x177c05885cd001a 0x76005863b014e))) (q (q (w 0x4fc042802b0d19 0x7415585a908be 0x24cc02d863b0182 0x165c03f800b0c62) (w 0x9405885cd00be 0x3c11d813e803b 0xaa40c480190346 0x7404c800b001a)) (q (w 0x1862007c02500fe 0xe3c05b83d50122 0x260431d8633007a 0x3c0058001001a) (w 0x18cc1c780a88033 0x7631886f10c76 0x66007800b0032 0xc488815b0131)))))) (q (q (q (q (q (w 0x7400c800f009e 0x8a007c00b001e 0x2c435c809f0ade 0xa2c52484988033) (w 0x27c2b7862f00ee 0x3cc041401d801e 0x4a430c823507aa 0x18e4018803d07d6)) (q (w 0x18ec06480cb0072 0x18ac499805b0036 0x4006801d0c5e 0x27c2f1856f0016) (w 0x17c2d085970b16 0x25ec00c401b801e 0x126441a849c8033 0x62403b83ed0516))) (q (q (w 0x761c7862f0016 0x18b400e8a230c51 0x27c2b7843d0032 0x18ac31780b10b9a) (w 0x18d4005863b001e 0x8942fc400f8036 0x5f44b283cd041a 0x18ec31a838f001e)) (q (w 0x27c2e1801b0c5e 0xfaa007c00b001a 0x41c11a4019817a 0x1a40f581d08037) (w 0x24440a0815b0c52 0x59c10d401d8006 0x107c172807b0922 0x15431683bb082e)))) (q (q (q (w 0x18ac24c81490ee2 0x18640908079003a 0x14f429c85bb0036 0x4c1f683f10b5a) (w 0xffc00c8639031a 0x464000800d01b2 0x168404f85e30bb6 0x154405885cd00be)) (q (w 0x18ec317800f014a 0x6623a843d0016 0x114c0188a5f0c71 0xfac32a83cd007a) (w 0x464000801900fe 0x66005863b001e 0x742d685390241 0x4c00d83ed07e2))) (q (q (w 0x27c2f1800d01b2 0x2942a8805f0b42 0x6e1ff800b0c76 0x20400ec03d07d5) (w 0x1dc2011c00b0002 0xfc424c85ad0ada 0x634009801b002a 0x4641ff80230c72)) (q (w 0x2c31d862f001e 0x4e00c8635087a 0x1fc1f583cd0095 0x2c00080190026) (w 0xe3c02f85a10232 0x5c0be4013801e 0x3c08c838f0026 0xc4e7400f8002))))) (q (q (q (q (w 0x340a181848027 0x5e00780158002 0x342588a130319 0x18aa00cc00b001e) (w 0x64007808d003e 0x17e403286308037 0x2adc0978a7d0c52 0xfb416d813f0572)) (q (w 0xb6400b863501f6 0xe3c00c801b0c5a 0x3c04681330c56 0xcc141400f801a) (w 0x3c006815b054a 0x6ac03a86ca802f 0x25c436088db0012 0x56c09f81fd0846))) (q (q (w 0x1d450e4019801e 0x1a6400785f50012 0xa2c10b4009801a 0x75c00781b100a6) (w 0x6410180a08037 0x139c00980170036 0x252009c623001e 0x1fc40c580a503c6)) (q (w 0x9bc31d862d138e 0x4c314862f0016 0x15a009c623001e 0x2c54366863b12ca) (w 0xc7c21384eb0962 0x7a41e683db07be 0x139c009802707d6 0xfc094800b0002)))) (q (q (q (w 0x279a009c00d001e 0x27ac4b880090476 0x1fc43be81e10516 0x5340234009801a) (w 0x400489710372 0x2942bb86310c72 0x6c414587f103c2 0x26317800b0c76)) (q (w 0x25ec31a837f008d 0x784004862901da 0x18c4499863b0fe2 0x4a4000862f0c72) (w 0x2c009800d007e 0x7d40b24009801e 0x5e005800f001a 0x62c0f0806115f5))) (q (q (w 0x1cec3f880110302 0x18c431d8633074a 0x5c113862d0c5e 0x2c009800907f2) (w 0x1ac05240098c46 0xf34317863b162a 0xfc094800907d6 0x2c000800f001a)) (q (w 0x271c56f86348013 0x2c31d800f002a 0x42c984908027 0x6e43c83108033) (w 0x29940a384170032 0x49c31480130c62 0x18ec0bf861905d6 0x16f42ef862d0c56))))))) (q (q (q (q (q (w 0x2404680b1014e 0x26005800f001a 0x29a401482af0205 0xc03385711276) (w 0x3c273800b001a 0x29a41578a1c8007 0x19c03883f9034a 0x66007800d029e)) (q (w 0x8405c8205027d 0x4cc375401f8002 0xc00c4021801a 0x66170801e8007) (w 0x2401f80030c45 0x9c534401f801e 0x3c004803f003e 0xfb400383ea803f))) (q (q (w 0x4003c4e715e6 0x3409982d9002a 0x7c05885bd0012 0x6a011c00f0016) (w 0x18c45328147082e 0x29c00a85df0046 0x8431582d90c52 0x34004801f011a)) (q (w 0xf6c26c81da8013 0x6e1f5800b001e 0x400780170066 0x6a00bc0090232) (w 0x464000800f02d6 0x1ff400e401b8012 0x2408c8001003b 0x7e00784e70016)))) (q (q (q (w 0x216c2f681830389 0x7c31a8af312ca 0x18e41ff84e7138e 0x2942bb8b150b7a) (w 0x2c31d862d001e 0xbc245401f8c5e 0xf3453384530caa 0x18ec08c800107d6)) (q (w 0x2c05385df0c5e 0x2400f89330c62 0xb40fb84708047 0x1f40cf85f903c2) (w 0x754008849900c2 0xfe431983a5002e 0x464000800d0046 0x2942bb803f0012))) (q (q (w 0x7c318800b001e 0xeec29d85808023 0x24ac0028121076e 0x3e420c83ed01a6) (w 0x7c31880110c6a 0x414004800d01b2 0x18e4317863b007e 0x176c2e1805f0b2e)) (q (w 0x3c05385df013e 0x7457940058016 0x2408c800109ce 0x18a2008c00b001e) (w 0x18c407c871f0032 0x6c31583ed0022 0x16f42ef80050006 0x3c01f8b15014e))))) (q (q (q (w 0x1e2c4b28a668007 0x2c31d800f09ce 0xc1f583cd0c5e 0x1600481190002) (w 0x18c2588211017d 0x2c5405386cd0bbe 0x18ec00286311266 0xfac1ed83cd0016)) (q (w 0x2408c80010006 0x2aa001c00f007e 0x18d40098adf07ea 0x14dc00a86290a7a) (w 0x186409182eb024e 0x18ec31c862d02fe 0x2c405385bd0bbe 0x2c007800d01b2))) (q (q (w 0x16004800305fe 0x54000800f000d 0x16f408c800505b2 0x24001800b0162) (w 0x18c40a383108003 0x5405385df0002 0x1401082d90c52 0x6001808d0c56)) (w 0xaf40f78765027d 0x3c0018001004e 0x1a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h94 h95 h108 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have good : Claims4 f s2088325 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1213,Z2604,Z3903⟩,⟨Z386,Z1381,(R Z2884 u55 55),Z386⟩,⟨(R (R Z666 u79 79) u109 109),Z1623,(R u94 Z3221 94),(R (R Z666 u79 79) u109 109)⟩,⟨Z1023,(R u112 Z2054 112),Z3641,Z1023⟩⟩,⟨⟨(R u65 Z130 65),Z1232,Z2678,Z3957⟩,⟨(R u65 Z446 65),Z1413,(R (R Z2935 u59 59) u61 61),(R u65 Z446 65)⟩,⟨(R (R Z799 u15 15) u48 48),Z1746,Z3328,(R (R Z799 u15 15) u48 48)⟩,⟨Z1064,(R u98 Z2151 98),Z3739,Z1064⟩⟩,⟨⟨(R u65 Z226 65),Z1271,(R (R Z2721 u55 55) u61 61),Z4034⟩,⟨Z512,Z1441,(R Z2991 u50 50),Z512⟩,⟨Z917,(R u98 Z1841 98),Z3495,Z917⟩,⟨(R u82 Z1115 82),Z2239,Z3823,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),Z2787,Z4077⟩,⟨Z584,(R u94 Z1532 94),(R Z3092 u59 59),Z584⟩,⟨(R Z964 u81 81),(R u98 Z1943 98),Z3589,(R Z964 u81 81)⟩,⟨Z1182,(R u112 Z2371 112),Z3866,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1217,(R (R Z2620 u55 55) u59 59),Z3916⟩,⟨Z401,(R (R Z1393 u95 95) u123 123),Z2904,Z401⟩,⟨(R Z694 u30 30),(R Z1631 u31 31),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z694 u30 30)⟩,⟨Z1037,(R Z2060 u103 103),Z3684,Z1037⟩⟩,⟨⟨Z172,Z1236,Z2682,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u65 Z452 65),Z1425,(R (R Z2959 u123 123) u125 125),(R u65 Z452 65)⟩,⟨(R u112 Z816 112),(R u43 Z1766 43),Z3339,(R u112 Z816 112)⟩,⟨(R Z1072 u81 81),(R Z2166 u108 108),Z3763,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1280,Z2736,Z4046⟩,⟨(R u43 Z528 43),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2997,(R u43 Z528 43)⟩,⟨Z936,(R u45 (R u39 Z1866 39) 45),Z3538,Z936⟩,⟨Z1129,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3830,Z1129⟩⟩,⟨⟨(R u39 Z310 39),(R u94 (R u82 Z1331 82) 94),Z2794,Z4155⟩,⟨(R Z615 u108 108),(R u94 Z1536 94),Z3112,(R Z615 u108 108)⟩,⟨(R u18 Z981 18),Z1955,Z3595,(R u18 Z981 18)⟩,⟨Z1189,(R u112 (R u111 Z2470 111) 112),Z3880,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1224,(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z405,Z1400,(R (R Z2910 u119 119) u128 128),Z405⟩,⟨(R u94 Z705 94),Z1649,(R u63 Z3269 63),(R u94 Z705 94)⟩,⟨(R Z1046 u17 17),(R u45 (R u43 Z2077 43) 45),Z3718,(R Z1046 u17 17)⟩⟩,⟨⟨Z186,Z1248,Z2692,(R (R Z3975 u15 15) u79 79)⟩,⟨Z486,Z1429,Z2965,Z486⟩,⟨(R u112 Z821 112),(R (R (R Z1798 u97 97) u103 103) u107 107),Z3445,(R u112 Z821 112)⟩,⟨(R u18 Z1083 18),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3784,(R u18 Z1083 18)⟩⟩,⟨⟨Z249,(R Z1286 u81 81),(R (R Z2752 u119 119) u125 125),Z4060⟩,⟨(R (R Z560 u79 79) u107 107),(R u94 Z1478 94),Z3004,(R (R Z560 u79 79) u107 107)⟩,⟨Z950,Z1905,Z3543,Z950⟩,⟨(R (R Z1154 u31 31) u55 55),(R u45 Z2337 45),Z3841,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1355,(R Z2804 u114 114),Z4160⟩,⟨(R u45 Z625 45),(R u94 Z1541 94),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u45 Z625 45)⟩,⟨(R u82 Z1000 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3615,(R u82 Z1000 82)⟩,⟨Z1196,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3884,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1228,Z2652,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u65 Z437 65),Z1406,Z2922,(R u65 Z437 65)⟩,⟨Z777,(R u98 Z1735 98),Z3318,Z777⟩,⟨Z1057,Z2117,Z3724,Z1057⟩⟩,⟨⟨(R u1 Z205 1),Z1262,(R Z2697 u114 114),(R (R Z3979 u15 15) u79 79)⟩,⟨Z498,Z1437,Z2977,Z498⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z3473,(R u82 Z906 82)⟩,⟨(R u82 Z1108 82),(R u43 Z2227 43),Z3792,(R u82 Z1108 82)⟩⟩,⟨⟨Z287,(R u18 Z1303 18),Z2768,Z4073⟩,⟨Z565,(R u94 Z1527 94),(R Z3017 u114 114),Z565⟩,⟨Z960,(R u98 Z1932 98),Z3575,Z960⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2367 112),Z3854,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z353,(R (R Z1367 u31 31) u59 59),Z2875,Z4164⟩,⟨(R u45 Z638 45),(R u94 Z1547 94),(R (R Z3199 u30 30) u61 61),(R u45 Z638 45)⟩,⟨(R u82 Z1010 82),(R u39 Z2021 39),Z3620,(R u82 Z1010 82)⟩,⟨Z1202,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3897 u15 15) u79 79),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,(R (R Z2615 u55 55) u59 59),Z3912⟩,⟨Z392,(R (R Z1389 u95 95) u123 123),Z2897,Z392⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1628 u30 30) u31 31),(R u94 Z3222 94),(R (R Z670 u79 79) u109 109)⟩,⟨Z1025,(R u112 Z2055 112),Z3680,Z1025⟩⟩,⟨⟨Z139,Z1233,Z2679,Z3958⟩,⟨(R u65 Z447 65),Z1421,(R (R Z2938 u59 59) u61 61),(R u65 Z447 65)⟩,⟨(R (R Z800 u15 15) u48 48),(R u43 (R u39 Z1751 39) 43),Z3333,(R (R Z800 u15 15) u48 48)⟩,⟨Z1065,(R u98 Z2152 98),Z3741,Z1065⟩⟩,⟨⟨(R u65 Z227 65),Z1273,(R (R Z2724 u55 55) u61 61),Z4035⟩,⟨(R u43 Z516 43),Z1446,Z2992,(R u43 Z516 43)⟩,⟨Z924,(R Z1850 u108 108),Z3496,Z924⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u45 Z2285 45),Z3826,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u39 Z304 39),(R u94 (R u82 Z1325 82) 94),Z2788,Z4078⟩,⟨Z612,(R u94 Z1533 94),(R Z3093 u59 59),Z612⟩,⟨(R Z966 u81 81),(R u98 Z1944 98),Z3591,(R Z966 u81 81)⟩,⟨Z1184,(R Z2380 u109 109),Z3873,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1218,Z2624,Z3917⟩,⟨Z402,Z1394,(R (R Z2906 u119 119) u128 128),Z402⟩,⟨(R Z695 u30 30),(R u94 Z1643 94),(R u63 Z3265 63),(R Z695 u30 30)⟩,⟨Z1038,Z2064,Z3686,Z1038⟩⟩,⟨⟨Z176,Z1239,Z2683,(R (R Z3964 u15 15) u79 79)⟩,⟨Z459,Z1426,(R (R Z2960 u123 123) u125 125),Z459⟩,⟨(R u112 Z818 112),Z1782,Z3341,(R u112 Z818 112)⟩,⟨(R Z1074 u81 81),(R u43 Z2179 43),Z3765,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1282 u81 81),(R (R Z2747 u119 119) u125 125),Z4048⟩,⟨(R u43 Z532 43),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2998,(R u43 Z532 43)⟩,⟨Z937,(R u45 (R u39 Z1867 39) 45),Z3539,Z937⟩,⟨Z1135,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3832,Z1135⟩⟩,⟨⟨(R u39 Z319 39),(R u94 (R u82 Z1332 82) 94),Z2795,Z4156⟩,⟨(R Z616 u108 108),(R u94 Z1538 94),(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z616 u108 108)⟩,⟨(R u82 Z997 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3596,(R u82 Z997 82)⟩,⟨Z1190,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3881,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1225,(R (R Z2645 u119 119) u123 123),Z3925⟩,⟨Z406,Z1401,(R Z2911 u128 128),Z406⟩,⟨Z715,(R (R Z1657 u95 95) u128 128),(R u63 Z3271 63),Z715⟩,⟨Z1051,Z2100,Z3719,Z1051⟩⟩,⟨⟨Z187,Z1251,Z2693,(R (R Z3976 u15 15) u79 79)⟩,⟨Z488,Z1430,Z2966,Z488⟩,⟨(R u112 Z822 112),Z1799,Z3451,(R u112 Z822 112)⟩,⟨(R u18 Z1089 18),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3787,(R u18 Z1089 18)⟩⟩,⟨⟨Z262,Z1288,Z2753,Z4061⟩,⟨(R (R Z561 u79 79) u107 107),(R u94 Z1479 94),Z3007,(R (R Z561 u79 79) u107 107)⟩,⟨Z951,(R u34 Z1910 34),Z3553,Z951⟩,⟨(R (R Z1155 u31 31) u55 55),(R u45 Z2338 45),Z3847,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1363 u31 31) u59 59),(R Z2805 u114 114),Z4161⟩,⟨(R u45 Z627 45),(R u94 Z1542 94),Z3177,(R u45 Z627 45)⟩,⟨(R u82 Z1007 82),Z2011,Z3616,(R u82 Z1007 82)⟩,⟨Z1197,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3885,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1229,Z2664,Z3944⟩,⟨(R u65 Z440 65),Z1407,Z2932,(R u65 Z440 65)⟩,⟨Z789,(R u98 Z1736 98),Z3321,Z789⟩,⟨Z1058,(R u34 Z2131 34),Z3733,Z1058⟩⟩,⟨⟨(R u1 Z211 1),Z1264,(R Z2699 u114 114),(R (R Z3980 u15 15) u79 79)⟩,⟨(R Z506 u66 66),Z1438,Z2978,(R Z506 u66 66)⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z3475,(R u82 Z907 82)⟩,⟨(R u82 Z1109 82),(R u43 Z2231 43),Z3793,(R u82 Z1109 82)⟩⟩,⟨⟨Z288,(R u82 Z1316 82),Z2781,Z4074⟩,⟨Z571,(R u94 Z1528 94),Z3071,Z571⟩,⟨Z961,(R u98 Z1936 98),Z3577,Z961⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2368 112),Z3858,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z361,Z1369,(R Z2880 u55 55),Z4165⟩,⟨(R Z639 u15 15),(R u94 Z1548 94),(R (R Z3200 u30 30) u61 61),(R Z639 u15 15)⟩,⟨(R u82 Z1011 82),(R u112 Z2051 112),Z3632,(R u82 Z1011 82)⟩,⟨Z1210,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3900,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1215,(R (R Z2616 u55 55) u59 59),Z3914⟩,⟨Z398,(R (R Z1390 u95 95) u123 123),Z2898,Z398⟩,⟨Z671,(R (R Z1629 u30 30) u31 31),(R u94 Z3223 94),Z671⟩,⟨Z1027,Z2056,Z3682,Z1027⟩⟩,⟨⟨Z141,Z1234,Z2680,Z3959⟩,⟨(R u65 Z449 65),Z1423,Z2947,(R u65 Z449 65)⟩,⟨Z814,(R u43 (R u39 Z1763 39) 43),Z3335,Z814⟩,⟨Z1069,(R u98 Z2160 98),Z3742,Z1069⟩⟩,⟨⟨(R u65 Z231 65),Z1274,(R (R Z2726 u55 55) u61 61),Z4044⟩,⟨(R u43 Z521 43),Z1447,Z2994,(R u43 Z521 43)⟩,⟨Z926,Z1852,Z3521,Z926⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3827,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z306,(R u82 Z1328 82),Z2789,Z4153⟩,⟨(R Z613 u108 108),(R u94 Z1534 94),(R Z3094 u59 59),(R Z613 u108 108)⟩,⟨(R Z967 u81 81),(R u98 Z1948 98),Z3593,(R Z967 u81 81)⟩,⟨Z1186,(R u112 (R u111 Z2463 111) 112),Z3874,Z1186⟩⟩⟩,⟨⟨⟨Z113,Z1222,Z2630,(R (R Z3919 u15 15) u79 79)⟩,⟨Z403,Z1395,(R (R Z2907 u119 119) u128 128),Z403⟩,⟨(R u94 Z700 94),(R u94 Z1644 94),(R u63 Z3266 63),(R u94 Z700 94)⟩,⟨Z1039,(R u45 (R u43 Z2065 43) 45),Z3688,Z1039⟩⟩,⟨⟨Z184,Z1242,Z2690,(R (R Z3965 u15 15) u79 79)⟩,⟨Z460,Z1427,(R (R Z2961 u123 123) u125 125),Z460⟩,⟨(R u112 Z819 112),(R (R (R Z1793 u97 97) u103 103) u107 107),Z3349,(R u112 Z819 112)⟩,⟨Z1076,(R u43 Z2185 43),Z3773,Z1076⟩⟩,⟨⟨(R u65 Z238 65),(R Z1283 u81 81),(R (R Z2748 u119 119) u125 125),Z4049⟩,⟨Z541,(R (R (R Z1471 u30 30) u31 31) u61 61),Z3001,Z541⟩,⟨Z948,Z1888,Z3540,Z948⟩,⟨(R (R Z1151 u31 31) u55 55),Z2329,Z3835,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z329,(R u82 Z1334 82),(R Z2800 u114 114),Z4157⟩,⟨(R Z617 u108 108),(R u94 Z1539 94),(R (R Z3119 u123 123) u128 128),(R Z617 u108 108)⟩,⟨(R u82 Z998 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3613,(R u82 Z998 82)⟩,⟨Z1191,Z2488,Z3882,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1226,(R (R Z2646 u119 119) u123 123),Z3935⟩,⟨(R u1 Z423 1),Z1402,Z2912,(R u1 Z423 1)⟩,⟨(R u94 Z717 94),(R u34 Z1723 34),(R u63 Z3273 63),(R u94 Z717 94)⟩,⟨Z1052,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3721,Z1052⟩⟩,⟨⟨(R Z190 u66 66),Z1254,(R Z2694 u114 114),(R (R Z3977 u15 15) u79 79)⟩,⟨Z489,Z1433,Z2968,Z489⟩,⟨(R u112 Z823 112),(R u34 Z1801 34),Z3458,(R u112 Z823 112)⟩,⟨(R u82 Z1103 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3789,(R u82 Z1103 82)⟩⟩,⟨⟨Z275,(R u18 Z1290 18),Z2755,Z4063⟩,⟨(R (R Z563 u79 79) u107 107),(R u94 Z1481 94),(R Z3015 u114 114),(R (R Z563 u79 79) u107 107)⟩,⟨Z952,(R u34 Z1916 34),Z3572,Z952⟩,⟨Z1167,(R u45 Z2339 45),Z3848,Z1167⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1364 u31 31) u59 59),Z2859,Z4162⟩,⟨(R u45 Z628 45),(R u94 Z1545 94),Z3194,(R u45 Z628 45)⟩,⟨(R u82 Z1008 82),(R u39 Z2014 39),Z3617,(R u82 Z1008 82)⟩,⟨Z1199,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3886,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1230,Z2665,Z3946⟩,⟨(R u65 Z441 65),Z1411,(R (R Z2933 u59 59) u61 61),(R u65 Z441 65)⟩,⟨Z791,(R u98 Z1739 98),Z3325,Z791⟩,⟨Z1059,(R u34 Z2134 34),Z3735,Z1059⟩⟩,⟨⟨(R u1 Z213 1),Z1265,Z2700,Z4019⟩,⟨(R Z509 u66 66),Z1439,(R Z2989 u50 50),(R Z509 u66 66)⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z3488,(R u82 Z910 82)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u43 Z2232 43),Z3803,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R Z296 u66 66),(R u94 (R u82 Z1319 82) 94),Z2782,Z4075⟩,⟨Z572,(R u94 Z1529 94),Z3086,Z572⟩,⟨Z962,(R u98 Z1937 98),Z3578,Z962⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 Z2369 112),Z3860,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z362,Z1370,(R Z2881 u55 55),Z4167⟩,⟨Z650,(R u94 Z1551 94),(R (R Z3201 u30 30) u61 61),Z650⟩,⟨(R u82 Z1012 82),(R u112 Z2052 112),Z3637,(R u82 Z1012 82)⟩,⟨Z1211,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3901,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1216,(R (R Z2619 u55 55) u59 59),Z3915⟩,⟨Z400,(R (R Z1392 u95 95) u123 123),Z2901,Z400⟩,⟨Z675,(R (R Z1630 u30 30) u31 31),(R (R Z3224 u125 125) u128 128),Z675⟩,⟨Z1032,(R u112 Z2057 112),Z3683,Z1032⟩⟩,⟨⟨Z146,Z1235,Z2681,Z3960⟩,⟨(R u65 Z450 65),Z1424,Z2948,(R u65 Z450 65)⟩,⟨Z815,(R u43 (R u39 Z1764 39) 43),Z3337,Z815⟩,⟨(R Z1070 u81 81),(R u98 Z2163 98),Z3756,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1277,Z2733,Z4045⟩,⟨(R u43 Z522 43),Z1464,Z2995,(R u43 Z522 43)⟩,⟨Z935,(R u45 (R u39 Z1854 39) 45),Z3536,Z935⟩,⟨(R u82 Z1121 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3829,(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 Z307 39),(R u82 Z1329 82),Z2793,Z4154⟩,⟨(R Z614 u108 108),(R u94 Z1535 94),(R Z3096 u59 59),(R Z614 u108 108)⟩,⟨Z970,(R u98 Z1950 98),Z3594,Z970⟩,⟨Z1187,(R u112 (R u111 Z2465 111) 112),Z3875,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1223,(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨Z404,Z1397,(R (R Z2909 u119 119) u128 128),Z404⟩,⟨(R u94 Z703 94),(R u94 Z1646 94),(R u63 Z3268 63),(R u94 Z703 94)⟩,⟨Z1043,(R u45 (R u43 Z2076 43) 45),Z3716,Z1043⟩⟩,⟨⟨Z185,Z1247,Z2691,(R (R Z3966 u15 15) u79 79)⟩,⟨Z472,Z1428,(R (R Z2964 u123 123) u125 125),Z472⟩,⟨Z820,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3395,Z820⟩,⟨(R u18 Z1077 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3774,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1285 u81 81),(R (R Z2750 u119 119) u125 125),Z4059⟩,⟨Z546,(R (R Z1473 u31 31) u61 61),Z3003,Z546⟩,⟨Z949,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3542,Z949⟩,⟨(R (R Z1153 u31 31) u55 55),(R u45 Z2335 45),Z3837,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z332,Z1341,(R Z2802 u114 114),Z4158⟩,⟨Z618,(R u94 Z1540 94),(R (R (R Z3120 u108 108) u123 123) u128 128),Z618⟩,⟨(R u82 Z999 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3614,(R u82 Z999 82)⟩,⟨Z1192,Z2499,Z3883,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1227,Z2647,Z3938⟩,⟨(R u65 Z434 65),Z1404,Z2920,(R u65 Z434 65)⟩,⟨Z719,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3317,Z719⟩,⟨Z1053,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3722,Z1053⟩⟩,⟨⟨(R Z191 u66 66),(R Z1259 u17 17),(R Z2696 u114 114),(R (R Z3978 u15 15) u79 79)⟩,⟨Z497,Z1436,Z2971,Z497⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),Z3469,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u43 Z2226 43),Z3791,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z276,(R u18 Z1297 18),Z2767,Z4064⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1499 u95 95) u125 125),(R Z3016 u114 114),(R (R Z564 u79 79) u107 107)⟩,⟨Z953,(R u34 Z1922 34),Z3574,Z953⟩,⟨(R Z1176 u95 95),(R Z2355 u48 48),Z3849,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1366 u31 31) u59 59),Z2872,Z4163⟩,⟨(R u45 Z637 45),(R u94 Z1546 94),(R Z3198 u61 61),(R u45 Z637 45)⟩,⟨(R u82 Z1009 82),(R u39 Z2017 39),Z3619,(R u82 Z1009 82)⟩,⟨Z1200,Z2525,Z3896,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1231,(R Z2670 u50 50),Z3955⟩,⟨(R u65 Z443 65),Z1412,(R (R Z2934 u59 59) u61 61),(R u65 Z443 65)⟩,⟨Z794,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3327,Z794⟩,⟨Z1063,(R u98 Z2148 98),Z3737,Z1063⟩⟩,⟨⟨(R u65 Z221 65),Z1268,Z2710,Z4030⟩,⟨(R Z510 u66 66),Z1440,(R Z2990 u50 50),(R Z510 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1838 98),Z3491,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1114 82),(R u43 Z2233 43),Z3806,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1322 82),Z2783,Z4076⟩,⟨Z575,(R u94 Z1530 94),Z3091,Z575⟩,⟨Z963,(R u98 Z1942 98),Z3579,Z963⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 Z2370 112),Z3861,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z378,Z1375,(R Z2883 u55 55),Z378⟩,⟨Z652,Z1606,Z3220,Z652⟩,⟨Z1021,Z2053,Z3639,Z1021⟩,⟨Z1212,Z2594,Z3902,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
