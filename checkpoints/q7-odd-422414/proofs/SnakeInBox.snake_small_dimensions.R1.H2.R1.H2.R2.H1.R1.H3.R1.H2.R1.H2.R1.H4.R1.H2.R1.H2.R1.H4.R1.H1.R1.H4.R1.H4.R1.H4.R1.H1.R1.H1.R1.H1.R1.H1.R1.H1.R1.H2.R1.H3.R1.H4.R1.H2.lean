import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2209692 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 15906611405) (lf 13872528070710125068344)) (node (node (lf 918828892453707914) (lf 933989) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 47834326425623) (lf 3162407)) (node (lf 954862087519248530) (lf 1396146674501730326) (lf 14832738461) (lf 3162467)) (node (lf 103914386186389) (lf 1728707) (lf 136905372803241) (lf 100065759117336))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (lf 8486285992611741450374) (lf 7583965201) (lf 1941693)) (node (lf 95667109314694) (lf 26941189365777) (lf 66526963769431) (lf 3277113)) (node (lf 118207768879251) (lf 12416639157) (lf 123709823844512) (lf 3285391)) (node (lf 1812127759) (lf 47833655336967) (lf 16175177933) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 16643981379) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 1080978823225868432) (lf 3326211)) (node (lf 7674638247921714299016) (lf 1466419) (lf 136903762043081) (lf 3260741)) (node (lf 101715631349911) (lf 3422904347) (lf 2007269) (lf 3187075)) (node (lf 53328528744465) (lf 5436416009) (lf 132507057856689) (lf 12215148598))) (node (node (node (lf 11476770955) (lf 16107044954) (lf 11476770955) (lf 11476770955)) (lf 1417261) (lf 7852466261) (lf 3424537)) (node (lf 12013723795) (lf 7852236853) (lf 1558296054712582170) (lf 3408215)) (node (lf 1946378259) (lf 12685090993) (lf 66528037642343) (lf 95667175669776)) (node (lf 811043) (lf 58829979607051) (lf 66528306159669) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (lf 56628540203047) (lf 5033746447) (lf 136905641238713)) (node (node (lf 3154255887) (lf 15435907174) (lf 3154255887) (lf 3154255887)) (lf 1360113478899417126) (lf 1540278906820018198) (lf 3408175)) (node (lf 47830433718291) (lf 101167352135830) (lf 70925010313297) (lf 3424615)) (node (lf 103914386137229) (lf 1679555) (lf 9150634525732254580904) (lf 10201284632))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 62128917192777) (lf 134156258083004)) (node (lf 82209907429036952849072140) (lf 97318524526737) (lf 53332287332377) (lf 3473723)) (node (lf 118209782145171) (lf 16711622839) (lf 63229100089443) (lf 3506545)) (node (lf 157232310435854) (lf 98531217821732469624815622) (lf 1080994217999302828) (lf 10469720092))) (node (node (node (lf 900812294652502150) (lf 14362124374) (lf 900812294652502150) (lf 900812294652502150)) (lf 25841543503883) (lf 63228026216531) (lf 3514795)) (node (lf 1204243) (lf 7717969971) (lf 123709622493337) (lf 3342663)) (node (lf 119309428007063) (lf 172626681348122) (lf 1612345848116297798) (lf 3383707)) (node (lf 10805813393) (lf 15638012103) (lf 132506990739632) (lf 14362001443))) (node (node (node (lf 7453250302387237781643) (lf 15369764960) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094042157) (lf 16443416787) (lf 3359007)) (node (lf 14161436819) (lf 16443154611) (lf 53332555817037) (lf 3539287)) (node (lf 221195) (lf 103366442483872) (lf 66527500754985) (lf 9664413712)) (node (lf 1859747) (lf 5436448843) (lf 16712114357) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 12214640694) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 183623408467982) (lf 136905574121656)) (node (node (lf 122891) (lf 16107044970) (lf 122891) (lf 122891)) (lf 97318524510375) (lf 118761685926086) (lf 3522863)) (node (lf 47830433718279) (lf 31339772813337) (lf 12987084341976316444704) (lf 3228009)) (node (lf 8117288054694580748428) (lf 1876169) (lf 1630362445917470794) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 123709085556881) (lf 8657969249)) (node (lf 114908697059465) (lf 16174686383) (lf 66526963769369) (lf 3244349)) (node (lf 963870385950048390) (lf 136901614280857) (lf 1876069) (lf 3178869)) (node (lf 2214830097) (lf 1035937878814244998) (lf 70926084153393) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 7181033515) (lf 118211795902611) (lf 3457291)) (node (lf 3422773267) (lf 98968060313746) (lf 136903761928345) (lf 3440975)) (node (lf 6789122479188201341064) (lf 1423171020843745308) (lf 128108608413863) (lf 3506559)) (node (lf 123705863905425) (lf 14027399305) (lf 64329148555347) (lf 15033172003))) (node (node (node (lf 86321394720907) (lf 15033319520) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 14564368533) (lf 3490079)) (node (lf 46731190542357) (lf 12685058197) (lf 53332555767837) (lf 3473755)) (node (lf 6107127819) (lf 12349472928) (lf 108807751456828358694338600) (lf 9664544784)) (node (lf 1482915) (lf 6241787981) (lf 70926621122665) (lf 13087653934)))) (node (node (node (node (lf 1543626759) (lf 131953610063926) (lf 1543626759) (lf 1543626759)) (lf 127005338427527) (lf 6510223433) (lf 2007277)) (node (node (lf 96216999387275) (lf 136355548954736) (lf 96216999387275) (lf 96216999387275)) (lf 96768768688270) (lf 118211594469526) (lf 3473719)) (node (lf 3691175943) (lf 66524279136281) (lf 123709890961569) (lf 3457387)) (node (lf 8117414157133615890572) (lf 1026937276964864194) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 40133852274697) (lf 16107044931) (lf 40133852274697) (lf 40133852274697)) (lf 12416589993) (lf 132505178546321) (lf 3195139)) (node (lf 114910844559501) (lf 11879653521) (lf 119311441764505) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 136901614182553) (lf 958565) (lf 3252619)) (node (lf 6509830161) (lf 7047028807) (lf 13577312604388730732592) (lf 136349911810076))) (node (node (node (lf 5033385995) (lf 827482) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 6241820755) (lf 3391763)) (node (lf 10403094675) (lf 3557187605) (lf 51133398278219) (lf 3162451)) (node (lf 7969822190145161560200) (lf 1548461) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 1335331) (lf 1663051) (lf 1666395641519685682) (lf 15435874339))) (node (node (node (lf 112711552966797) (lf 868453) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 1761367) (lf 3227941)) (node (lf 99516339658901) (lf 1499191) (lf 15101305037) (lf 3375457)) (node (lf 1286173) (lf 680003) (lf 132506789404841) (lf 85772107743256)) (node (lf 1482925) (lf 14832738507) (lf 70926621024313) (lf 11677769774))))) (node (node (node (node (node (lf 1138823) (lf 11677876270) (lf 1138823) (lf 1138823)) (lf 30239724216359) (lf 8707854109071898132620) (lf 13872496542763149099064)) (node (node (lf 1171471) (lf 1876082) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 1540279456911474758) (lf 3211559)) (node (lf 1237015) (lf 1396146124410372118) (lf 1008927826794610844) (lf 3309923)) (node (lf 103914386186381) (lf 1859779) (lf 132506789159081) (lf 10201096216))) (node (node (node (lf 9597689991) (lf 737347) (lf 9597689991) (lf 9597689991)) (lf 8486322021408760414342) (lf 62128917192781) (lf 1810621)) (node (lf 1187857) (lf 62125695688745) (lf 53332287348761) (lf 3326265)) (node (lf 100615582834823) (lf 136901614297269) (lf 123709823778976) (lf 3375473)) (node (lf 1288047087359016974) (lf 6912925767) (lf 16175177901) (lf 10469531676))) (node (node (node (lf 110511187435657) (lf 16644595832) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 1728595) (lf 3350935)) (node (lf 7674638256168252850316) (lf 3691421747) (lf 119311441666201) (lf 3293509)) (node (lf 119307817394327) (lf 172627352502314) (lf 1892455) (lf 3219847)) (node (lf 88521223381137) (lf 7047159881) (lf 132507057660081) (lf 1597475))) (node (node (node (lf 10403045515) (lf 933978) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 5973385237) (lf 3391773)) (node (lf 14161207443) (lf 12416622771) (lf 1558295504352788506) (lf 3424599)) (node (lf 6107144219) (lf 12685090977) (lf 62129454243913) (lf 100065222246416)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 13724904574675183108148) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 56628003266567) (lf 183623811153990) (lf 136905641107641)) (node (node (lf 139279) (lf 131956831289446) (lf 139279) (lf 139279)) (lf 1360113478899417102) (lf 119311441748167) (lf 3440943)) (node (lf 1677910023) (lf 101167352037526) (lf 53332555735073) (lf 3457383)) (node (lf 121508719730837) (lf 1745091) (lf 9150666052578913616040) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 1876035) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 62127843385361) (lf 3129472)) (node (lf 82209907429036952849072136) (lf 132503030849709) (lf 66526426865689) (lf 3506491)) (node (lf 819738705199775878) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 157231907782670) (lf 127008023060679) (lf 1974385) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 15369683030) (lf 1138699) (lf 1138699)) (lf 58827026571307) (lf 50033618214931) (lf 3547567)) (node (lf 1812127763) (lf 7717937171) (lf 136904298930377) (lf 3244363)) (node (lf 119307817394325) (lf 1548349) (lf 1612345848116297766) (lf 3408255)) (node (lf 123705863938193) (lf 13490512009) (lf 132506990543024) (lf 14362632278))) (node (node (node (lf 15944059559947) (lf 126458870415456) (lf 15944059559947) (lf 15944059559947)) (lf 7315365933) (lf 14295916693) (lf 3408159)) (node (lf 7748434236364146507923) (lf 12685090997) (lf 53332555816989) (lf 3359067)) (node (lf 6107127819) (lf 12617973936) (lf 66528037642313) (lf 123154966773776)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 16443416757) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 15369420854) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 1712209) (lf 136905573990584)) (node (node (lf 3154239495) (lf 933994) (lf 3154239495) (lf 3154239495)) (lf 97318524477583) (lf 972895731106496662) (lf 3359031)) (node (lf 47832447000599) (lf 66524279136309) (lf 12987084341976316379168) (lf 3309929)) (node (lf 8117414157133615939732) (lf 1745101) (lf 1630362445917470762) (lf 10201415704))) (node (node (node (lf 7305658333200028598407) (lf 15436636262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 132505178579089) (lf 1729453183464243296)) (node (lf 114909770817679) (lf 132503030849681) (lf 66526426767385) (lf 3277117)) (node (lf 1253401) (lf 12416524441) (lf 827491) (lf 3277173)) (node (lf 6509830173) (lf 1646665) (lf 70926083956785) (lf 10469851164))) (node (node (node (lf 2885804043) (lf 14362230870) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 116562394103954) (lf 3244301)) (node (lf 5570453523) (lf 100067571941522) (lf 8265118743802991411352) (lf 3457359)) (node (lf 7969714099905612644488) (lf 12685058205) (lf 127558852821190) (lf 3539327)) (node (lf 15100813465) (lf 15638143177) (lf 64329148424243) (lf 15033720928))) (node (node (node (lf 95118293049483) (lf 136354475212896) (lf 95118293049483) (lf 95118293049483)) (lf 12685025453) (lf 14832803989) (lf 3522847)) (node (lf 10182981059645553156114) (lf 16443220149) (lf 53332555702301) (lf 3490139)) (node (lf 10470252690) (lf 1597507) (lf 108807751488355205353373736) (lf 131951059927056)) (node (lf 1417385) (lf 7315529805) (lf 70926621122617) (lf 117659421818926)))) (node (node (node (node (lf 2617368583) (lf 12214747190) (lf 2617368583) (lf 2617368583)) (lf 127005875298439) (lf 5436416017) (lf 2007261)) (node (node (lf 79174434898054) (lf 16643981426) (lf 79174434898054) (lf 79174434898054)) (lf 96768768655502) (lf 1777753) (lf 3506487)) (node (lf 5838659591) (lf 66524279021593) (lf 123709890896033) (lf 3506539)) (node (lf 2214813719) (lf 1630279) (lf 62129722712141) (lf 10469269532))) (node (node (node (lf 84122371432583) (lf 16107724912) (lf 84122371432583) (lf 84122371432583)) (lf 11879653513) (lf 132506252353681) (lf 3227907)) (node (lf 114910844690577) (lf 16174686377) (lf 123709622509769) (lf 3178821)) (node (lf 84122774184073) (lf 9150418326558640242840) (lf 1876195) (lf 3375481)) (node (lf 18143888220177) (lf 4899528713) (lf 13577380161132188794928) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 1876058) (lf 5033517067) (lf 5033517067)) (lf 95669055742114) (lf 7852433491) (lf 3424531)) (node (lf 12013707411) (lf 7852171315) (lf 50033349713947) (lf 3277139)) (node (lf 1269787) (lf 1548445) (lf 127558852591782) (lf 85771570872336)) (node (lf 319523) (lf 7181279307) (lf 1666395090623021106) (lf 15436374118))) (node (node (node (lf 774704907479523466) (lf 1876074) (lf 774704907479523466) (lf 774704907479523466)) (lf 15906349229) (lf 48934106587207) (lf 3260709)) (node (lf 117108525703317) (lf 31339772698647) (lf 123709890863261) (lf 3490145)) (node (lf 85837127537679366701088780) (lf 811075) (lf 136904835915977) (lf 10200834072)) (node (lf 1876141) (lf 14832771277) (lf 66527500640313) (lf 15369355310))))) (node (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 5436432455) (lf 13872528070709319761976)) (node (node (lf 1140973579) (lf 16643981413) (lf 1140973579) (lf 1140973579)) (lf 26941189316623) (lf 1540279456911474710) (lf 3309863)) (node (lf 1677910035) (lf 101717107859607) (lf 1843297) (lf 3342691)) (node (lf 121506572230797) (lf 11953940565911115726914) (lf 136904835670185) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 1597530) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 53331750395921) (lf 16443613405)) (node (lf 44531361882121) (lf 62125695688721) (lf 66526426882073) (lf 3391803)) (node (lf 118207768879239) (lf 12416639145) (lf 123709555343520) (lf 3457393)) (node (lf 157232310468630) (lf 5839052807) (lf 132507057627309) (lf 13087506460))) (node (node (node (lf 110512261243017) (lf 14362034262) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 50033618231379) (lf 3449251)) (node (lf 7674638256168252850312) (lf 7717953587) (lf 136903762043033) (lf 3342661)) (node (lf 101715094462601) (lf 172627352502298) (lf 57731273482311) (lf 3416479)) (node (lf 10805813401) (lf 14027399367) (lf 132506789224625) (lf 1335363))) (node (node (node (lf 11476787339) (lf 16643981402) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 14564368595) (lf 3490077)) (node (lf 12013756563) (lf 12685058227) (lf 1810525) (lf 3473751)) (node (lf 221203) (lf 12685025441) (lf 62129454243881) (lf 13087408144)) (node (lf 1400995) (lf 13624688778) (lf 13724918087123332661300) (lf 933923)))) (node (node (node (node (lf 1335435) (lf 12214550582) (lf 1335435) (lf 1335435)) (lf 88859811084653856798556166) (lf 183623811153934) (lf 136904835801273)) (node (node (lf 3154255887) (lf 15435972710) (lf 3154255887) (lf 3154255887)) (lf 1360113478899384334) (lf 119311441649815) (lf 3457327)) (node (lf 3691192343) (lf 100617260679318) (lf 12987084341976316444752) (lf 3506535)) (node (lf 121508719730829) (lf 1679561) (lf 59930565173291) (lf 10201374744))) (node (node (node (lf 11208417415) (lf 1597541) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 62128917192721) (lf 8658034801)) (node (lf 97316511015053) (lf 11879702697) (lf 66526963769417) (lf 3522875)) (node (lf 963870386017198226) (lf 12416622745) (lf 106994141352965631956762658) (lf 3424627)) (node (lf 1318945) (lf 127008023044231) (lf 70926084186217) (lf 10469810204))) (node (node (node (lf 1006739467) (lf 126458199326806) (lf 1006739467) (lf 1006739467)) (lf 7181017131) (lf 63228026183699) (lf 3383707)) (node (lf 3422740499) (lf 100617462112403) (lf 123709622395033) (lf 3359055)) (node (lf 119309428007061) (lf 4094074909) (lf 1612345848116068390) (lf 3441023)) (node (lf 15100813469) (lf 14564335817) (lf 132506722107568) (lf 737315))) (node (node (node (lf 24740957921293) (lf 15033253984) (lf 24740957921293) (lf 24740957921293)) (lf 11879686315) (lf 14832836821) (lf 3440927)) (node (lf 15944596496403) (lf 12416622741) (lf 51133398294557) (lf 3391835)) (node (lf 745499) (lf 12617973920) (lf 66528037642281) (lf 15369109520)) (node (lf 1384611) (lf 7315497035) (lf 1117027413064843444) (lf 100067235512366)))) (node (node (node (node (lf 873787397950750854) (lf 126456051843126) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875314855) (lf 6510223437) (lf 136904768684216)) (node (node (lf 122887) (lf 16643981418) (lf 122887) (lf 122887)) (lf 792729753094504590) (lf 118761685926038) (lf 3408183)) (node (lf 3691175955) (lf 31339772715033) (lf 12987084341976047943712) (lf 3342697)) (node (lf 8117414157133615939724) (lf 1876173) (lf 1630362445917274154) (lf 131951596797976))) (node (node (node (lf 13745036271623) (lf 868419) (lf 13745036271623) (lf 13745036271623)) (lf 12416524455) (lf 132506252353737) (lf 3162371)) (node (lf 97316510998665) (lf 11879686289) (lf 123709622509781) (lf 3309885)) (node (lf 84628054144109948558278664) (lf 16711622825) (lf 860261) (lf 3309941)) (node (lf 2214797329) (lf 5436416071) (lf 13577380161132188991568) (lf 131951865233436))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 7181000715) (lf 1744981) (lf 3457297)) (node (lf 82814444134824463330082835) (lf 1482805) (lf 9150562459341049888920) (lf 3490127)) (node (lf 7969822190145161576596) (lf 1548469) (lf 127558852821158) (lf 3277185)) (node (lf 15100813457) (lf 14564270217) (lf 1666395641519816786) (lf 1335397))) (node (node (node (lf 112710479093899) (lf 15435874405) (lf 112710479093899) (lf 112710479093899)) (lf 11879686285) (lf 16443416725) (lf 3178789)) (node (lf 86321931657363) (lf 16443154581) (lf 15101305045) (lf 3539291)) (node (lf 10470252682) (lf 581699) (lf 136905372803303) (lf 9664610320)) (node (lf 1482921) (lf 5436448781) (lf 66528306077753) (lf 11677679662)))) (node (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 6715398561535624495238) (lf 7584096337) (lf 2007229)) (node (lf 95667176464522) (lf 96218677297294) (lf 48934106603545) (lf 3522871)) (node (lf 5838921751) (lf 11511025036863824265240) (lf 123709622460577) (lf 3244397)) (node (lf 2214813711) (lf 5839069255) (lf 62129722712109) (lf 10940022812))) (node (node (node (lf 92919001325703) (lf 933955) (lf 92919001325703) (lf 92919001325703)) (lf 15637815465) (lf 1080987069898653896) (lf 3260675)) (node (lf 6493974569610265067656) (lf 16174686353) (lf 136904298930391) (lf 3195205)) (node (lf 101715094462613) (lf 4094058523) (lf 1908965) (lf 3424633)) (node (lf 53328528777241) (lf 5973352521) (lf 13577380161131920359472) (lf 11678277678))) (node (node (node (lf 80396297311661228071944203) (lf 15435874394) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 94569476931722) (lf 5704933397) (lf 3178773)) (node (lf 14161191059) (lf 4094107701) (lf 1558296054712647754) (lf 3293523)) (node (lf 237595) (lf 12685058205) (lf 127008761233574) (lf 9663963152)) (node (lf 352291) (lf 7181393995) (lf 2007157) (lf 868387))) (node (node (node (lf 918820095555379338) (lf 16107044965) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906218125) (lf 48934106587159) (lf 3309861)) (node (lf 117110136348821) (lf 1396146674501828646) (lf 15101304989) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 1630403) (lf 136904835915945) (lf 10939990040)) (node (lf 1876149) (lf 15906513101) (lf 13872528070710125199448) (lf 126455514972206))))) (node (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 30239724199943) (lf 5436432399) (lf 136905641238745)) (node (node (lf 25839664226315) (lf 16644874360) (lf 25839664226315) (lf 25839664226315)) (lf 25841409253391) (lf 1540279456911376406) (lf 3309867)) (node (lf 30238247673875) (lf 101167352135846) (lf 53332555800657) (lf 3408231)) (node (lf 121508719730843) (lf 1646787) (lf 8855486620552901755048) (lf 117657945423896))) (node (node (node (lf 10134610055) (lf 15033172035) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 62127843418129) (lf 16443482301)) (node (lf 82208726765350394861289480) (lf 11879702701) (lf 66526963769429) (lf 3440955)) (node (lf 118209782161559) (lf 12416639129) (lf 1013430876934635680) (lf 3482023)) (node (lf 157232310468622) (lf 6912794631) (lf 15906480301) (lf 117658213859356))) (node (node (node (lf 900812294115631238) (lf 123159664394326) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154485291) (lf 63228026200147) (lf 3482023)) (node (lf 7674638256168252833928) (lf 3691405331) (lf 136904298930389) (lf 3211591)) (node (lf 119307280507017) (lf 172627352436762) (lf 57731273252903) (lf 3359103)) (node (lf 123705863938201) (lf 14564270279) (lf 132506990739664) (lf 1597603))) (node (node (node (lf 11476885643) (lf 15033213024) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 14832804051) (lf 3522845)) (node (lf 14161240211) (lf 12148170901) (lf 53332555817045) (lf 3490135)) (node (lf 6107127827) (lf 12416589985) (lf 66527500755017) (lf 117657408552976)) (node (lf 1466531) (lf 1679437) (lf 16712114389) (lf 1335410)))) (node (node (node (node (lf 1597579) (lf 123157516910646) (lf 1597579) (lf 1597579)) (lf 88859811120682653817520134) (lf 183623811121166) (lf 136905574121688)) (node (node (lf 3154239499) (lf 136354877866086) (lf 3154239499) (lf 3154239499)) (lf 1360112928808026126) (lf 118211661586583) (lf 3506479)) (node (lf 5838675991) (lf 1515577) (lf 12986944727638820388896) (lf 3211625)) (node (lf 6936696433977169445004) (lf 1745097) (lf 58830516477995) (lf 15369175064))) (node (node (node (lf 13355901063) (lf 1876163) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 132506252353741) (lf 8658034785)) (node (lf 114908697059469) (lf 11879702673) (lf 53332287234073) (lf 3178813)) (node (lf 963870386017198214) (lf 16711622837) (lf 125359560868002) (lf 3506547)) (node (lf 2214830105) (lf 963880284776317062) (lf 62129722695761) (lf 15369207836))) (node (node (node (lf 5033271307) (lf 14362165334) (lf 5033271307) (lf 5033271307)) (lf 3154468875) (lf 102157552558725185994768402) (lf 3391755)) (node (lf 5570224147) (lf 100067639189666) (lf 136904298930329) (lf 3408207)) (node (lf 119309428007049) (lf 4094009373) (lf 1612345298024710182) (lf 3473791)) (node (lf 10805780625) (lf 15638077641) (lf 1085497268139327664) (lf 1335386))) (node (node (node (lf 9887797121271134789642) (lf 131956428636256) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12684992683) (lf 16443449557) (lf 3473695)) (node (lf 29139004497941) (lf 16443187381) (lf 51133398229021) (lf 3440987)) (node (lf 6107127827) (lf 12617908384) (lf 108807456308923179341512744) (lf 126453501706256)) (node (lf 1417379) (lf 5167996941) (lf 2039929) (lf 11677491246)))) (node (node (node (node (lf 4764803079) (lf 12214681654) (lf 4764803079) (lf 4764803079)) (lf 127005875364007) (lf 5436448785) (lf 1121530463204868280)) (node (node (lf 385039) (lf 16107061360) (lf 385039) (lf 385039)) (lf 96768768688294) (lf 118761685827734) (lf 3424567)) (node (lf 5838659603) (lf 66524279136297) (lf 123709890961617) (lf 3391851)) (node (lf 8117414155484147122316) (lf 1876181) (lf 1630361895557480490) (lf 10201481240))) (node (node (node (lf 22541666230281) (lf 1597546) (lf 22541666230281) (lf 22541666230281)) (lf 15637749927) (lf 123709085524113) (lf 3187075)) (node (lf 114908697043081) (lf 16174686381) (lf 136903762043093) (lf 3350935)) (node (lf 84628054252200188107210772) (lf 16711622809) (lf 893029) (lf 3342709)) (node (lf 6509830169) (lf 5973286983) (lf 13577380161132188991536) (lf 10469916700))) (node (node (node (lf 2885902347) (lf 15033172058) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 5973385299) (lf 3490065)) (node (lf 10134659219) (lf 4094074931) (lf 9150593986187708924056) (lf 3539279)) (node (lf 7969822190145161576584) (lf 12684992669) (lf 1044962122311188646) (lf 3309953)) (node (lf 1008894837687255184) (lf 15638012041) (lf 1666395641519816754) (lf 1876131))) (node (node (node (lf 95118293082253) (lf 15436914790) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 9003002018649834406036) (lf 3195173)) (node (lf 117108257235091) (lf 9002857885867424759956) (lf 123709890928797) (lf 3318163)) (node (lf 10403070090) (lf 614467) (lf 132506789404873) (lf 136349106503696)) (node (lf 1876137) (lf 7315628109) (lf 66528305946681) (lf 123156980039726)))) (node (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (lf 8486322024707362447522) (lf 6510223377) (lf 1941725)) (node (lf 95667176464518) (lf 1450033) (lf 53332287348809) (lf 3211577)) (node (lf 47832446984199) (lf 11511308765289616048152) (lf 123709823844560) (lf 3342701)) (node (lf 2214780943) (lf 6912811079) (lf 13429734148748914294828) (lf 95667980976156))) (node (node (node (lf 110511187370119) (lf 1597554) (lf 110511187370119) (lf 110511187370119)) (lf 12416524425) (lf 1008921229187940496) (lf 3293443)) (node (lf 7674566190327676371080) (lf 8855234388183685070992) (lf 123709622509721) (lf 3227973)) (node (lf 119307280507029) (lf 4093992987) (lf 1941733) (lf 3449251)) (node (lf 53328528777233) (lf 7047094345) (lf 132507057856721) (lf 12214255651))) (node (node (node (lf 10403029131) (lf 868442) (lf 10403029131) (lf 10403029131)) (lf 95668988559498) (lf 6241853525) (lf 3277077)) (node (lf 10403111059) (lf 7852204085) (lf 1558296054712647706) (lf 3342675)) (node (lf 6107144219) (lf 12684992669) (lf 1908841) (lf 10939924496)) (node (lf 417827) (lf 7181262859) (lf 66528306159701) (lf 1335402))) (node (node (node (lf 918828891648401546) (lf 16108003440) (lf 918828891648401546) (lf 918828891648401546)) (lf 8707709976289488486540) (lf 48934106488855) (lf 3326245)) (node (lf 954848893111279762) (lf 1396146674501828630) (lf 14832803997) (lf 3539297)) (node (lf 85837127663781805736280076) (lf 1663171) (lf 136905372803273) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 14027432077) (lf 13872528070710125199416) (lf 11677810734))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22763b582a50fed 0x152244fc41d0815 0x152a450c37506f6 0xe62451c1db03c2) (w 0x22414548a5879a 0x19a63a48668914f 0x1c24454c73f0d15 0x21ca456c2891157)) (q (w 0x1e42457c86b0ac2 0x12c43ca48b18962 0x692459c89910de 0x22c443548b582da) (w 0x1cfc39e48b1911e 0x22de26183988e7b 0x217245cc5610bf9 0x19a437c48bb82da))) (q (q (w 0x18aa45fc1a9117b 0x1be2326c64d0e8e 0x1d243a348c18e92 0x231631586f91187) (w 0x10b43b748c78a2a 0x191c38548c99116 0x1cea466c54f1197 0x233e31588c39186)) (q (w 0x1c8a468c2370b15 0x16f43a388d38e92 0x192c33947478c56 0x195e37e86568ce7) (w 0x1ed246ac2090511 0x18aa46bc86109d6 0x19c432488d98ea2 0x18ac325875291b7)))) (q (q (q (w 0x1a34393866e91bb 0x2386100830c91bf 0xa2a471c16d034d 0x15442c448e584a2) (w 0xeac11048e78792 0x237c0d348e98062 0x6dc08681a891d7 0x23be10b855491db)) (q (w 0x23c641087cb0029 0x1b4a479c6fd0df5 0xd0418148f58e4e 0xcdc267861691ef) (w 0x23e629e8541110e 0x149247dc2bb06e1 0x1bf436a48fd886a 0x1a5a47fc68f0dab))) (q (q (w 0x22f428946458c8a 0x1bae3a486ea9203 0x192435549038df2 0x241e3a286a4920b) (w 0x241437949098cd6 0x20943e78014920b 0x1f4c41480148f9f 0xe1432186c49217)) (q (w 0x1d34315490d8cfe 0x237646e869c8e9b 0x13e4487c4f50731 0x12e625c88b69223) (w 0x5ca45bc6470d19 0x520b9c1750016 0x1a6a0bac3990fae 0x19c418087d78c92))))) (q (q (q (q (w 0x1b8e39f86e29227 0x245e24389158cda 0x5248cc6450cd9 0x1d3a3e0c8090f82) (w 0x246e315868d0e4e 0x192c348491d851a 0x247e37186d08d23 0xd64490c2a706dd)) (q (w 0x249632486709247 0x1842493c4c50c25 0x1d0c33b4929847a 0x7fa33bc1eb0d3e) (w 0x1924347469f854e 0x7fa324c671051a 0xe123e5c84b0f96 0xd641b7492b8d76))) (q (q (w 0x7ac321867e925b 0x19fe156869e8c87 0x1a7e0f181e70619 0x24be1be83810931) (w 0x1b32498c2b106d5 0x24ce37c87498e92 0x10d44884935881e 0x24e63a286ec926f)) (q (w 0x24dc40c493b8dc2 0x19ba49bc8091026 0x24fe207893d91ea 0x2506316863110e5) (w 0x20724a1c5a10b95 0x24b24a2c80f0c5e 0x21a43fb81ff0cfe 0x232c372467f8fa6)))) (q (q (q (w 0x1a5e45486968dcb 0x1854179823d03fd 0xdba179c2730c26 0x22a61ac87d3856e) (w 0xbcc0f181e7060d 0xdc42f784cf11f2 0xbce19381d306da 0xbc4239818b0201)) (q (w 0xbc649f81a88317 0x1a34323866f0351 0x24b648b81a88d1b 0x15720c5c0d70315) (w 0x15324a3c37d0706 0x1fc400a49498ac2 0x1a7c00a47bd8f7a 0xb9c080469f925e))) (q (q (w 0x1eac0af885685cf 0x21ac317888e9297 0x1a36346828c929b 0x253e280835f032d) (w 0x1622110c1e30441 0x25462e585c9079e 0x254e10882ad0535 0x1d424aac15d0f61)) (q (w 0x19c633887518dfa 0x22624abc8db0351 0x25664a0886f0c5e 0x256e29e85410c21) (w 0x25761e683d30b99 0x20124afc6470e49 0xcea4b0c7f30942 0x1cb24b1c1f303f2)))))) (q (q (q (q (q (w 0x19405e472d8e7e 0x16642e4406180c2 0x259e11a821e92cb 0x25a61be83810925) (w 0x25ae406820910b9 0xa3a4b6c7450d29 0x1d0431a496f8d2e 0x7ac000867512e3)) (q (w 0x92e125825312e7 0x1caa129c5df0c01 0x94414749758e8a 0x18dc31a800092ef) (w 0x18de48387068c6b 0x9724bcc8b70511 0x1d14344497b84da 0x87a4bfc6a512fb))) (q (q (w 0x944402421f83c6 0x260e1cd84929303 0x1a62325c64b0d59 0x234c36646478c8e) (w 0x804122829c8d5b 0x158421685bc8d9b 0x261616485da91a7 0x124a4c3c46f0bd9)) (q (w 0x124e00984b90242 0x1daa395c97d0e55 0x1c9c38c49898112 0xa624c5c6a90e33) (w 0x1c2a4c6c26f04e6 0xb241a246478c8e 0x263e12885948e17 0x1a544c8c7450e2d)))) (q (q (q (w 0x2656192836a9327 0x16a24cbc2b90179 0x192c1a145c38b86 0x1c5e4be87169333) (w 0x16ea36cc7410db1 0xbbc314497d853e 0x1c2639f87089337 0x16224cec46d0731)) (q (w 0x267e2e385cb047a 0xe624d0c46f0731 0xe624d1c4b50976 0x25b437649a58996) (w 0x269e160830c92db 0x191e2a686470601 0x183c30982410b0d 0x26ae38c85949353))) (q (q (w 0x26b635488b70515 0x1df63c2877d0029 0x26be1b882eb06dd 0xe1400089710d75) (w 0x3b401c80350d77 0x6ec09b813901e2 0xb0c1638972806b 0x1cc1ab818e8073)) (q (w 0x7b60f680148587 0xdbc1b682390675 0x25c621a8398858f 0x26c629283fb0a41) (w 0x26ce1c6839309aa 0x7aa4dac55f0c21 0x9cc1b6490d921a 0xf3429049b786e2))))) (q (q (q (q (w 0x58c3d349b98a46 0xf1c1d749bb908a 0x26fe2168514937b 0x184a394c6fd0e51) (w 0x1d8a4e0c60f0482 0xa624e1c7ed0112 0x22f428849c5855e 0x43c0d249c7834a)) (q (w 0x272e3a2866a9393 0x27360ea84310a45 0x180631588c30c01 0x1d2a461c8c50a21) (w 0x18ac26e89cf9272 0xdc18d813893a3 0x137c4b682fe93a7 0xd1a4b6c4490592))) (q (q (w 0x5744e489d59212 0xbfc48c81a893af 0x14840e5844093b3 0x276e1c9838f0a3e) (w 0x27762cb83410bb5 0x17224efc5dd0bf9 0xf2c02449e18576 0x279611f89e3804a)) (q (w 0x1bb24f3c1c506d9 0x138445a86ed9396 0x111435d49cb82da 0x1d3c31549e98896) (w 0xe624f5c7270e9f 0x17324f6c4cd0992 0x131c4d249ef8abe 0x25c62178970934b)))) (q (q (q (w 0xf744f8c15f09c1 0x5412c81fe93e7 0x145212cc2190426 0x5740d249f5917a) (w 0x1d640d8877893ef 0x30c011804893f3 0x19c40d349fb818e 0x27f604b86718c56)) (q (w 0xbfa37dc7290df5 0x1f5c373472991ba 0x27ac36947d785fe 0x692500c41113ff) (w 0x246417f4a0391b6 0x255a503c1a5140b 0x24540d44a098116 0x27d40d24a0b890a))) (q (q (w 0x245e48b81a493eb 0x106428a4a0d823a 0x284615c8370941f 0x18aa509c35b06d9) (w 0x28563a2874b8e96 0x121c31587510dcd 0x1b1636283848ea3 0x1d4250bc03b02a1)) (q (w 0x23043494a19823a 0x23062df860e8d27 0x1492373c6fd0dcd 0x104c2054a1b83a2) (w 0xd243258752943b 0xec42484a1f8c56 0x1a7635c869c9443 0x288e248802f0929))))))) (q (q (q (q (q (q (w 0xdc2512c30f06e1 0x74c1b64a278482 0x28ae15d836a9453 0x2882516c69d0605) (w 0xcac30a4a219446 0x1c964f587248657 0x22e24f5c4bd0a3d 0xb41104a2f919e)) (q (w 0x1e7a518c3070612 0xe8c2414a338326 0x28de08e81a4946b 0x28e620083fd0a3d) (w 0x181251dc8c10a3d 0x15842a448cf919e 0x28fe3718484947b 0x15f42aa82350c29))) (q (q (w 0x290e10a85549483 0x1afc1c24a458afa 0x155401883ae8d7f 0x23442ae4a478aa6) (w 0x285435248d18aa6 0x183a50ac3470d4b 0x23142864a498aea 0x293625e8a209497)) (q (w 0x161a527c16d0691 0x72c3b04a51846e 0x2956045876094a7 0x149a52bc16d09c1) (w 0x294e209842114a6 0x15ca361c6c30709 0x8ae2a4854f0456 0x69a462c8c50a25)))) (q (q (q (w 0x1b4e36987270cde 0x1bca52cc08b081e 0x1a941a246f38dfa 0x296e1a5836a8d4b) (w 0x273e31589cf09bd 0x11b42924a5d82c6 0x9041b54a5f8a46 0xe8c2054a618576)) (q (w 0x29962ba85c694c7 0x103a533c08b034d 0xca43094a698736 0xb9e06d82e694d7) (w 0x872168c1e705a1 0x15042f6421d83c6 0x14be0f4852e8bdb 0x114a1d7c37d075d))) (q (q (w 0x79412d44538702 0x9760f2825c84b7 0xb4a111c1e30445 0x14f447342d383ce) (w 0xec61be83b091cf 0x97a167c1e7059d 0x14fc2d4425f83ca 0xdfe1bf83e48b53)) (q (w 0x162a1f2c53d0b0d 0x14f42c445878a7a 0x162e0f189668b13 0x25ea4b3c541130d) (w 0xdf44de497b83ca 0x95e0ee8256930f 0x22e2474c1e311d1 0x14d42b748b98c5a))))) (q (q (q (q (w 0x178e29c85e28adf 0xf8a1d4c3750751 0x14d42b843e386ee 0x15ce29a85728ae3) (w 0x167a2f2c5390bc9 0xde4227459f8a6e 0x83e0ed820e889f 0x14b2106c1db0419)) (q (w 0x784295452d83c2 0x253e03c894e8a57 0x26fa2e1c53f0b85 0x13dc4ed49bd8c62) (w 0x9660f28258937f 0x27a2125c1dd0495 0x6d445a49db86f2 0x18fe31f800093d3))) (q (q (w 0x2320c6410001 0x18ec00046398c72 0x631e80008c77 0x17231ec65100b9) (w 0x196406a405d8c9e 0x35632d80d48c9f 0x7aa328c67503d5 0x19ec0f546598cf2)) (q (w 0x7ae33e81ea8cb7 0xe1233ac6bd0709 0x1d4c31543858d82 0x19e63aa86328c57) (w 0x198a319c7570c65 0x1d1402e46638e8a 0x193e3a2864e80bb 0x352330c73f0cc1)))) (q (q (q (w 0x1c9c32a40d58e7e 0x18f6393863c8cab 0x199a332c6fd0cc9 0x1d0438046678d72) (w 0x19f63a086808cf7 0x19d231cc7430c71 0x1ce438846758e86 0x18ee39c863a8d03)) (q (w 0x1afa32cc7390cb1 0x1c8400046b98e72 0x196e390865a8003 0x1b721c2c7210709) (w 0x1bdc31f46bd8dee 0x1afe37b86c28c7f 0x1902351c6b70d45 0x78c00a46418d6e))) (q (q (w 0x7c60f8801483c7 0x520f4c1e90029 0x79400a41d983b2 0x79e0f3801483cb) (w 0x520f7c1ef0029 0x1f5400a46b78f8a 0x1b0e3ed80148d83 0x5236ec7e70029)) (q (w 0x1e7400a46f78fc6 0x1c063f580148dfb 0x52388c7df0029 0x1c0ff40158ebe) (w 0x3600681fe800f 0x7fa008c01103fd 0xdec29641ff8f8e 0x14ae1bd852a8a5b)))))) (q (q (q (q (q (w 0x14aa296c5330a59 0x14ec297452b8a66 0x1c8611b88e68a5f 0x7620f4c38303d1) (w 0xdcc35b41d98f86 0x1ade41686c086e7 0x170a0ffc82f03fd 0x20cc36145c387fa)) (q (w 0x1b0e41f86dc8d83 0x1bf236ec83b0ded 0x210c38046f78f4a 0x1c0641b87108dfb) (w 0x275a00ac7650029 0x1b942a44711835e 0x1c9e1ee8a628dcb 0x1c9a39cc9390d9d))) (q (q (w 0x1c0f3473f8826 0xf742714741801a 0x27423a2c16d0e87 0x10042e5475387ba) (w 0x159c2b4890c8eab 0x1d7e0af879e8eaf 0x10423cec15f146d 0x22c0af87c38da6)) (q (w 0x7540e687610f3e 0x1c643a747c5835a 0x1f561ab836e8f8f 0x104c21d8a550819) (w 0x1f7e0e585228fb7 0x1ef23f1c4fb0862 0x1f9e0068011000e 0xdbc199832d056e)))) (q (q (q (w 0x156a3f5c7fb06da 0x1b4c206482d8402 0x5b4473c08b0da7 0x22c21086d293a3) (w 0x298e0af89c893af 0x74c0e6877f0f3e 0x6d44eb4a6d835a 0x19b42528a3e94df)) (q (w 0x296e1878a5a947f 0x1372538c1b114b1 0xe6c20547398e72 0x29d6187836c94e7) (w 0x1c3252ec44914b9 0xe8c2a484dd0de6 0xcd43f3470d87ba 0x289253bc7fb065e))) (q (q (w 0x1fec4874a25853e 0x16644be490f8fe2 0x29e648a81a292fb 0x1242503c2c9140d) (w 0x136622184d914e6 0x29ee14f830f06d5 0x28fa53ec103092d 0x1dfc2248a6d021e)) (q (w 0x44c2424a3f83a6 0x2364373848494db 0x29fe3bf849b021e 0x12d43f984490992) (w 0x1c4e35f87129503 0x129408781b51415 0x2a164ba85d49507 0x299a543c4410a3d))))) (q (q (q (q (w 0x1b543ed4a8991b6 0x6d44e447db91b2 0x72c52a82f09517 0x6b4501815f0f3e) (w 0x124424a839b0206 0x104c2908a3f0fe6 0x1d7c2714a558a3e 0x23643ed86f3137e)) (q (w 0x110c28f87ff07ba 0xe64487880514aa 0x1f6e40187f10ff6 0x1e7c52ac15d14cd) (w 0x6b40ea81cd0ec2 0x2a043ed87f4951b 0x200c3f887fb0732 0xdc414f85bc8fb7))) (q (q (w 0xafa540c30f0bea 0x2a3e1b8836d04e6 0x1c8c39d8a810c09 0x1fd2540c73b0bfa) (w 0x56c0c947db8fb6 0x2a4e08789569523 0x148428f81d50881 0x1fec1cc84c7121e)) (q (w 0x18a254ac7db0fe2 0x184c54a88c106c6 0x131c290851f0bce 0x243c3f887fb0732) (w 0xe8c2a447db8fb6 0x243e4d887da9183 0x26c631586731519 0x1cb4377490f921e)))) (q (q (q (w 0x2a5619389e6951b 0x126254bc29f06dd 0x15845404a998056 0x102c1cd88d10ffa) (w 0x200446c864d0daa 0x14bc209842f07ba 0x1fec3f885230ffe 0x1fd43ed84f9100a)) (q (w 0xea254dc90f0936 0x99c2cf4a9d8d8e 0x1f9a54fc5970b22 0x32c32047e78ff6) (w 0x165427180571543 0x13a43628aa387ba 0x121426e839d074a 0x1b8c49c89910906))) (q (q (w 0x11541ee874d0e96 0x16642d083990ffe 0x1fbc3fc87fb0fe2 0x741d444558f76) (w 0x1074206889f154b 0x292e20e8a4a954f 0x18042fe82310add 0x1cf429485d10adf)) (q (w 0x1c3c38e8a9f0e9a 0x1d4c22386750d72 0x1ae63a5899107ba 0x1ffc1ee85290b21) (w 0x19043644a9f8b32 0x2a9c2268051003a 0x1374270889f081a 0x14041cc4aa9883a)))))))) (q (q (q (q (q (q (q (w 0x67428944ff89fe 0x1b5447984e1081a 0xf743a588d91272 0x227c2a285b49557) (w 0x1b543918591154e 0x1d2c46c864d1322 0x2ab612181568a8b 0x115238fc6430e3d)) (q (w 0x277427144558892 0x111c22686ba93bb 0x165c2cd825513ba 0x1584294839f0b6a) (w 0xe6c00e88d10ffa 0x200420e889f081a 0x1eec3f787f90ff6 0x295a557c3dd100a))) (q (q (w 0x2ac63a5893907ba 0x103420586c71549 0x2a9625685070cea 0x104c2aa82330b99) (w 0xe6c3f3840b0af2 0x3f623b849101fa 0x110c2358a9109c5 0x1fcc4b084549523)) (q (w 0x13ac3cf8a9101fa 0x2a7c1cc87fd1562 0x188430f85a10b46 0x2abc1ee87fb0c32) (w 0x236436a874f12be 0x1cb43a589391322 0x1ffc3f8852f0e9a 0x14a44ee40fd9006)))) (q (q (q (w 0xf742838aa509b2 0x115623c84e709d2 0x107c2e582bd0ec1 0xe6c20584d98826) (w 0x5b427145078922 0xf7428384431523 0x236436a874b1272 0x112454845078fea)) (q (w 0x3f42834a918fe6 0x1b543a7895f155e 0x14bc396899111b2 0x1d2c49c8a910fe2) (w 0x200c3ff83dd0e9a 0x58c51940fd8fea 0x29d4300450782b6 0x11c428384e30ba2))) (q (q (w 0x187c2d085910732 0x1fec3f885990c42 0x1d2c4c889390ffe 0x1ae2283c49b1006) (w 0x17462868419082a 0x1ae6237835b0c51 0x6642af83ff0b8d 0x17744b382f50bfa)) (q (w 0xe641ad849b0c52 0x1394275879f0d72 0x3f424d85070ba2 0x23cc4af8aaf0b56) (w 0x1cf449c89910daa 0x1d2c46c874f0e5a 0x1ffc29783dd0e9a 0x1fe43fd87f11006))))) (q (q (q (q (w 0x1fd440287f70fde 0x1dfa17ac50501fb 0x13ac258879f038a 0x141e0d685130a2a) (w 0x1ae61cd84430921 0x28ce20e8aab0ffd 0x14c320844d13b9 0x2a941d385290b2e)) (q (w 0x1ffc1ee889f081a 0x1bcc36a87bb0942 0x1d2c4c8874d0e5a 0x1fbc3fc84e90d8a) (w 0x23cc28382f50766 0x139c402841d11b2 0x89c0f54a919466 0x22e42a585bd0bc2))) (q (q (w 0x2a9c2ce85610a52 0x1cf4384841d0a8a 0x15163a7895f0e9a 0x121427180511541) (w 0x103400e85450892 0x2a443ff83dd113e 0x19d435f86c50d8e 0xecc51984e909ce)) (q (w 0x1bcc479850705ea 0x107446c86d50dce 0x20143dd87ef0ff2 0x1244071845285eb) (w 0x15dc2a943b3892e 0x25432045078756 0x12441cd816b0822 0x138436a87bb0fde)))) (q (q (q (w 0x110c46c86f307ba 0x10543628753089a 0x12b425387ff1556 0x1fbc3fc849b12c2) (w 0x17443ff4545900a 0x1fe446c88f30a8a 0x151617a88050fde 0xd6c2e8c2bd06dd)) (q (w 0x6f43b0879f1467 0x1ffa0e0c1ad0382 0x1bcc396899108aa 0x23643a6874b0daa) (w 0x151440287ef0ff2 0x1d8222ac9610936 0x6b428a841f0392 0x14bc3fe850701fa))) (q (q (w 0x23cc28287f1153e 0xd6c3f5450791b2 0xf241d947eb835a 0x3f41c784c30b8e) (w 0x104c20f87610386 0x1fae28287eb0a2a 0x70426cc4d90a29 0x23cc28387eb0efe)) (q (w 0x2a8c3ff450791b2 0x1fae3dd87ef0b32 0x25862bb852f0aa5 0x258407e81ad09b1) (w 0xe743fe86c50fd6 0x120c1d183a50736 0x141c3f98449090a 0x1b9c37988f31322)))))) (q (q (q (q (q (w 0x1fe43f888d90e96 0x139c27485050fde 0x20042a284eb0f3e 0x171a07ec45505ea) (w 0x172217ac3c9078a 0x104222ac5cb079e 0x13661d284870032 0x3f63fa80fd1005)) (q (w 0x32283c39b0aa5 0xaf41b8454586a6 0x125a4b0c1c90fd7 0x2a7e2a48a918736) (w 0x1c52340c6810e39 0xf242aa471d8c86 0x24040d24aa18aba 0x2a8e4b885229203))) (q (q (w 0xdb40ab818b02b1 0x2a8c25a85208317 0x2a9e1e283b2954b 0xeac1d94aab871e) (w 0x2aac2924aaf871e 0x2a6e4dc8a9a9563 0x29743f984bb1561 0x244427e879f0fea)) (q (w 0x1fec3f88a9b09ca 0x2a6e40180fd0fee 0x2a6c07e89b10fed 0x56406b810081fb) (w 0x24f420640d782ae 0x259614f89649363 0x15c254dc5dd0c21 0xca41b54ab18e26)))) (q (q (q (w 0x154c018821c9567 0xb8c1684ab58aaa 0xe62171c30d0616 0x291a186c4c1096e) (w 0x2292260c553078e 0x1852452c46d07f6 0x8bc5584ab7866e 0x8d4182821c9563)) (q (w 0x2ae624b8559005a 0x2aee2f483230c21 0x136c248839b113d 0x29043f34abd8886) (w 0xe3c1c987da957f 0x2b060b68a588fb7 0x1b14028816f0c81 0x74224839d09c6))) (q (q (w 0xd741af87e6803b 0x18a42f383b280a3 0x1e7c00e87f300a2 0x1fe427284e709d6) (w 0xe6c40187bb0fde 0x11241db8aa8803b 0x166c00e87531496 0x227c2da840d0b32)) (q (w 0x15d42be8801083a 0x3f43dd87ef0a86 0x1c8c2af87f707ba 0x236437986d50c9a) (w 0x5be40187f50ffe 0x277412a844d0c81 0x1fe427484e70d8a 0xe762cb87bb0fde))))) (q (q (q (q (w 0x15241d3839f14ae 0x26440b787fd0a52 0x1d2c37987090e5a 0xf7440188d90e9a) (w 0x157c3fb87f50ffe 0x138455e84dc82df 0x2aa62d18abe93bb 0x16ec2da83b91561)) (q (w 0x2aa4400841d113e 0x17bc3f787f90b32 0x104c5394ab18a86 0x156255ec5c70aa6) (w 0x10341cd801d046a 0x2af4400841d113e 0x183c30a85e91562 0x1fb200ec4e709d2))) (q (q (w 0x17742eb82c90652 0x1ff4294860f0c2a 0x1b54379872d003a 0x193446c874d0e46) (w 0xf743f8852f1006 0x3f43fb87f50ffe 0x2af4400401d82de 0xf9c55889dd0ab3)) (q (w 0x111c3f98aaf0732 0x1c8c36a86f30892 0x1fec32688d90ea6 0xf743f8852f1006) (w 0x743fb87f50ffe 0x5bc30785e90bce 0xd042eb49dd81fa 0x13842cb860f0bba)))) (q (q (q (w 0x1d2c379872d1322 0x1ff429488d90e9a 0x3f40b7801d13ba 0x1fd43ff83dd1006) (w 0xe8c1d987f2803b 0x294c3af416f8736 0x15ec487801c8683 0x2aa455e475f81fa)) (q (w 0x102a487c60f0bd2 0x138c27283410a0e 0x200437984490ea6 0x200c46c86d5121e) (w 0x1fd41ee801d0ebe 0x3f43f8852f0ffe 0xe6c50e89ea8683 0x1fcc5578ab91222))) (q (q (w 0x1fec46c86d50682 0x1ffc1ee87f10a5e 0x743af86150fea 0x1a042cf434181fa) (w 0xfcc2d782670456 0x15242c88597077e 0x1b5438489910816 0x5bc46c874d0e96)) (q (w 0x1f6c1a087fd0a52 0x1fe43ff83dd003a 0x200c3fa80fd0bde 0x1e7c0288628803b) (w 0x16d427284eb0b32 0x2004391841d1496 0x181c2ba857d0c9a 0x7424d87f50abe))))))) (q (q (q (q (q (q (w 0x169c2ac405181fa 0x29141cd87e7113e 0x1fc41868abb0aa6 0x14400e80fd0ff6) (w 0x720b7c8d90daa 0x1fc429780510982 0x200420985cc8683 0xe6c119889f0816)) (q (w 0x5bc2a98555156a 0x14bc46c86d50682 0x1ffa028c0510fe2 0x1fd4028816f87ba) (w 0x70440040518fee 0x28d20e0c5111496 0x7043fb43418892 0x13143bf864d0df2))) (q (q (w 0x236437383410fe6 0x1fd424d80510ffa 0x70607e801d1006 0xf741d3839f0739) (w 0x6c1ce44c18a52 0x102c208854f0832 0xf7429481c10982 0x1c2439689910ffe)) (q (w 0x1d343a586d50de6 0x1fdc02887fd11b2 0x29fa028c8030fea 0x12f43f98449099e) (w 0x200c00e80fd00a2 0x104c2e5401d8fea 0x3f608681a480a3 0x7061c785e71351)))) (q (q (q (w 0xe762c085750441 0x17542ed82db0bc9 0x13062f3839885b7 0x16ea283c4a314d9) (w 0xd543f345598df6 0xa7c2db459186b2 0x16be308836b0abe 0xdb22dac1c906d9)) (q (w 0x15e44f045d58652 0x1bee23284528d03 0x1d4e2a983d311a1 0x1852397c6e70e5d) (w 0x16a219cc57d0672 0x1124242475f8726 0x120e22484828fb7 0x227e08784491415))) (q (q (w 0xd1a487c353031d 0xb041834905920a 0x18342c8836c9353 0x27762e585c7047a) (w 0x168c3108a7706d9 0x181c31449dd93ba 0x282e2e585c706ca 0x29dc30885c106d5)) (q (w 0x287630c85a30c42 0x1be40b186eb09c1 0xe64280850f0f3e 0x282c1e984e508da) (w 0x1fc424d89dd035a 0x201450e85c70ff6 0x1bae31888010c5e 0x29dc4eec5e90c25))))) (q (q (q (q (w 0x1f9c3b0841f0dd6 0x171c11e82b7057a 0x1ffc1ee8a1d0b96 0x18c4400862f100a) (w 0x16042c8836a8dd7 0x18a2505c5c50c1a 0xadc2c887e70bd2 0x229450585c913c2)) (q (w 0x282e50e87fb0fe2 0x1dfc272810d1395 0xca419b86290fda 0xdbc1b581ad0c12) (w 0x28742e285810b22 0x29da3f6c7ff07ba 0x1fb42e48615056e 0x20143758a1d1416))) (q (q (w 0x1fdc31888010c5e 0x1f9c2f486108dd7 0x1fb615b82bb14ee 0x1fd2481c9030a1d) (w 0x58c4b646eb8dd6 0x57c53749cb8226 0x7543bf879f0ec2 0x2442505c1d3039a)) (q (w 0x28d629285230996 0x28d40b7c16f1415 0x1bac3fa87fb0fe2 0x291600e862d100a) (w 0x18a42c8823d06e1 0x1c9a303c60d0c0e 0x291c3fe8341123e 0x1fcc3f887ff0a5e)))) (q (q (q (w 0xff4303891f9006 0x269425e88a50a3a 0x1fec3f8849b079a 0x5bc29046078826) (w 0x181c3fd87f11222 0x74400862d100a 0xf74505852082df 0x201430787ff0c36)) (q (w 0x2762505c01d0c5a 0x1ce43934a53821a 0xf3c505473987ba 0x2014522860702de) (w 0x1bac3fa88010c5a 0x14a4372416f803a 0x1ff43ff83a30682 0x200c2e3855f0aea))) (q (q (w 0x269425e85a10fe6 0x181e3fd87f10936 0x15fc2e386250c1d 0x1fc4303851f1222) (w 0x181e37587f50ff6 0xea40368017014d 0x1b1418d86c70c86 0x13b420d86030cea)) (q (w 0x138420682d50bba 0x23d43e287e70c52 0x150c49c873d0caa 0xa7c11e82b706ca) (w 0x19ac336866f07ba 0x299c3ff85cb133e 0x22c0af83e70b42 0x1dfc3cf87611346)))))) (q (q (q (q (q (w 0x74c0e681d50fe6 0x200c29181ad147e 0x1fc42af83d31222 0x1eec3f787f90ff6) (w 0x200a053c49b100a 0x1fcc30f8523147e 0x29c2e385a11346 0x29e40287fb0fe2)) (q (w 0x19ac49c89f30ffd 0x1e7c3b0815f14ce 0x6b40e681d509ca 0x181c05385250a3e) (w 0x5bc00e86eb0fea 0x18a45138590814f 0x12d448f85c50b7e 0x104c24d851d08de))) (q (q (w 0x1fec3f8897109ea 0xf744e84607886a 0x10ec3b084130ffe 0x25c427a8521035a) (w 0x1c6a372c7fb0fe2 0x181c372479f8daa 0x1bac3fa816f014e 0x1644314401d803a)) (q (w 0x25b2053ca1d1382 0xcd430a416f8226 0x181e31f87348b23 0x26f2372c29f06d5) (w 0x16f22acc42d0ab2 0x8f42c346eb883a 0x58c26f473587a6 0xb407181e28f77)))) (q (q (q (w 0x1fbe25f84968f8b 0x13823faca69092d 0x12c446147f987ba 0x5940b486408ff7) (w 0x13ec27b83988ffb 0x4400687c08fff 0xac414b48059026 0x20160038804923f)) (q (w 0x25ee14d897b0539 0xa6a496c10f1259 0x6b41b74a0b8566 0x289e1098554943b) (w 0x103251fc3dd0b2d 0x204c40249339266 0x29161998370900b 0xcb41b64a698572))) (q (q (w 0x1f52537c35314db 0xd4c1b64a7f856a 0xd5c1a988049553 0x65406c81989563) (w 0x90c1eb89fa81b3 0x8dc11149fb818e 0x2af610982969573 0x2afe19683331009)) (q (w 0x17b2561c15f034d 0x8041464ac588d2 0x1f1424b4ac78d22 0xaac4a847c58922) (w 0x1bec24b42ab83e6 0x12541e383b08df7 0x9944b94ac98932 0x7940f1829c9597))))) (q (q (q (q (w 0x157411b821c959b 0x9441444acf8aa6 0x2b4e128886c95a3 0xc224bfc97f0685) (w 0x8840fa823505a2 0x8144b94ad585c6 0xb242ec4ad78416 0x2b6e4ad888695b3)) (q (w 0xa2256ec9750bb1 0xb2417e4adf8d22 0xdec299897295c3 0xf4c1e4849695c7) (w 0x2b9e104852a95cb 0xa32383c9910e0d 0x25fc1474ae9811a 0x2a4624d8a9092ff))) (q (q (w 0x2bae014802b0ab9 0x1252576c42d112d 0x8044d44aef89ae 0x192c14483431353) (w 0x104c4f74af18d22 0x2bce10089a693df 0x25ce035806d12e5 0x103a57ac5290bad)) (q (w 0x10842de4af78746 0x2bee48d828e95f3 0x247257ec09712ad 0x10843b5491d8412) (w 0x1074499851495ff 0x4742424b018c62 0x2c160ae87b49607 0x1dd24ccc9990c55)))) (q (q (q (w 0x1c3614b07855e 0x1a584c883001a 0xa5a585c2ad054e 0x3400381e503c6) (w 0xeba586c01103fe 0x8d414b43af9542 0xfc0a94b0f8472 0xaae2d182aa807f)) (q (w 0x2c4611c82350529 0x2c4e3dc84b10ef1 0x2c5643284b10f11 0x173258bcae50b11) (w 0xf742054b1992e2 0x2c761ee840c9637 0x13ec29183ff0331 0x2c861cd8410963f))) (q (q (w 0x2c8e1978335000d 0xe341c9845315dd 0x2c96294881495df 0x2f406283ff0101) (w 0x2c9e19a837087ff 0x2ca657582190535 0x2cae21884370731 0x184430983d314a1)) (q (w 0xa6c032825c965b 0x8e411a81f3161e 0x2cc62b085b6965f 0x147a599c0830531) (w 0x28ec3144b3592e2 0xbac3084a3b9222 0xe6259bc5e90c52 0xf4c2c344398872))))))))) (q (q (q (q (q (q (q (q (w 0x2cee30682411673 0x155259ec2510b25 0x23fc1464b3f8afa 0x298c45e850e9683) (w 0x18a245ec4a309d6 0xc1a1afc4ff06be 0x23343a74b438652 0x11243dd48cd8a52)) (q (w 0x1f1601887c4968b 0x18525a3c3cf0b0d 0x12943c54b498652 0x128c4394b4b8942) (w 0x1e1a5a6cb4b0f32 0xdc25a7c8470962 0x2d4e1568b51864a 0x2d5617480e905a1))) (q (q (w 0x2d5e1c783930881 0x2d365a68b4f10a9 0x23c25acc2e9060d 0xd641b5469f8d3e) (w 0x19414b4b5b854e 0xc1c07082d096bb 0x16a431440e18616 0x2d861c984f516bf)) (q (w 0x23f25aecb5d0535 0x176a5b1c38d13da 0x1cbe22487db0e5e 0x2d9611e82370535) (w 0x28a25b3c1af01f9 0x443804b69866e 0xcbc43d8b23001a 0x18545a64b6b866a)))) (q (q (q (w 0xf2c0234b6d8936 0xaec15b880496df 0x2dce04b81aa96e3 0x14925bac5611029) (w 0x2cac15f4b779346 0x3e40ac4b7992e2 0x2df604b81a896f7 0x170a297c3830a5d)) (q (w 0x14f452845c384ee 0x2afe1938abe94a3 0x29a2537c1c514dd 0x2d2c5a74b7f839e) (w 0x1d0600887409697 0x2aaa155c1fb0555 0x6bc5314aab879a 0x7860f08ae294c7))) (q (q (w 0x2cb20e0c3970381 0x6bc45e4ae392b6 0xd7e0fd835e917b 0x292a517c62d145d) (w 0x18c42ac4a4b8c62 0x2b5e0ed8ad68ab3 0x2a023abc5350ead 0xc04f4a818c5a)) (q (w 0x14097409d813a 0x7fc3a0409f825a 0x4be15887ec825b 0x2a623a0c2710b51) (w 0x13b43dd47ed804e 0x2cb6294854a9533 0x2d3e01885511571 0xc845c0c35506d5))))) (q (q (q (q (w 0x2d74138825c9707 0xc841b54b85852e 0xc941908b0c970f 0xc9419087e69713) (w 0xb4400282209717 0x14fc2e44b8d81c2 0x2cc04d4b8f8a7a 0x2e4e10b8ae29723)) (q (w 0x2a842c34b958616 0x119c5434aa18aaa 0x15c2543c38f0726 0x8cc070471d8e3a) (w 0x2e660d6836c972f 0x2c2c00680111599 0x2b3615382ad03fe 0x1c00680110df9))) (q (q (w 0x15725cec8871737 0xe8c44643af875e 0x2e862348494973f 0x26c2539c3dd14e5) (w 0x68e0d189b187ba 0x265225bc4b714d5 0x49c18449958576 0x2e8e27d89a294d7)) (q (w 0x2b3203ec07d04fd 0x7a213fc2af0136 0x14ec003800d0022 0x2e9e00881e2974b) (w 0xdaa5d4c4210ee9 0x19025d5c335055a 0x12943ed4bad8216 0x179c2368612975f)))) (q (q (q (w 0xf3c1e686149763 0x16962d285ca9767 0xc22386c4490e19 0x104c2074bb58252) (w 0x148411d818a976f 0xdc25dcc1d306e2 0xbfa5ddc33303a6 0x443be4bbd8592)) (q (w 0x1e3c003878f001a 0x3400387008efb 0x238a5dfc87b0022 0x1c0f24bc191b6) (w 0x1c1c59e4bc38022 0x1842383c2090a96 0x24cc2874bc58b82 0x242c20f808d07ba))) (q (q (w 0x20dc3e7849b0a32 0x2f1431484e50c26 0x3c00987f1002a 0x152a3f8c1ad0012) (w 0xb2410483490c6e 0x14a40b182510f82 0x1c043e786c101c2 0x7c43de86c30dee)) (q (w 0x24ce20f850e8f7b 0x152c294877510e2 0xb240b18348978f 0x2f1c3d8888d04a2) (w 0x1a3c483870911e6 0x2f1e56886890d16 0x14a456888ab0a95 0x2f1e5e3881b102a)))))) (q (q (q (q (q (w 0x5fc043834f15ad 0x25cc348866711ca 0x82e0ed82050416 0x58c10586f50ff1) (w 0x201c4088763102a 0x234472420b8f42 0x58c1a486a9116e 0x223443a824b0592)) (q (w 0x80c3d888310ede 0x2f1c1058209040e 0x92e16683068417 0x94410488ad0a95) (w 0x218c42e880d0a52 0x23cc499420b8416 0x21b41048ae90d1e 0x82c3b88889102e))) (q (q (w 0xbdc0a580fe8417 0x1ef4169800701ff 0xb54105414b843e 0x6b40a580c90022) (w 0x92a0a5c01d0936 0x82e0028011073a 0x48e185812303ad 0x238c10fc15d0f51)) (q (w 0xbde324824b834e 0xbda324c5290e19 0xa7c0918201012e 0x1ef2091c1ad057a) (w 0x52c1058123073a 0x15d42af84e5053e 0x2b6c308857f09fe 0xadc3f88bb10bde)))) (q (q (q (w 0x146400e8a2b057a 0xdac1b686290c26 0x50c0eb41239262 0xb4c07f414395aa) (w 0xc005800d0286 0x15d428c84ff0246 0x2b6c30886130afe 0x1fc42f786291762)) (q (w 0xdac15e82b706da 0xdac5e289311456 0x48e1838b7081ff 0xa220a1c5751569) (w 0x8240a5c5d70e56 0xb240a186c10a52 0x2e9414f812305f2 0x1f9c12881ff03c6))) (q (q (w 0x1c5848bbf056e 0x17a40968011001a 0x24c407f85dd0a82 0x3fe1b582b71456) (w 0x2a6a091c69111c9 0x1cb42a585d70abe 0x1a9c29482091196 0x50c1a186c10d52)) (q (w 0xb2417c828104a2 0x82c48f87e68417 0x2c240f2834b177e 0x3400381e3174a) (w 0x7fc2f78adb0022 0x82e07f835506b2 0x78c10583071009 0x340968011000e))))) (q (q (q (q (w 0xd640ff85ef15b6 0x19b2105c0ff06aa 0x187430842d38e5a 0x82c07f8581073b) (w 0x82e294885c81ff 0x87a2c0c3dd10ad 0x2444290466782da 0x14f42bf860d0e57)) (q (w 0xd841b181ff0b92 0x3fc19a832f06b2 0x14a438688f08f7b 0x1b0c24886c10f9e) (w 0xdf40078013106e 0x1394386c0090702 0x15d430686291476 0x157c29e86090afe))) (q (q (w 0x18a428b85c68fe3 0xd9c29048318c1e 0x20c4305861b0b92 0x1ef607f87bd0fe2) (w 0x183c2f386251669 0x7fc29f85a1134a 0xcbc19a87bd0b46 0xd8c293462581fe)) (q (w 0x15fc2df8a3b1222 0x7fc4d286250c12 0x1ef429f85a30b42 0x189607f8335065e) (w 0x16645868707014d 0x17042af8329100a 0x1b04294860d0c12 0x4400386c30aea)))) (q (q (q (w 0x168c5df853f001a 0x29e07f8335065e 0x82459e899305f9 0x2cf44c583488e0f) (w 0x58c5868a7704a2 0x29c27f87cf0dee 0x15d436085290592 0x20142cc85c10afe)) (q (w 0x1b0c5df81ff0652 0x14fc0068011000e 0x3fc19783350b46 0x1f9c0978296814f) (w 0x3400381e503c6 0x14fc2d1801103fe 0x29c07f8335065e 0xb242948706825f))) (q (q (w 0xa0455a86c10e0f 0x2efc36180a7025e 0x2e940068011000e 0x14fc2cc85a3100a) (w 0xcd4194832f061e 0x116c38940a781fe 0xee4117857307da 0x153c2cb85db0bae)) (q (w 0x94438382890a96 0x1c6446588b70a52 0xbf434a89750d32 0x2dac097c2090592) (w 0xdcc360822f9612 0xc3c2f785ab0d6e 0xcbc19a8329100a 0x16ac117437381fe))))))) (q (q (q (q (q (q (w 0xca4402830f0bde 0x21dc07f832f066a 0xdcc00385311056 0xdce07f8335065e) (w 0x14c4415822f10ed 0x17bc2d58373001a 0xcd41948805061e 0x2efa117c0ff065e)) (q (w 0x20ac43b8883025e 0x16ac11780110a62 0xcbc402830f0bde 0x50c07f8329066a) (w 0xcd45d283290502 0x2c320a1c0ff065e 0x1f9c158822f971e 0x3fc19a832f0286))) (q (q (w 0xa6c059843e8287 0x2d72059c0050446 0x21321b9c1ef0446 0x119c1b98a2302de) (w 0x1ec428181630716 0x5be42e881509ca 0xd7c004800f0d81 0x5be446879102de)) (q (w 0x23c425181130e5d 0x1f0424882c90a52 0x1e143e786c31216 0x2d741c0837d106e) (w 0x1eaa1b9c22306e6 0x1a6c0b186e70a0e 0x44c2248bbd12da 0x80412282968773)))) (q (q (q (w 0x232c483854b0692 0xbfa298c6990d2a 0x26ec2948531021a 0x143a298c2c9109e) (w 0x215c34d84a311e6 0x14c408983b9177a 0x128c48184de8a1f 0x202c407844902c6)) (q (w 0x128e287880d0f42 0x58c26f8a8d0bb5 0x1e1c22482c90a52 0x1e243c087930ef2) (w 0x22f442944a38946 0x21c43db88630f2e 0x119c51184a30a1f 0xdcc004835f0732))) (q (q (w 0x157c22a81fb02de 0xfec27284130b92 0xdbc0d680b30b96 0x1834314801d07f6) (w 0x11542e586090aea 0xcdc194830f0b92 0xadc31280ff066a 0x2ce053814306b2)) (q (w 0x1f20b7c6090b91 0x4343c3407d84be 0x2124097435f823a 0xdce427884d103e) (w 0x1e4c3c8878d025d 0x4bc42e44a38f06 0xee442f882310b2 0x1ce21b9c3730946))))) (q (q (q (q (w 0x203440a880b0892 0x28842878373102e 0x724281838b08ce 0xfec20984e50b56) (w 0xee6104864686e7 0x10fa251c251102d 0x15d4306837307f6 0x172422a85cb06de)) (q (w 0xcdc194830f0bde 0xd6415b862501fe 0x2ce05980a70286 0xd64059816f0c51) (w 0x3fc0538143056e 0x6fc2758512814f 0x18bc46c86f711e6 0x543e786fd0332))) (q (q (w 0xe4c23a890b00fe 0x14840068011000e 0x150417789670bda 0xd9c15e82b70826) (w 0x27842e485c70c52 0x18bc46240b3814e 0x2074097888e81ff 0x2e6c1908ab50287)) (q (w 0x226c4208895110a 0x5be187852f0b56 0x1c1c59e89450f8d 0x18bc3fd43738a52) (w 0x22c44a688c288eb 0x11d43cb450390d6 0x11d43c9450f90e2 0x140c287837310da)))) (q (q (q (w 0x2c241b986c08a07 0x340088007177e 0x14bc55a8503065a 0x140e00e816f061e) (w 0x4400384751215 0xc9c190877d001a 0x11d600e816f0a06 0x1bdc48584eb0f9d)) (q (w 0x140e0068011000e 0x1edc3d983730f61 0x2032298c4eb0a1f 0x217c431885d0e0e) (w 0x203c383886a8ae7 0x15cc298886d10e2 0x14bc2818321156a 0x242a281c01d061e))) (q (q (w 0x14c60068011000e 0x1eac0dd878b065a 0x6fc00a46258ed6 0x3400880070dee) (w 0x6fc0de87588c8f 0xcb41908ab50a1e 0x140c23a86250c8e 0x6f600e830f0a5e)) (q (w 0x6640c9805f00fd 0x2cf431787c6837f 0x155436085291216 0x2efc0ff8b0903c6) (w 0xbb40068011000e 0x740b781bd037e 0xaf415885c30a46 0x14fc297823906ce)))))) (q (q (q (q (q (w 0x18bc46341bd8b32 0x1df448584b10a1f 0x18960068011000e 0x21b4438837310d5) (w 0x1e5c383878086e7 0x22c425886478f26 0xc8455a83730a1e 0x5bc28181c50c4a)) (q (w 0x6b4187852f08ea 0x4bc40e4475803a 0x226c4208895110a 0x140e45886470962) (w 0x210444a88850285 0xdcc281850f1136 0xccc19282350aaa 0x14bc2d5801d08ea))) (q (q (w 0x3f20a1c1ad061e 0x1a6c49280fd82da 0x1e6440e82c905fa 0x11d60d6889b10ca) (w 0x11d431781ad118d 0x23745704475861e 0x18bc25887970f02 0x191e53985528a07)) (q (w 0x1bf600180090f89 0x1a6447a86470446 0x219444a881d15c2 0x126c5a685031136) (w 0x804187852f08ea 0xe6c2c0840a88eb 0x97414c440b8aa6 0x88a281c0030052)))) (q (q (q (w 0x1a6447a85030816 0x21b4438880f15c2 0x2c34100832d08ea 0x50c5c48b2f170a) (w 0x166429f830f0a5e 0x2b8448c8b668287 0x22c207440b82da 0x203223acb1b0ed2)) (q (w 0x24e43a2886315c2 0x11d436b86cf0d3a 0x1ecc205885e88eb 0x11d44498793102e) (w 0xbb423b844308eb 0xe6c1be833b0732 0x15542a98201046a 0x88a23bc30f0a5e))) (q (q (w 0x8d42c586478a06 0xc04251828e8b17 0x19b43378645116e 0x43c40546998496) (w 0x11d2367c35f0f02 0x125424b84430736 0x11d634c81030d9e 0x1a66104810d0f21)) (q (w 0xe6c34c8ac10ec5 0x1a6608186cf092e 0x2232383cb1d102d 0x1c1c10489d90592) (w 0x1a640d4866f11ea 0x7404b857308ea 0xc3c23b858b170a 0x10d420985990a7e))))) (q (q (q (q (w 0x26442ca44758876 0x94447183dd0cd6 0x1c5df80970f9e 0xc845c5800d0022) (w 0x147423a8b89064a 0x6b40a181d3039a 0x6f42e6836f0826 0x16642d185a10c32)) (q (w 0x2ce05380b30a7e 0xd840a1c6210b91 0x1a2449c89f2837b 0x2444145885b0f5e) (w 0x139421a84fd012e 0x6d40db876a88eb 0x215c07f886488ef 0x162e46f88e28ae7))) (q (q (w 0x18943bb46998516 0x15cc34c80890eda 0x1394053847508ee 0x7fc20982bd053e) (w 0xadc5df82510efa 0x15ce006801488eb 0x1896258862f0a19 0x2e2a298c8690a61)) (q (w 0x2784193832108ea 0x171c2e482b70562 0x11d60de80b30c3e 0x103417e86450da1) (w 0xf74164808d0412 0x216c441876d10ee 0x1c1e20984351222 0x3400880070d81)))) (q (q (q (w 0x824397c8770e27 0x18bc3a788b70512 0x2e7412887070a62 0x20145df81ff0fce) (w 0x1e441048ae08e0f 0x23cc31287970f02 0x18bc31588d90d3a 0x5be187801d02de)) (q (w 0x824144869715c1 0x203c436886b04a2 0x272c478462590e2 0x1bdc1d987cf0d86) (w 0xdf400780130f0a 0x13d449b89110012 0x16ac21a851709fa 0x18943fb469789ca))) (q (q (w 0x7f4196816f0d2e 0x104c23a8ab50e0e 0xa7c15e82b1056e 0x187c4f085c90b8e) (w 0xc3c0de80b309ca 0x1892059c52f014e 0xdaa0b7c37312ca 0x152a0a1c0b30286)) (q (w 0x22dc384874f0bf2 0x5bc14481bd8d16 0x203c43585290412 0x21b4128887310e2) (w 0x742978281156a 0x2b842fa854a82df 0x25d432287090bae 0x82414486890d16)))))))) (q (q (q (q (q (q (q (w 0x217412882c90a52 0x217c431880d10ca 0x11d61aa836c86e7 0x6f610481bd15a1) (w 0xa243448907149d 0x14a40de89810592 0x74c3c941bd8412 0x22541aa831906da)) (q (w 0xd5438945f5977e 0xc643c881d306da 0x2c22312c877111e 0xdb41aa86978022) (w 0x226c18c879703a6 0x17d431281bd1106 0x6b44e18698837b 0x2dc4128835506da))) (q (q (w 0xac415e829f102e 0x1dbc104840a8beb 0x2243ac87750eb6 0x82434646258d32) (w 0x94431247078112 0x18960d681d3039a 0x5b404b89ad068d 0x23fc206471384a2)) (q (w 0xd2c38947398516 0x6f415e862506da 0xaec15b82b1003a 0x29c0598143053e) (w 0x43404489d88c4b 0xdb40d681d30f26 0x224c3b883550592 0x17d40de8625177e)))) (q (q (q (w 0x2ad40b7801d06e6 0xa7c059852f014e 0xac415b82bd0576 0x1134327416f8286) (w 0x2b5c07681050596 0xbdc3358247049e 0x1ecc0448ac30d32 0x74c0e6879302da)) (q (w 0xb541aa836d035a 0x20d444988890ee2 0x23920decbbf10f2 0xd2435488b7012e) (w 0xa7c0de825102da 0xac400e82b7057a 0xb0405981430576 0x50c15d82b11462))) (q (q (w 0x162c14641bd8166 0x155410081ad012e 0xa7c158801d0a5e 0x1c4c5df42f78286) (w 0xbdc1b6834b06aa 0xaec15b82b1003a 0x6f40598143053e 0xd6c10f8346837b)) (q (w 0x734125421f8696 0x249410f836d035a 0x2394344868f120e 0x217c3b482510112) (w 0xa7c059801d037a 0x6f60a182b1057a 0x6b410fc0890d31 0x1fdc128835506da))))) (q (q (q (q (w 0x215c436876b0a62 0xa7c059816f037a 0xac415b82bd0576 0x2b7c315416f8286) (w 0x224091862a837b 0x217c3b488650c5e 0x2240dc88e28247 0x162e46c892505ef)) (q (w 0xb0416483070ec5 0x5b414483490402 0x1a442c5877104a2 0xa7c3a5862b120e) (w 0x87a2c5c62f057a 0x1dd42fac2510372 0x17d43bb46259126 0xa7c312858b112a))) (q (q (w 0x5bc00e8123057a 0x50c14f82bd0562 0x1042059c0a70166 0xc02091c3a3012e) (w 0x14c565416f823a 0x2d9a2c5c28d0512 0xe6c01945f582ba 0x189604b828c8067)) (q (w 0x14e411482df03d5 0x16462be85908c9f 0x2b62389c0970d19 0x2c402347458892) (w 0x14f430740b187a2 0x82444447bd8a82 0x1f0614688e5102e 0x1e9c27d882113d9)))) (q (q (q (w 0xdba3e2c4bf1096 0xad41b747c7855e 0x1fc648284e08fcf 0x1fee40586cf140d) (w 0x5b4415c089034d 0x22b6128821e9063 0xeba45ec4ad141d 0x23762ae829b0056)) (q (w 0xa24145801b041d 0x15545b28aa091e3 0xf661ec8a5691ff 0x23c6328867d11e1) (w 0x2112481c16d089d 0x13ac07f490582da 0x247e1a5836881ff 0xea2499c7190b25))) (q (q (w 0x5a431a49378d92 0x25b63678a0292cb 0x21444b9c41d118d 0x264e1098b3e9317) (w 0x149429084f71655 0x26b63f189ed09ef 0x1f2a4ecc2010605 0x234c3b349e186ae)) (q (w 0xd5c19987ca91a7 0x714537836f06e2 0x26cc17681be940f 0x2c9c4f049b39552) (w 0x283e0e6836f135e 0x29bc15682a70f95 0xd4c4f04a07940e 0x1e9c503878693c3)))))) (q (q (q (q (q (w 0x6aa515c1b3036e 0x1e9a51dc3471212 0x6d40d8878714de 0xabc15387670f96) (w 0xcbc3094a73855a 0x2a3608c863494ef 0x180254dc6ed13e5 0xcf43944ac1969a)) (q (w 0x2b2e27587ba867b 0x238a568c45b0bc9 0x287c49282451666 0x214a56ac16d11b2) (w 0x18d256bc80b0592 0x69c08a8119009a 0x287a026c15d13ee 0x13245954ad982e2))) (q (q (w 0x1a9256fc5210a46 0x26ec3854ae98592 0x1a4c5de4b0990a6 0x2d344298319137a) (w 0x202c50387870d9e 0x1d9c158885110aa 0x1a4e4238a73055e 0x1a4c3d380ff1089)) (q (w 0x211c2168a7310aa 0xac442882af0ece 0x1b3c4f4884481ff 0x1e9a349ca070f0e) (w 0x1bfc339869314aa 0x7344d946938a26 0x74c3fd49b3940e 0xd54177885306da)))) (q (q (q (w 0x1fec0e98522940f 0x281c31488530b86 0x74c3c34a0786aa 0x2cce187831906da) (w 0x26cc3d3815d140d 0x3fc5998a73055e 0xa9c15687cb06aa 0x28a24d9c80b10aa)) (q (w 0x26ec4b68a07865a 0x29cc07f89b309fa 0x215415888510c5a 0xa9c15687cb06aa) (w 0x148c2e1862881ff 0x29ce3fd88529367 0x214c42282c915a9 0x18bc07f880b1456))) (q (q (w 0x29ca56ac855108e 0x5743c381af0632 0xd6c3e587a71776 0x2154405835506b2) (w 0x29ca59fcad501fe 0x6b440588551666 0x7343d3815d03a6 0x2b5407f8b3f06de)) (q (w 0x15662ac884681ff 0x190c36284471531 0x1c2c2dc834f0856 0x19bc483893912be) (w 0x1fec2fa83150cd6 0x7340b687870f4e 0x157c1f3855916d2 0x184c30885a90936))))) (q (q (q (q (w 0x214c2cc8845035a 0x17a4197862906da 0x1d9c3e582d506aa 0xa7c15682af054e) (w 0x202c3e48849103e 0x23122acc0a710a2 0x211c2758631085a 0x1d9c0e7896c8b73)) (q (w 0x29c42886310b72 0x1f2c59388471456 0x57407f835506b2 0x1564422835b0f4e) (w 0xb2439445b981fe 0xc3c19b88530d9e 0x156440585b906d6 0x29c42888470c62))) (q (q (w 0x13ac46245b981fe 0xd2c584880a8ff7 0x1aac49285f492db 0x283c3d3880b12da) (w 0x1f2c2dc8bbb0f0e 0x3fc2ac835506b2 0x29ce1878a729533 0xdbc1b58b69035a)) (q (w 0x283c3d3815d1532 0x156607f85590b72 0x1a4a2dcc3590f95 0x13941578767085a) (w 0x28ac05388510c62 0xef44954693908e 0x144c231804d07ea 0x23cc0be817f0a22)))) (q (q (q (w 0x1360ae8665124a 0x1e9c02686ab12d9 0x212440f834b06b6 0x18c4272880b0f92) (w 0x211c51580a710a2 0x2402026c0ff0ab2 0x21143b3816d085a 0x5f631884e50392)) (q (w 0x1e9c0ae841d1201 0xdac19b86cf02fa 0x28ac349804d06de 0x29c42888470c62) (w 0x1362ac84e501fe 0x1f2c19a85850c2d 0x132c1aa83590c4e 0x5f642588211222))) (q (q (w 0x132c0bfc5e914ed 0xfd642588211222 0xfd43e58a7316b5 0x2eac5b48787035e) (w 0x13f43d389bb02fa 0x1362ac80ff009a 0x3fe31586910c49 0x172c4ae84010731)) (q (w 0x10064fd85ce87eb 0x118e18b820305f9 0x156614781a10605 0x25922c2c251109d) (w 0x185e32885cf82ca 0xe2332c1151519 0x91c12782070406 0x2406197836c8d27))))))) (q (q (q (q (q (q (w 0x26924b2c2511331 0x25b6291852509f6 0x2666328867b0a55 0x27ee2eb8ad10bb5) (w 0x19ec507c7370a56 0x2b62515c6510c86 0x33c227863f049e 0x25d42eb85db0bbe)) (q (w 0x211235ec6bd0e96 0xd6c4dd417182e2 0xc041878a7386d6 0xa24147829f0342) (w 0x1a744278251068e 0x1d2c31589070d22 0xd542dc4a778412 0xa3414f8a728b73))) (q (q (w 0x2b84181830f0342 0x17842eb4a738592 0x2a3638181eb0a56 0x81c54681650c7d) (w 0x118c127824714e6 0xb2438589650686 0x25d4348869d10a6 0x29dc3a5862b120e)) (q (w 0x202c3e48849103e 0x2154317804d0fe6 0x24945b94a73908e 0xb244b2884e94ef) (w 0x1343f9880b10a6 0x29cc05388510c62 0x91c1444a73908e 0x6841474a9984d2)))) (q (q (q (w 0x18ac3488ad1943e 0x2b54127866495ab 0xc0c23183130ca2 0x1a4434e8a9915c2) (w 0x207c42a862f0c56 0x2b6616487c91092 0xc7a584c6310dd5 0x196c2c586a1020e)) (q (w 0xa3400c8b090aca 0xc3c37282dd0412 0x1c8c54c8ae10606 0x18ac32686910d3a) (w 0x17bc05388510c62 0x82442982c915b2 0x202c3e48849103e 0xd2c423804d0fe6))) (q (q (w 0x2b64429456594e6 0x1343f9884714e6 0x279c3d3458b9016 0xd42350c34b069e) (w 0x18d40b0c6b302c2 0x1e1c35086510cb6 0x1a8618783190626 0x18042ec84a71205)) (q (w 0x9a436f865105c2 0x32c47286410c6a 0x212440f8bbd0342 0x1a443a589750f92) (w 0xb24317862b0d3a 0x287c42781710d42 0x18bc3e48849103e 0x190a350c8530592))))) (q (q (q (q (w 0x14ac2ec87050bc2 0x25d454686bd019e 0x2a3431f81ab0e96 0x93c123833f050e) (w 0x214c16486a104a2 0x25d42c582070406 0x18bc46c874b124a 0x1f24424881f10aa)) (q (w 0x211c02687f31016 0x283a2c5c56514e6 0x8c437546a18e0a 0x9443508643045a) (w 0xbf418182dd15aa 0x25d43e488491532 0x18ac34e86910e96 0x8b6318864d0e46))) (q (q (w 0x1b3c19b81cf06d1 0xa2c14f82a50ece 0x207c3fe46a18342 0xefc2b846b38f92) (w 0x9a413585bb0b6e 0x196c0b081e08ae3 0x1cdc4fd81710ae2 0xcf416e86b30e2a)) (q (w 0x1f244248a1f0d42 0x21442f7834b1016 0x18ac3488975014e 0x1d2c56b864d0e46) (w 0xb740678bbc82c3 0x176429587050c82 0x91c51582e10bae 0x80c0b08251049e)))) (q (q (q (w 0x2b5c429822d040e 0x1d2c31589750d3a 0x202c3e48849103e 0x1fcc2b285ef14e6) (w 0x29c4288631009a 0x1f7a0b0c8470b16 0x11b41fa41718876 0xcf615b8850845b)) (q (w 0x2a321fac8db0355 0x118c17e863f0412 0x454128824f048e 0x287c4ba869d0232) (w 0x15963a5862b0e52 0x74c5dd85b906dd 0x162e33286508ae3 0x1f2c127824705aa))) (q (q (w 0xa7c15d82b70516 0xbfc36780970ae2 0x241c2c283488d43 0x1a5423186a08b0b) (w 0x18b442885850d12 0x212440f89050aca 0x214c42a880b0f92 0x16e450387ca8acb)) (q (w 0x15c62b882b70576 0x162a2b2c5650fe5 0x287c1fa824f048e 0x25c3e48849103e) (w 0x18b42b888508b0b 0xc5c18989050b0a 0x159442a83190f0e 0x1343f9880b15ae)))))) (q (w 0x2cac3b3431382c2 0xce40d381c10362 0x16e404b87a70a4e 0x74c5b4835b02fa) (w 0x29c410884b099e 0x2fb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1425454),(25,6124994650490130194503),(26,3122240455364105195389349438561857214248787978),(28,2028404385074964498368057458114566),(31,65289410570967669760229511),(38,117659959418966),(40,132506990280785),(46,126033247002113479417102347),(48,6494024117452704669832),(62,4787153802823830214726680507973770),(78,11678122127),(79,117659959230615),(83,2040049),(88,941344690694856838),(89,1974504),(106,127242468005662085500534803),(107,534854176828936409132123234440),(108,8117414157133615882380),(112,101167352152230),(126,1288079524898275353),(127,70371965788198),(145,1504258906229653551),(150,1026919683100868776),(151,19940752691209069401735408180477222959),(161,16175136944),(165,287236849347309189185243791398),(176,123159665098838),(183,1396163716999208998),(184,1085491220019650705),(185,1278107),(186,64080595611984007657504902),(190,708176966405507215516391301146),(191,16711876789),(197,8154433759264942268552),(209,32342123342418309682479118),(222,576487143736950822),(223,544755279439118145865691332752),(236,80273610948643),(240,29922832695026112912244742),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,14905419600110310195234),(246,873791246241448070),(247,873793445264703622),(248,873797843311214726),(255,107214464712872),(261,1035891143395270746),(262,10847144907794660253702),(263,10847144912192706764806),(270,819750800968704134),(271,3357523620038594265105),(272,1035923583082487942),(273,1035927981128999046),(277,7302553858654636807934968194465862),(278,72846193342493847952310448),(279,8892141388229699272872),(293,157240632016910),(297,113643749955256794804297784),(299,10994736874783114616842),(300,571997214079711165617330774162),(301,11678351531),(302,11544125578),(303,11678343306),(319,8412526042863006466182),(341,1117025214175502509),(353,6383294111765882896523),(355,9150431837357522288792),(359,12215287987),(360,12081062034),(361,3039519),(365,112443752355270242096283730),(369,100616455241874),(371,116560246309013),(376,360326455244275726),(377,136904298651801),(378,132506990485703),(379,1288082825849200657),(390,9187505488733838868674),(393,136353804632150),(405,1121523865061089449),(414,963867638647095382),(416,12618090917005437370455),(431,117657945169943),(441,9150620988535831134255),(447,1663114),(450,14794739153262386675778),(462,136904768463032),(468,12027736550504451858438),(471,1040455773099180166),(472,126457260597382),(473,118761685942470),(476,31435871654542306642878486),(492,190229135458395),(497,12175328519691929477130),(498,1080992019110232232),(506,70370489188366),(511,435806883542358030672054009992),(512,596758433233548811791408177292),(517,34759974873573822164082713),(540,72846193301957052991029393),(551,12470404365078758055954),(553,14228807826),(554,132506990485680),(561,11437526291494759424041),(570,12349513888),(571,123154966257689),(577,12618090910408166268998),(585,68916704763853643288092819),(593,100059182391339),(603,1121530462063993015),(604,8412692696941886718105),(608,9187582055974079889602),(620,12619077197077225750535),(635,68917073725751215135105169),(639,1026942224498704541),(641,792729753228730503),(643,12618009843415447429145),(647,544988887132012576),(661,194620672491619),(662,194621209362531),(663,227),(664,1008905284121591904),(674,8412566572510404124811),(684,767614100285683728870908674075),(695,7627077366491404415415201427030088),(697,564555065922452710034360025104),(704,123152483745867),(707,1117024664621220008),(708,1117020816129196200),(712,136904701575337),(719,1639371844329504812),(722,1085481873164337325),(724,131957301805228),(727,911199133549168778855748345964),(730,103366442328209),(732,117660429123670),(737,15906513073),(743,1751936541212762118),(744,132503768924305),(746,136901815623840),(753,1675403390463148084),(754,1675405039931916340),(758,136355885252788),(762,157233853997081),(768,576527280542253112),(771,13761568335255637671942),(779,247607957051759260403119644678),(786,166029477404710),(789,3539072),(793,1819525176011653216),(794,14351864145614343323654),(795,2941243),(796,14499438098204019736582),(797,14647012050793696149510),(798,128451098641342737766514699),(799,14942159955973048975366),(800,15089733908562725388294),(801,15089887040847405711394),(802,3449143),(803,69519950035413761051132071),(804,34760565385583354886971479),(805,3547451),(806,3383424),(807,14905496164052754554914),(808,14315123789751604543522),(810,3481873),(811,3514641),(812,14647165183078376472610),(813,14794739135668052885538),(816,3449113),(817,3416349),(818,14351864157160289263626),(819,1277979),(820,3383583),(824,70370891874318),(825,3547423),(826,14499591248083033849922),(827,11548112178695171801122),(828,1801510777502171232),(829,3187043),(830,3186983),(831,8264952085324520751150),(832,132506990731433),(838,1771099121151471960078),(840,3547439),(841,247607957162471253891663323170),(843,1026919682631073906),(844,3357523620038594265102),(846,3547447),(847,6752183951195412414550),(849,3350841),(850,70372771119130),(854,3023183),(859,80273610948709),(860,118761684885575),(861,2028448957264014187361744988487686),(863,14942313105852063088706),(864,1035908187906162790),(865,80273610948722),(866,15052993570294320398402),(870,96216797241383),(871,117659959230487),(873,360328654267564046),(874,3514703),(876,3187027),(878,1080944184179867760),(881,3449175),(882,12617973809),(883,3514711),(886,2842911),(889,3514715),(891,702641815480746012),(893,968389931650171026),(894,118761685573767),(896,80273610948714),(899,31131869213123432084062225),(900,3449191),(901,1414193508939915290),(902,1035946674638094428),(904,391846155748876313),(905,216198623187435542),(907,2973999),(908,3481963),(910,2434149150677748454006948261855266),(911,13466573562360965169186),(912,136355079839911),(914,3022976),(915,12322906983029065572432),(916,576491542320398358),(917,8412728726288393060512),(918,3449203),(919,1035926881885814886),(922,1117024664621359281),(924,2951812344557387202574),(926,3449209),(927,12323366352390885957719),(928,131957301805227),(929,1558304301049856026),(930,13651113095329869389879),(931,576522881690370096),(932,3383631),(933,3408000),(934,3440768),(935,3473536),(936,576509136654090262),(937,74962256293719262833090758),(938,1085489020191482032),(939,2454431560583041301546289728946210),(943,131957301878956),(958,810742502202212376),(974,10551947485560401297437),(975,2974031),(989,1558296054712647709),(990,16711983320),(992,11142869348493644128270),(993,333304857480085518),(994,8302030247994227081244),(995,103365838373009),(997,963869287847886934),(999,80273610948698),(1001,132503769030816),(1002,96768634388637),(1003,1544765462205054998),(1005,12618090910408166268950),(1009,123708816728209),(1011,103365704155281),(1013,132503500488849),(1014,118211594018951),(1015,1013428126947156118),(1016,3394610777814605316122),(1018,12323397936965059477518),(1020,1558304301117038618),(1021,4722803382066648186909),(1022,1842008533760172038),(1023,8412728729037172129949),(1026,819754099772031030),(1045,1288055334098911249),(1046,127558852591655),(1048,1288079524361404433),(1102,8264925050529462878257),(1103,34759975017706602023297038),(1104,196819561537603),(1105,196819561537571),(1106,1026942225639678146),(1107,1360113478899417105),(1108,16174653600),(1109,2941231),(1110,3948013085731368206353),(1111,9150621011627119288416),(1112,9150621011629736509529),(1113,9150666047626010296409),(1114,157236269940758),(1115,3481903),(1116,13872496542763753201752),(1117,15435874331),(1118,12987084355170791399456),(1119,194065949966350),(1120,1612345848116297815),(1121,576514084792107040),(1122,576514084792041504),(1123,576514084523606048),(1124,8855473062466563088465),(1125,3481959),(1126,4722884455657577693222),(1127,576527279736946744),(1128,74962256293719262832951494),(1129,61148828598326733016084066016172884016),(1130,11142297321521979711530),(1131,1080949679992873053),(1132,3506304),(1133,2351232),(1134,8523413693229155344550),(1135,2482463),(1136,100617260548135),(1137,157236269940750),(1138,1360145914559586318),(1139,360328654267564049),(1140,7933005284633293947047),(1141,166578159304718),(1142,1288082823433101326),(1143,1044962122311065775),(1144,411078048925814595148352666896638757109794),(1145,3514721),(1146,3481935),(1147,11437229047321477734422),(1148,125909182128248),(1149,132503500562592),(1150,1085491219751575712),(1151,74962256293718159898493070),(1152,136901815607456),(1154,14362001435),(1155,3416379),(1156,2580767),(1157,1008886590141939808),(1158,2028448957264014187371642338213922),(1159,6678442016945235722380),(1160,1026944424931295426),(1161,1292563883072208918),(1162,2810143),(1163,3247018808625516986390),(1164,2547999),(1165,2482304),(1166,4722830383871055749134),(1167,101166882226237),(1168,103365838479520),(1169,11745468576),(1170,3514655),(1171,1121530462063755417),(1172,1121530459983323305),(1173,14315123807345938333762),(1174,3247018808625516978190),(1175,14430003350),(1176,132503769120943),(1177,1914089222441812010),(1178,194069171585038),(1179,15053002578592818323462),(1180,3416411),(1181,2842967),(1182,2744607),(1183,157785287868430),(1184,136354475286641),(1185,132505111470256),(1186,1117015865105063990),(1187,15503745190),(1188,13208413754460270542886),(1189,123155772080155),(1190,1117019166458519654),(1191,923333041904107668),(1192,74962293209726508034556072),(1193,100617059377294),(1194,126454307012635),(1195,70370891841550),(1196,136355549806721),(1197,16711983288),(1198,132505715417264),(1199,3481969),(1200,132503500464273),(1201,1116994424628682904),(1202,576519580202450991),(1203,136355885293748),(1204,118761685803158),(1205,1035927975893524519),(1206,75264044999732556069077149),(1207,1400645325454360590),(1208,8892357587952331268290),(1209,576522881220673568),(1210,3416435),(1211,1360145914492403726),(1212,1914056233065988134),(1213,96218408665226),(1214,13577871088677286715472),(1215,2213834494667856855054),(1216,1116988373153439787),(1217,972895731106103367),(1218,1666395090623021111),(1219,119311374540934),(1220,1008885487811026959),(1221,72543444959855382694117408),(1222,103915594293390),(1223,1630362445917274159),(1224,3416427),(1225,1121523315976298665),(1226,132503769112745),(1227,6235720152578331345032),(1228,262474119626695491017844785186),(1229,1062970470956474549),(1230,8412710712439907877058),(1231,74962293209726508034818248),(1232,9039931536143424225474),(1233,8412728726839155589314),(1234,9187505493132019597506),(1235,100616455241779),(1236,101167351095335),(1237,1914089222441615402),(1238,68917073626653331433922705),(1239,12148146336),(1240,1292591923034980366),(1241,9003024538845316522144),(1242,136905573728361),(1243,12349448352),(1244,123709823721632),(1245,117658213859355),(1246,12987016787981636993041),(1247,1080987620124303517),(1248,136905573990569),(1249,819750799357165583),(1250,96218677125262),(1251,38689205310397979621015574),(1252,1288077324331466777),(1253,284754017687187865070553243673),(1254,123709823754385),(1255,576511335945879578),(1256,409871551522144273),(1257,693282995252667918627511648273),(1258,157783945461786),(1259,508947441970790417),(1260,1396207697397170198),(1261,2028466291749516060052333485178886),(1262,136903694680245),(1263,13873054995715153789016),(1264,963874235381686358),(1265,109412682498185),(1266,109413823348873),(1267,103366442328217),(1268,1288079522884927505),(1269,1121520017039089872),(1270,8412728726838417309849),(1271,132502963167313),(1272,1558296054712582173),(1273,1558304301117038621),(1274,38689205292379183065022486),(1275,157232310493206),(1276,702645114417455128),(1277,112443752355270242096021554),(1278,70371898556442),(1279,2744448),(1280,70373710807054),(1281,70370891874326),(1282,1292563883072307222),(1283,123707676074137),(1284,70370891841553),(1285,1085463728604979342),(1286,3247018808627060539418),(1288,101166412464273),(1289,12349341853),(1290,70372771053594),(1291,55616491349509745386070151),(1292,576509136654090295),(1293,1013428677374058641),(1294,12617908257),(1295,70372099964954),(1296,8486475169637500256450),(1297,118761685926023),(1298,10737885233),(1299,1044962122311000233),(1300,123707676098713),(1301,503637843795665278203456558679590902759458),(1302,1950088878576943126),(1303,544999334170386520),(1304,8486331036855090659496),(1305,132501889851537),(1306,9187505493131415535776),(1307,1288077325875019802),(1308,130307229155533),(1309,270239069131423758),(1310,13208413754460270772294),(1311,1630361895557619754),(1312,1121523315976634537),(1313,1044962122311065769),(1314,96768365953177),(1315,8560329705974331408578),(1316,1121530463808970968),(1317,62128917282904),(1318,75264118786712700272050370),(1319,172629432877098),(1320,1080992019110232231),(1321,2066283061724913541134),(1322,157232310493201),(1323,190221686366282),(1324,360326455244308497),(1325,11811659833),(1326,4722884447410435317789),(1327,123709354016928),(1328,132506789052585),(1329,1288079527045734425),(1330,1121528814205984976),(1331,157232310468625),(1332,92919471218833),(1333,968375087236792473),(1334,103366241026201),(1335,12147990681),(1336,360326455042981905),(1338,12617777209),(1339,235848398487574),(1340,1544752266119135246),(1341,12616933425),(1342,118761685827607),(1343,95118494507153),(1344,124525262923408076350095440),(1345,4464503924086947323918),(1346,1878064824006230098),(1347,8855450584058294853776),(1348,70370891874321),(1349,1288077323928805393),(1351,8855265913380808163472),(1352,118207567044679),(1353,576508583206920206),(1354,103366375219353),(1355,12617777201),(1357,1292591923102179357),(1358,14462706768234112671750),(1359,108206830817305543899406434),(1360,9150666051479267508390),(1361,72846193360509895997669536),(1362,72846193360509896198996128),(1363,972895731240804553),(1364,101167217770653),(1365,14430118089),(1366,70427898814747242860322966),(1367,127008090284233),(1368,851280396406726710),(1369,136901815623856),(1370,8560329705972183711912),(1371,136904768684185),(1372,1049465169229701254),(1373,136904768413877),(1374,1040428282691272873),(1375,101716369547318),(1376,614085967227338116651662868536),(1377,1288079523354746894),(1378,136355885244596),(1379,1950150451093954574),(1380,1035946125889290374),(1381,1558298803491717149),(1382,1026919682966675598),(1383,8523413684433464967302),(1384,91278621972593195046191127),(1385,123151745146923),(1389,15369437304),(1390,1878064824006098994),(1391,68917073743765613644554385),(1392,1396179110161997862),(1393,9187577558973266985127),(1394,128107534688406),(1395,13060772240176380764199),(1396,576523978249003034),(1397,127008760782983),(1398,1080926589241925649),(1399,74961665925838660739186834),(1400,130873009199294453656182826),(1401,100615380688935),(1402,13651113095330943262770),(1403,1504258906229702670),(1404,13577380161131920097297),(1405,576486593645559822),(1406,70371898556438),(1407,1008885488952279121),(1408,4169401058205691543566),(1409,1540279456911474743),(1410,131951865233435),(1411,97318524043280),(1413,1026919682966675591),(1414,8412526042313250930856),(1415,101716571013289),(1416,833262149740863630),(1417,9150287705671201398812),(1418,1116976276981891161),(1419,9150634525731381903510),(1420,72846340947976033335263408),(1421,1504261105521393734),(1422,1504261105521393678),(1423,8301958174457740894356),(1424,183631797108750),(1425,1121521663957368967),(1426,8486321992267675230262),(1427,136901010202784),(1428,1040455770549117063),(1429,8412728724089973784721),(1430,13208386729564038815782),(1431,12416573609),(1432,111225898316026438285582384),(1434,72846193360509896266252482),(1435,1121526065158389941),(1436,1117024664621359272),(1437,131957033476281),(1438,1630362445917470767),(1440,1508732266602610702),(1441,136901480038566),(1442,12765664863547799822365),(1443,1117024664621293736),(1444,136904768684215),(1445,1008923974476701785),(1446,1117015867252736089),(1447,128106460790951),(1448,100617126486176),(1449,100617059377312),(1450,16443400371),(1451,131955691233424),(1452,1103483076057931942),(1453,12349464749),(1454,96768768655499),(1455,9003092092840800911532),(1456,9003092095590183960748),(1457,72846193360499449428967577),(1458,128104850071694),(1459,1288059731944095769),(1460,136904298692761),(1462,8560298174177856389209),(1463,896308694488260742),(1465,157233317101590),(1466,8486321995566612815926),(1467,68917073721255315042222240),(1468,4624946526731039330177480918401192),(1469,65288783476248604570755208),(1470,157233317150742),(1471,11342651537),(1472,12349513904),(1473,12282405040),(1474,130303940485286),(1475,103366375415984),(1477,833266548055834670),(1478,69520023853918002529812648),(1479,16175112368),(1480,941340842404167814),(1481,75264635363083714307678375),(1482,75264635363083714307678358),(1483,828762948831158441),(1484,12617973793),(1486,1116991675178483832),(1487,126451488317511),(1488,1103500670391722134),(1489,68917073748281861346967709),(1490,124806650757288),(1491,564559297457987292910505246854),(1492,79172488536145),(1493,136901815558313),(1494,123615100178949695544115210),(1495,103367622207080622914215958),(1497,136903225057464),(1498,968375087236792467),(1499,183632468164622),(1500,1013428675763576985),(1501,123706870669465),(1502,1396179110161997846),(1503,98967590600810),(1504,70374851346446),(1505,68915929865476964667949194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209692,get4 s2209692 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209692 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24940be86cf16e5 0x2414405870b0d56 0x70653b869a82fb 0x25d445b88e51455) (w 0x19bc04482a5069e 0x6943b387a70cd6 0x21240d681d5039a 0xc54104836d0f92)) (q (w 0x2ef4181830f05ba 0x2da43c386cf0382 0x17bc482817d0696 0x202c16480a710a2) (w 0x706305852082fb 0x1fcc189817d10a5 0xa2a026c161009a 0xf743f8416191be))) (q (q (w 0xc4e12888f082fb 0x10e219cc10b0ff9 0x9441a144338866 0x149e29485da8873) (w 0x15965ae825d052d 0x17a41f283d30c25 0x90452145719576 0x181423085e28b0b)) (q (w 0x1c7c2cf44618bfe 0x167e2b087468b17 0x178e17282eb060d 0x238a302c16d13f9) (w 0x1a863398695812e 0x263a2c1c5830731 0x84407046b387ba 0xa3410080e08d7b)))) (q (q (q (w 0x1bae4d285208dbf 0x244238fc1030615 0x74456f47df886e 0x194e31d865283a3) (w 0xc943e585b90fcd 0x16e23f9c04d0642 0x1fcc1b683710572 0x202e45f85148fe7)) (q (w 0x804142829b0039 0x28da142c29f0106 0x11a45fc11d140a 0x10743b9404787ae) (w 0x57c4e343d7883e 0x10b4250889891bf 0x184a478c5130a22 0xf4c26946278c4e))) (q (q (w 0x240e309861108da 0x876004821d128d 0x2f0a482c4790d9d 0x184a4c7c1ff001a) (w 0x1f6a198c5e90662 0x8cc55a4915922a 0x237e27588de938f 0x231a34bc8830d2d)) (q (w 0x2343ba4a0587ae 0x78e0f18306941f 0x2bf2521c007001a 0xf743e14a738206) (w 0x2a6a546c0970f87 0x224404b81a709d6 0x2a663da8b0510c2 0x13c627984f10d89))))) (q (q (q (q (w 0x2b0a279cac70615 0x5b45014a9b8ce6 0x8245a08af6958f 0x18ac08184f295ab) (w 0x94450f44f392ae 0x19c60ae867095af 0x285256cc21501c1 0x14d42fe4adf84a2)) (q (w 0xcfc14545fd8a72 0x211408e880c9613 0xe0c1be85529667 0x24e41f484e08707) (w 0x2cfe274874b118a 0x5525a0c0410179 0x442b94b6b8262 0x140bb4573800e))) (q (q (w 0x179c3094b718006 0x2e6e11b80e09713 0x78a521c12d1485 0x260444a41e383ce) (w 0x241be8ace83cf 0x25be4b783029303 0x54a0dec2010379 0x1bda567c46d08e6)) (q (w 0x2ec600680070022 0x3400380110db9 0x21f441c890c8dbb 0x19dc18f4bc38fc2) (w 0x19de1288a4e863f 0x27ca527c29f0e25 0x9b44c74bc589d6 0x2f1e1048b2c84db)))) (q (q (q (w 0x176a1a0c3411111 0x69a5e4c59709b6 0x2f360d98bcb82ba 0x2f140d98a9b0de9) (w 0x2f1605388949537 0x57c4eb4bcf9122 0x20c43b849d787ba 0x1ecc04b8bcc97a3)) (q (w 0x25c0d9824a979b 0xd545d24bd38f52 0x6e43ad4ba586b2 0xd545ce4bd58366) (w 0x19cc0d34bd786b2 0x2f6e0e7836e97b3 0x29b25eec2511121 0x445214a6d86aa))) (q (q (w 0x7e415f4a4383fe 0x73c3f54bdf83ea 0x25fe128897e8fd7 0x6b40e28a550f55) (w 0x236e46d824a97c3 0x1eaa5f1c1b313ed 0x5743ad4be58362 0x1daa5f3cb05054a)) (q (w 0x2f4442f4be997c2 0x2fae456877697a3 0xdaa1f0c3e10c79 0x1c3e7463d856e) (w 0x1df25f6c011001a 0x6e40db8759056a 0x219446f87b897df 0x6dc0d9877891bf)))))) (q (q (q (q (q (w 0xdac15e81d697e3 0x21fc36e4bf386da 0x2f4c1ee8bcc8dbb 0x2c0428a86ff0ce6) (w 0x235a54cca99083a 0x1be42888515083a 0x25c54c48d78cd2 0x2fd60b6886497a7)) (q (w 0x2c525f6c85b17d9 0xc8c4ee4bf78d2a 0x2fee3b6857297f3 0x1bfa5fec0890351) (w 0xaf436e4bff8d42 0x43c5fe4c01856a 0x2724044875897fb 0x20ac3b34c03834e))) (q (q (w 0xae40e48b26980b 0x302604b8ac2980f 0x302e0dc81b70eb1 0x382606c32511f5) (w 0x89c10745e38bc6 0x69c37687f8841f 0x304656d812c981f 0x304e0e482b506d1)) (q (w 0x2bf260ac3530d2d 0x30660878c17836e 0x306e1ab835317d9 0x307604b83d71015) (w 0x24b22dac35b0b69 0xc45644c1f8746 0x65a564c30b0932 0x30861ab836b04ea)))) (q (q (q (w 0xad4060827906d5 0x308661081d69847 0x304a1fcc3f900d1 0x25c1254c1386ae) (w 0xc14247855c984b 0xd5c0398196860b 0x309e0e48a7e891f 0x1244f283d5092d)) (q (w 0x2240b687688093 0x2aca4f2c1a9034a 0x40c60b4a4f949e 0x15161ab8544982f) (w 0x1dd2614c41d112d 0x10f46114c2b883e 0x135c1cb8393025a 0x126424a89e311d2))) (q (q (w 0xb4400580e90142 0x25c58040a18612 0xb8c10d869e91d3 0x2b660fa8ad893c7) (w 0x214404b841d1015 0x2c0629e85529017 0x2b62611c9730db9 0xd6431e4c2d864a)) (q (w 0x87e10f87768c7b 0x237c1b585b5053e 0xa045eb81e710ca 0x13944ef862891bf) (w 0x19a439e86f90a22 0x16d42e089e50cda 0x157c2828bf306d6 0x1c5d346698166))))) (q (q (q (q (w 0x290a4efc00d03fe 0x18f446f866906aa 0x2cc29e8c2d014e 0xadc02889f48cd3) (w 0x2e74432816d0b46 0xc3c19088cf014e 0x157c61681030cd2 0x3c27f40518166)) (q (w 0x1a7c5f985c10c52 0xd541668b8705d2 0xc24185812d0436 0x2cc2bb853d0c7a) (w 0x104c5ff85148cd3 0x21942d182b70b96 0x233c34fc0a7173a 0x144334830f0642))) (q (q (w 0x141461680b30abe 0x19a62e080b280a3 0xd545c382e90c52 0xaec11b814291bf) (w 0x237c16880050442 0x233a0a1c3090616 0xc94059869f0abe 0x29cc0a1830f0642)) (q (w 0xa0402888c309ca 0x14609981b71832 0xdac2da829f17d5 0x2c6a0a1c0a717e6) (w 0x19bc34fc39b11ea 0x40c18288b50922 0x125c1cd8a8c860b 0xadc2e58413060a)))) (q (q (q (w 0x50c1908b9d0b46 0x30b45eb8b1502da 0x22542828b4d0936 0xb6a0a1c52f014e) (w 0x1c3c399822b0d72 0x164c1f68675070a 0x26444ba87090b2e 0x22c4294874b0e9a)) (q (w 0xa040f3889b0286 0x14145a6849b0b56 0x29c44a88851082 0x14425484af0962) (w 0x23a2028c1b70266 0x83c145414387ba 0x18fc3488685051e 0x23a428a83df0dfe))) (q (q (w 0x42c1288097083a 0x2144405884f020a 0x83e0db87c9103e 0x8ae37f815b17b1) (w 0x75c04b8515091e 0x2a6216dc50507ae 0x30661380c10106 0xf1c26b42db85b6)) (q (w 0x233a182c4950932 0x16d446b43df8ac2 0x114a247cc1d16fa 0x12de0748b55096e) (w 0x17544a782b503ad 0x187407280db1566 0x2aec30882d1025a 0x125424c830d0aa2))))))) (q (q (q (q (q (q (w 0xc2c1848ad9096e 0x83c06dc92f12b6 0x3064099850505f2 0x135e60b80510a86) (w 0xd542d484670c51 0xb44577845303f2 0x2d7a33ac0e916aa 0x2a3a35cc1f906aa)) (q (w 0x4b405080e51842 0x11c423686b905a2 0xc141cb839308de 0x86c1848ad9092a) (w 0xc2426b86750616 0x305c09985050502 0x30640288543041e 0x2cec2a940a185f2))) (q (q (w 0xb6c1b740e58916 0xd64314827d04ee 0xe5c2358467001a 0x278c5778453087a) (w 0x50c5df412d8a0a 0x2f4a0a1cbed0dba 0x39c06e8399129e 0x7ec497812d08a2)) (q (w 0x3945578ac50286 0x2a8410d80490642 0x376192852f0652 0x25c28a822b032d) (w 0xdbc06083d703ae 0x10f4314827d04ee 0x259c1c9847108da 0x125424c8305078e)))) (q (q (q (w 0x1240a1835901ba 0x14bc2828aa10436 0x28419283290642 0x6dc09982f9041e) (w 0x305c2a180511832 0x1aa414f89788093 0x211433b8ab304a2 0x2b6406d85b9109e)) (q (w 0xc2c10083090582 0x40c1008a4e8143 0x17a405080e10c3a 0x28624d85050c26) (w 0x1b140d48339034d 0x1ce434783db124a 0x10741b5829f11ca 0x22140f38895012e))) (q (q (w 0x22cc5eb88410fd2 0x4cc2828ad90142 0x12bc2548281036e 0x26c45fb40a18962) (w 0x225420e8097162a 0x141405083291166 0x12425881b70266 0x2b22024c0511832)) (q (w 0x123c0818309096e 0xc2433a8ac88143 0x14140508afd0206 0xf5c6138c248143) (w 0x308c46c88c7124a 0x262c0508321064a 0x28c400282d08143 0x17a407082370442))))) (q (q (q (q (w 0x1fd2060cb490c26 0x107446c81030daa 0x22cc5a6809715fa 0x30206dc49b0a0a) (w 0x28424d80db0652 0x30640db81330502 0x17b2024c04900a2 0x64a028c9671742)) (q (w 0x5b41a240a18392 0xbc24689868183 0x1db4537857281b7 0x6f206ec1b917aa) (w 0x9dc15f40e584a2 0x7142a28368825b 0x65e4dd8c048287 0x12540aa846b05cd))) (q (q (w 0x2be20dec12714d6 0x2e5c1b8420f8e4a 0x8865c68a308437 0x1d620bec16d02f9) (w 0xdac2da829f114e 0xbdc3c4422b86b6 0xc943be8c270eb2 0x2494348822b0642)) (q (w 0x1e4c12888d90c56 0x8ae1ad8a950092 0x1de40ae8bf113f9 0x2b42024c0490456) (w 0x2f34160820104a2 0x249434883090616 0x2bf446c862b0206 0xd5415c8bb084fb)))) (q (q (q (w 0xdb41b889b70f5e 0xb6e0d681b317aa 0xb9e4fb88b50f51 0x8ac024832704f9) (w 0x124193822b05b6 0x8ae04484f28093 0x2ec213ec8eb0515 0xd5c3e942db8f5e)) (q (w 0x8e01180b085ef 0x2412058c1db0c9d 0xae4600430585f2 0xf1e1c38b628673) (w 0x2cc21edc3331771 0x2e3c4a844518c5a 0x11b629a871c88d7 0x1a4a237c465150d))) (q (q (w 0x70c4d6448b83be 0x12de0d889d6891f 0xe226bc5370b15 0xe441e3403983be) (w 0x13ce31788bc878f 0x2f82116cb8f0459 0x120c40f457383a6 0x1bea1bac375107a)) (q (w 0x1d6a2c5c7ed0056 0x263a327c76909d6 0x168c2e5467584e2 0xd545ef8b868d27) (w 0x1bee15c8b508d73 0x2e6a23ac32108e9 0x2cc58b81f5064a 0x16f43568af68dff)))))) (q (q (q (q (q (w 0x1de40448a928d5b 0x7144a5470f8eb6 0x255c0d3810f0f16 0x25c46c8925035a) (w 0x1c3a38ec049108e 0x24940cb8c0302ba 0x7340ea81d311b2 0x27da0cbc1ad0e3a)) (q (w 0xa943b8470f821e 0x217a38ec25117ba 0x297c26a43418682 0x6d43c447258a4a) (w 0x6d43ad47338ed2 0x1fb60d88ac28fa7 0x1d9c42281b51061 0x6bc3da47f58f0e))) (q (q (w 0x207e4f685249017 0x1f4a418c35306d1 0x2a8a3e9c9f9035e 0x22f629088458992) (w 0x1e4c3c8873f0f11 0x1cfe24d84a50a4a 0x79c39f88e50681 0xd0614080970516)) (q (w 0x86e0cb84750435 0x58c50a8251177d 0x86c39fc2db17da 0xdb41a5835906b6) (w 0xc4a10dc19708ea 0x178445b856d0ac2 0x2b043a788cf10da 0x21bc2988b4d04c2)))) (q (q (q (w 0x21cc3e8886710e2 0x26cc27e82da8627 0x180449285dd14c6 0x1df45f684a511b2) (w 0x26ca46bcb9d0f96 0xd0246fc52112ce 0x23d445b874d0dc6 0x236449287f50e9e)) (q (w 0x2a8410086248683 0x1d3c45b852f0682 0xa7c18988d7056a 0xbe4024830f064e) (w 0x11d410d832506de 0x283c4724341832e 0x1d3c45b83411126 0xa7c18988d7056a))) (q (q (w 0xc3c192832706de 0x11d417c80490436 0x77435d4313832e 0x44450a84ef00b6) (w 0xdd43dd84e30212 0x12942248baf02c6 0x1d2c49c874d0dc6 0x14d42b585df17da)) (q (w 0xb6c25288cf0c02 0x16e434b86dd0efa 0xd2c1ac835b17ae 0xc3c19283270626) (w 0x16e0cb84750436 0x13f45f68a5d05b5 0x14c41b788df09ca 0x303445486970092))))) (q (q (q (q (w 0xd6c39f410988ea 0x30343e581090696 0x65c23a805b1152 0x38411989de80b7) (w 0x17541b883590213 0x11d402d832912b6 0x108457b405b832e 0x2d2c45788ce8223)) (q (w 0x213c2528792832f 0xc4e0af8a788437 0x27221a0c2171541 0xdd64288795160a) (w 0x18964aa8a890edd 0x28f239fcc230a61 0x1e5c4fb852908fe 0x2a223fac4a50ef2))) (q (q (w 0x1d643bc88d782ba 0x2f545f2876a91d3 0xac44d7822e91d7 0x1ec2482cc0d003a) (w 0x252e42687910e1e 0x21543cc870f0f71 0x254621586be929f 0x24824aac97310e5)) (q (w 0x8dc2b2492186ae 0x261e0d787aa92f3 0x1dd24c5c1b50eed 0x57c0d1498f8116) (w 0x26b61cd8a7c8347 0x26c607082330441 0x8162cd82051219 0x25422cdc25115e1)))) (q (q (q (w 0x1eaa213c1eb084e 0x2f7c4d849519626 0x2c1453387729393 0x1af24ebc1ad03aa) (w 0xa9c1b546bd83ea 0x80455049e386ae 0x9f6044827c93eb 0x27e63cb81af0f6d)) (q (w 0x6f619384bf0379 0x3092527c3211551 0x1af252ec8d9124a 0x57456b4a5f864a) (w 0x28c43d5886d0582 0x27240fa85b503aa 0x7402483671362 0x239415a89889393))) (q (q (w 0x262614f853110da 0x19dc26f85d30bfd 0x1a5c5f686670ac2 0x1b745df872f173a) (w 0x25c3e9824a8ba7 0x139427e85d3056a 0x192c39e898911be 0x1d3449286f30d22)) (q (w 0xc941b088d90c56 0x11d44d8830f064e 0x174e00e80491392 0x2cf42a585e10409) (w 0x14a42ff84ab0966 0x21b413088af07be 0x219c41387d10f16 0x21bc438886b10e6)))))))) (q (q (q (q (q (q (q (w 0x1cf43a589910a62 0x69a102c74d0e12 0x57451e85970812 0x1a5c16d82510a52) (w 0x1b745df872f173a 0x1d2c4c888d9124a 0x2972204c74d0e12 0xc9410284ab839a)) (q (w 0xdac5c3830f064e 0x6b42e9801d0092 0x21b44578b2c840b 0x12ce437887110d6) (w 0x166c1288be71429 0x1dc4152822a8b37 0x12cc0ea859b1122 0x18ac3a682010e12))) (q (q (w 0xd2c1b1835b0bc6 0x7402481ad040a 0xb6c0d78408840b 0xd6419383250efa) (w 0xdbc23a837106b6 0x81600e85d3040a 0xb6c04b81af0ce1 0x1674213422b8efa)) (q (w 0xc6c2de85df0813 0x1dac4578a2f08a2 0x1f44436878b032e 0x21ac4398867104e) (w 0x1d3c4af8a0510e2 0x28144374427969a 0xd6c1b5829f084e 0x2d3439f82d503ae)))) (q (q (q (w 0x8140d68b5b0d7a 0xd54157836a884f 0x6b45a6873f084e 0x109e1028b5b0d7a) (w 0xc7421486a309e1 0x1784450854b0452 0x15841ef88c70a22 0x14c429485fd1172)) (q (w 0x2efc36e8b9d0e5e 0x236447982db0d2e 0xc763a687090e7a 0x1022214c42b1219) (w 0x11442de85df0452 0x257c4578a2f07be 0x219c439886b0e9e 0x1dac43787d1104e))) (q (q (w 0x2814438886d0966 0xb541aa836b053e 0x1d3438482f9063a 0xc761028b5b0d7a) (w 0x1f2c5ce84a10a61 0x1284469884c8813 0x13c404286408857 0x23c40d3811b022e)) (q (w 0x1ddc24f815d17c6 0x1fa442088850f72 0x10ac428408590aa 0x1522042c0850942) (w 0x22bc29489f708fe 0x21c4435886d0f56 0xa7c042884710de 0xc74204835506d6))))) (q (q (q (q (w 0x109c09981cf038a 0x23644798925035a 0x1d3c4af874d0e12 0x2161028b5b0d7a) (w 0x45e087892505cd 0x1d9c2ef859d0851 0xc6c08b8853109e 0xdd42b088a31142)) (q (w 0xfcc16f89251296 0x1e5c5a28788822f 0x139408b87870ef2 0x11442de85990c52) (w 0x754379829f06ca 0x7341ba894b0ac2 0x17740d681d3124a 0xb6c387877c822f))) (q (q (w 0xf7a08dc3550b72 0x1c2439e88b9022e 0xa7c22885370e9a 0x2d6c35e811b06d6) (w 0x252c3a7895f06ea 0x24940d681d3039a 0x2be43b3411791b2 0xa7c08b821b0fea)) (q (w 0x252c2b0811b06d6 0x74c0ea8375129e 0x2d6c35e8085039a 0x236449281ad040a) (w 0x1d3c4af874d0e12 0x253c1ef894a810b 0x26f43b7411786ea 0x2364479819707be)))) (q (q (q (w 0x10945e1411b969a 0x15a412985e1118e 0x225c43787730ace 0x2b04467811b1116) (w 0x46e5a6874d0e7a 0x226443989bd0eed 0x98408b81c90236 0x24940d68b4d0e7e)) (q (w 0x2a2208dc8d911e6 0x86c3fa87671376 0xdd44a7894b022e 0xc9408d81cd03aa) (w 0x2141878321064e 0x23643a689250e12 0xc4c5d74085835a 0x46e1568370822f))) (q (q (w 0xd6c1578bd51409 0xf7c187836d06e2 0x14c436e872f173a 0x11d4102892316a6) (w 0x10745404197810a 0x10240cb43138c9a 0x2145a9892308ea 0x2d145f64197840a)) (q (w 0xd6c29182db09ca 0x1bcc540836d0826 0xf7c46c864d061e 0x2d4c3e585610d2e) (w 0x1d1a18dc92308ea 0x104c1938371053e 0x126c25285250efa 0x1cbc2b081970636)))))) (q (q (q (q (q (w 0x2d4c36e87cb173a 0x81404284751246 0xf7c1878b5a810b 0x65e4b9886b0a62) (w 0x83a18dc1ad12a9 0xa7c4b9876b115e 0xc6c0cb8b83055e 0x65e10281ad14be)) (q (w 0x180412985e10ead 0x9845ad830f119e 0x2e0c1578a04841f 0x1cec1f8820f0dba) (w 0x21bc32688c3118e 0x20e444c888b112e 0x81452f81970fc2 0x15841894197835a))) (q (q (w 0x19fc3978b9d0dba 0x65c23a892316a6 0x2a7a0cbc2050502 0x1e4c4fb85290206) (w 0x83e24d89510f2e 0xc2c1cd82011291 0x94e0938327092e 0xe6c24b81031411)) (q (w 0x14a40e485490eb2 0x94c3cb8793041e 0x12c40d6849b0ac2 0x1d3438488d9124a) (w 0x1ec43fd885c841f 0x22c40e781c51192 0x2140d68197041e 0x40c45a8856841f)))) (q (q (q (w 0x1c242a4839b092e 0x14a446c874d124a 0x21ac43688af10e2 0x6b40cb849b041e) (w 0x2bcc2a7420f810a 0x125c221839b0bb6 0x22d458a4313892a 0x1c241898103024e)) (q (w 0x1d2c3a6892512ea 0x2254439852911b2 0x214107888f1136 0x83e0d681970936) (w 0xe6c10088cd112d 0x49c19384970616 0x126c44588911166 0x1d343848252824f))) (q (q (w 0x1cbc5ce84b10efa 0x11d44918b530cfe 0x65c24d8127041e 0x49e10280850502) (w 0x2cb20cbc5a70c51 0x3845df86970402 0x80438f82e6841f 0x14641d942539292)) (q (w 0x166412986290736 0x2e0c5b0829f08a2 0x17745ad820f06aa 0x2494384895f061e) (w 0x1d343a783df145e 0x7340d6856111b2 0x7340d6862514be 0x814042812703aa))))) (q (q (q (q (w 0x1ee446b877684a7 0x7540e681ad04a6 0x3a44704253824e 0x11bc1cd84531292) (w 0xb9c0818495092e 0x23643a689250e12 0x49c0ea81cd035a 0x3a604282530936)) (q (w 0x25d438481030625 0x5743a5874d1406 0x226c44a87b90a52 0x6b4042862501d2) (w 0x126c09381d5039a 0x13d422940e984a6 0x125c24885210252 0x28f4467839b0936))) (q (q (w 0x1a5c1078529061e 0x1d343848561177e 0x248c5a9872f173a 0x81404280e908ea) (w 0x7344eb4085824e 0x11d449186dc81d3 0x23644928a5f01d2 0x2161028127010a)) (q (w 0x16c0d68a730dfd 0x2fb2093c01d010a 0x1a5c294859707ba 0x26445df82510e5e) (w 0x303423a88a90e96 0x49e042801d024e 0x2e0c094ca5f1619 0xac41558b8f040b)))) (q (q (q (w 0xa3a042c085024e 0x18ac348809713ea 0x74128852f185a 0x21400e804910da) (w 0x69c5f3828a824f 0x236431589250d22 0x83e00e809704a2 0x94e3d988d70ee1)) (q (w 0x7540e681ad041e 0x1f4c1074313824e 0xd6c46f836e841f 0xd643f3431b89fa) (w 0x1f4c1078252863b 0xc6c0de822b063a 0x16c23a8127185a 0x49e0428313003a))) (q (q (w 0x49c2978a5f0681 0x181442b4127810a 0x12ac0d6801d0092 0x2a920dec01d035a) (w 0x22a429881ff1222 0x12402d81bd08ea 0x15dc29e8c2d003a 0x16e04281270166)) (q (w 0x22a4349802b1721 0x2c342ae8b5d0536 0x16c15882171706 0x2cc616852f0a7a) (w 0xda202dc085024e 0x107458d40858572 0x6f62728a4a824f 0x83e07a81c302a1))))))) (q (q (q (q (q (q (w 0x149a0e1c1c3031d 0x2e7c243422b8892 0xb9431442538fb6 0x28fa168c2d105d2) (w 0x14bc2ae42e58a52 0xc4e002858a85d3 0x1ef21bac9110a3d 0xdf424843f1897a)) (q (w 0x14fc2e343818702 0x2c043a943f38a7a 0x10962c28ad88813 0x12ec44388430731) (w 0x3bc09b4427897a 0x93c123803881df 0x10a655589108073 0x1da2215c0970039))) (q (q (w 0x114656389570116 0x233a237c16d09bd 0x11dc3c5449f8962 0x37429844779816) (w 0x12ae0868ac68943 0x2bea0bec25102f9 0xfec3aa44b38412 0x149e4d7853089e3)) (q (w 0x25b229bc4370a49 0x1074430454f839a 0x46e199811a8acf 0x286a2b4c69510ad) (w 0x14f455a4585886e 0x6922c5c53b03ee 0x4840a9459b9226 0x24241a445a781ea)))) (q (q (q (w 0x225431688908b73 0x219431688608ba7 0x14c43178b9c8bc7 0x18060d880148bfb) (w 0x9440f3862f10d9 0x18bc42b4605803a 0x75429b462590ca 0x223c316888a8a6f)) (q (w 0x18b421087768ce3 0x6b43e384768cff 0x1af60e487c68d47 0x11da37fc4bb1221) (w 0x57c5b3470f8ba2 0x1dbc10487628e3f 0xeb410c855c8e7f 0xeb60e2833a8433))) (q (q (w 0x1d1e44582091031 0x63a3a9c49b1495 0x244c5be4755827a 0x1fa660487b08eaf) (w 0x2aba3abc10d0ead 0x225a3fac7ff1746 0xdd23fdc631014e 0x245a1bac883107e)) (q (w 0xa6400e484d821e 0x1212447c083011a 0x58c3f847d78fae 0x22860e682f68fe3) (w 0x6a2451c1130fad 0xa411148af927a 0x22be4578af68053 0x22c619a832f1619))))) (q (q (q (q (w 0x22ba313c6270a3d 0x225c4468ba90116 0x6a2457c77510a6 0x2a1433548b38116) (w 0xc4e01383129173 0x103a464c2010d19 0x12bc36248cd935a 0x94439c44a98952)) (q (w 0x2d64309473987ba 0x8b429248d38646 0xb361668bb491af 0x1c8c28983f70b75) (w 0x103a1fbc4230df2 0x13a42894423812e 0x2b941f248df882a 0x5860b081a891c3))) (q (q (w 0x179c52448f18112 0x11b6118846c8bcf 0xd4c0c189970d2d 0x29dc46c418386ae) (w 0x2426318815b0206 0x2c1c05e814506e1 0xae434b490d8eea 0x4f407c80bd1826)) (q (w 0x242444b413b8276 0x5140a14909857a 0x200c48480bd0082 0x220c0388063121a) (w 0x1a5a484c7750f2e 0x5da486c333065a 0x24263db80df1212 0x1eda489c90d06e1)))) (q (q (q (w 0x1edc03b890d0b6a 0x1a5c15c8b40922f 0x4ec0c7835706a6 0x56209dc7b7122e) (w 0x243a48bc191114a 0x2b415c869701f2 0x1d54609490f9226 0x4ec487807706ae)) (q (w 0x1e5c3ba87b71212 0x6b40db81b90366 0x3e450886968277 0x30523aaca7f121a) (w 0x1d540a8818f0082 0x1a5a3aaca7f121a 0x3e40c48085810a 0x20c434b4189921a))) (q (q (w 0x6240a88041016a 0x1edc53f890d0eaa 0x6b40dc81b30eea 0x29bc34b41898276) (w 0x10648681510082 0x1040c080f90109 0x22940634041921a 0x309c020408582a6)) (q (w 0x6e40d987750f6e 0x1060c4813b035a 0x10602081b70f2d 0x2b60568361031d) (w 0x2fe28b8185017d 0x2e629180b90331 0x2fe3ff83d5017d 0x2cac23880b906dd)))))) (q (q (q (q (q (w 0x10443884f70a46 0x2e6441883f035a 0xd4c0c1823f0d2d 0x21c427b80bf0172) (w 0x220c41f81ad0082 0x286401986c28173 0x1a5c167823501d6 0x28403880b706a6)) (q (w 0x2cac23884650322 0x268c429849b0a46 0x226c316805b1036 0x1f8c0d684f7134a) (w 0x1044388883107e 0x2860b681aa8067 0x200c04b88d9124a 0xf5443180c5055e))) (q (q (w 0x2e401985170ffe 0x18b402d809f12c6 0x1e5c4d18853021e 0x6b427b89a51136) (w 0x20fc02088710fc6 0xf5439240339106 0x225c15e843b018a 0x13dc4d289a30066)) (q (w 0x10443887e3035a 0x148a019c883107e 0x27e15e843b045a 0x2de063818d06dd) (w 0x2b4492815b0355 0xae434b82ed11b2 0x1c9429183d5016e 0x20c3cb8853021e)))) (q (q (q (w 0x18b402d89630066 0x226c4d1809f112e 0x1f8c0d684f7134a 0x220c41f804110e2) (w 0x2de0ad83f4815b 0x2bc45284710322 0xcc04180ad1656 0x18b43cb8853021e)) (q (w 0x226c4d1809f112e 0x20fc3f184f7134a 0x6b402088711106 0x156c44640338b6a) (w 0x2be420782010a8e 0x1dd41528a0f051a 0xcc0da8774813f 0xa32019c9f90f2e))) (q (q (w 0x285434880ad8916 0x2204507862b0d4a 0x244429140af907a 0x6b41e3883f1106) (w 0x2e6019804110e2 0x1ffc05fc1b10f6d 0x25c43ba84c90a42 0x220c1e380b90876)) (q (w 0x10443881ad107e 0x5b443140b98066 0x18b402d881b015e 0xab426788031136) (w 0x225c01982b907b6 0xd2c1b8829f0172 0x6b4020887106da 0x2bc1aa8696815f))))) (q (q (q (q (w 0x2be1b8836d04e6 0x2fc3ba413b835a 0x6b41b082b5163e 0x20fc44189ed121a) (w 0xcc0a6804110e2 0x1dd404281d0817f 0x9e41ab87b70362 0x5340a780bf06de)) (q (w 0x21c40d6883f1106 0xcc09d890d0082 0x1bcc1ec8068810b 0x2364011803b0d86) (w 0x218c0b9815301d6 0x1dd4595847308ce 0xd5c16787b70362 0x20fc441827904de))) (q (q (w 0x27a011c4e5035a 0x193436a86910e46 0x1ffc1e288d90c56 0x200c3ba81b10f6e) (w 0x8c1b782a7056a 0x14842928413168e 0x243444d862d010a 0xc9c1998337065a)) (q (w 0x6b441f88830276 0x225c019804110e2 0x2dc0c740238172 0x1dd40d880890f6e) (w 0xa9c15a82751006 0x4f4486810306c2 0x226c31681ad0046 0x2e444b8033066e)))) (q (q (q (w 0x2f404183f48083 0x1edc0ae81b10eea 0x1041b7827906ae 0x24340a2889b0c5a) (w 0x225c01981ad066e 0x2bc01181030172 0x24d428a4023835a 0xa944534033883a)) (q (w 0x18bc3fd889a8083 0x2161938a2880d3 0x157204fc3dd09b9 0x11244e740af842e) (w 0x2e63768b66816f 0x2f6164815d117d 0x7205fc39b0845 0x112427140eb8246))) (q (q (w 0x4ee2108a708247 0x1dca0a7c6ed09c5 0xa3400e41838116 0x22c49f88b2830b) (w 0x1dac456886c8313 0x8b622488a2831b 0x52a13ac6731169 0xe0a0a5c2090592)) (q (w 0x99c1a342cf8aea 0x2c842ae426784d6 0xf6616487d684d7 0x119627e81cb0a41) (w 0xeca233c61b0c1d 0x43c0c444718736 0x406080815288e7 0x208228ac4e50ff1))))))))) (q (q (q (q (q (q (q (q (w 0x23f439545478702 0x29942a089708ab7 0x27cc0af80b88aeb 0x1bb630f85ca8173) (w 0x11ca1c1c383148d 0x5b460744738746 0x5b40a788e28e57 0x29242f38574829f)) (q (w 0x179e209840c8aeb 0x19bc27288f50a3e 0x1d561ee81a7181e 0x1d2a3ebc1cd06dd) (w 0x73452747fb95ba 0x1de408788b29063 0x6b40ea81d30eb6 0x1fce0d687f29147))) (q (q (w 0x211a452c9ab0e9d 0x229e3f987670372 0x2144316805b0099 0x13243e288551546) (w 0x6b44258821099e 0x1e9a3e2c179114e 0x18b419e48218362 0xcf642a805b0f96)) (q (w 0x1e9c3c387c507b5 0x1fcc3b381b1036a 0x278441047c5914e 0x1f163f987670f8a) (w 0x175419283210679 0x6b43e2836f06da 0x1ffc45e433d809a 0x15e42e647c5878e)))) (q (q (q (w 0xe3c1e681008af3 0xa6401482968203 0x161626685848053 0x2c620e8c1d11222) (w 0x15de48884f50aee 0x22923e2c1c70f89 0xcb449847f387ba 0x205c22487429043)) (q (w 0x17dc3a24743901a 0x1a7408e8b03177a 0x1bbc39686e30dea 0xbd448845f78892) (w 0x1d8c52a87a085eb 0x1bbe0d681d5039a 0x33c22b80550d75 0x1bcc59f87bb14ae))) (q (q (w 0x236449281a70032 0x230c1de815d1406 0x18c40194457918a 0xdb411c826c8067) (w 0xe8c3a8426d86de 0x60e0ea81828d77 0x30c11f82790db9 0x1f1c1b880c5135e)) (q (w 0x25c3b98801055e 0x104c0c180830116 0x31627e85228187 0x60e43f883b0dfd) (w 0x13823a2c39b1099 0x20062728861160a 0x101433589390a46 0x30c405892d0352))))) (q (q (q (q (w 0x2264252810f0826 0x1492062c413018a 0x21fc41d8911099a 0x3143ca85230826) (w 0x20ec51a40c58826 0x316062841310fe 0x60e29181830a49 0x104c0c180c510a1)) (q (w 0xb2452940c590de 0x9341f041838632 0xf040528bc3006a 0x4dc09c83e701e2) (w 0x20e424d89a313a6 0x21fc41d887d0fc2 0x4e63aa8860806b 0xd624d80ef0069))) (q (q (w 0x17e42eb89a90a95 0x4e401a830f0be6 0x224408b852910a2 0x19843848b0510c2) (w 0x19ac336866f12ea 0x225c0c188190352 0xd606187b51132 0xc944b381970db9)) (q (w 0x152a077c3630642 0xb0410085d70be2 0x1c2407783090616 0x19b428c89a312ea) (w 0x92c29481390cd6 0x43c4288b051122 0x60c40c80350206 0x22643ca887f1076)))) (q (q (q (w 0x74c0ea8773112e 0xd606181ad039a 0x4e4204839b0f85 0x2c14448852f10c2) (w 0x6b406180351116 0x268c28f4035839a 0x21bc01a80c481df 0x3c422c817a806b)) (q (w 0x5ee5ef836a8273 0x60e1de83b51259 0x4d424280a50271 0x105c35f80f1093a) (w 0x27ac428810f0306 0x21f441c86331002 0x1ed40ea87730826 0x17bc0e98795039a))) (q (q (w 0x19ac49c8663006a 0x69c33686e30cc2 0x21bc06280c3035a 0x21bc06281cd160a) (w 0x3140e68b04814b 0x27cc5e740f190de 0x17bc27287b510c2 0x69c3358939039a)) (q (w 0x31406181ad01e2 0xd426584130a3e 0xe1433c40c390de 0x20e4428884d093a) (w 0x24444f5413590fa 0x30c20d8405026a 0x1dcc209887f1076 0x17bc0e9879503aa)))))) (q (q (q (q (q (w 0x3c405283e9006a 0x29643780c5035a 0x121a061c3ed09ad 0x2182062c4831666) (w 0x28b431540f182da 0x7cc2d1846a826b 0x60e1648a1e8273 0x65e47a85e70a45)) (q (w 0xdb411c82ef0d2d 0x26fc21e43b586de 0x13f40e38522877b 0x5541ea899c838f) (w 0xc845f643c182a2 0x73c06343d5864a 0x211c60f878a818f 0x72c37543e190d6))) (q (q (w 0x217a1f6c7ff0fc6 0x11a4229440595ea 0x105e2638b888813 0xf5e1eb8aff10dd) (w 0x2e3a21ec62f0091 0x10f45c544598562 0xc941908531173a 0x12161ee86d2887b)) (q (w 0x17bc1948adb1485 0x10fe278843e890f 0xc1c48382c10181 0x21940f3821e893b) (w 0x87e00e80490c5e 0xaf410f818d10ad 0x2e0c05381ad053e 0x103a0c6c01d08ea)))) (q (q (q (w 0xefc236421f8842 0x11b60458762877f 0xebc0018aeb12f5 0xabc1b844c7842e) (w 0x1a322f3c1d5099b 0x1e9a2f8c86f113a 0x17ce3ad877917fa 0x17560e6835b0ba9)) (q (w 0x1bec18e84751821 0x8cc54745f983aa 0x18b45ce466386e2 0x11d418e86eb8dba) (w 0x1bee4ac81d50df6 0x1f0e1ac82b51565 0x20060e68a4f0635 0x241c4fd834d0181))) (q (q (w 0x2f2c2f9480b92ea 0xa3434789250be7 0x22a423a85fc9097 0x9f242ac0a7181a) (w 0x2e6c059427d82ba 0x22b442748a583ea 0x19cc12548a78ece 0x5b437a84de917b)) (q (w 0x744538449117a 0x293c0e4817a914f 0x29420bdc32106a6 0x160c58c45518aa2) (w 0x19d629f86748b07 0x23f615c833306d1 0x23f2213c4b5084d 0xca421e48fd839e))))) (q (q (q (q (w 0xfde31883f6887b 0x267a167c2cf0ae9 0xe04510457587e6 0x11ce0da84729213) (w 0x45a080c3d10201 0x18b42cf4117821e 0x31623c80c48b3f 0xc6a1dec38f0779)) (q (w 0x1f4c425431b839a 0xf7e31683de9097 0x45a191c3230ae1 0x18c44b94117835e) (w 0xef61c983bc8ae3 0x2436199832d000d 0x243e2ca8717051d 0x14c2489c1cd0a41))) (q (q (w 0x1b4a49ac63d114a 0x1a4c209816d012e 0x63449a843d06ce 0x21540d68857003a) (w 0x18bc436858112b2 0x8645c8418d80b6 0x85c263829b16ba 0x2e0c09486930556)) (q (w 0x14bc0c681298562 0x2564317885510d2 0x1b5a0c6c87300b6 0x1caa10cc1ad0d42) (w 0xf740d6840d0a12 0x7210cc219012e 0x21945e782190252 0x14bc29e818d0c5e)))) (q (q (q (w 0x25044ac80b310aa 0x19fc01a412980b6 0x18b40ae87b8831b 0x18b43b9443d960a) (w 0xaac10245098eee 0x160c23542058562 0x15dc27c84f50c3e 0x13bc27686be8557)) (q (w 0x1ac12a805c89db 0x1364277841b13b6 0xf7460784a511ce 0x214c3cb87e51102) (w 0x19ac0af87751126 0x19bc47a866d0dc6 0x2a0c3b8405d9586 0x138c1ee884f0f26))) (q (q (w 0x2b0c335893900ba 0x6b43db886302be 0x4a40ea81cd03a6 0xac4456801c80bb) (w 0x172c3ba8893053e 0x218c09481d5035a 0x20fc30f80ee80d7 0x57c4d1875481df)) (q (w 0x136644987b7107e 0x4a403585a101dd 0x10bc26c406b80ba 0x4a40e681ad00d6) (w 0x17602e888310c6 0x2c1401a84851121 0x6b4282805d006b 0x18b44318129039a))))))) (q (q (q (q (q (q (w 0xb6c08b877c80bb 0x2322035c7cb17da 0x239442f40ef8206 0x17cc33788b7114e) (w 0x17ac26a4117803a 0x139428f862907a6 0x3bc1834117822e 0xbd41d940ef8612)) (q (w 0xb4428c84f50702 0x6b408b82cd01de 0x4a40ea81cd03a6 0xa7c00e853d00ba) (w 0x2cc1b585c10b8a 0x2cc29e863d1486 0x168420140ef932a 0xaac1bf807b0a3a))) (q (q (w 0x340b687551346 0xf540358bbf03fe 0x7540e681d3035a 0xc84059853d0252) (w 0x40c0d4406b86ce 0x1b5c1d784950ce6 0x25c41cd8469081e 0x1ee20989470aba)) (q (w 0x180c14782510435 0x19b4337873d116e 0x80439084910be6 0xc005807b0812) (w 0x10bc314807d0bba 0x4e4349851d0a36 0xc3c1b3806b0b46 0x74c0d6801d01de)))) (q (q (q (w 0x14bc09481d5039a 0x2cc29e855f00ba 0xc4c04d405d932a 0x85c5ae829b098e) (w 0x75402e82b1040a 0x2cc29e852f0252 0x38445289de80bb 0x1741aa835906c6)) (q (w 0x178a02ec0b30a7a 0x1414316805d006a 0xd609481cd035a 0x219444c84b70ba5) (w 0xd43dc81d50eee 0x13b202ec129039a 0xf7460788e70836 0x16ac319889502be))) (q (q (w 0x1ee43bb886500ba 0x141401a8841110a 0x4a40ea81cd035a 0x85c09c403580b6) (w 0x254c5c18b0d0536 0x1db402d85090562 0x20c04b808b0ec2 0xd609481d5006a)) (q (w 0xd428488a91209 0x1bec4c6890480bb 0x22c00e805d0f8e 0x1760418035012e) (w 0x16a035c08b17f5 0x5f45df405d80ba 0x10ec606852309ca 0x17441a589af0252))))) (q (q (q (q (w 0x241415e837107aa 0x9ec200407b806a 0xdc4193807b04f2 0x4a421d82bd0ba2) (w 0xd4454407b806a 0x148c49c851480fb 0x1ce447284130d12 0x1aa427281968137)) (q (w 0xdbc1a583470fe2 0xf74128809b053e 0x2fb416d8163177e 0x303402e812908ea) (w 0x26e01a807d120a 0xa7c3be81b51159 0x24141ad836f010a 0x20c45f6807b17f6))) (q (q (w 0xd460681290136 0x26c4188bbf00fa 0x1f401a8c0d0252 0x1ee431687b480f7) (w 0x216400812880fb 0x6c4561849d0cd5 0x198c042807d0a12 0xc9437d836d0696)) (q (w 0x178c01a8b5300ba 0x174a042c05b00f6 0xdbc00e829f0e72 0x21437583591246) (w 0x1bec2f1818d08ea 0xd402e807b00b6 0x88201ac1290a0a 0x7e40f9805b96b6)))) (q (q (q (w 0x1762a180350652 0x2fe430a8b9b17f5 0x10843ac892d0936 0xd417981ad0652) (w 0x11cc5fd407b83aa 0x150c01a83230efa 0xd41948b96810b 0xca4070409b83ea)) (q (w 0xa3208bc03501df 0x8442a6801d0b62 0x2140fa81170402 0x1b5c36886910e12) (w 0xbcc0ea807b15ee 0x14c203dc3a3006a 0x227414640858646 0x45c1008211003a))) (q (q (w 0x2bfc57b86d70d22 0x18c42a1808503ea 0x2e6c5b64129806a 0x7d409481cf07c2) (w 0xca40d6807b010a 0x150c23c8631006a 0xdc423a810880f7 0xca42f78adb00f6)) (q (w 0x17602e807b806a 0xa34084c2110039 0x384094c20113be 0x2b6c0d4866f116e) (w 0x6b401a83290bde 0x45c15281088273 0x1dbc3c8810f0272 0x121c01a4139985a)))))) (q (q (q (q (q (w 0x636616886a82fb 0x18c401a813905e6 0x7540c6413982fa 0x4e6318817d0272) (w 0x240c269875f0c51 0xd419481d5039e 0x36e06d82e8831b 0x1ae40cbcb951726)) (q (w 0xd54191857b031a 0x7d42f48abb13ba 0x11e401a83290272 0x11d404d817c8273) (w 0x4e4102c371031b 0x17602e80350652 0x18c43b5857303ad 0x86c17985f28437))) (q (q (w 0x804146868f124a 0xdac00e829f01c2 0x5e43e1835916b6 0x26dc0d681f908f2) (w 0x17601a832900ba 0x78210dc3c90aa1 0x12c2a6854b074e 0x16c413182c50596)) (q (w 0x804094887103c6 0xc24183886b005a 0xb041128c2d176a 0xd641a283470a62) (w 0x2b6c5598b830696 0x20a401a83290bde 0x26c042402d8c62 0xabc0eb404b806a)))) (q (q (q (w 0x17a447289270fee 0x12c616817d10da 0x12e14f80350652 0x2d6c00e88e510d9) (w 0x22dc016829f0096 0x19b433789070e12 0x211c5e5815d0cd6 0x6b431880350652)) (q (w 0xeca016c17900ba 0x18545fc80e10436 0xd41948417097a 0x2d6c36f801c8097) (w 0xa7c01a832903f2 0x190c2a18936810b 0x26c3e582d50646 0xeec01b806d010a))) (q (q (w 0x22dc05580a9002e 0x108409d866f0caa 0x1e1c3b389bb1796 0xa7c02588490f92) (w 0xbcc0bc805d035a 0x5e01681d5006a 0x3be01a8b8301dd 0x12f43b382a51095)) (q (w 0x84411b801d0656 0xd640be80ef0402 0x17400b8ab31706 0x75401a82f302f2) (w 0x26dc0c64017805a 0xca400b802d86e2 0x2d6c2154017806a 0x42202ec0350652))))) (q (q (q (q (w 0x42604d80ef012e 0x17a44ee81970645 0x42404b806b003a 0x42601a832903aa) (w 0x2e0c094ca5f02f9 0x1fdc3b5813b855e 0x17408480970116 0xd4194820480bb)) (q (w 0xca402e802c831b 0x5e00b8631006a 0x7202ec08d0ee5 0x1dcc3e180970276) (w 0x4a2046c0350116 0x4a601a832916b6 0x218209dc61d15c5 0x17bc4378bcf1536))) (q (q (w 0x65e00b808d006a 0xb5401b806d0cb5 0xa7c0be80ab0152 0xd4194836b010a) (w 0xd641aa817c806f 0x12f41954037806e 0x3bc57b823710a2 0xdc616809b1116)) (q (w 0x19bc32a88b711ea 0x19e405287950ee6 0x141417981d501d2 0x21f401a85ef032e) (w 0x5c04681ad0fc2 0xa7c1538184802f 0xca400b802c806f 0xca40164017806a)))) (q (q (q (w 0x2e4c35c402d806a 0x1b601a83290bd2 0xcac03d84bd0f4d 0x5f410a82370f62) (w 0x1b43ad808b006a 0xb40ea8017039a 0x43c02587a680f7 0xdac00e829f0e26)) (q (w 0x1de403d835916b6 0xd419482f3039a 0xb40d68201002e 0x13c329806e80f7) (w 0x1b54054840d07de 0x13e08581050cae 0xdc00e85f10d1e 0x8cc0be826113c6))) (q (q (w 0x1e2c1b5808b053e 0x7141ad876b15fe 0x1f443d585b500da 0xca4318807b104e) (w 0x6b41008017006a 0x13c389406f805a 0x278c01b801d0d1e 0xa7c119817d04c2)) (q (w 0x22c036835b06d6 0x1e543b9886f083e 0x1f840e281c9039a 0x6b403787b51072) (w 0xd41948201005a 0x7e4070402d802e 0x1ed201bc0350652 0x5ec24d87ab0ae2)))))))) (q (q (q (q (q (q (w 0x5c194811713ba 0xb401b818d035a 0x36c191404f806a 0xca418581f513ba) (w 0x13c094806d806a 0xe8c09c404f805a 0x6b402581890f4e 0x1d6c0c681090842)) (q (w 0x175401b85f90f6a 0x40c5a180170bde 0xd4194802d0616 0x4ec0774017809e) (w 0xb601a83291566 0x26c191805b02f9 0xb4025c0350652 0xa7c00b80fe805b))) (q (q (w 0xafa027c201003a 0x13c5a180370bf2 0x26c01a83290bde 0x85c036817c806f) (w 0x26c01b804f96b6 0xde01680350652 0x2e0c1ac8c2d02f9 0xd401680371566)) (q (w 0x249404b8bca805b 0x7402487ab11b2 0xdc40d6835b002e 0xd41948ab3005a) (w 0x13a01bcb830252 0x12c04d80350652 0x2b4c34c404b806e 0x11d40d68857012e)))) (q (q (q (w 0x740248037053e 0x13e01680170096 0x13c08b80e510d9 0x5c025801d0092) (w 0xb601b829f005a 0x274201bc9ff0221 0x25fa024c8570b02 0x29c016404b812e)) (q (w 0x232c460402d806a 0x1243b540358e9e 0x2fc44c3878a8093 0x1e24086880c809f) (w 0xc64086872880b7 0x1b6407878b10e6 0x5dc0b9805f0331 0x1ee0e2892080df))) (q (q (w 0x216513823d1579 0x23633389d50495 0x21b204dc31910c9 0x57c3d040498092) (w 0x2ae27584568153 0x83a06dc79f0819 0x12e42d340e18242 0x1be037819281cb)) (q (w 0x3a623b8a6f11d5 0x3be157832f1701 0x132022c04501ad 0x269430a40ff805a) (w 0x25b421b83ec8213 0x2cac21d83bc8217 0x45e3f18b771346 0x13f423289b91341))))) (q (q (q (q (w 0x4e630f85c68253 0x1bda09dc5610d59 0x2400780130c02 0x5ee31187c682e7) (w 0xb6a0bec355140d 0x5f45fd81858362 0x5ec3e989230236 0xcb41b4418989fa)) (q (w 0xafc0c2818d86aa 0x11448841858fa6 0x7d40fb833313da 0x11627c84f509fa) (w 0xafc0c2818d17f5 0x4741dc41858fa6 0x2aac5bb418d8746 0x65e0fd891109f2))) (q (q (w 0x7263b18ad50edd 0x1ec403e813b0f71 0xb40e481b10f6a 0x6c43da413b812e) (w 0x15840c641c98842 0x1d8c3b787730eee 0x4ea0c6c02d0392 0x65c19e818d152e)) (q (w 0xd64547830f066e 0x5cc00e8045030a 0x4ee0c484fd0fa6 0xf920c2c1c10c51) (w 0x16a20c4c3cf0b8a 0xc3c4e5418d9472 0x277440487850a8e 0x1e943618bf90662)))) (q (q (q (w 0x3c009882503fe 0x139427e89110012 0x18241b08628832f 0x7fc13f8b788383) (w 0x8f429e8007001a 0x7044ee84170a3e 0x15ec11e853d032e 0x22f436b840e832f)) (q (w 0x244c153801d012e 0x147c29081ad0826 0x1d8c25b88168383 0x23220e4c8190f42) (w 0x25c1d9855d0d9e 0x185400e839b0312 0xd9c0e982a70382 0xa7c1c985ed005a))) (q (q (w 0x14bc31481f303f2 0x9dc28f8521035a 0x13045a341c184e6 0x75e0fd81f3079e) (w 0x23643e080890a11 0x78e3378925116e 0x147c29080bb16ad 0x17b41b38108840b)) (q (w 0x14840fd81f9040a 0x18a428f81c103ae 0x42615b827304ee 0x11020e0c3670c29) (w 0xe242f681c10b8a 0x2ec08483870716 0x7e4314851f0a42 0x184a084c27304ee)))))) (q (q (q (q (q (w 0x706084861b06ce 0x70429282b50881 0x42427c82cf0af6 0x157c38641c184ee) (w 0xa9c3f4801c83af 0x1bd43398525035a 0x13f41ee864909ba 0x13940e081890abe)) (q (w 0x816224810903e6 0xa9c00e867317a1 0x58c26f86f503aa 0x8143d98525035a) (w 0x7040c484fd0892 0x81608481f309ca 0x1da439987070039 0xa9c5b4880d1666))) (q (q (w 0x9cc14f8017056a 0x15fc23c855f006a 0x7ec27281d71222 0x217c0e0885d0a52) (w 0x27c200bc109040a 0xaa407540358de2 0xd447a87271752 0x218c44b84e507ba)) (q (w 0x224c08484fd0f6e 0x24442bf8017111a 0x42427281c103ae 0xecc429401783f6) (w 0x5c1d980fe806b 0x7040eb89110792 0x42427a84e503f6 0x20244e58784802f)))) (q (q (q (w 0x2f440640eb904a 0x42400b8466817b 0x7ec1c08428802f 0x70608483670a4a) (w 0x2abc1b981e311c5 0x244400e802d012e 0xad40fd829f0702 0xadc1b681ad054e)) (q (w 0x9cc08480170382 0x1ebc3d289108213 0x7fa0ebc4fd0383 0x296c38541e396fe) (w 0x19143358907177a 0xf9c1c242058cda 0x8460b6880c841f 0x149210ac9a3155d))) (q (q (w 0xf1a10dcb39168e 0xa84145422183a6 0x18d432d820d0492 0x3cc32e865f0cfa) (w 0x274c180845d05b2 0xe8c1d280d3026e 0x2a0c3308645116e 0x19b4337892d14a6)) (q (w 0x1eb43d188a30116 0x7543ad81ad0f36 0x1e8418c84a5021a 0x1ac41a840d3805a) (w 0xb7412682290cb2 0x3041a48bbd0606 0x19ac33689070c8a 0x1ea43cd87ad05ce))))) (q (q (q (q (w 0x1edc16487b30cce 0xc6401687a08183 0x1f6c49d87ba81e7 0x3cc3bc41378892) (w 0x8ce1db86c481e7 0x8c611882290a95 0x285211bcb25102d 0x11a124c6a50916)) (q (w 0x17dc23740478486 0x18bc5e742438892 0x15541208aa084c7 0x244427a8aa684e7) (w 0x1e943d785250a42 0x1bfc552807c84ef 0x1e943d78277097a 0x9e622483d884ef))) (q (q (w 0x3cc3bc81130f6e 0x1e943d78aa30992 0x126c3d3802d0f42 0x75c13dc0a70f72) (w 0x1eca13fc1d30442 0x1b842728939013e 0x44c06987db04f6 0x9fc3db87790892)) (q (w 0x126c01687a108f2 0x27e3d480a70f72 0x6b43bc810d0181 0x27c3d38277097e) (w 0xb6a04fc02d0f42 0x26dc1b883551252 0x25d42ec85dd0c52 0x11243ed830f0dc2)))) (q (q (q (w 0x1edc16487a904f2 0x44c24d8a3507fa 0xb43d084cf0ef2 0x269427c84bd0f4e) (w 0x1e943d7809f00fa 0x1e8418280c081a7 0x48a060c1ad005a 0x1e243cb83dd02c6)) (q (w 0xd4c1ab80108227 0x1401782e28247 0x1629782e9075e 0x1f5a017c1cb022d) (w 0x182c4b3411786b6 0x45c4d9836d05de 0x13f4489835b039a 0x9e608688f084ef))) (q (q (w 0x20aa13dc23b06e1 0x27344d2427f8362 0x240413642a98a42 0xa3c10184d684db) (w 0x13bc1a6834f0d66 0x303c0468991116e 0x1a5404b866b0cde 0x1edc155c16304a2)) (w 0x8c016881b0fca 0x160c8630b56 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(2,127007955804326),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1121520016770343085),(14,1425454),(17,933921),(20,8486322025807343861928),(22,183),(23,8412728725738234290321),(25,4169401058205423108110),(26,972894081033060438),(27,4722875446258225520654),(28,247607957162471253891663331334),(31,65289410570967669760229511),(32,1360149213027319825),(34,8302030235350917709977),(35,128102769434758),(36,1008885487811297312),(37,481918148833304614),(38,14362787926),(39,123155772538913),(40,1117027412192166038),(45,100065759412247),(46,1080943082922696719),(48,6494024117452704669832),(52,8657977441),(53,810742502202146831),(54,74961665777190734366769202),(55,8117414157133615890578),(61,96218878550169),(62,1117024659453255708),(66,1040455770481967273),(70,702594530037465102),(77,1116942189436788761),(78,11678122127),(79,8892344072751643893788),(80,157236269858830),(82,1080934836585889873),(83,2040049),(84,819740900195745819),(85,316942876781625930255452864541),(86,6125535308259966939286511575982094),(87,1040455772025577647),(88,1819518574713471015),(89,1974504),(91,4722884447410435317786),(92,3948017612971032420377),(94,55010367948974379623514141),(95,183631797157935),(96,725165312114876444),(97,33853944677216247882252322),(98,12618392664777339625542),(99,7674638252319962136712),(105,8302012202259837886492),(106,127242468005662085500534803),(107,534854176828936409132123234440),(108,8117414157133615882380),(109,199566729756686),(110,6346436650215787995169),(112,64986551913254707258335368),(114,4624921765511848427887129443590280),(116,123157450194977),(117,482851627054418935786332684317),(119,136901345796241),(120,16107044891),(121,702645112874147868),(126,1288079524898275353),(127,1753174),(128,517519691585273118271856623762),(132,1013428677844017325),(133,75264044999724857205956753),(136,12322934004626560786446),(137,12765831504980080828440),(139,15100936349),(141,96218610139289),(145,1026924630164873363),(147,12322934006826255736902),(148,606659536323508042720177528977),(150,8855504605810728960144),(151,19940752691209069401735408180477222959),(154,576490992228941846),(155,34760011924706101771345942),(156,132506722214096),(157,72544035692583079807942689),(161,68915560912578892004532363),(165,287236849531992806552810938410),(167,409872651033772046),(176,1771099123350495215630),(183,1396163716999208998),(184,1085491220019650705),(185,107212853870625),(186,64080595611984007657504902),(189,121507780231313),(190,15100977305),(191,16711876789),(193,576523977913352218),(194,75264340147644332089221280),(196,1049465171041722536),(197,8154433759264942268552),(198,1080994217798074540),(203,616565474784699833593200255148),(209,32342123342418309883805710),(222,121503618965592),(223,544755279439118145865691332752),(224,1013431425616281628),(225,56825306493165181198278796),(227,123709018054809),(228,8855256896284337594422),(232,1026944423118971025),(235,123709890822172),(236,80273610948643),(240,29922832695026112912244742),(241,878300894927724689),(242,873792345753075846),(243,136351119769643),(244,124804368777350),(245,14905419600110310195234),(246,873791246241448070),(247,873793445264703622),(248,873797843311214726),(255,107214464712872),(258,10589223795069309632534),(261,1035891143395270746),(262,10847144907794660253702),(263,14795212040019890470978),(264,12214255643),(266,69823878811470573745021122),(268,5940432614916788805679),(269,9150666052578712027296),(270,1040438728521531560),(271,1504264402646474766),(272,132506252288153),(273,1035927981128999046),(277,111829881547431942942285874),(278,284753715345052496971002429465),(279,8892141388229699272872),(280,1612345298024603689),(281,123314123350373469155549250),(283,1035927977571672118),(289,4464630030378501595191),(292,316942875637788180050570698778),(293,157240632016910),(297,12618608824365313875990),(299,10994736874783114616842),(300,571997214079711165617330774162),(301,11678351531),(302,11544125578),(303,11678343306),(305,70926017052769),(307,172630640795674),(309,12323465497007857680398),(310,1121521664158687392),(313,9150666051479267647654),(314,238050374582294),(315,1843357),(316,16624501118824501647450129),(317,101166412464265),(318,1771099123350495272977),(319,1288055333897584657),(322,3288653839),(340,75264044999739153138843793),(341,3164333229080583741153914476822557),(352,1085453279754543151),(353,6383294111765882896523),(355,9150431837357522288792),(361,3039519),(365,810742502202245148),(369,100616455241874),(370,13355960682153648021546),(371,157240632016918),(376,360326455244275726),(379,132502762291357),(390,9187505488733838868674),(397,136354542813341),(398,11611144337),(399,297135834677144667480610062360),(412,98967925956720),(414,14362001441),(416,74962256293718160435437736),(431,117657945169943),(442,1013428677374443634),(448,14497276099),(449,1044962122311319752),(462,136904768463032),(468,12027736550504451858438),(470,74960226931168380869419165),(471,1040455773099180166),(472,126457260597382),(473,118761685942470),(474,1103485274342817906),(479,297137347494756763937762803746),(480,4624936620792319960538468557439124),(483,1085491218744606873),(491,131956428898385),(493,123709555024025),(495,544997684231733304),(497,12175328519691929477130),(498,1080992019110232232),(504,136904567431383),(505,16175112400),(506,70370489188366),(507,15200626076826045120544),(508,66800715464475091397607563),(511,435806883542358030672054009992),(514,13651113095330674720818),(516,16443400338),(517,34759974873573822164082713),(529,183623811121199),(530,127008761110697),(531,1013429227600052344),(537,8892357580805304238225),(540,1414189110893363247),(542,1117024659453255707),(543,72846045768536859692368016),(551,12470404365078758055954),(552,79173427396630),(553,14228807826),(554,132506990485680),(556,16175112367),(560,931043344366741608341088698420),(561,11437526291494759424041),(565,9150670557827942449320),(566,100065222246415),(567,190221686366290),(568,118761685942343),(571,123155504037921),(577,12618090910408166268998),(581,30225580708309479234822183),(583,8412728714190879137937),(585,68916704763853643288092819),(591,4722911475605671706649),(592,67706487500997274375421985),(593,100059182391339),(596,123314123386405014953541657),(597,576510783773736985),(601,4722830383870988599310),(603,508965587872096273),(604,8412692696941886718105),(614,101166815117457),(632,132505983885488),(633,1585333595798052896),(635,68917073725751215135105169),(639,1026942224498704541),(641,792729753228730503),(643,12618009843415447429145),(644,1117024658647949328),(647,544988887132012576),(659,8264934073125571919968),(661,194620672491619),(662,194621209362531),(663,227),(664,1008905284121591904),(667,123709555286161),(674,1026924630164873355),(675,14497112150),(679,9187505493131415535773),(684,767614100285683728870908674075),(685,8892357587952599580832),(690,96768768704678),(691,131947905630289),(692,1288152645173108768),(695,7627077366491404415415201427030088),(696,62128917250080),(698,9150670557827942711496),(699,72846304054487886520139952),(700,1085494517749383337),(706,123708548259985),(707,1117024664621220008),(708,1117020816129196200),(709,127008962429102),(712,136904701575337),(717,2066283055127843782678),(719,544997684231667760),(722,1085481873164337325),(727,911199133549168778855748345964),(730,12349317265),(732,157783274373146),(737,15906513073),(743,1751936541212762118),(744,132503768924305),(745,136355549028458),(753,136355549028442),(754,1675405039931916340),(755,123707407589521),(758,136355885252788),(762,157233853997081),(766,9150593965844059193473),(770,1117015864568193067),(771,13761568335255637671942),(779,247607957051759260403119644678),(786,136354475286618),(787,9187491977384731058360),(789,3539072),(794,14351864145614343323654),(795,2941243),(796,14499438098204019736582),(797,14647012050793696149510),(798,16174743725),(799,14942159955973048975366),(800,15089733908562725388294),(801,15089887040847405711394),(802,3449143),(803,69519950035413761051132071),(805,3547451),(806,3383424),(807,702640713217318928),(808,14315123789751604543522),(818,14351864157160289263626),(819,1277979),(820,16175177905),(824,1117024664419311718),(825,3547423),(826,130304208887976),(827,1414189112973738031),(829,3187043),(832,132506990731433),(838,1771099121151471960078),(840,3547439),(842,157236270063648),(843,98967590600818),(846,3547447),(847,1914139250220818512),(849,1008909682369298465),(850,70372771119130),(859,80273610948709),(861,576517383058546710),(862,103365838348433),(863,14942313105852063088706),(864,1035908187906162790),(866,15052993570294320398402),(870,96216797241383),(871,117659959230487),(874,3514703),(876,3187027),(878,1080962878159519856),(881,3449175),(882,12617973809),(883,3514711),(885,9150666023438097121409),(886,132505983910064),(887,1288153200701218870),(889,3514715),(891,702641815480746012),(894,118761685573767),(895,8412728729038313152706),(896,80273610948714),(900,3449191),(901,1414193508939915290),(903,8892339553209366544417),(904,391846155748876313),(907,2973999),(908,3481963),(910,1080943078694838315),(911,1288079524898250777),(914,74961702814824861019668632),(915,12322906983029065572432),(916,576491542320398358),(918,3449203),(919,1035926881885814886),(921,83572548124705),(922,1117024664621359281),(924,3948013103323621482510),(926,3449209),(927,8486322008206566809616),(928,131957301805227),(929,12765966617366948659226),(930,7342200505934513651737),(931,8855473083357954695207),(932,3383631),(933,3408000),(934,3440768),(935,3473536),(936,576509136654090262),(937,119304595710044),(938,68010046828697923658924046),(939,2066283060076048810009),(958,810742502202212376),(974,10551947485560401297437),(990,16711983320),(994,8892357587951122882713),(995,103365838373009),(997,963869287847886934),(999,80273610948698),(1001,85772108693537),(1002,96768634388637),(1005,12618090910408166268950),(1007,8412728729037776109713),(1009,123708816728209),(1011,103365704155281),(1013,132503500431505),(1014,1288079523153321998),(1015,1013428126947156118),(1017,576520133112717354),(1018,69823878811473873018044573),(1020,1558304301117038618),(1021,576524531696025650),(1022,1842008533760172038),(1023,8412728729037172129949),(1026,819754099772031030),(1029,1032554427292967855308734349341),(1039,68917073689727917956006041),(1040,1085470876437438617),(1045,1288055334098911249),(1046,127558852591655),(1058,596756016009297070761687908505),(1062,3247018808625516986393),(1095,96768431890447),(1102,8264925050529462878257),(1103,34759975017706602023297038),(1104,132506252058781),(1108,16174653600),(1109,2941231),(1110,3948013085731368206353),(1111,72544035643001149621272598),(1112,9187505471139035340972),(1113,157232310435857),(1114,157236269940758),(1115,3481903),(1116,1292596872448065618),(1117,15435874331),(1119,3209985700644520198170),(1121,576514084792107040),(1122,576514084792041504),(1123,576514084523606048),(1125,3481959),(1126,12323397936960361390094),(1127,576527279736946744),(1128,74962256293719262832951494),(1129,1121515066753458342),(1130,11142297321521979711530),(1131,72846082662024456953004192),(1132,3506304),(1133,85770497163278),(1134,8523413693229155344550),(1135,12987084341976249245728),(1136,8855486620552029077654),(1138,1360145914559586318),(1140,5756068777314167816216),(1141,123155772473377),(1142,1288082823433101326),(1143,1044962122311065775),(1144,1771099123350495215633),(1145,3514721),(1146,3481935),(1147,11437229047321477734422),(1148,125909182128248),(1149,132503500562592),(1150,103365435662481),(1151,74962256293718159898493070),(1155,3416379),(1156,1035946675981140168),(1157,1008886590141939808),(1158,1026922431410020487),(1159,32644945066118975328665614),(1160,1026944424931295426),(1161,123709823844509),(1162,10588949062300115591190),(1163,310372248648528833011484091986929035346056),(1164,2547999),(1165,2482304),(1166,4722830383871055749134),(1167,101166882226237),(1168,96218878574749),(1169,11745468576),(1170,3514655),(1171,1121530462063755417),(1173,14315123807345938333762),(1175,14430003350),(1176,132503769120943),(1177,1914089222441812010),(1180,3416411),(1185,132505111470256),(1186,1117015865105063990),(1187,15503745190),(1188,13208413754460270542886),(1190,1117019166458519654),(1195,70370891841550),(1196,136355549806721),(1197,16711983288),(1198,132505715417264),(1199,3481969),(1200,132503500464273),(1201,1116994424628682904),(1202,576519580202450991),(1204,118761685803158),(1205,1035927975893524519),(1207,16624574905800796888285198),(1208,8892357587952331268290),(1210,3416435),(1211,1360145914492403726),(1212,1049435481946030249),(1214,13577871088677286715472),(1215,3947873475242431397902),(1216,1040455771824242862),(1217,972895731106103367),(1218,1666395090623021111),(1221,1116971880478416921),(1223,9664610319),(1224,3416427),(1225,1121523315976298665),(1228,262474119626695491017844785186),(1229,1062970470956474549),(1233,8412728726839155589314),(1234,9187505493132019597506),(1235,100616455241779),(1239,12148146336),(1241,9003024538845316522144),(1242,136905573728361),(1243,12349448352),(1244,123709823721632),(1246,12987016787981636993041),(1248,136905573990569),(1249,819750799357165583),(1250,96218677125262),(1251,70126220951324129169359015),(1254,123709823754385),(1255,576511335945879578),(1258,157783945461786),(1260,1396207697397170198),(1262,136903694680245),(1263,1026919682631073959),(1266,1288108661419540502),(1267,103366442328217),(1268,1288079522884927505),(1269,1121520017039089872),(1270,8412728726838417309849),(1271,132502963167313),(1275,157232310493206),(1277,112443752355270242096021554),(1278,70371898556442),(1280,70373710807054),(1281,70370891874326),(1283,123707676074137),(1284,70370891841553),(1285,1085463728604979342),(1286,3247018808627060539418),(1287,79172487995407),(1289,12349341853),(1290,70372771053594),(1291,55616491349509745386070151),(1292,576509136654090295),(1294,12617908257),(1295,70372099964954),(1297,118761685926023),(1298,10737885233),(1301,503637843795665278203456558679590902759458),(1303,544999334170386520),(1305,132501889851537),(1306,9187505493131415535776),(1307,1288077325875019802),(1309,270239069131423758),(1310,13208413754460270772294),(1312,1121523315976634537),(1314,96768365953177),(1317,62128917282904),(1318,75264118786712700272050370),(1321,2066283061724913541134),(1323,190221686366282),(1324,360326455244308497),(1328,132506789052585),(1332,92919471218833),(1334,12148015257),(1335,12147990681),(1338,12617777209),(1341,12616933425),(1344,124525262923408076350095440),(1349,1288077323928805393),(1351,8855265913380808163472),(1352,118207567044679),(1358,14462706768234112671750),(1360,9150666051479267508390),(1361,72846193360509895997669536),(1362,72846193360509896198996128),(1365,14430118089),(1366,70427898814747242860322966),(1367,127008090284233),(1368,851280396406726710),(1370,8560329705972183711912),(1371,136904768684185),(1372,1049465169229701254),(1374,1040428282691272873),(1375,101716369547318),(1379,70374851346454),(1381,1558298803491717149),(1382,1026919682966675598),(1383,8154420235271450837128),(1385,123151745146923),(1387,576519579531337754),(1391,576519580202426394),(1392,1396179110161997862),(1395,13060772240176380764199),(1396,576523978249003034),(1398,1080926589241925649),(1403,1504258906229702670),(1406,70371898556438),(1409,1540279456911474743),(1411,97318524043280),(1412,11142108166489272180750),(1413,1026919682966675591),(1414,8412526042313250930856),(1415,101716571013289),(1416,833262149740863630),(1421,1504261105521393734),(1422,1504261105521393678),(1423,8301958174457740894356),(1425,1121521663957368967),(1427,136901010202784),(1428,1040455770549117063),(1429,8412728724089973784721),(1430,13208386729564038815782),(1431,12416573609),(1434,72846193360509896266252482),(1435,1121526065158389941),(1436,1117024664621359272),(1447,128106460790951),(1451,131955691233424),(1453,12349464749),(1454,96768768655499),(1458,128104850071694),(1460,136904298692761),(1461,4381530368342877992106098368331910),(1463,896308694488260742),(1464,1269895),(1465,157233317101590),(1466,8486321995566612815926),(1467,68917073721255315042222240),(1469,65288783476248604570755208),(1470,157233317150742),(1471,11342651537),(1474,130303940485286),(1479,16175112368),(1484,12617973793),(1486,1116991675178483832),(1490,15235260584),(1492,79172488536145),(1493,136901815558313),(1494,123615100178949695544115210),(1497,136903225057464),(1499,183632468164622),(1501,123706870669465),(1502,1396179110161997846),(1503,98967590600810),(1504,70374851346446),(1506,16174219370),(1507,108203104088588605979025455),(1508,7505387856700126030734667175772187),(1509,157232310493198),(1511,8053981290),(1517,103365905424529),(1518,131948911910955),(1521,157236672569366),(1524,10552546504999349387360),(1526,98967590600794),(1527,6641625096038661234721),(1528,85772108308513),(1530,16643981339),(1533,810742502202146832),(1539,136900540342417),(1545,101166680875153),(1549,103915124400218),(1555,11611119761),(1556,131949046538321),(1557,79172488405073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209692 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3627e83b51365 0xd6c0e681171142 0x224c03488710582 0xf6c34b41179006) (w 0x2da4267817d06b2 0x1aac492871e8583 0xd6c3db8163068e 0x944016881b0696)) (q (w 0x1e5c40188631126 0x225c316889b0582 0xb3e0348871022e 0x75414f88ad0ee9) (w 0x22b2168c36d06d6 0xb660ea8775054a 0x283c5d4829f0e71 0x1a5c16c836f063a))) (q (q (w 0xb3c1688335065e 0x225c316889b1126 0x1a44388023022e 0x29d208bc8631006) (w 0x92418042cf8696 0xdbc1b8834b061e 0x1a52124c62b0d3a 0x218c46c89250046)) (q (w 0x9f208bc1171006 0x2f2c33788b7015a 0x139c20c86c4815b 0x237c25488c3118e) (w 0x148a168c8d911e6 0x33c27142d991ae 0x236437981671406 0xbce0af886285d3)))) (q (q (q (w 0xd8c08b8b5b0d2d 0xacc4c781a685eb 0xace46c8925022e 0x140c11185430a59) (w 0x16642d18b850b26 0x21c2111c893022e 0x104c2728577118a 0x88c2e5846b0c52)) (q (w 0x11842ee87310cf6 0x220c059855f0bfe 0x1c643a6873d107e 0x29c44d802d0e9e) (w 0x45c4988b2f061e 0x287c1a582d70566 0x7cc4bc4223942a 0x166c10085648567))) (q (q (w 0x24c43cb830f021a 0xac434b83551042 0xb5e016881b022e 0x2d6c49181d312c5) (w 0x21c405982b305ae 0x1a401680a70562 0xb32111c1170446 0xa9c34b8355039a)) (q (w 0x218a166c117055a 0x224c58382d7896e 0x1edc08b8223112e 0x18b425542cd859a) (w 0x7aa183c89b060b 0x2cdc35f889b0ada 0x157c1e1859904ce 0x139422f85bd0b76))))) (q (q (q (q (w 0x231439183f70c96 0x10b4326862b118e 0x1f94166887100d2 0x88c44b8881107a) (w 0x1a5c16a8b07053e 0xb3608b82ad054e 0x45c58382b115d9 0x25417486408613)) (q (w 0x23d41ee8b1d0122 0x23d458d82330e9e 0x220441e87e50e9e 0x231427488c708be) (w 0x218c44980690046 0xba60e2811a8467 0xc4e11980a71851 0x2084187849f0f2d))) (q (q (w 0x168c34b835506d6 0xc4c44d8069022e 0xc242e6855f0b96 0x107444b82330826) (w 0x23b43cb43138466 0x2d9412080830fd6 0x107444b85cd0626 0x236449281171856)) (q (w 0x206c184841300d2 0x1a5a034c233005a 0xac408b4233935e 0x6340cb85868613) (w 0x1cd2084c109155e 0x1e5a084c109097a 0x63625f84bd060e 0x65e03488710046)))) (q (q (q (w 0x2ec183c4b70ee9 0x24440cb85210a3e 0x23bc2a9881b0756 0xb3412280850212) (w 0x218c13b87b702c6 0xc2444b852f1126 0x21c4011883f1106 0x216429811700d2)) (q (w 0x21c429081d5060d 0x1edc0c680bb80d2 0x206c1d582771222 0x20fc44188ef0aa6) (w 0x214c431852f0046 0x1a44388893112e 0x12f459c418d822e 0x9dc05d87b6832f))) (q (q (w 0x244444b88631126 0x65c441883f155e 0x63408b80850566 0x2ee034887110a6) (w 0x88c1ae81630f6d 0x20fc441824504b2 0x53a0c6c023022e 0x1024314818d111e)) (q (w 0x12442df844301c6 0x8c2a9855d092e 0x218c44983dd0a5e 0x147c21d877510a6) (w 0x220c41f80850aee 0x38e03488710176 0x74c40d80fd0f2d 0x2c6c36b8673005a)))))) (q (q (q (q (q (w 0x147c20980e30736 0x2a9443188930046 0x1a443880850aee 0x2ec441883f10a6) (w 0x268c28e894281c7 0x2ec2bb8aa501c6 0x1a4438883f1106 0x5ba042c08510a6)) (q (w 0x85c00240bb8402 0xdac1aa82f4800b 0x248411940e386e2 0x166c17987b7039a) (w 0x80410980e3061e 0x1a443881170046 0xb440d8085023a 0x21423c88dc81c7))) (q (q (w 0x38e08b80e30a5e 0x112c35f83a10c69 0xf9c32881eb088a 0x95442688631606) (w 0x126c4d286e3049a 0x5744ee866d059a 0xc543db889b13ee 0xdb43cb81cd0632)) (q (w 0x1f9408e8355140e 0x20fc4418881107a 0x1a443880850046 0xb54449802d1036) (w 0x38c15682a70d2e 0x1d120a7c30f022e 0x27740ae855d0936 0xa4c4ab862d1136)))) (q (q (q (w 0x1a5c29780230106 0xac444b82ad054e 0x206c042811d022e 0x1edc0718367005a) (w 0x21c40e98797039a 0x1b342cd418d80d2 0x45c011815d059a 0x21408e814f01c6)) (q (w 0x7343db802d1036 0x6360c6806910e2 0xe6c34e80bb0aad 0x129431687510c56) (w 0x1e5c197889b0436 0x6341aa8a0706da 0x21c42978085023a 0x1a5c016881b00d2))) (q (q (w 0xac444b82ad054e 0x2160a780e3022e 0x21c441f88831221 0xc1443140bb80d2) (w 0x24443cb8b371136 0x225c1f2869702fa 0x170c15882ad054e 0x8c08b883f1106)) (q (w 0x38e042806910e2 0x218a0a7c0231411 0x1edc011808b0346 0x1e5c3ba818d821a) (w 0x21c40e681d303aa 0x65e209889300d2 0x26bc4918b2f0d2d 0x38c0cb811706e2))))) (q (q (q (q (w 0x29c159858881c7 0x45c15885cd010a 0xdd4438419781c6 0x22ba0d1c0e300d2) (w 0x53c316889b097a 0x7543cb8775021a 0x225c042802303a6 0x2ec29181a3032e)) (q (w 0x8e034887101c6 0xd205dc1d3103d 0x21444688630e4e 0x236436a838f1126) (w 0x8c1e283cd0826 0x13f42fa87b6806b 0x21c41c680bb0f2e 0x38e441883f00d2))) (q (q (w 0x754367814f0ee9 0xbe428f85230976 0x8c1c680350176 0x220c41f806910e2) (w 0x18ac339803501c6 0xac44ae40358046 0x28d444d862d112e 0x45c41f88830a4a)) (q (w 0x214a071c06910e2 0x1b8c24d84bb04a6 0x1c7c272866d0a3e 0x1edc44980850172) (w 0x2ec3cb810d039a 0x20fc0348871071a 0x21607188631106 0x104c44981cd0319)))) (q (q (q (w 0xb043cb84370eea 0x10d444b862d1136 0x21c401a8023010a 0xb5c3db40b980d2) (w 0x1dd405c89b909fa 0x21421a8437112e 0x21c44498023006a 0xc641ef402380d2)) (q (w 0x8c016881a806b 0xe342d085748047 0x234434f874e80d3 0x2162d5862d0842) (w 0xac43bc82ab0efd 0x2a942e581ad039a 0x2143ca89710b42 0x27343c087590a5e))) (q (q (w 0x12d44d1877b005a 0x1e243c984bd0f32 0x12ec3c787851222 0x21629780848173) (w 0x190c2ce824d0b25 0x1c6451e839f0d8a 0x1c2416f82310bbe 0x1d344678a2f0e9e)) (q (w 0x18b42b080230a52 0x1e343c1877b0f2a 0x1e144d183e70936 0x2e43c887930f1e) (w 0x1a2071c4bd0f32 0x2e407184b512e2 0x12f43c787851346 0xecc1e4813880d3))))))) (q (q (q (q (q (q (w 0x1a459a89711222 0x1d62071c7850f1e 0x1bd433981d51166 0x5b43aa4117835a) (w 0x156c0d687890f26 0x1d6404587850f1e 0x38c27a851f0876 0x233445940e380d2)) (q (w 0x11c452c41398116 0x1de43ac8b5702ba 0x148448981ad03aa 0x53e20980e300d2) (w 0x6361fd8aab0881 0x53c0c685371221 0x38c03487850f1e 0x110c2378788829f))) (q (q (w 0x19ac1cd89390922 0x22c0ae8bcb14b2 0x7543bc87590842 0x14942a784e5035a) (w 0x1e143c7814f0a3e 0x636071879500d2 0x6b40e681d511d1 0x1e64316814f0a4a)) (q (w 0x1a40718795031a 0x45c01686ce80d3 0x1c940e687790226 0x44e03487930f0e) (w 0x44c1e980b30f29 0x24aa089c795014e 0x1e5208bc4e709d2 0x18bc3188799014e)))) (q (q (q (w 0xbbc15c8bee829f 0x6360d6836d06de 0x108a0cbcbf10f15 0x1b5424d81031306) (w 0x236452583f50886 0x53c04b841d139e 0x68e3c4816d0f16 0x1a9450a82250071)) (q (w 0x26bc1a581190efa 0xbdc15e85d10492 0x1e343c181a30f2a 0xb43c0878b029e) (w 0x6b40cb878902da 0x28541228b0e8073 0x1a8c4d7834b0efa 0x1e240b68c2706e2))) (q (q (w 0x6b43c5814f032e 0x18a20d1c77f055e 0x6341b7879512fa 0x1394285835b0ba2) (w 0x193439181a30072 0x6b40cb878b029e 0x2064318880e8073 0x53e0a7878a831b)) (q (w 0x65e430863110ad 0x68e4de864f0a21 0x1d8c40b825104f9 0x2b4a0f5c01d0f42) (w 0x18140538bdd0c62 0x29c3b94223803a 0x1dac31786310eee 0x88e00e822311e2))))) (q (q (q (q (w 0x8c60d5816d10bd 0x8242f78a2b0045 0xa1c0d5866b12ea 0x91c10186510b9e) (w 0x21e4245820703ba 0x742518251106a 0x18c41314233805a 0x94e2f78bce8493)) (q (w 0x4345de89190461 0x9660168817012e 0x98e2ad86ff1549 0xb440b831904b1) (w 0x244442242598046 0x1e4c0e983c70ab6 0xa0412981e704b2 0x924436887b106e))) (q (q (w 0xc4411941e79122 0x2b43468a530467 0x1dc438e8097021a 0x7340ea87930f66) (w 0x205c14081ad03a6 0x174c41a8879005a 0x92443681e70b56 0x94e1648022815b)) (q (w 0xbfa12cc02d102e 0x191412c83030466 0x25c08682310cda 0x174c01688170502) (w 0x8c63c981e70b56 0x7442908045151d 0x2b41188337099e 0x21b40f385ab0ba6)))) (q (q (q (w 0xa0441b887b0492 0x2064316881c815b 0x94405641e7805a 0x8c6124886c815b) (w 0x8ce46a88ab178d 0x2ec3674249936a 0x18a212cc02d04c6 0x1a2131c4f90b42)) (q (w 0x16e41254277821a 0x2894570427d8cce 0x1a9c45b864511aa 0x82416483430d52) (w 0xaae3ab814e8527 0x5740d889d51795 0x14bc55a42c18112 0xb5e29e80b2859b))) (q (q (w 0x22a2179c8eb04f9 0x7e40f9863d075a 0x88a17ac0a7005a 0x53c0868a5314f6) (w 0x88e1ad80e914de 0xbd41118a610bf9 0x8c16482f306b6 0x29c01689450166)) (q (w 0x69610281a48447 0xd0a179c62106d5 0xc161648b2d0c6e 0xc1e1ac83550bf9) (w 0x6b418783330555 0x82415d836f06d6 0x29c4a28681129a 0xb2402542ab805a)))))) (q (q (q (q (q (w 0x8c01689450412 0xaac1a58681129a 0x1652025c0a70462 0xf7431240db81b6) (w 0x1c5c2c940db81b6 0xaae1048529051e 0x15e420980a701b5 0x8c04b82ab129a)) (q (w 0x2b415d804b0b32 0xb405389450462 0x253415580228097 0xb44a28231015a) (w 0x1b5413540db814e 0x1654487871b0402 0x2b4297862507ba 0x36e06d80a70462))) (q (q (w 0x2b414082bd0445 0x19cc2b44223812e 0x6b410c8b1d0dae 0x172c1b786250826) (w 0x88c0538307012e 0x12c04b80db0b32 0x74c19d404b8462 0x36e016836f06d6)) (q (w 0x2f210cc04b014e 0x2f6016804d113e 0x44c05e821d1345 0x126c1e9809f0b12) (w 0x6b40e6851f012e 0x281c1b785bf061e 0x864059861f05e6 0x29c2d58281005a)))) (q (q (q (w 0x168429f80230096 0x7542e841138cd2 0x36c28d899a8433 0x2cc2e2836b06de) (w 0x8760258113014e 0x6b40b982590355 0x1a3c492824b0cce 0x13e405680970516)) (q (w 0xfcc10c804b09fa 0x87402585cb053e 0x249412542198226 0x73404b828b0d1e) (w 0xa7c10c8523035a 0x2b4089821d0b96 0x7443be41138096 0xb0451d8bfb021a))) (q (q (w 0xb5c0ff809702ba 0xd5416d802d100a 0x44c1a5835b06b2 0x232025c04b015a) (w 0x9041b881ad012e 0x12c15d80ad0166 0x2ca046c35b0696 0x44e15d836b0482)) (q (w 0x9f2025c08d0096 0x7aa046c0ad0592 0xb440c8763054a 0x1eaa0f5c04b0502) (w 0x2e620ffc7b50c62 0xbfc0d48219861e 0x1de4011810d0592 0xb403e87a116d2))))) (q (q (q (q (w 0x1b7431885308353 0x1cfc1528746843b 0x2b4016828f0516 0x18c402e42238096) (w 0x87202ec0890ed6 0x872120c2b50572 0x966593836f06b2 0x52c18785dd0491)) (q (w 0x164c1bb85ad025e 0x1a2429a89910b2e 0x17bc46a85290466 0x21ac318888a8297) (w 0x9264e385548467 0x26444ba8bc90691 0x4340b0426b920e 0x6b44f3805d029e))) (q (q (w 0x17a4304824106da 0x58614f804b015a 0x9f6025816d032d 0x4b4120832f0b69) (w 0xa040b084ff0c52 0x90402e41618096 0x53a155c32f0483 0x120c02689270e3e)) (q (w 0x65c15586130936 0x15ec0b081ff0046 0x162c29782490afa 0x586025802d0502) (w 0xe6c0b085e90481 0xa24100855d128e 0x22dc49286e70516 0x9f41a486a90d56)))) (q (q (q (w 0x2b4164814b0466 0x12c2978023053e 0x2694075804c82c3 0x13e427e84bd01a6) (w 0x6140fd801709ca 0xd9c11c812d057e 0x6a200bc02d061e 0xdb40d681cd1796)) (q (w 0x1a3c3228925002e 0x2b404b828b0d16 0xa040258023053e 0xeba069c16116d2) (w 0x92459189df0212 0xcbc0a5872f0b16 0x75415a82b906da 0x8c297816101a6))) (q (q (w 0x2b4140802d053e 0x25c04640d38096 0x34c1b781cd035a 0x81407e408d8046) (w 0x65c075c10d02da 0xcdc0a781ad0046 0xdbc1b5808d0096 0x6ec13c408d81a6)) (q (w 0x1ecc29b8771054a 0x13e427e8911134a 0x224443d8837015a 0x8c45b487930096) (w 0x6d447840d3811a 0x7541544109854a 0x34c08681090ee2 0x8c44488b690f26)))))))) (q (q (q (q (q (q (q (w 0x2b4046883710f6 0x1f7c154408d8096 0x1e82069c1d5146a 0xb427e880d0fda) (w 0x5e40d881ea8213 0xdb20b0c02d0ec6 0x244c267836f002e 0x8c0b087a1039a)) (q (w 0x10434789250212 0x206405682811386 0x12c0c680d30ec6 0x23401688131012) (w 0x1e840698160802f 0xb44098809031a 0x10600b835b0096 0x23d411180bf0ab9))) (q (q (w 0x25fc3548201116e 0x8c29782c90686 0x16cc052408d815a 0x12c04b808d0516) (w 0xb241a186a9116e 0x1041a580ad0046 0x1dc2046c505002e 0x2b404687b30582)) (q (w 0x23600b835b0696 0x64083808703c1 0xa3c2eb82a10622 0x17741448ae10606) (w 0x15f42aa86110402 0xcd411282c9015a 0xa8418880c28033 0x52c09785970b26)))) (q (q (q (w 0x1dcc00c82330a52 0x2b43f0887d1072 0x89411885ef0096 0x52c00c8232810f) (w 0x21c318889d0ed6 0x8c402580ad0502 0x12c02e82228033 0x1344262838280bb)) (q (w 0x53c02e8a410afa 0x1c64322872d0032 0xd0c35486a7116e 0x14bc046821d0592) (w 0xd2c02580ad0046 0x10400b835506b2 0x17d45bf814e8033 0xb241a186ab124a))) (q (q (w 0x2b410e81ff0046 0xd541ac834b0096 0x64020801706b6 0x52c2d8830480bb) (w 0x20dc41980878412 0x23602580ad1076 0x21ec43f808710ed 0x12c056808d01a6)) (q (w 0x6402080170696 0x2604069401780ba 0xb429780170b16 0x8c02e80190502) (w 0x7dc0fd86ea802f 0x24bc0e8401983fa 0x40c08e804d00d2 0x25640f3802d0356))))) (q (q (q (q (w 0x25c02580170032 0x24942fa827f0a12 0x2b421e83490d56 0x1f40f380230592) (w 0xc6c00cc04b002e 0x12c00b895903ea 0xdbc14f88d48083 0xa4c135834b0d12)) (q (w 0x178c33882c90a52 0x2b4140802d156a 0x8c29785d303ce 0x12c00b89590436) (w 0xd5437540418082 0x73400c405d86b2 0x12c00b89590082 0x175c16985f4802f))) (q (q (w 0x6616485390a66 0xb2c076844d01a9 0xd12020c15d020a 0x1e52025c34d058a) (w 0x10ec16c40878c5a 0x21c3cc408d857a 0x296197821c810f 0x292056c0970141)) (q (w 0x3ac0a740a5866a 0x6b401689451042 0xac4312802306de 0x5c00e8959017f) (w 0x14421f86288187 0x73c33388bf009a 0x2c3419d82f50282 0x44c01182c90186)))) (q (q (q (w 0xb44a285cb08aa 0x6b4498830f171e 0x744ac82b106de 0x2fc2fe4051802e) (w 0x5c00e80510b46 0x1464ac811312b2 0x741b58b2f01b5 0x178a05fc051002e)) (q (w 0x79c043807d0816 0xd7c08680e28187 0x268c05e40d58b36 0x354404878108da) (w 0x27c24d802d0cce 0x98c05985bf0a3e 0x2e1401182010186 0x2fc0fe82ef0c52))) (q (q (w 0x74c0d6836b061e 0x741b781cd03aa 0x1bb204fc051002e 0x14404f836f0a36) (w 0x191412982fe813f 0x1f42f1871f0cda 0x4341b5830f039a 0x79c1b781d3010e)) (q (w 0x202a04fc051013e 0x19c403e87370a52 0x221455081cd0c86 0x8a418c820106da) (w 0xc0c0ee824d061e 0x241c3228349177a 0x5b44f4866b0cda 0x14bc2f182c9021a)))))) (q (q (q (q (q (w 0x5f404385d30046 0x79c28486eb05aa 0xac415682a7055e 0x5c00e8051013e) (w 0x6c010841080a3 0x1cdc405858f03c2 0x17bc00c80410c86 0xd3c025866f11ea)) (q (w 0xd2412a81dd0e16 0x8a40af866b120e 0x19b43228303177a 0x66164817905ce) (w 0x8a400c878d063d 0x2ef4181834f03ba 0x191438583490096 0xb9c335866d120e))) (q (q (w 0x5e43e9815f0bde 0x9dc1af40198592 0x12f43ed804c8083 0xabc00c40878936) (w 0x1445b480410046 0x244a00cc017003a 0x2eac0bf82db09fa 0x27e00b801d00a2)) (q (w 0x2f63be89e917f5 0xcbc1b681cd0181 0x1343748673017a 0x6404f84bd010e) (w 0xa9c5d5802d0082 0x1445b48023055e 0x72200cc017003a 0x2014197836d039a)))) (q (q (q (w 0xabc1538bab005a 0x5c00e8051014e 0x21c13a86e8813f 0x1e4c5df81b502fe) (w 0x27c02080190ee2 0xa9c5d5802d16d2 0x8c00b801d055e 0xf5c178401980a2)) (q (w 0xa742ae80830736 0xd2418182450402 0x19ac33689070c8a 0x14bc0a7810d01fa) (w 0xf4c1f282af01d2 0x5fc05285e90c22 0x2eac10e82c902da 0x8c00b801d054e))) (q (q (w 0x1440538019031a 0x24543ce4087805a 0x279c02681ff023a 0x5fc24d8087098a) (w 0x8740c680a501d2 0xa9c15780230032 0x5c00e8bab005a 0x63200cc051014e)) (q (w 0x8c01680a701d6 0x1441b58337029e 0x21e00c836f035a 0xcdc02082051169) (w 0xdac0b68023035a 0x641b7808700a2 0x21c0ea81cd0392 0x29c016801906de))))) (q (q (q (q (w 0x8142fa401980a2 0x1ea402d87890cce 0x1572043c02d101a 0x19b41cd864513b2) (w 0xf9433382e7141a 0x12f426581cd009a 0x5fc1b686110936 0x29c5d5832f0bd2)) (q (w 0x8c164805b0a5e 0x34c399802d101a 0x2da400c885b104a 0x27e00b801d00a2) (w 0x248c15381cd010d 0x2da4011809f17da 0x5c00e80511756 0x29c00c81970032))) (q (q (w 0x22c088401980a2 0x12f41d7818880a3 0x148c30889df1616 0x188c30e895b0a42) (w 0x2e9402e836106ca 0x7415882ad043a 0x641aa8359002e 0xc3c116804c810f)) (q (w 0x256c5f6849b097a 0x23e43c782c90f7a 0x740168b0d0046 0x641aa8359002e) (w 0xe7204fc5ef010e 0x27c19a80190566 0x27e00b801d010e 0x5c00e822f00b9)))) (q (q (q (w 0x17600c835506b2 0x7405ec2b30165 0x21c04f805d002e 0x1040ae81a4817f) (w 0xd6c0d680bf00fa 0x27c02e8bbb0032 0xdc203ec023010e 0x27c02e807d165e)) (q (w 0x1760438017003a 0x744ac80bd060d 0x1740438019002e 0x134493814e80fb) (w 0x17740168a370bea 0xb24353872d0bae 0x14bc4c982330a52 0x1c2c35589250462))) (q (q (w 0x9640d6834b0046 0xd6c0ff8017003a 0x1f4053821d014a 0x641aa835900ba) (w 0x29c0ff815d010e 0x641ad805d00fa 0x2514053818c80bb 0xab405e407d805a)) (q (w 0x641aa8359100a 0x21e00b801d005a 0x11b422188b9034d 0x8c5d98a4d046e) (w 0x270431385910bba 0x34c19a804d097a 0x5740d688131012 0xab404381e7164e))))))) (q (q (q (q (q (q (w 0xd644028017003a 0x1743d0807d06aa 0x27e00c835b005a 0x2af447a80511029) (w 0x1c4454582450cde 0x1d8c0ae809f0f02 0x21c40c81e701a6 0x1e84156807d1776)) (q (w 0x1744098809100a 0xd2c00b801d005a 0x641aa835b06b2 0x27f200cc6bb002f) (w 0x7244064051802e 0x1f600b88d880bb 0x7740ef81db12dd 0xb241438134810f))) (q (q (w 0x144204fc0170306 0x5c2dd40a5802e 0x2fe00b85b6817b 0x1432060c0170a25) (w 0x5c2de40c3802e 0x36e00b895681ab 0x1ca2071c0171185 0x5c50c40eb802e)) (q (w 0x3f600b864c81db 0x18aa083c0170add 0x5c3a64109802e 0x4be00b874a8227) (w 0x280a09ac0170e9d 0x5c4634141802e 0x53e00b88c48297 0x25920b0c0171401)))) (q (q (q (w 0x5c48e4185802e 0x63600b8afc8313 0x2ba20cbc0171429 0x5c46d41a9802e) (w 0x6ee00b88ce8357 0x12ca0e4c017158d 0x5c4e741df802e 0x79e00b845083c3)) (q (w 0x246a05bc017016d 0x5c0c141eb802e 0x7fe00b84aa8307 0x2aa102c0170fe5) (w 0x5c2d740ab802e 0x87600b83f48437 0x1fea111c0170ea1 0x5c01b4225802e))) (q (q (w 0x8b600b8ad6806f 0x2f02036c01700d9 0x5c56f422f802e 0x8ce00b82d08463) (w 0x44a00bc0170345 0x3aa0d1cae10c8a 0x81440b42378592 0x24ca120c599101a)) (q (w 0x164a124c1350a52 0x4d438c82050416 0x205a105c2450b32 0x217c0b68183005a) (w 0x60a105c2450416 0x234c1a04259848a 0xb8c24686750b82 0x23bc05784250536))))) (q (q (q (q (w 0x194005852f042e 0x205a131c27104b6 0x82c0b6826304b2 0x205c0b6825884c7) (w 0x96c1058263000a 0x9c412e885f04e2 0xc3c0d18240800b 0x9c412d82451262)) (q (w 0x68e01682010c42 0x68c5c285c10aa9 0x82c138825b0a5e 0x14fc45886108347) (w 0x9c412d82910c32 0x1264262812a8483 0xc1208b4f0766 0x68c3a0839308a6))) (q (q (w 0x96c10582170016 0x474181424184e2 0x81440642598592 0x42434e8259040b) (w 0x80410b824101fe 0x1410582450b32 0x122120c27104b6 0xf5c0d6849b0296)) (q (w 0x14fc077826d02fe 0xff430f89eb0c42 0x9041d781a30e82 0x14bc4c986750006) (w 0x126138825b0416 0xdac1878ae10409 0x85c14881090d3a 0x68c02488ff0402)))) (q (q (q (w 0x82c29782450b32 0x9c412d8065000a 0x8c138825d0c42 0x12624b80fe800b) (w 0x1332032c1d30081 0x158442e40ef839e 0xa7c15680d51542 0x3bc3b4842d0aca)) (q (w 0x257c430852f16b6 0xdaa0d1c865026a 0xd2c5508555047a 0x217c297843912d6) (w 0x203416481090c96 0x2fb2102c2010046 0x159442b82ad02fa 0x81400e8b5b0346))) (q (q (w 0xc3c18c82010f12 0x203416480eb0606 0x8c43281090d3a 0x82e081802d0347) (w 0x11fc2ed89a70345 0xe6c24b80ff08f6 0x14a41ef8a3d0936 0x217c297827310ba)) (q (w 0x25d409a88cb10c2 0x82c0118865025e 0x15845964217861e 0x96e016880c8483) (w 0xc3c10b820115c2 0x85e01181090d3a 0x98e12885590459 0x10b428785fb01a9)))))) (q (q (q (q (q (w 0xdac42b81ad053e 0x1da41aa817d06da 0x2d6c077821313be 0xc643c48263003a) (w 0xb440682c915c2 0x216c100824110ba 0x1a74348886110be 0x4d4465895f0212)) (q (w 0x3be10b802310ca 0x8f413185650039 0x2174550855503e6 0x218442f852f0482) (w 0x232c084869d0d22 0x20341648865026a 0x85c10580ef0616 0xe6c02441f38046))) (q (q (w 0x28f42ed849b08fa 0x126011852907be 0x8f415982050039 0x12442e8aa10aaa) (w 0x68c16481f305f6 0x85c077830b101a 0x4bc46589750416 0x8c2978865026a)) (q (w 0x16a024c86110be 0x239414f836b066e 0x8b421c834b0342 0x3be084864b0d22) (w 0x3240c181690c71 0x8340f782450d06 0x15945ae82971652 0x208c297829f044e)))) (q (q (q (w 0x150c01188250f9a 0x215a064c01d0402 0x199c02d81c70ace 0x257c06a841305f2) (w 0x179206ac861026a 0x116c17080cf0c0e 0x163412a85d70bb6 0x2fc06a81830352)) (q (w 0x15542af80ef0192 0x2b8417f8201003e 0x217c3e688230a5e 0xbe402485ef10c2) (w 0x257c084869d0592 0x8c0978975026a 0x27ec0678606803f 0xefc05f40c98bb6))) (q (q (w 0x1b6422740bd817a 0x33c06ac731023e 0x176c4fd80c908b6 0xb7405e858d0bae) (w 0x60c0d48255049a 0x25d409a895f0592 0x116c06a40ef825e 0x175c2ed89fb0192)) (q (w 0x2fb205ec0bd0b1a 0x32618782d516b6 0xb2412a824d0179 0x4bc4ba813512be) (w 0x215a05ec0ef0196 0x15ec48884ff002e 0x5fc30886290936 0xdb45f681ad0bd2))))) (q (q (q (q (w 0x216c5ad836b055e 0x5e2978993104a 0x5c2cc86190435 0x208c05e83430696) (w 0xb242f7885f0f9a 0x1f447981090c96 0xc3c2a1813512be 0x8c29789930192)) (q (w 0xdac1aa8bec817b 0x2f4065c29f16b6 0x2f6187852f1326 0x744bb81a10459) (w 0xb2442f82fb017a 0x2f601181090d22 0xa1405f859d0c2d 0x257c42c87cd1046))) (q (q (w 0x1b9447240d5826a 0x10e41a582dd01aa 0x192c3488207045a 0x1a741818229061e) (w 0xc3c06540d58212 0xd0c1a580168197 0x190c39b89fb0b1a 0x32c05f85990b3a)) (q (w 0x15f406a801d0192 0x80411485550abe 0x7c18780bd0606 0x217c42c87cd0a5e) (w 0xb2402485ef10c2 0x23cc084864b0d3a 0x25d409a895f00fa 0xaca00bc023025e)))) (q (q (q (w 0x2f1c1f2801d047a 0x1844309855f07a6 0x4d4465804910be 0x5c42e84050bba) (w 0x8c09789750592 0x152424080fe803f 0x2f6081855f11c2 0xe6c240849901fd)) (q (w 0x1b6a05fc1030886 0x3fc227830d041e 0x2fc2a48563018a 0x2cbc05e860f0936) (w 0xbfc4b580cf003a 0x116c00f830f15c2 0x14a420285db0bba 0x232c4ba801710ba))) (q (q (w 0x4d4097869d0dce 0xbe4164810900fa 0x2164411885b0046 0x124430885f104a) (w 0x1b9c03e401784b6 0x1260d987b2803f 0x38a05ec2c90459 0x204c37f880f0366)) (q (w 0x1e8424d84e51012 0x316275880c817f 0x5c540808516e9 0x148c40c8413102e) (w 0x12d425d849b1546 0x1d8c25e80fd103a 0x204c4d180bf139a 0x1f449286ef1012))))))))) (q (q (q (q (q (q (q (q (w 0x3140d980a4810b 0x21440780fd0df2 0x1d8a042c7a10936 0x58c3a140bf83a2) (w 0x1e84406807d0de6 0x2032042c085009a 0x1b3c03e86e70fb6 0x8ba026c49b009a)) (q (w 0x32640680c588da 0x1340178763036a 0x21440488130f02 0x1b5458e880c809b) (w 0x1f440b846d0826 0x204c02681d1038e 0x1f6a026c0851012 0x309c55f401f803e))) (q (q (w 0x1e82042c35b06da 0x203c27e80cb835e 0x203a067c781036e 0x204c0d981b1017e) (w 0x35606780bf9012 0x1e8427e81b9101d 0x2143b140ef81aa 0x33c06a87a101de)) (q (w 0x6b404240cf835a 0x21405f87a0810b 0x2140658780810b 0x4a44d9836e817f) (w 0x6dc40787e306b6 0x204c0428781017e 0x21606781ad1012 0xdb44f6814d163d)))) (q (q (q (w 0xd6c3c0880f0a42 0x202440981b50372 0x2143b180cf035a 0x2fc0d887a0817f) (w 0x872042c0850ec6 0xad45ed40bf812e 0x33e0e584f68197 0x2024067804d0045)) (q (w 0x21406240d59026 0x22a2062c80d01aa 0x8dc01140d5835a 0x47e117880c81df) (w 0x42072c01301c9 0x4c1e0832d0666 0x63c06f82d70253 0x28cc23b807f01ea))) (q (q (w 0x6b4280835b01aa 0x6cc3d7414d8016 0x10c063417f90d2 0x10e15e84330732) (w 0x1e9c0d1c2430045 0x71e05387b90242 0x1ea40e380f70251 0x4c27280810086)) (q (w 0xaf427841c78016 0x4840d1833c8397 0x3dc42b88730252 0x13c0e380430366) (w 0x2040bf801309ca 0x2c0d688eb0396 0xb404280a701aa 0xec0ac40f7829a))))) (q (q (q (q (w 0xccc0064129921a 0x68e1b8814d865a 0x71e48581b30ded 0x10c567802707fd) (w 0x2040e380090076 0x72c06a804f0346 0x6b4475817f057a 0x6e400a402781ee)) (q (w 0xaec1b440159216 0x3e400a890d000e 0x5dc2e8807f031e 0xd6c28080f7035a) (w 0xdb201dc0d5004e 0xd6c0d6803b029a 0x1c3a01dc0d5004e 0xec0d6802706b6))) (q (q (w 0x2f443d402785ae 0x1f1c0b68023003a 0x6e41ad876d10b6 0x2140d6886902fe) (w 0x5b405e403b805a 0x1e4a03fcbbf0087 0x1fe03f8a6f0086 0x743e380dd0d45)) (q (w 0x8e4016808500fe 0x6b41ad836f06da 0x10c00e407f836e 0x1fc61389230ee2) (w 0xb404281ad0372 0x9e0138023002e 0x872021ca7515c1 0x1a8c00e807f813e)))) (q (q (q (w 0x13f442b835b02da 0x1ea412187b88103 0x6bc09b8788813f 0x14dc51a849b013e) (w 0x1f4c0d68387086e 0x13c01680850082 0x6bc3c2409f867a 0x139404f81d71222)) (q (w 0x6bc3d7409f809e 0x2cac5bb40d58f1e 0x27c03481af0f4a 0x13c27a84f901aa) (w 0x20204fc1ad0fa6 0xb4042810d036e 0x9c3c54081813e 0x20604f84fd0102))) (q (q (w 0xc3c34e882d02dd 0x85406b833d0212 0x4ec1e783c507a2 0x22a448889ed0176) (w 0x2040d681f903f6 0x5cc47584f909ea 0x2fb204fc02d010a 0xcdc1968b9d0486)) (q (w 0x4ec10a833d0316 0x13941c8822107a2 0x6b40b9804509f2 0x27c01680850102) (w 0x1db204fc8eb0a2e 0x3560eb89110362 0x3541c8809f0175 0x20447584f902e6)))))) (q (q (q (q (q (w 0x1f1c1668908813f 0x6a40f0834b0886 0x90c0af833d097e 0x74429e88f910b6) (w 0x2140d684e5008a 0x2042c281d7005a 0x145c05b8546808b 0x75c412815f09ca)) (q (w 0x90c19e40b78b0a 0x149426784bf1086 0x2140228825016e 0x20427281ad005a) (w 0xd542984045813e 0x80c151828c8103 0x27e0cf86650ca2 0xb741a882690515))) (q (q (w 0x2c42eb40b7867e 0x61412380b18a56 0x1c0c35a80b70686 0x59410482070c7e) (w 0x3ac1818169033a 0x1a7434882c900fe 0x44c39681090c96 0x2b8457385d6816f)) (q (w 0x27c38182dd05c2 0x60c123824f0c7e 0x4540cd822d0352 0x1a7439680b70232) (w 0xb2408481130d22 0xe4429e8382813f 0x2ee3968112816f 0x2da01ec03d02a1)))) (q (q (q (w 0x3f454040b78a76 0x714100804281ab 0x1e3c3d7855506b6 0x8ac2838acb10ee) (w 0x1a74371872d1272 0x4bc43d84490592 0x5c01181090226 0x14f429d87cb0166)) (q (w 0x7f401681fb1026 0xe6c093404383ee 0x14f429d88770aa6 0xe6c51e888681af) (w 0x3de1cb83b30f7a 0x18a4272803b01c5 0x126c282853f0a82 0x23d406b852901ee))) (q (q (w 0x1c2400b887b026a 0x14f4059887f0226 0x1eba01dc0430046 0xd2c1ad81a902c6) (w 0x2cc00b80230076 0xee01688130a7a 0x25c409820912ed 0xb400e81090d22)) (q (w 0x2ad443b404390f6 0x7dc29e853b0086 0x12fc19d4043805a 0x104c5fd85250bce) (w 0xe6c47a840f043e 0x11642a9813510fe 0x7ec0fb853b03fa 0xfc4021802d0a7a))))) (q (q (q (q (w 0xa52059c03b10d2 0x10c0fd82af04ba 0x1d2424d8a8081af 0x1104210821f0a4a) (w 0xc401580d70eda 0xe441cd83b10006 0x221c2b085ab072a 0x1cbc01d886907e2)) (q (w 0x7f40fb81fb0166 0x149424d80d48057 0xe443b684410842 0x21a41f88887072a) (w 0xa62018c5ab0076 0x5140ba809900c2 0xcec3f78121024a 0xac01885e7055e))) (q (q (w 0xe5c1ca83910ac2 0x221c021802d105e 0x1cbc01d886907e2 0x7f40fb81fb0166) (w 0x74c02080da8057 0xb4409802b035a 0xec43482d710fe 0x1ac0bd85208057)) (q (w 0x7ec0fb81fd097e 0xac01d88690086 0xcec2f3806a8063 0x7ec0fb81fd0062) (w 0x21a41f88043005a 0x1aa018c02b0076 0x7f4015803103aa 0xec43481fb03ee)))) (q (q (q (w 0x3b2018c0b70057 0x2fec0ea85250936 0x204c16b887f0222 0x1cbc57b84130746) (w 0x7f40fd87cb0062 0x21a409a88f503ee 0xae015802d0076 0xb415786470535)) (q (w 0xc40fb81fb0086 0x7f4035802b0106 0xae01581fb03ee 0x36a018c1c50321) (w 0x1dbc43581b90112 0xba40a681428077 0xac0e282f70562 0x82416483028087))) (q (q (w 0x249401d89e5010a 0xee089864500fa 0x205442e816d00fd 0x61c1ad806e8133) (w 0x215a037c1c513ce 0x249447980c30142 0xf5c00e809700fa 0x139425f849b0236)) (q (w 0xd4c1ab800d0062 0x12e403a81c5031e 0x31a018c02b001e 0xd5c00680310572) (w 0x1bc0c7891706a6 0x5240a384b900ea 0x4c40078103027e 0xb4001812b038a))))))) (q (q (q (q (q (q (w 0x9ec0ac40318056 0x5140e2827a80df 0x28601680030256 0x279c059c02b0a89) (w 0x4ac0a280a1016f 0x532050c02d0006 0x71405081590586 0xc401680030256)) (q (w 0x62406240a18056 0xee55780990076 0x65204cc1c5136d 0xe6203ac07507f2) (w 0xa2c12280750076 0x40c01681090d22 0x8c01581c5001e 0xab400e809d012e))) (q (q (w 0xa7c04c800d11fa 0xc40e2813106d2 0x28407d80f9027a 0xac01680030256) (w 0x2fc00e403b86b6 0x6040a6806e80eb 0xac0e283570166 0x266081821c80df)) (q (w 0x279a04ec03b02b6 0xac14c82a7029a 0x7404b809c8143 0x18c033806f0142) (w 0xc09580310076 0xac0174031805a 0xee19988fa805f 0x25c04c4063838a)))) (q (q (q (w 0x534039818f02b6 0x18c05980b7027a 0x7140188043003a 0xac01680030256) (w 0xac03d8b0c8007 0x4941c081ee8063 0x18e15b85a48087 0x12e2033c02b1221)) (q (w 0xac249406f8056 0x26601589a280e7 0x32008c02b0021 0xac003400d8056) (w 0x2760158aa4800f 0x2c32050c02b09fd 0xac56640b78056 0x31e015848e8187))) (q (q (w 0x156a06ac02b0ffd 0xac3e240d78056 0x3de0158b7681db 0x2432088c02b03a1) (w 0xac08541278056 0x48e01581228217 0x1fd2069c02b01a5 0xac06741318056)) (q (w 0x39601580e4819f 0x532094c02b0251 0xab4040402b8056 0x2065ad837106da) (w 0x248c19783350a61 0x94c40741378102 0xb4196806d005a 0x248c298406d826e))))) (q (q (q (q (w 0x1b60408b2f00da 0x2060d681c910ad 0x4343c581cf17d1 0x203c03e8081124a) (w 0xc2036c06d005a 0xc615882e914de 0x2ec1bc837b1309 0xb440340818046)) (q (w 0x5ac0d340818102 0x4145d640bb8122 0x273404c41058102 0x2ec3328116826f) (w 0x52c07189250832 0x2a7209dc08100fa 0x103420886390832 0x1f406d86d50232))) (q (q (w 0x6e43b9413d8102 0x50e028801c827f 0xd0a0a2c1eb11c9 0x13e429141478696) (w 0x20431d414981ee 0x60408000829b 0x24aa0acc0810c7d 0x204362415f8102)) (q (w 0x5ae040863482c7 0x1ff20b7c0810c71 0x20433241738102 0x2ae04080aa82eb) (w 0x45a0bbc0810465 0x20404f41178102 0x27e0168ab08103 0xb1a001c00b0005)))) (q (q (q (w 0xb4377400b805a 0x2ae0d980aa82f7 0x20ac4e180bd0ee1 0x7403e8925034e) (w 0x57e0b5815e82ff 0x6061ef8a911291 0xd120c2c1c910c9 0x37202bc34300ae)) (q (w 0x11dc0d682f70076 0x46c5fd41878a0a 0x2fea0c4ca6f1242 0x3fa0c5c35706a6) (w 0xc0c081811d125e 0x80416481130c8a 0x7a40f2837d0aba 0x2024057825e831f))) (q (q (w 0x7941be81e9031e 0x12fc09540af8046 0x20da0c7c92f0702 0x91409a871905ca) (w 0x1f3c05786c103ca 0xe8c0b040af8046 0x111c256815e826b 0x29406083e900aa)) (q (w 0x23cc0d38a571596 0x15627589250de6 0xa5c187820105f9 0xd241a5824506d6) (w 0xb2434d86ab0e16 0x10341f5814e814b 0x30603e86d5082a 0x50404a816702d5)))))) (q (q (q (q (q (w 0x249405d810501b6 0x4340c6409580fa 0xabc15380dc820b 0x3760d6811b06de) (w 0xb240d482cf01d5 0xb4040808482bf 0x141401c84768103 0x1a43c54039836e)) (q (w 0x5ac29c865080d3 0xb24123824f0bae 0x2aac06a416183ba 0x11e4213854682cf) (w 0x59c292416b8712 0x264033852082cf 0x6b40a48431086e 0x17bc587833a8133))) (q (q (w 0x3c009816b015e 0x1f1c17580990012 0x26601681ad0bce 0x15920a4c1b50ec9) (w 0xab41b882351242 0x167c3b7416b8316 0x3dc0df84130262 0xcbc1768777163e)) (q (w 0xab41588bfb0ee6 0x5ac1b7836d053e 0x5240d68921036a 0x2643e9803900d2) (w 0x149a04cc03900da 0x4c601c81ad184e 0x7d419a835b0015 0x2e09881ad06e2)))) (q (q (q (w 0xbc0048013031d 0x24ba005c02d0016 0xbc00480130256 0x864077412b805a) (w 0x4ac298810d06a6 0x21400582b9056a 0x2e01c8069005a 0x1a402781af0381)) (q (w 0x14da077c00b0072 0x4dc290412b8976 0x6bc3d280ef0263 0x2c027812b035a) (w 0x3da005c03900d2 0x6b406a84fb1556 0x1f4c01c80690292 0x1b1a027c00b08ee))) (q (q (w 0x81c1d4805902de 0x103c20683df0ad6 0x1dcc17f830101a2 0x6d4086821d0eba) (w 0x1f436a83190376 0x25c23c81090d3a 0x126c25e84131316 0x13c2908523013a)) (q (w 0x7400584770292 0x6b401c80690132 0x1482005c02d010a 0x12fc1c084bf02ce) (w 0x12fc02285208073 0x8c0d6800b0072 0x29bc61381e2808b 0x49400181ec809f))))) (q (q (q (q (w 0x6b4534800a80b3 0xd6c5ed800a80d3 0x2760928a168133 0x2d4037850101b1) (w 0x3e409080e102aa 0x66426180a081a3 0x7c4001807102aa 0xcb407c809d01a2)) (q (w 0x206040802280e3 0x1c00886b703b2 0x5e40388339001a 0x1a40d6800b009e) (w 0x264157801d056a 0x6cc298404f86b6 0x40c180407185b6 0x1c204cc2090302))) (q (q (w 0x2c0d688fd0fce 0x1c204ec04f008a 0xd64022804f00d2 0xdb41aa804f813a) (w 0x6b4005804f065a 0x3c0098014809f 0x6e43b840698012 0x23ac537800a80e3)) (q (w 0x1a04ec045009e 0xf60928127007a 0x2c09080030029 0x346022804f11d6) (w 0x23ac1ab83330941 0x54411d836881ab 0x2dbc03940d98666 0x364008807901ca)))) (q (q (q (w 0x2dc4068801501ce 0x6b40c9819900be 0x11402788eb0016 0xccc13d405f813a) (w 0x13c475805f0246 0x1ce0d6800b008a 0x54059802b04f5 0x17c1ab803d00e6)) (q (w 0x274022804f11d6 0x542015c1ad0016 0xf4068802b01aa 0x2c0d6805f06ae) (w 0x274022804f11d6 0x130c092803e8057 0x130c1e58496807b 0x1a4475800b0142))) (q (q (w 0x3440158045009e 0x54406a8a1c807f 0x2740d680d1007e 0x17e0058045009e) (w 0x23ac15b81870a61 0xa9c040801c80e7 0x1f44433853110de 0x17c03988eb02f2)) (q (w 0x34401f81510666 0x13c04e800b035a 0x292c09f4079808a 0x126c02f807300f2) (w 0xfc0a881530666 0x13c00581ad01a2 0xac272809d008a 0x6b401e80a0807f)))))))) (q (q (q (q (q (w 0x13c47580690056 0xae005803f008a 0x5201ec2bb00e5 0x2914003c007001a) (w 0xac07a81ad007a 0x11402788eb0016 0xf40d687d5013a 0x11402788eb013a)) (q (w 0xcdc02c8aac801b 0x11a00ac4c5156e 0x960ab8497004a 0x1c01280030085) (w 0x131419b8ab7002a 0x3d404e8069035a 0x13c475800b0056 0x5144364015808a))) (q (q (w 0x1b400e889d0112 0x34437804f0ed6 0x17b43144025808a 0xdbc199812d004e) (w 0x3ec04e81ad06da 0x37400a800d0056 0x13c475835b004a 0x2efa005c00b008a)) (q (w 0x361ab835316fe 0x2dca00ac49b0379 0x249400a819302b6 0x2dec0a8807d0206) (w 0xaf405a801d1122 0xcb407c8369055e 0x23f40d68077177e 0x4a45b54015801a)))) (q (q (q (w 0x13943a98c13005a 0xaf407c88910332 0x6b46098369177e 0x5400688fd0016) (w 0xcb46138bbe804b 0x9600688fd004a 0x23f419680cb177d 0x126c00f8022804f)) (q (w 0x217c08e802702aa 0x9407a81c301be 0xcf40d6800d002a 0x3601688170016) (w 0x1c400681b70f25 0x22442b8800d8092 0x1c0400187b2802b 0x288c081812113ee))) (q (q (w 0xb241128443092a 0x1774011807d124a 0x342628337124e 0x1c0200fc02d102e) (w 0x125451181210006 0x960e28a128007 0x1944343846304ad 0x14c1a7817502b2)) (q (w 0x4540c181a90096 0x2f8c5e5815d0232 0x2644cc40278592 0x248c448801d08c6) (w 0x2efc2f082611152 0xccc19682250bb6 0xc0128443061e 0xb2401387b3038a))))) (q (q (w 0x205c00688790fba 0x192c34e8673005a 0x25d400f88950212 0xe0898709025e) (w 0x46408a805510bd 0x1ecc0ae80a5034a 0x21e43ee82b10062 0x22540168817001a)) (w 0x25803e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,7969961797882768867425),(2,1941675),(3,67706487500997273905659937),(5,1761313),(6,7114334241),(8,98967590600851),(10,131948509667416),(11,1966170),(12,56630755123222),(14,1425454),(15,1121514514983764065),(17,114),(18,72845713519947158030991457),(19,3501638993826645102546835921394353215994331165),(20,8486322025807343861928),(22,183),(23,1013428126678753425),(24,132502896484505),(25,4169401058205423108110),(26,4464621029226359218201),(27,508963388580306958),(28,1013428124397052057),(29,132502493855897),(32,123705259122711),(38,1013429225384730678),(40,3154378778),(42,4783674560860089318632130621110426024649310214),(43,172627352502283),(45,100065759412247),(46,1080963976597209142),(48,6494024117452704669832),(49,132505111470253),(50,123705863102487),(51,123709890822338),(53,810742502202146831),(54,15033819232),(55,977399330331181209),(58,11677155350),(61,96218878550169),(62,428),(63,517944196871700502),(66,12214255649),(67,247723820377620494),(70,1085491218274844817),(74,15091188602579521372185),(77,1116942189436788761),(79,103915124400182),(83,2040049),(84,819740900195745819),(85,450413295158181917),(86,157236270063638),(87,94018043199622),(88,67133519155187911042231414372339908647),(91,810744701695393960),(92,8523409191281412472856),(93,157236269940747),(94,517972784711065626),(95,3154329622),(96,53331481591822),(97,98967926202510),(98,123707273224246),(99,1013416579323601041),(100,100065222246432),(103,1013428676434567313),(105,136904298741905),(107,1085491219751518368),(109,2147663886),(113,53332488683552),(116,123157450194977),(117,30790016974870),(118,1085491218274820249),(120,16107044891),(121,702645112874147868),(126,413),(127,1753174),(128,517519691585273118271856623762),(130,30239724142617),(131,931039717331005828323848421448),(132,432),(133,9187491965286881665169),(136,123708078497937),(137,420),(139,14315123814493904920648),(141,96218610139289),(143,100059182268430),(152,8302025743297840152721),(154,56630687907854),(156,100955858448327420332474385),(157,247617327665905478158510194711),(158,16949624552937285505597928913105960970),(160,2147696662),(161,11677204506),(163,172636009545770),(165,53332220182560),(166,1787947744971800582),(167,53332488618016),(172,1823976541990764550),(175,720639165989077014),(176,61479127524809651412527141993708666886),(177,1837523629186318408),(183,1769933346462318598),(184,1085491220019650705),(185,224852409802758),(186,1751930493898776586),(187,15052993577442152284185),(189,157245263585334),(190,15100977305),(191,6715398548337994235930),(193,63225609928730),(194,136347495170070),(196,6457081088060653961232),(198,3154378774),(203,4026875930),(212,63225945579546),(213,10469244942),(221,66527433523256),(228,6107168790),(239,463901001343385614),(243,9663938582),(255,50031470313497),(262,10847144907794660253702),(264,12214255643),(270,1745010702),(273,48384350666774),(279,6107168782),(280,58827899002906),(292,517973337956999210),(293,157240632016910),(300,1396179112242372646),(307,172630640795674),(371,157240632016918),(414,14362001441),(468,12027736550504451858438),(495,544997684231733304),(497,12175328519691929477130),(511,435806883542358030672054009992),(540,1414189110893363247),(551,12470404365078758055954),(565,9150670557827942449320),(566,100065222246415),(633,1585333595798052896),(661,194620672491619),(667,123709555286161),(675,14497112150),(684,767614100285683728870908674075),(755,123707407589521),(802,3449143),(805,3547451),(819,1277979),(825,3547423),(827,1414189112973738031),(840,3547439),(842,157236270063648),(846,3547447),(862,103365838348433),(871,117659959230487),(874,3514703),(878,1080962878159519856),(883,3514711),(889,3514715),(894,118761685573767),(918,3449203),(919,1035926881885814886),(921,83572548124705),(995,103365838373009),(1001,85772108693537),(1013,132503500431505),(1020,1558304301117038618),(1114,157236269940758),(1117,15435874331),(1138,1360145914559586318),(1147,11437229047321477734422),(1161,123709823844509),(1167,101166882226237),(1168,96218878574749),(1169,11745468576),(1170,3514655),(1176,132503769120943),(1200,132503500464273),(1204,118761685803158),(1205,1035927975893524519),(1239,12148146336),(1250,96218677125262),(1271,132502963167313),(1277,112443752355270242096021554),(1285,1085463728604979342),(1289,12349341853),(1307,1288077325875019802),(1334,12148015257),(1335,12147990681),(1367,127008090284233),(1372,1049465169229701254),(1412,11142108166489272180750),(1416,833262149740863630),(1431,12416573609),(1458,128104850071694),(1465,157233317101590),(1470,157233317150742),(1499,183632468164622),(1502,1396179110161997846),(1503,98967590600810),(1506,16174219370),(1511,8053981290),(1530,16643981339),(1539,136900540342417),(1549,103915124400218)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209692 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4640a686cb07c5 0x4ec0b28169027a 0x740288097031a 0x3443c87dd004a) (w 0x126c23c802d102e 0x20dc001806f07ce 0xc24d80150a86 0xec4d78bbe802b)) (q (w 0x18c3b881cf057a 0x340a58413083e 0xc41b806f0936 0x284c01387b2804b) (w 0x192c2168771039e 0x52c18786730d3a 0x9444883df0212 0x21e43ee80151112))) (q (q (w 0x22540168817001a 0x8c001849b003e 0x4740e4885e8007 0xb440b8003109e) (w 0x27bc0dd4003801a 0x345e783190296 0xc3c9802d102e 0x10b444882b11122)) (q (w 0x1ecc1ad86bd0ee2 0x34071814b09d6 0x25408b401590be 0x1f7420e8177029e) (w 0x12bc42f800d10f2 0x1e4c2588bc51122 0x41200ac0150006 0x1e4c0168817001a)))) (q (q (q (w 0xe00a801d0006 0x36252810f0309 0x31440680a90281 0xe001886c802b) (w 0x7e10681590d09 0x872012c16d10ad 0x1a0c0b7809102d2 0x2ef41818317041a)) (q (w 0x9e084869d0592 0x2da003c011000d 0x199c5b9402b84de 0xf6056885c8077) (w 0x1efc3d080ab1019 0x101c270403f9022 0xfc4074043829e 0x11624d8138807f))) (q (q (w 0x112023c1110081 0x1f40a586730daa 0x2ef2022c41f0212 0x12fc07f40498082) (w 0x1bcc27580428097 0x136c244404380fa 0x26a027c3a3026a 0x12fc05c804903fe)) (q (w 0xb9a024c1130c8a 0x14e290891300ca 0x11e4557854700ce 0x1f4492804900b3) (w 0x2ef418785e68093 0x74089864503ce 0x17e07f811d16fa 0x12603e89250092))))) (q (q (q (q (w 0x11b4290853700cd 0x134404824b02f6 0x1f44928049018a 0x7a024c023005a) (w 0x16200fc22903b6 0x1f4492805f097a 0x34c236404d8092 0xb406288090356)) (q (w 0x1260118049009a 0x1da435e8c071835 0x28c00e88b505ce 0x1f449281e716fa) (w 0x30c16a8350809b 0x5d414c80430d5e 0x774122826500da 0x60c0d48083003a))) (q (q (w 0x5b411780bb0d2a 0x5c021c07d124a 0x8c024804d014e 0x1f3400d8026809b) (w 0x2df41818bf502ca 0x249406d81410392 0xb24089864500fa 0xabc53680b68037)) (q (w 0x9e0e7811b1246 0x129c2ef8033020d 0x1b2438a81630752 0x25c02880c102e6) (w 0x1143b48027003a 0x216442b805b09e6 0x3fc02188650f9a 0xb400d811d0232)))) (q (q (q (w 0x1cec37c80490a86 0x6e026802301fa 0xd6c23686bd0039 0x203401f822f00a2) (w 0x6c013c02d0422 0x7140c4401b8092 0x7c18140338eb2 0x7e1648bbd02ca)) (q (w 0x199a021c09f0d79 0x3a400340318062 0xdc415682af054e 0x14ac0b04007835a) (w 0x44c396828b11ca 0xda2024c1090d22 0x13614f8283028e 0x12429582df0bad))) (q (q (w 0x5cc382804d11ca 0x21c12c82070406 0x1cb4348864b061e 0x3ac0ce81650c8a) (w 0xb2405f81130212 0x21408e81ad0a86 0x6c005833d005a 0x3ac18780068093)) (q (w 0xb4042811d0592 0x7400d800b067a 0x2edc29240598092 0x7c01082230936) (w 0x19140ce816904b2 0x1f4089815f0daa 0x2c19e811d035a 0x6c2a1802d010a)))))) (q (q (q (q (q (w 0x2c200dc04900b2 0x5cc12381590e0a 0x10e402b834302ca 0x44c39682c90352) (w 0x81c0ed81090c96 0x1fc0ce8b08803f 0x1a440d6804d003e 0x3ac18781090c96)) (q (w 0x191412c82c9023a 0x214005833d0226 0xc3c48f401f805a 0x91418083470043) (w 0x20c14d82990402 0x191408e81ad043a 0xcf4084864b0226 0x12601680850016))) (q (q (w 0x96200dc01b0045 0xcf4042801f0412 0x1ad200fc02d0016 0x334162835102b2) (w 0x8c41338093011e 0x9240bc81c90cee 0xfc4068211023e 0x192c12888150f7e)) (q (w 0x44c322801f0212 0x156200fc01b005a 0xb2405e867712d6 0x1914348864b003e) (w 0x6c01681130212 0x74011800304a2 0x175c22d844e803f 0x5b400b404d8bb6)))) (q (q (q (w 0x71408d872e802f 0x1ec402bca6f00f6 0x1f6442e87910156 0x154026405990ea) (w 0x1cc436d89fb06a2 0x429c82e10d5e 0x77412a85d702ea 0xb240c1852904ca)) (q (w 0x28dc089872d0352 0x46408a807d124a 0x43402c80230282 0x6c01380170282) (w 0x600f806d0006 0x7e011811d02bd 0x2c19e8085002e 0x60168001035a))) (q (q (w 0x5e10488f703bd 0x2c19e811d033a 0x65c0108300804f 0xa6414d82450402) (w 0x1da2010c1130c8a 0x79c08e80ff008a 0xc402d404582da 0x18342354031805a)) (q (w 0x2ae45b289310dfa 0x140cb85c90696 0x20c14c829b048a 0x249408e81a701fe) (w 0xac4016807d0282 0x402280058036 0x1360168210808b 0x11601680450191))))) (q (q (q (q (w 0x10e4b08b2f0085 0x1fac07980a70f71 0x804180830f12c2 0x36c32280831416) (w 0x5740b680310226 0xb401f4031800a 0x402280310086 0x6840ef885c8063)) (q (w 0x6c128816d031a 0x14201fc01d00a2 0xc401f801d009a 0x9601280038006) (w 0xc0168005101d 0x940a18001004a 0x2cbc01580288007 0xac4003836f135e))) (q (q (w 0x160d6801b005a 0x191404280271175 0x2dcc00d802d0226 0x1400e807d124a) (w 0x2c19e811d0002 0x6001802d010a 0x2fd43c4800d0069 0x5040e480f11176)) (q (w 0x19c00881008007 0xf2002c17d09fa 0x474067849b0032 0x12a003c07d124a) (w 0xa006c041023a 0x31c08580ff0d9e 0xb406281cd005e 0x3fa001c01b0002)))) (q (q (q (w 0x314020811d0072 0x79c00081cd005a 0x22ec02440038006 0x126c00e8019055e) (w 0x47400d80cf000e 0x314001800b067a 0xda003c001005a 0x15c53786dd00d6)) (q (w 0x4cc490811b0066 0x25c00b88ba8023 0x42434e801d00ea 0x1ccc0b6801e802f) (w 0x47400380170022 0x734001800b067a 0x6c000802d018a 0x402381408007))) (q (q (w 0x1b3a003c0030cce 0x1fe408884e50262 0x54016807d0de6 0xb40038817101a) (w 0x1e00186670002 0x149408d89230009 0x104006817f00a6 0x50449281030046)) (q (w 0x199c000802d00fa 0x1c02e80070006 0x502002c003005a 0x174003c00100ca) (w 0x4016800503aa 0xffa002c0030cce 0xcec11f8b1100c2 0x1f1c157892305d6))))))) (q (q (q (q (w 0x44401d801d0bce 0x1f449281ad01a6 0xcf408e821d0106 0x21400580030cce) (w 0x46000802d000a 0x46c0be892300d5 0x87400887d300ea 0x2c19e8085023a)) (q (w 0xc3338005035a 0x5c2001c001005a 0x13c45d400589fa 0x46005833d033a) (w 0x25c00e82b10041 0x4400ac21d0106 0x1f437381e70e66 0x7340768041000a))) (q (q (w 0x4016801b018a 0x23400040058006 0x3406b40118006 0xc00286670282) (w 0xb400880c90002 0x21408e80148023 0xb4008800b067a 0xe00286670006)) (q (w 0x6b40ea80070191 0xb400286670006 0x5b441240038002 0x344b480fe800b) (w 0x24940a08a370206 0x1d92003c00500fa 0x2dcc045801d138a 0x3c0048013015e)))) (q (w 0xcf408e821d0106 0x249400280070016 0x4001880900fa 0x5a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h29 h31 h39 h55 h59 h61 h62 h79 h95 h96 h123 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2209692 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u98 Z1948 98),(R Z3094 u59 59)⟩,⟨⟨(R Z298 u66 66),(R Z4147 u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,Z2185,Z3498⟩,⟨(R Z510 u66 66),(R (R Z1366 u31 31) u59 59),(R u126 Z2375 126),Z3765⟩,⟨Z703,(R u98 (R u65 Z1694 65) 98),Z2691,Z3923⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,Z966,(R u39 Z2021 39),(R u126 (R u125 Z3212 125) 126)⟩,⟨(R (R Z352 u79 79) u103 103),Z1185,Z2229,Z3585⟩,⟨Z542,(R u96 Z1421 96),(R (R Z2484 u111 111) u128 128),Z3823⟩,⟨(R u15 Z735 15),Z1755,(R u126 Z2793 126),Z3944⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,(R u82 Z1011 82),(R Z2060 u103 103),Z3327⟩,⟨Z402,Z1235,Z2257,Z3637⟩,⟨Z597,(R u29 Z1464 29),(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨Z795,(R u34 Z1812 34),Z2898,Z3984⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4129 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1076,(R u34 Z2131 34),Z3434⟩,⟨(R u65 Z446 65),(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3718⟩,⟨(R u29 Z624 29),(R u96 Z1643 96),Z2652,Z3900⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,Z2969,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,Z935,(R u39 Z1971 39),Z3112⟩,⟨⟨(R u15 Z308 15),(R Z4153 u117 117),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3538⟩,⟨Z516,(R (R Z1390 u95 95) u123 123),Z2449,Z3787⟩,⟨Z714,(R u98 Z1731 98),Z2697,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4086,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),Z2028,(R (R u126 Z3229 126) u128 128)⟩,⟨Z377,Z1211,Z2236,Z3594⟩,⟨Z554,(R u96 Z1427 96),Z2499,Z3831⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1770,(R Z2802 u117 117),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4116,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1026,Z2076,Z3337⟩,⟨Z406,(R u29 Z1248 29),Z2262,Z3651⟩,⟨Z601,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨(R u96 Z817 96),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z3995⟩⟩,⟨⟨⟨Z244,Z4134,Z244,Z244⟩,(R u18 Z1087 18),(R u98 Z2151 98),Z3460⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),Z2331,Z3724⟩,⟨(R u29 (R u15 Z632 15) 29),(R u96 (R Z1653 u95 95) 96),Z2656,(R Z3908 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R u126 Z3004 126),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4158 u117 117),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1156,(R (R Z2217 u111 111) u123 123),Z3543⟩,⟨Z521,Z1397,(R Z2458 u47 47),Z3795⟩,⟨Z719,(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),Z2052,(R u63 Z3272 63)⟩,⟨Z386,(R u96 Z1217 96),Z2242,Z3601⟩,⟨(R Z564 u79 79),Z1436,Z2541,Z3842⟩,⟨(R u15 Z779 15),(R Z1795 u103 103),Z2877,Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u29 Z1038 29),Z2094,Z3366⟩,⟨(R u1 Z423 1),(R (R Z1286 u93 93) u121 121),Z2269,Z3683⟩,⟨Z612,(R (R Z1526 u32 32) u62 62),Z2630,Z3885⟩,⟨Z821,(R u98 Z1838 98),Z2920,Z3999⟩⟩,⟨⟨⟨Z275,(R Z4138 u121 121),Z275,Z275⟩,(R u82 Z1109 82),(R u98 Z2158 98),Z3465⟩,⟨Z472,(R u82 Z1331 82),Z2342,Z3738⟩,⟨(R u29 Z638 29),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2671,(R Z3913 u117 117)⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),Z3082,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4046,(R u1 Z99 1),(R u1 Z99 1)⟩,Z962,(R u39 Z2016 39),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z329,Z4163,Z329,Z329⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3577⟩,⟨(R u15 Z529 15),Z1404,Z2474,Z3806⟩,⟨Z723,(R u98 (R Z1745 u66 66) 98),Z2753,Z3938⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,(R u82 Z1007 82),Z2056,Z3319⟩,⟨Z395,(R u96 Z1225 96),Z2253,Z3620⟩,⟨Z590,Z1440,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u15 Z786 15),(R u34 Z1802 34),(R Z2882 u55 55),Z3959⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4125 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,(R u34 Z2122 34),Z3403⟩,⟨(R u65 Z437 65),(R u18 Z1296 18),Z2281,Z3697⟩,⟨Z617,(R u126 (R u96 Z1541 96) 126),(R Z2644 u123 123),Z3895⟩,⟨Z830,Z1852,(R (R Z2935 u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨Z293,(R Z4143 u117 117),Z293,Z293⟩,(R u82 Z1119 82),Z2170,Z3491⟩,⟨Z497,Z1341,(R u126 Z2369 126),Z3758⟩,⟨Z671,(R u34 (R u1 Z1668 1) 34),Z2680,Z3918⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z3089,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4031 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,Z922,Z1955,(R Z3095 u59 59)⟩,⟨⟨Z300,(R Z4148 u121 121),Z300,Z300⟩,Z1130,(R (R Z2191 u47 47) u59 59),Z3500⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R Z2377 u109 109),Z3773⟩,⟨Z705,(R u98 (R u65 Z1695 65) 98),Z2692,Z3926⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4083 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,Z967,Z2025,(R u126 (R u125 Z3213 125) 126)⟩,⟨Z353,Z1189,Z2230,Z3587⟩,⟨Z546,Z1424,(R (R Z2485 u111 111) u128 128),Z3826⟩,⟨(R (R u15 Z746 15) u47 47),(R u39 Z1763 39),(R u126 Z2794 126),Z3947⟩⟩,⟨⟨⟨Z185,Z4100,Z185,Z185⟩,(R u82 Z1012 82),Z2064,Z3328⟩,⟨Z403,(R u29 Z1236 29),Z2258,Z3639⟩,⟨Z598,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2594,Z3868⟩,⟨Z814,(R u34 Z1813 34),Z2901,Z3990⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4130 u109 109) u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),(R u34 Z2132 34),Z3452⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3719⟩,⟨(R u29 Z628 29),(R u96 Z1644 96),Z2653,Z3901⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,(R Z2990 u62 62),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,Z936,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3113⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4154,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R (R Z1153 u31 31) u55 55),Z2198,Z3539⟩,⟨(R u15 Z517 15),(R (R Z1392 u95 95) u123 123),Z2450,Z3789⟩,⟨Z716,(R u98 Z1732 98),Z2699,Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),Z2030,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z378,Z1212,Z2239,Z3595⟩,⟨(R Z559 u79 79),Z1429,Z2511,Z3835⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1780,Z2859,Z3952⟩⟩,⟨⟨⟨Z194,Z4117,Z194,Z194⟩,Z1027,Z2077,Z3339⟩,⟨(R u1 Z417 1),(R u29 Z1254 29),Z2266,Z3665⟩,⟨Z604,Z1500,(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨Z818,(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨Z249,Z4135,Z249,Z249⟩,(R u18 Z1094 18),(R u98 Z2152 98),Z3462⟩,⟨Z455,(R u82 Z1325 82),Z2333,Z3733⟩,⟨(R u15 Z633 15),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2664,Z3909⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u126 Z3010 126),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,Z2011,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z317 15),(R (R Z4159 u117 117) u121 121),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1161,(R Z2218 u111 111),Z3572⟩,⟨Z522,Z1398,(R Z2459 u47 47),Z3799⟩,⟨Z720,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u82 Z997 82),Z2053,(R (R Z3290 u32 32) u62 62)⟩,⟨Z388,Z1218,Z2243,Z3602⟩,⟨Z565,(R u96 Z1437 96),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R u15 Z781 15),Z1799,Z2879,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4121 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,(R (R Z2115 u109 109) u121 121),Z3375⟩,⟨(R u1 Z426 1),(R (R Z1287 u93 93) u121 121),Z2271,Z3684⟩,⟨Z613,(R u96 Z1538 96),(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨(R u96 Z822 96),(R u98 Z1839 98),Z2922,Z4000⟩⟩,⟨⟨⟨Z281,Z4139,Z281,Z281⟩,(R u82 Z1113 82),(R u98 Z2161 98),Z3467⟩,⟨(R Z484 u2 2),(R u82 Z1332 82),Z2344,Z3739⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z1659,Z2673,Z3914⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z3084,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4047 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,Z963,(R u39 Z2018 39),(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4165 u121 121),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1180 u95 95) u119 119),Z2223,Z3578⟩,⟨(R u15 Z530 15),Z1414,Z2476,Z3808⟩,⟨(R u15 Z725 15),Z1746,Z2756,Z3941⟩⟩,⟨⟨⟨Z172,Z4096,Z172,Z172⟩,(R u82 Z1008 82),Z2057,Z3321⟩,⟨Z399,(R u96 Z1226 96),Z2254,Z3632⟩,⟨Z593,Z1444,(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z788,(R u34 Z1803 34),(R Z2883 u55 55),Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4126 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1071 u93 93) u117 117),(R u34 Z2125 34),Z3405⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),Z2294,Z3703⟩,⟨Z618,(R u126 (R u96 Z1542 96) 126),(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1855 39),(R (R Z2938 u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4144 u117 117),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1120 82),Z2172,Z3493⟩,⟨Z498,Z1349,Z2370,Z3762⟩,⟨Z693,(R u34 (R u1 Z1669 1) 34),Z2681,Z3920⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),Z3091,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R u39 Z1959 39),(R Z3096 u59 59)⟩,⟨⟨(R u15 Z302 15),Z4149,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1135,(R (R Z2193 u47 47) u59 59),Z3505⟩,⟨(R u15 Z513 15),Z1375,Z2435,Z3774⟩,⟨Z706,(R u34 (R Z1729 u2 2) 34),Z2693,Z3927⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4084 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,Z2026,(R u126 Z3220 126)⟩,⟨Z366,Z1192,Z2233,Z3591⟩,⟨Z547,(R u96 Z1425 96),(R (R Z2486 u111 111) u128 128),Z3829⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u39 Z1764 39),Z2795,Z3948⟩⟩,⟨⟨⟨Z187,(R Z4114 u109 109),Z187,Z187⟩,Z1023,Z2065,Z3333⟩,⟨Z404,(R u29 Z1242 29),Z2259,Z3641⟩,⟨Z599,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2597,Z3875⟩,⟨(R u96 Z815 96),(R u98 Z1826 98),Z2904,Z3991⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4131 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),(R u98 Z2145 98),Z3456⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),Z2329,Z3721⟩,⟨(R u29 (R u15 Z630 15) 29),(R u96 Z1646 96),Z2654,Z3905⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1904 u103 103) u109 109) u117 117),(R Z2991 u62 62),(R Z4011 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4040 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z940,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3117⟩,⟨⟨(R u39 Z310 39),(R Z4155 u121 121),(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1154 u31 31) u55 55),Z2205,Z3540⟩,⟨(R u15 Z518 15),(R (R Z1393 u95 95) u123 123),(R Z2456 u47 47),Z3791⟩,⟨Z717,(R u98 Z1735 98),Z2707,Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4089,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),Z2031,(R u63 Z3269 63)⟩,⟨Z382,(R u96 Z1213 96),Z2240,Z3596⟩,⟨(R Z561 u79 79),(R u96 Z1432 96),Z2512,Z3837⟩,⟨Z777,Z1792,Z2870,Z3953⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4118,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1032 29),Z2083,Z3341⟩,⟨(R u1 Z420 1),Z1264,Z2267,Z3680⟩,⟨Z607,(R u29 Z1506 29),(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨(R u96 Z819 96),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z261,(R Z4136 u117 117),Z261,Z261⟩,(R u82 Z1103 82),(R u98 Z2154 98),Z3463⟩,⟨Z460,(R u82 Z1328 82),Z2336,Z3735⟩,⟨(R u29 (R u15 Z634 15) 29),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2665,Z3911⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),(R Z3015 u121 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4044,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z952,(R u39 Z2013 39),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4160 u117 117),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3574⟩,⟨(R u15 Z524 15),Z1402,(R Z2460 u47 47),Z3800⟩,⟨Z721,(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨Z146,(R Z4093 u117 117),Z146,Z146⟩,(R u82 Z998 82),Z2054,Z3317⟩,⟨Z391,(R u96 Z1222 96),Z2250,Z3603⟩,⟨Z587,(R u96 Z1438 96),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u15 Z782 15),(R u34 Z1800 34),(R Z2880 u55 55),Z3957⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u29 Z1043 29),Z2117,Z3395⟩,⟨Z429,Z1288,Z2273,Z3686⟩,⟨Z614,(R u126 (R u96 Z1539 96) 126),(R (R Z2642 u119 119) u123 123),Z3890⟩,⟨(R u96 Z823 96),(R u98 Z1840 98),(R (R Z2933 u59 59) u61 61),Z4003⟩⟩,⟨⟨⟨Z282,Z4141,Z282,Z282⟩,(R u82 Z1114 82),(R u98 Z2163 98),Z3488⟩,⟨Z486,(R u82 Z1334 82),(R u126 Z2367 126),Z3741⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u34 (R u1 Z1663 1) 34),Z2678,(R Z3915 u121 121)⟩,⟨(R u82 Z907 82),(R u34 Z1918 34),Z3086,(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,Z964,(R u39 Z2019 39),(R u126 (R u125 Z3210 125) 126)⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1181 u95 95) u119 119),Z2227,Z3579⟩,⟨(R u15 Z531 15),(R Z1415 u32 32),Z2479,Z3813⟩,⟨(R u15 Z726 15),(R u39 Z1751 39),Z2757,Z3942⟩⟩,⟨⟨⟨Z175,(R Z4097 u121 121),Z175,Z175⟩,(R u82 Z1009 82),(R Z2058 u103 103),Z3323⟩,⟨Z400,(R u96 Z1228 96),Z2255,Z3633⟩,⟨Z594,(R u29 Z1453 29),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z790,(R u34 Z1810 34),(R Z2884 u55 55),Z3982⟩⟩,⟨⟨⟨Z218,(R Z4127 u109 109),Z218,Z218⟩,(R (R Z1074 u93 93) u117 117),(R u34 Z2126 34),Z3412⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),(R (R Z2297 u47 47) u61 61),Z3704⟩,⟨(R u29 (R u15 Z621 15) 29),(R u126 Z1545 126),(R (R Z2646 u119 119) u123 123),Z3898⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1866 39),Z2965,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4145,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1121 82),Z2174,Z3495⟩,⟨Z504,(R (R Z1363 u31 31) u59 59),(R u126 Z2371 126),Z3763⟩,⟨Z694,(R u98 (R u65 Z1689 65) 98),Z2682,Z3921⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R Z3092 u59 59),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,Z934,(R u39 Z1962 39),Z3111⟩,⟨⟨Z303,Z4150,Z303,Z303⟩,Z1141,(R (R Z2195 u47 47) u59 59),Z3524⟩,⟨Z515,(R (R Z1389 u95 95) u123 123),Z2446,Z3786⟩,⟨Z707,(R u98 Z1730 98),Z2696,Z3929⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4085,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),Z2027,(R u126 Z3222 126)⟩,⟨Z374,(R u96 Z1210 96),Z2235,Z3593⟩,⟨Z548,(R u96 Z1426 96),(R Z2487 u128 128),Z3830⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u39 Z1765 39),(R u126 Z2799 126),Z3950⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4115,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u29 Z1025 29),Z2070,Z3335⟩,⟨Z405,(R u29 Z1247 29),Z2261,Z3644⟩,⟨Z600,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2604,Z3880⟩,⟨Z816,(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z3992⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4133,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R u98 Z2148 98),Z3458⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),Z2330,Z3722⟩,⟨(R u15 Z631 15),(R u96 Z1649 96),Z2655,Z3907⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R u126 Z3003 126),(R Z4012 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4041,(R u65 Z30 65),(R u65 Z30 65)⟩,Z941,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z314 15),Z4156,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1155 u31 31) u55 55),Z2211,Z3542⟩,⟨(R u15 Z519 15),Z1394,(R Z2457 u47 47),Z3794⟩,⟨Z718,(R u98 Z1736 98),Z2719,Z3933⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),Z2051,(R u63 Z3270 63)⟩,⟨Z383,(R u96 Z1216 96),Z2241,Z3598⟩,⟨(R Z563 u79 79),(R u96 Z1433 96),(R (R Z2539 u117 117) u121 121),Z3840⟩,⟨(R u15 Z778 15),(R Z1794 u103 103),Z2871,Z3954⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4119 u117 117),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u29 Z1037 29),Z2086,Z3363⟩,⟨(R u1 Z421 1),(R (R Z1283 u93 93) u121 121),Z2268,Z3682⟩,⟨Z611,(R u29 Z1508 29),(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨(R u96 Z820 96),(R u98 Z1837 98),(R Z2911 u128 128),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4137,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1107 82),(R u98 Z2157 98),Z3464⟩,⟨Z471,(R u82 Z1329 82),Z2338,Z3737⟩,⟨(R u29 Z637 29),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2670,Z3912⟩,⟨(R u82 Z902 82),(R u34 Z1912 34),Z3071,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4045 u117 117),(R u1 Z92 1),(R u1 Z92 1)⟩,Z961,(R u39 Z2015 39),(R Z3123 u128 128)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4162 u121 121),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3575⟩,⟨(R u15 Z525 15),Z1403,Z2472,Z3803⟩,⟨Z722,(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z158,(R Z4094 u117 117),Z158,Z158⟩,(R u82 Z1000 82),Z2055,Z3318⟩,⟨Z392,(R u96 Z1223 96),Z2252,Z3613⟩,⟨Z588,(R u96 Z1439 96),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u15 Z784 15),(R u34 Z1801 34),(R Z2881 u55 55),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4124 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,(R u34 Z2119 34),Z3397⟩,⟨(R u65 Z434 65),(R u18 Z1293 18),Z2275,Z3688⟩,⟨Z616,(R u96 Z1540 96),(R Z2643 u119 119),Z3891⟩,⟨(R Z825 u79 79),(R u98 Z1841 98),(R (R Z2934 u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,(R u82 Z1115 82),Z2166,Z3489⟩,⟨Z489,Z1337,Z2368,Z3756⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u34 (R u1 Z1666 1) 34),Z2679,Z3916⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z3087,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4081,(R u1 Z102 1),(R u1 Z102 1)⟩,Z965,(R u39 Z2020 39),(R u126 (R u125 Z3211 125) 126)⟩,⟨(R (R Z351 u79 79) u103 103),Z1182,Z2228,Z3582⟩,⟨Z532,(R Z1420 u32 32),(R (R Z2482 u111 111) u128 128),Z3817⟩,⟨(R u15 Z729 15),(R u39 Z1752 39),(R Z2779 u62 62),Z3943⟩⟩,⟨⟨⟨Z176,(R Z4098 u121 121),Z176,Z176⟩,(R u82 Z1010 82),(R Z2059 u103 103),Z3325⟩,⟨Z401,Z1231,Z2256,Z3635⟩,⟨Z595,(R u29 Z1455 29),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨Z792,(R u34 Z1811 34),Z2897,Z3983⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4128 u109 109) u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1075 u93 93) u117 117),(R u34 Z2128 34),Z3417⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨(R u15 Z622 15),(R u126 Z1546 126),Z2647,Z3899⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1868 39),Z2968,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4146,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1126,Z2179,Z3496⟩,⟨(R Z507 u66 66),(R (R Z1364 u31 31) u59 59),(R u126 Z2374 126),Z3764⟩,⟨Z695,(R u98 (R u65 Z1692 65) 98),Z2690,Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1944 98),(R Z3093 u59 59),(R Z4029 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
