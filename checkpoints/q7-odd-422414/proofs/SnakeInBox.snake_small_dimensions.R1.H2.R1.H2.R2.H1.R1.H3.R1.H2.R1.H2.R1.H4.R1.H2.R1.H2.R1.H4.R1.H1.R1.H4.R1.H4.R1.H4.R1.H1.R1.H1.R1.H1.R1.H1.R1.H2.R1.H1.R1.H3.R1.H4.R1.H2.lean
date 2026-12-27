import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2261231 : Store4 := (node (node (node (node (node (lf 90119) (lf 828762948696850582) (lf 1612345848116297766) (lf 10201374744)) (node (lf 11745239183) (lf 15638077641) (lf 1099011914909499570) (lf 126456051843126)) (node (lf 972878684850667656) (lf 8929188018558074372242) (lf 3195179) (lf 136355146301546)) (node (lf 12416589993) (lf 12765570287955624935450) (lf 3342691) (lf 12416589993))) (node (node (lf 2617368583) (lf 16711622825) (lf 108807751456828358694338600) (lf 1875996)) (node (lf 3422740499) (lf 6241755211) (lf 13872528070710125068344) (lf 14362894422)) (node (lf 51129237069837) (lf 47834326425623) (lf 3391803) (lf 51129237069837)) (node (lf 128654337392778) (lf 123709890978005) (lf 3482023) (lf 128654337392778))) (node (node (lf 110512261177481) (lf 1728707) (lf 7315742797) (lf 14631067738)) (node (lf 30238247673875) (lf 1504253957957566478) (lf 25636634718) (lf 123159664394326)) (node (lf 811043) (lf 53332287348809) (lf 3244363) (lf 811043)) (node (lf 11879702697) (lf 53332555735073) (lf 3416479) (lf 11879702697))) (node (node (lf 13624369291) (lf 5839052807) (lf 1657395038865129552) (lf 119858445107246)) (node (lf 14429642899) (lf 1728595) (lf 3178761) (lf 126458870415456)) (node (lf 88858040197222780681601030) (lf 123709622509721) (lf 3359067) (lf 88858040197222780681601030)) (node (lf 7852171315) (lf 106994141370980030466244642) (lf 119856431841296) (lf 7852171315)))) (node (node (node (lf 1335431) (lf 31339772813337) (lf 15638257863) (lf 133051108442136)) (node (lf 82209907429036952849072140) (lf 1663051) (lf 66528306159669) (lf 548922)) (node (lf 50029725442067) (lf 5704933397) (lf 3457327) (lf 50029725442067)) (node (lf 15637881001) (lf 120410684874907) (lf 3506535) (lf 15637881001))) (node (node (lf 13355786375) (lf 172627285393450) (lf 1049465172316979368) (lf 16643981340)) (node (lf 10134659219) (lf 14027432139) (lf 136905641107641) (lf 15033983072)) (node (lf 10335993998) (lf 12617996332616565440534) (lf 3522875) (lf 10335993998)) (node (lf 1433647) (lf 14832853197) (lf 3424627) (lf 1433647))) (node (node (lf 1138699) (lf 1679555) (lf 15906726093) (lf 15436374118)) (node (lf 47832447000599) (lf 663629) (lf 3162371) (lf 128657222615126)) (node (lf 1859747) (lf 66526426882073) (lf 3440975) (lf 1859747)) (node (lf 1466419) (lf 106390194929471084095537184) (lf 3441023) (lf 1466419))) (node (node (lf 42333143965709) (lf 118210990497927) (lf 64329148424243) (lf 126455514972206)) (node (lf 14429905047) (lf 50033618214931) (lf 3522833) (lf 15435874405)) (node (lf 127005875364007) (lf 136904298930389) (lf 3490139) (lf 127005875364007)) (node (lf 31339772796951) (lf 8929278099347788546210) (lf 128652524994576) (lf 31339772796951)))) (node (node (node (lf 1597579) (lf 66524279136281) (lf 15503777959) (lf 12214255644)) (node (lf 114910844559503) (lf 7181262859) (lf 136905641320661) (lf 15033172026)) (node (lf 50031738707987) (lf 16443416787) (lf 3309875) (lf 50031738707987)) (node (lf 32438747504683) (lf 120410617757850) (lf 3457387) (lf 32438747504683))) (node (node (lf 11208417415) (lf 1515697) (lf 1630362445917274154) (lf 12215148598)) (node (lf 14161207443) (lf 14832771277) (lf 136905573990584) (lf 15436636262)) (node (lf 10335993998) (lf 972895731106496662) (lf 3195205) (lf 10335993998)) (node (lf 1360113478899384334) (lf 6510338139) (lf 3342709) (lf 1360113478899384334))) (node (node (lf 9597722763) (lf 1745101) (lf 1892527) (lf 16241680498)) (node (lf 118207768879251) (lf 6510223377) (lf 3326211) (lf 14630559834)) (node (lf 15302197410) (lf 66526963769417) (lf 3162451) (lf 15302197410)) (node (lf 63225878470707) (lf 123709823844560) (lf 83572547584016) (lf 63225878470707))) (node (node (lf 25839664226311) (lf 1646665) (lf 1666395090623021106) (lf 12214288438)) (node (lf 31337759301641) (lf 120410953392339) (lf 3490077) (lf 16241279077)) (node (lf 8486322021408760414342) (lf 136904298930329) (lf 3318163) (lf 8486322021408760414342)) (node (lf 1396146674501730326) (lf 958565) (lf 10939990040) (lf 1396146674501730326)))) (node (node (node (lf 1105927) (lf 16711622839) (lf 7047274569) (lf 14362001436)) (node (lf 936845489248256140) (lf 129207314768011) (lf 2039929) (lf 15704342586)) (node (lf 119857170497674) (lf 16443482325) (lf 3473719) (lf 119857170497674)) (node (lf 58827026554891) (lf 51133398229021) (lf 3285391) (lf 58827026554891))) (node (node (lf 9740205152083657170950) (lf 680003) (lf 130307900334283) (lf 1597603)) (node (lf 15944596496403) (lf 14832738445) (lf 2007261) (lf 16241942642)) (node (lf 53328528744465) (lf 118211594469526) (lf 3342661) (lf 53328528744465)) (node (lf 792729753094504590) (lf 778331) (lf 3449251) (lf 792729753094504590))) (node (node (lf 10403045515) (lf 1630279) (lf 8657936465) (lf 11677417518)) (node (lf 100615582834823) (lf 123709085556881) (lf 3482023) (lf 133055537627226)) (node (lf 30239724199943) (lf 136903762043093) (lf 3424599) (lf 30239724199943)) (node (lf 133602945163411) (lf 1859683) (lf 100065222246416) (lf 133602945163411))) (node (node (lf 3154239495) (lf 14564270279) (lf 133605898215603) (lf 119858981978166)) (node (lf 84628054252200188107210760) (lf 120410953375891) (lf 3260709) (lf 128658296356966)) (node (lf 7046897705) (lf 1794139) (lf 3514795) (lf 7046897705)) (node (lf 100617327796375) (lf 2007269) (lf 13087473688) (lf 100617327796375))))) (node (node (node (node (lf 9518817198302440800262) (lf 101167352037526) (lf 1612345848116068390) (lf 15369175064)) (node (lf 11745222795) (lf 14027399305) (lf 133605831098546) (lf 128655075131446)) (node (lf 972878684850651272) (lf 8929206032956583854226) (lf 3359023) (lf 136355683172466)) (node (lf 11879653513) (lf 12765570287405265141786) (lf 3359079) (lf 11879653513))) (node (node (lf 4764852231) (lf 16711622809) (lf 136904835915977) (lf 15435874332)) (node (lf 5570224147) (lf 6241787981) (lf 13872528070709319761976) (lf 14630469699)) (node (lf 10478164982626875818004) (lf 12617996333166656897094) (lf 3440955) (lf 10478164982626875818004)) (node (lf 3288703019) (lf 123709890977997) (lf 3506545) (lf 3288703019))) (node (node (lf 110512261243017) (lf 1859779) (lf 7315742765) (lf 15033720928)) (node (lf 47830433718291) (lf 1504253957957533710) (lf 1056889) (lf 14362124374)) (node (lf 1368227) (lf 66526963769431) (lf 3375437) (lf 1368227)) (node (lf 11879702673) (lf 53332287299617) (lf 3359103) (lf 11879702673))) (node (node (lf 15944059559947) (lf 6912794631) (lf 1657395038864932912) (lf 123156980039726)) (node (lf 118209782145171) (lf 50033618231379) (lf 3375377) (lf 128657893703776)) (node (lf 100616656707719) (lf 136903762043081) (lf 3391835) (lf 100616656707719)) (node (lf 7852204085) (lf 133606435250403) (lf 123154966773776) (lf 7852204085)))) (node (node (node (lf 1597575) (lf 66524279136309) (lf 15638257831) (lf 136349643374616)) (node (lf 82209907429036952849072136) (lf 6107537483) (lf 13724904574675183108148) (lf 1597498)) (node (lf 32437539397643) (lf 6241853525) (lf 3506479) (lf 32437539397643)) (node (lf 15637749897) (lf 120960977617098) (lf 3309929) (lf 15637749897))) (node (node (lf 10134610055) (lf 172627285393434) (lf 1925227) (lf 11677319203)) (node (lf 10403094675) (lf 14832738507) (lf 136904835801273) (lf 1597541)) (node (lf 1261718) (lf 119311441748119) (lf 3350935) (lf 1261718)) (node (lf 25841409253391) (lf 15101305045) (lf 3178869) (lf 25841409253391))) (node (node (lf 2885804043) (lf 1679561) (lf 130307833233612) (lf 15704342563)) (node (lf 47832446984211) (lf 5436448785) (lf 3187075) (lf 133055269191766)) (node (lf 10773348927599370633250) (lf 66526963769429) (lf 3457359) (lf 10773348927599370633250)) (node (lf 32439284441139) (lf 106390194929471084095471648) (lf 3473791) (lf 32439284441139))) (node (node (lf 13691363466) (lf 127008023044231) (lf 1666395641519816786) (lf 128654538260526)) (node (lf 7896026202252887867526) (lf 63227757748243) (lf 3375385) (lf 15436914790)) (node (lf 127005875298439) (lf 123709622493337) (lf 3539291) (lf 127005875298439)) (node (lf 30239992635415) (lf 827491) (lf 133050571571216) (lf 30239992635415)))) (node (node (node (lf 1335443) (lf 66524279021593) (lf 1044962122311188646) (lf 475164)) (node (lf 114910844559497) (lf 99740291233316286277107722) (lf 16443662549) (lf 827450)) (node (lf 50031738707979) (lf 14832836821) (lf 3359031) (lf 50031738707979)) (node (lf 58827831877675) (lf 1810525) (lf 3178861) (lf 58827831877675))) (node (node (lf 13355901063) (lf 1507504) (lf 1630361895557480490) (lf 475171)) (node (lf 12013756563) (lf 15906513101) (lf 136904768684216) (lf 15704342595)) (node (lf 18143888220177) (lf 118761685926038) (lf 3227973) (lf 18143888220177)) (node (lf 1360112928808026126) (lf 6510338135) (lf 3252619) (lf 1360112928808026126))) (node (node (lf 10403029131) (lf 1876173) (lf 15705358510) (lf 16643981347)) (node (lf 10268893319) (lf 663569) (lf 3350935) (lf 15369715802)) (node (lf 1368103) (lf 53332287234073) (lf 3342675) (lf 1368103)) (node (lf 63225878437907) (lf 15101296856) (lf 9663905808) (lf 63225878437907))) (node (node (lf 1140973575) (lf 7047094345) (lf 134706483716307) (lf 12214362166)) (node (lf 48932092846103) (lf 133605092925651) (lf 3522845) (lf 16242221170)) (node (lf 1384489) (lf 8265118743802991411352) (lf 3375457) (lf 1384489)) (node (lf 1396146124410372118) (lf 1876195) (lf 95667712540696) (lf 1396146124410372118)))) (node (node (node (lf 1543577607) (lf 101717107875993) (lf 66527500754985) (lf 14630469660)) (node (lf 936845489248256136) (lf 981896882577490058) (lf 66528306077785) (lf 16241279034)) (node (lf 51129505521691) (lf 14832803989) (lf 3506487) (lf 51129505521691)) (node (lf 90067113590792198824411146) (lf 53332555767837) (lf 3375473) (lf 90067113590792198824411146))) (node (node (lf 92918464454791) (lf 811075) (lf 15772442827) (lf 14362001443)) (node (lf 29139004497941) (lf 5436432455) (lf 1941725) (lf 16643981379)) (node (lf 319523) (lf 1777753) (lf 3211591) (lf 319523)) (node (lf 1450033) (lf 778327) (lf 3539321) (lf 1450033))) (node (node (lf 11476787339) (lf 5839069255) (lf 8657903697) (lf 11677491246)) (node (lf 118207768879239) (lf 123709085524113) (lf 3514795) (lf 136354072559706)) (node (lf 56628540203047) (lf 119311441764505) (lf 3473751) (lf 56628540203047)) (node (lf 100067571941522) (lf 63229100089443) (lf 9664151568) (lf 100067571941522))) (node (node (lf 9731956875) (lf 15638012103) (lf 134156727894226) (lf 123157516910646)) (node (lf 101715094462601) (lf 133605092909203) (lf 3309861) (lf 133056342933606)) (node (lf 11879653543) (lf 51133398278219) (lf 3539297) (lf 11879653543)) (node (lf 828762948696850582) (lf 1892455) (lf 117657945423896) (lf 828762948696850582))))) (node (node (node (node (lf 1138823) (lf 100617260679318) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 11745222791) (lf 15638143177) (lf 2007157) (lf 133053121708086)) (node (lf 1269787) (lf 1744981) (lf 3408175) (lf 1269787)) (node (lf 15637815465) (lf 121510733439179) (lf 3424615) (lf 15637815465))) (node (node (lf 4764917767) (lf 136901614182553) (lf 136904835915945) (lf 15704342556)) (node (lf 3422773267) (lf 7315628109) (lf 136905641238745) (lf 14631329882)) (node (lf 10478164982626875817996) (lf 12617996333166656897046) (lf 3473723) (lf 10478164982626875817996)) (node (lf 7315234859) (lf 15101305051) (lf 3539313) (lf 7315234859))) (node (node (lf 900812294115631238) (lf 11953940565911115726914) (lf 7315497005) (lf 1876131)) (node (lf 30238247673863) (lf 1504253957554880526) (lf 8658034785) (lf 15369683030)) (node (lf 1400995) (lf 53332287348761) (lf 3359055) (lf 1400995)) (node (lf 11879653521) (lf 106390194929471084095537232) (lf 3383707) (lf 11879653521))) (node (node (lf 24740957888523) (lf 98531217821732469624815622) (lf 1657395038596497456) (lf 11677769774)) (node (lf 12282159239) (lf 63227757764691) (lf 3457297) (lf 133055940280416)) (node (lf 127005875314855) (lf 119311441666201) (lf 3440987) (lf 127005875314855)) (node (lf 1499191) (lf 8634112179769926238370) (lf 15369109520) (lf 1499191)))) (node (node (node (lf 1204363) (lf 31339772715033) (lf 15504007367) (lf 1335324)) (node (lf 97316511015049) (lf 7181393995) (lf 13724918087123332661300) (lf 14362001466)) (node (lf 50029725442059) (lf 14564368595) (lf 3522863) (lf 50029725442059)) (node (lf 8560118009301034123400) (lf 120960977617050) (lf 3359083) (lf 8560118009301034123400))) (node (node (lf 11208351879) (lf 172627285327898) (lf 1630362445917470794) (lf 11678277678)) (node (lf 10403111059) (lf 15906480331) (lf 136905574121688) (lf 1876163)) (node (lf 1261710) (lf 119311441649815) (lf 3547567) (lf 1261710)) (node (lf 1360113478899417126) (lf 15101305037) (lf 3277173) (lf 1360113478899417126))) (node (node (lf 5033287691) (lf 1745097) (lf 1925351) (lf 15704809578)) (node (lf 47832446984199) (lf 6510223433) (lf 3227907) (lf 136353804124246)) (node (lf 1384611) (lf 53332287332377) (lf 3490127) (lf 1384611)) (node (lf 63225878454323) (lf 106390194929471083827036192) (lf 3506559) (lf 63225878454323))) (node (node (lf 1171471) (lf 963880284776317062) (lf 1666395641519816754) (lf 133052584837166)) (node (lf 1253401) (lf 102157552558725185994768402) (lf 3424537) (lf 15704342629)) (node (lf 6715398561535624495238) (lf 136904298930377) (lf 3244381) (lf 6715398561535624495238)) (node (lf 1396146674501828646) (lf 860261) (lf 136349106503696) (lf 1396146674501828646)))) (node (node (node (lf 1597587) (lf 12416639145) (lf 1908841) (lf 548892)) (node (lf 792713258540826760) (lf 129207314784459) (lf 16712114389) (lf 1876026)) (node (lf 14698111123) (lf 16443449557) (lf 3408183) (lf 14698111123)) (node (lf 32438747488267) (lf 53332555816989) (lf 3244397) (lf 32438747488267))) (node (node (lf 13356032135) (lf 581699) (lf 15906726115) (lf 1335354)) (node (lf 14161240211) (lf 14027432077) (lf 1121530463204868280) (lf 15705071722)) (node (lf 53328528777241) (lf 972895731106496662) (lf 3260741) (lf 53328528777241)) (node (lf 11879702671) (lf 794719) (lf 3375481) (lf 11879702671))) (node (node (lf 11476770955) (lf 1876181) (lf 7315726417) (lf 16644333688)) (node (lf 12282175639) (lf 6510223433) (lf 3416479) (lf 126458467762266)) (node (lf 30239724216359) (lf 66526963769369) (lf 3359063) (lf 30239724216359)) (node (lf 92487031301390908245950482) (lf 15101296848) (lf 10939924496) (lf 92487031301390908245950482))) (node (node (lf 3154255887) (lf 7047028745) (lf 134706483716275) (lf 13087719478)) (node (lf 48932092911641) (lf 133605361361107) (lf 3178789) (lf 16643981413)) (node (lf 3288670247) (lf 9150562459341049888920) (lf 3440993) (lf 3288670247)) (node (lf 101717107957911) (lf 1908965) (lf 100065759117336) (lf 101717107957911)))) (node (node (node (lf 2617319431) (lf 136901614297257) (lf 8121032777) (lf 15033171996)) (node (lf 936845489248239752) (lf 1053954476615417994) (lf 66528306077753) (lf 16643981370)) (node (lf 15944730714125) (lf 1761367) (lf 3522871) (lf 15944730714125)) (node (lf 95668988559498) (lf 53332555702301) (lf 3441009) (lf 95668988559498))) (node (node (lf 92919001325703) (lf 1630403) (lf 1062978719843958954) (lf 14362632278)) (node (lf 14228299922) (lf 5436399631) (lf 16376496348) (lf 16644595832)) (node (lf 352291) (lf 53332287348821) (lf 3293511) (lf 352291)) (node (lf 3288719405) (lf 1843297) (lf 3187075) (lf 3288719405))) (node (node (lf 13624270987) (lf 6912811079) (lf 8657903665) (lf 13087653934)) (node (lf 118209782161559) (lf 123159329734856) (lf 3547567) (lf 15033213024)) (node (lf 56628003266567) (lf 123709622509769) (lf 3490135) (lf 56628003266567)) (node (lf 133052920774802) (lf 106993846205060452603936802) (lf 13087408144) (lf 133052920774802))) (node (node (lf 96216999387275) (lf 13490512009) (lf 134156727894194) (lf 12214640694)) (node (lf 828746454143238280) (lf 133605361344659) (lf 3326245) (lf 136354877866086)) (node (lf 12416524455) (lf 12765570287955625001034) (lf 3162467) (lf 12416524455)) (node (lf 101167352135846) (lf 56631493189671) (lf 119856968712216) (lf 101167352135846))))) (node (node (node (node (lf 1204359) (lf 1515577) (lf 15638257891) (lf 128653061865496)) (node (lf 783705509597364358) (lf 15638012041) (lf 66528306159701) (lf 136351656640566)) (node (lf 32437539397651) (lf 7852433491) (lf 3440943) (lf 32437539397651)) (node (lf 12416524425) (lf 121510733439131) (lf 3457383) (lf 12416524425))) (node (node (lf 9597689991) (lf 1116994424628641944) (lf 136904835670185) (lf 16241279004)) (node (lf 5570453523) (lf 100344827939109294114947084) (lf 136905641238713) (lf 15033172035)) (node (lf 10403111055) (lf 12617996333166656798742) (lf 3506491) (lf 10403111055)) (node (lf 7315267629) (lf 14832853205) (lf 3391859) (lf 7315267629))) (node (node (lf 900812294652502150) (lf 1646787) (lf 13429720636300764741676) (lf 15435874339)) (node (lf 47830433718279) (lf 1712209) (lf 1056865) (lf 126458199326806)) (node (lf 1466531) (lf 66526426882121) (lf 3408207) (lf 1466531)) (node (lf 97318457376912) (lf 106389051217826615441096736) (lf 3408255) (lf 97318457376912))) (node (node (lf 24740957921293) (lf 127008023060679) (lf 1990771) (lf 15369355310)) (node (lf 14429642887) (lf 63228026216531) (lf 3490065) (lf 136354475212896)) (node (lf 100617059360903) (lf 136903762043033) (lf 3473755) (lf 100617059360903)) (node (lf 31339772796967) (lf 8929260084949279064226) (lf 126453501706256) (lf 31339772796967)))) (node (node (node (lf 1335435) (lf 66524279136297) (lf 15504007335) (lf 11677319196)) (node (lf 114908697059465) (lf 6107521035) (lf 16712114419) (lf 14630469690)) (node (lf 50031738724379) (lf 14832804051) (lf 3162419) (lf 50031738724379)) (node (lf 1400875) (lf 120960977551514) (lf 3391851) (lf 1400875))) (node (node (lf 13355835527) (lf 1414162721943142426) (lf 1630362445917470762) (lf 12214255651)) (node (lf 12013723795) (lf 13758980237) (lf 136905574121656) (lf 15435874371)) (node (lf 1228942) (lf 118761685926086) (lf 3178821) (lf 1228942)) (node (lf 1360113478899417102) (lf 1008927827197329612) (lf 3309941) (lf 1360113478899417102))) (node (node (lf 5033517067) (lf 1876169) (lf 1925295) (lf 16241279011)) (node (lf 10268893331) (lf 794705) (lf 3293443) (lf 123159932829786)) (node (lf 1876137) (lf 66526426865689) (lf 3539279) (lf 1876137)) (node (lf 32439284424723) (lf 123709890961617) (lf 3539327) (lf 32439284424723))) (node (node (lf 1140973579) (lf 1035937878814244998) (lf 1666395641519685682) (lf 136351119769646)) (node (lf 31338296188951) (lf 102158438020455122562727954) (lf 3490073) (lf 15705350250)) (node (lf 8486285992611741450374) (lf 123709622395033) (lf 3342685) (lf 8486285992611741450374)) (node (lf 1396146674501828630) (lf 893029) (lf 10200776728) (lf 1396146674501828630)))) (node (node (node (lf 873787397950750854) (lf 12416639129) (lf 8121032807) (lf 1597468)) (node (lf 936828446616682632) (lf 120410282221707) (lf 1117027414004498644) (lf 15435874362)) (node (lf 14698111115) (lf 14564368533) (lf 3424567) (lf 14698111115)) (node (lf 58827831894059) (lf 51133398294557) (lf 3309933) (lf 58827831894059))) (node (node (lf 13745036271623) (lf 614467) (lf 15906726091) (lf 1597475)) (node (lf 14161436819) (lf 15906611405) (lf 2007277) (lf 16241279043)) (node (lf 53328528777233) (lf 118761685827734) (lf 3293509) (lf 53328528777233)) (node (lf 11745419407) (lf 6376087639) (lf 3424633) (lf 11745419407))) (node (node (lf 13624254603) (lf 1026937276964864194) (lf 7315726385) (lf 100067235512366)) (node (lf 14429659287) (lf 6510223377) (lf 3449251) (lf 128657491050586)) (node (lf 56628540153895) (lf 123709622509781) (lf 3408215) (lf 56628540153895)) (node (lf 92487031319405306755432466) (lf 15101264080) (lf 95667175669776) (lf 92487031319405306755432466))) (node (node (lf 3154239499) (lf 14027399367) (lf 134706483585203) (lf 117659958689846)) (node (lf 84628054252200188107210772) (lf 133605361377491) (lf 3227941) (lf 16644874360)) (node (lf 7046766631) (lf 9150593986187708924056) (lf 3490145) (lf 7046766631)) (node (lf 101717107859607) (lf 1941733) (lf 10201022488) (lf 101717107859607)))) (node (node (node (lf 1543626759) (lf 12416524441) (lf 8121032745) (lf 827420)) (node (lf 1812127763) (lf 1679437) (lf 13872528070710125199448) (lf 14362001475)) (node (lf 51129237069845) (lf 48934106488855) (lf 3359035) (lf 51129237069845)) (node (lf 1053937981793255562) (lf 12839352759550854397980) (lf 3457393) (lf 1053937981793255562))) (node (node (lf 110511187435657) (lf 1663171) (lf 1941613) (lf 14630469667)) (node (lf 1237015) (lf 1504253957957566534) (lf 1056863) (lf 119861129461846)) (node (lf 417827) (lf 66526426882133) (lf 3162443) (lf 417827)) (node (lf 3288719377) (lf 53332555800657) (lf 3219847) (lf 3288719377))) (node (node (lf 11476885643) (lf 6912925767) (lf 8657707057) (lf 117659421818926)) (node (lf 12282159251) (lf 114912656949392) (lf 3383707) (lf 15369764960)) (node (lf 56628540137479) (lf 136904298930391) (lf 3539287) (lf 56628540137479)) (node (lf 3825639475) (lf 106994141352965631956762658) (lf 117657408552976) (lf 3825639475))) (node (node (lf 9731956871) (lf 14564335817) (lf 134156727763122) (lf 15369420854)) (node (lf 972878684850667668) (lf 8043744303020015894674) (lf 3326247) (lf 133056611369066)) (node (lf 15637749927) (lf 12765570287955625000986) (lf 3309923) (lf 15637749927)) (node (lf 101167352135830) (lf 1612345848116297798) (lf 123155503644696) (lf 101167352135830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198a382c2f7065d 0x111a383c5e3037e 0xed415f470987de 0x9fc12b470b859e) (w 0x1c3e2e285828e1b 0x1c462c285b90a0d 0x1c4e37084170dcd 0x1bf437083550c09)) (q (w 0x1c5e2dc85b68e2b 0x1c662db85b90b39 0x19a238dc5c50a05 0x16e42ba471d882e) (w 0x127a38fc3cd0b6e 0x170c2604721882e 0x17142da472389be 0x1c9e2e285c28e4b))) (q (q (w 0xf34394c4c10ae6 0xffc38785b48e57 0x147a396c4170e42 0x13642c3451f8b8a) (w 0x16d2398c4050e5f 0x1cce26087278e4e 0x1c32392c7250a25 0x17142cd47358552)) (q (w 0x119439cc5c30e6f 0x16cc2ca473b8982 0x1cf612284470a66 0x6b2273c57909cd) (w 0x1c6c2cd473f82b6 0x1d0e2e684c08e83 0x1d1626084dd0b9d 0x6ba3a3c0db066d)))) (q (q (q (w 0x16f42874749832e 0x7560a581d509ea 0x143e13b827f066d 0x1cd23a5c7370b05) (w 0xe341e983d5061a 0x123c23f474d871e 0x1d461b783d68e9f 0x4aa3a9c0d7025d)) (q (w 0x1d5e32f875581ae 0x4ac06a80d70ced 0x1a8431e80168eb3 0x1d7604180168eb7) (w 0x152a3afc5790aed 0xdc425a454b8b42 0xfd41fc86f70446 0x15362bc854c8ec3))) (q (q (w 0x135c28b47638a16 0x15862e285608ecb 0x136c29347678ae6 0x1dae2e085208ed3) (w 0x5a3b4c7690ad1 0x5a320c6a50c82 0x5a3b6c6430d52 0x130231ac68b0c6a)) (q (w 0x1d1428e476f8b92 0x1dc61d582568e8b 0x87c0a84773875a 0xee41dd86be8eeb) (w 0x1de626c85088eef 0x1dee1da83bb0d81 0x5a3bec20703e1 0x5a3bfc2570c8a))))) (q (q (q (q (w 0x1afc3c0c115022e 0xee41dd86a10c7a 0x8fc120838a8f07 0x144e2e285128f0b) (w 0x12f226dc4db0a35 0x1cd43c3c3f707f2 0x1e261d283d50716 0x15522acc5b90ab1)) (q (w 0xacc25e478b8b8a 0x1e3e12b84970f1b 0x1e4623284dd0b49 0x18c633a8631002d) (w 0x14243c9c5a10b95 0x1e560d885098982 0x1e5e10b80d501f9 0x6c43ccc4dd0a19))) (q (q (w 0x15262ac85488f37 0x1a1a3cec3a904ad 0x1e7e33d86770686 0x1e86362863d02a1) (w 0x13f23d1c52f0489 0x4b2269c14b09a6 0x33c09544fd8106 0x1e9e24784b08f4b)) (q (w 0x11f23d4c1c102a1 0x8123d5c3f307f2 0x4c23d6c143028e 0x90419c47af8106) (w 0x2cc00b47b1847a 0x4bc09581ff00b2 0x1dac28a47b381d2 0x1ede0f9822b0f6b)))) (q (q (q (w 0x1d723dcc48f08f9 0x1d76095812d01c2 0x15123ddc1150255 0x1efe2b987bd8b8a) (w 0x155c3e0c5c10ac5 0x1f0e24784ac8aaf 0x1f1626184c70dcd 0x190e32186df02a1)) (q (w 0x1f1e0a1814703f9 0x1ea218dc31b0179 0x2a418d47a98f8e 0x40c08083d30f8f) (w 0x1f2e05580bc8f93 0x1e5c3e4812b062e 0x1b523e4c21701aa 0x1f3e37d87cd85ce))) (q (q (w 0x11923e8c4170805 0x197400b47d38e96 0x1eb400b47d58c5a 0x2ac18d47d78f62) (w 0x1f6e1ed86e28fb3 0x1f761f983f908f5 0x17320b7c14302dd 0xfe425747df8af2)) (q (w 0x13642cf47e187ea 0x197c1a1866e89b3 0x16362e2858c8fc7 0x148c2d4c5b90b51) (w 0x1f9e1dc86ce8fcb 0x15602a805b0129 0x1fa633c815b0da9 0x13223f5c5c10a29)))))) (q (q (q (q (q (w 0xc27a87ed8b7a 0xed437147ef8296 0x169e2e085a68fe3 0x2f23f9c1970365) (w 0x13240014317862e 0x4543b644c98996 0x7c439284a28997 0x14842e085048e4b)) (q (w 0x1fde1da86e48feb 0x1f9a3fcc3b50cf5 0x74411747e7876a 0x137626e85288ff7) (w 0x1012294c0bf0261 0xfcc1f347fd82b6 0x74434843e78292 0x20063a081b08fff))) (q (q (w 0x11b2401c4170945 0x1cdc2a24805890a 0x201e24284bc8e6f 0x11c2404c7b503d9) (w 0x16c096480b83a2 0xe9c3ce480d80be 0x4aa407c38b0f3b 0x10fc40348118162)) (q (w 0x16842c8481388d6 0x205e24b84bc902b 0x10c240cc1d10455 0x17042c7481b832e) (w 0x20761da876c8b1f 0x1b8240fc4dd0451 0x9041c84821876a 0x16f42a84823847e)))) (q (q (q (w 0x14fe2de853e8aa3 0x166a412c4bf1005 0xbdc1c8478b8f16 0x20a62dc8584904f) (w 0x95a415c3a304ad 0xaac1c6482d8626 0x20c608a8130905f 0x20ce1ab835d04ad)) (q (w 0x158a41ac36d04ad 0xe8441545638fd6 0x16ee3cd85ba8743 0x7ba3f5c0b50255) (w 0x204c21648378f6a 0x20e620a84b29027 0x12b425881890851 0x20f60c284b29077))) (q (q (w 0x16ee0ad85bb1049 0x5a286c7910a19 0x8ca2f8c5f90be2 0xee432047918376) (w 0x1b4a41fc0e1104b 0x148411648418772 0x65c0d7850509aa 0x1b5422686d709ab)) (q (w 0xee403a81bf0b76 0x120c3c748438422 0x114422783e503b6 0x178436d88430cc2) (w 0xee433c85fd0d1e 0x1fec0e888369087 0x16762ce8464906f 0x210400781051085))))) (q (q (q (q (w 0x47407b48458022 0x137c27184eb0112 0x1a3c0cb81af0a06 0x1b5422686d71086) (w 0x4cc10881bf0b76 0x186c2f086db0cc2 0x1b41dc86790bfa 0xb64422812d0eba)) (q (w 0x3a405f82c7079e 0xcec00780e101ae 0xd5c420825706be 0x4761ae883f0022) (w 0x2640e28047012d 0x1fb429744e380f6 0xf52275c2450006 0x441ae811d0ee6))) (q (q (w 0x20da08ec83f1082 0x1b643478211032e 0x17f436d86d70cc2 0x4b408283b90cf2) (w 0xb7c23d84ad00f6 0x114420684090632 0xac41378257089a 0xf5c1e9832f04ee)) (q (w 0x35c07480bf023a 0x47641f88410022 0x16ee228844f07c9 0x1d760e581cf0fdd) (w 0x7bc0bb844302b2 0x145c232846303e2 0x141c26f84d70b36 0x12fc0cb81af0a06)))) (q (q (q (w 0x56c3e9840082ef 0x1b5c22686d5082e 0x198403a81bf02ee 0x76c23e83d90b76) (w 0x1b4435184bf0d1e 0x12e41dc86790c7e 0xee42fe86790422 0x135e1dc86da82ef)) (q (w 0x135c1dc81770bc1 0x95c16d82810f86 0xb1c18782b10606 0x47419583d707a6) (w 0x3c00880491082 0x3a406b80e1107e 0xc3c1e9411d817e 0x20cc12b833302ef))) (q (q (w 0x53400b44d78f62 0xce411380b5029b 0x11440da826f0466 0xb641e9808706c2) (w 0x143c42084d70562 0x1dca26bc0590f62 0xd741ea87b11082 0x4bc09584d707ae)) (q (w 0x6dc0b744d7823a 0x85419c82050822 0x1eb43d980b50166 0x4ac02c87b10fae) (w 0x2d441241b7825e 0x6dc26b835f0666 0x474097812b00b2 0x9fc1af878e823b))))))) (q (q (q (q (q (q (w 0xe1c32283d507a6 0xbc417b82410f02 0x135e1d283d2836f 0x4740db812b0656) (w 0x137e1d2811c836f 0x45413f83570efd 0xf541e982a900c2 0x137c3c2838b071a)) (q (w 0x20ca08ec11d036e 0x94c3c741b78f0e 0xbdc1c383d5036e 0xd741af830d0256) (w 0x4ac0028118836f 0x1c0058339036e 0x39c097802f066e 0xac41e9411d823a))) (q (q (w 0x9441ba81b787ae 0x112c25e44df8496 0x4ba281c257062a 0x1dda28bc12d015a) (w 0xeec362463f823a 0x2c41d2838c8c8b 0x1b4631f81150256 0x1e3e1ea873507a5)) (q (w 0xf4a3d6c44d0d8d 0xe943d9c3d504fe 0x12f23f6c63f0fa7 0x1dd407e4825862a) (w 0x12f4180848f09be 0x9441598789017a 0x1d6c03f802705be 0x45c09383bb0c7a)))) (q (q (q (w 0x1e141ea83d30e9a 0x1914368863f074a 0x197a31ec7ed023a 0x34c3c147758776) (w 0x20de24784bc8fdb 0xaa426f838b0602 0xf5436882510566 0x4bc31f87850fda)) (q (w 0x1b4608e863d025a 0x19dc0e8815b0f6d 0x1a3436386cb01ca 0x2fc08283bb0f06) (w 0x113c21d877508f6 0xc541c5829d089a 0x9fc3688257061a 0x4bc3c283d507a6))) (q (q (w 0x18fc31e812d022e 0xf5a08ec11d0c8a 0xe9408e463d8502 0x43c30c411d8c7e) (w 0xedc330463f8d7e 0xfcc1f246458cbe 0x53c020825687cb 0x1b461da86628083)) (q (w 0x9b23c1c0b101d5 0xb5c1e647ed84f2 0x21062bc85a2907f 0xe3a421c2f70665) (w 0x12b2422c3a9052a 0x12c2423c42706c6 0xe420c4c4ad0312 0xb641ea482f905e))))) (q (q (q (q (w 0x130439384a09093 0xf2639483c88943 0xdf4393c7c10b8d 0x158c0f7484b8982) (w 0x158e17381d106fe 0x2136145828f09d5 0xa72427c3e308f5 0x21461c6838b00c2)) (q (w 0xf12429c477092d 0x215616782c10f7e 0x215e014827d008d 0xb8e17482e309d5) (w 0x21661b7836b04ad 0x159a41ac3691069 0x10cc1be85910b42 0x1c7c2514591851a))) (q (q (w 0xa6a38fc41706aa 0x216e11f825705e2 0xf2a420c8410aed 0x1d140f7485d859e) (w 0xf343df82be8e8b 0x136e26d855c90bf 0x4a22e5c5cb0981 0xb3c230412980da)) (q (w 0x218e16683cc90c3 0x21962bf83e107fd 0x1f7e26087df0ab9 0x80a2e3c5c70981) (w 0x9120b1c1630436 0x61c119421b8a72 0x13043c985868a73 0x11ea2c3c41707fe)))) (q (q (q (w 0x1d2c1ff4793886a 0x15e42ae474b88c2 0x1e4e24987928abb 0x173a433c2c7057d) (w 0x21a6260822f09ba 0x1e02435c26f065d 0x11823c0c62d0cba 0x19a420b87210e32)) (q (w 0x1476296851c8e33 0x21b606482110e89 0x21be19780330665 0x8ca38cc2cf0e31) (w 0xb1c1ea4871840e 0x21d619d83d290e7 0x21aa43bc51d03e5 0x112412b486b90de))) (q (q (w 0x199c32e879310f3 0x21ee1af83d08f27 0x5ba43ec7330e41 0x21fe0fe81ff0062) (w 0x95c18683111075 0x1e4c32e86670892 0x11843c583229103 0x1f8c26382cf04be)) (q (w 0x112412b82f30cbe 0x199c440866f082e 0x1e4c170843f0cba 0x1e2e33183b10cd2) (w 0x21e2441c25f0645 0x1984333865d05ea 0xf523c5c7930f16 0x221615b88798566)))))) (q (q (q (q (q (w 0x14ba39cc7390981 0x14be122857d0b7a 0xf42442c8850f15 0x197412b830d061e) (w 0x1e4c3c588850cce 0xf841a3852e8f17 0xafc3a583230516 0x17142ad854504be)) (q (w 0x11842cf859b0b42 0x191432f878b058e 0xc1417a82f30cc2 0x196c20b888504ae) (w 0x197433386650c56 0xb8421f842b08ce 0x220433784c30f26 0x105c1ff43478cd2))) (q (q (w 0x156e10a81fc8a5f 0x9122cfc2cf0789 0x17042e345338a66 0x170611685218a42) (w 0xf121a3c44d068d 0x12f41c9878b8e52 0xcec1d88347091e 0x1e4e167865d10d6)) (q (w 0x17341de86d10981 0xcec1e285770af2 0xe4c368886b059e 0x1e4c33082950716) (w 0x199c32e8257077a 0x198c1af886a8b9b 0xcd22e6c65d0b9a 0x1dcc41b433584b2)))) (q (q (q (w 0x197433384c70cc6 0x1b405f812e8f27 0x221619d81b69103 0x221e14a83a30715) (w 0x133c20c857110c9 0xba400f800305c6 0xb0c1918327051e 0x16242a285550e16)) (q (w 0x15dc2b985790b8a 0xb3c12f83b3078a 0x5fe0bf842885d3 0xcec33082e90cc5) (w 0x20ec1c9879d075a 0x18ac32d848f106e 0x19a421584670cca 0x199c32e8257053e))) (q (q (w 0xd1c3c985cd0cbe 0xece29b824485d3 0xffc24283d908f5 0x16e42da85850e42) (w 0x130c2e185c90b8a 0x1ccc2514419882e 0x16e40d3859c8a6f 0x1c642c985b7088e)) (q (w 0x15f424285bd093e 0x196c1ec83e108f6 0x10ac23386650c56 0xb3c33484170986) (w 0xf141c984bc888f 0x160c24285c50ae6 0x105c26183ff0e5a 0x151616783b10cd2))))) (q (q (q (q (w 0x151412c80d70671 0x21ac19d8377088e 0x95c14f83470cc6 0xba433786670cba) (w 0xcec399849e8aab 0x12f4242886b0772 0x19741a385550ee6 0x19bc20b84c30cce)) (q (w 0x203a2aac66905d2 0x111c2a24577852a 0x19a41a387e304be 0x197c330866f053e) (w 0x111e333865d0aee 0x19bc26184190981 0x198c3b9825f10ea 0x155432f8645088e))) (q (q (w 0x95c33485770cc2 0xba617486670cba 0x20da20cc1a70e79 0xd1c333883b0626) (w 0x15e42b444478922 0x111e22382e88923 0x19a22a2c49305d1 0xc4c25e45558b0e)) (q (w 0x15a62a282e9068e 0x197c2bbc25f0b0d 0x11ec1ec866f0cd2 0x1514223865d10d6) (w 0xd5c43545458ad2 0x151432e86d10eea 0x2cc095454585d2 0x1486290822a8ad3)))) (q (q (q (w 0x124c2c1c3ab0979 0x161e26286630b0b 0x15122cec7290795 0xba4223866f0b0e) (w 0x1c9c1bf42e9868e 0x151608784478982 0x161e1ea831307ad 0x15522dbc7730979)) (q (w 0x97c15f455584be 0x171612f870a8b87 0x5da174c44d05d1 0x1faa0bbc2e9061a) (w 0x173617f85c98162 0x19160958059025d 0xc8a368c0e7066d 0x11cc2db47198fbe))) (q (q (w 0xba41a3865d0cce 0xaae155878e8e4f 0xba432e81770b99 0xd1c155843c82ef) (w 0x5dc17982570e4e 0xaae333865d05d2 0x173632281190255 0x6dc12b47278656)) (q (w 0x18b4322819c8e53 0xbcc12b81b70656 0xb0a316c6670cba 0x18b4155472d84b2) (w 0xf4a0bbc2e902ee 0xcec38c42ab8746 0x1dd412b825f0556 0x5dc17b82f50cbe)))))))) (q (q (q (q (q (q (q (w 0xba4170865d0cce 0x130c33741778cd2 0x5dc174c7930557 0x8642584177868e) (w 0xf9e12183e6868f 0x7721f2c14907c9 0x50c0b641dd828e 0xbfe12082fe82db)) (q (w 0xfa224bc3f9092d 0x8f413643e98292 0xc0e120830284db 0x6820cec1450339) (w 0x5140cf41a1828a 0xa6e11f829a833f 0x5c2180c2410601 0x8f413741718286))) (q (q (w 0x76e0a381da84df 0xa72225c3f70895 0x8fc39a429d847e 0x10a61fa84288c5b) (w 0x1fb22ddc1490b75 0xfe44294719847a 0x1c8626187208e67 0x992245c3f10915)) (q (w 0x8dc1494265846a 0x10861f684208527 0x75a246c3f10919 0x4ec0b041d7827e) (w 0xbbe11c82ee82c3 0x66a176c23905d9 0x5041ef419b827a 0xf760a083dc87bf)))) (q (q (q (w 0x58a1f0c14107c1 0x131c41f40d981b2 0x1cd611f878e82c7 0x21520eac13f03a9) (w 0x8dc426473d898e 0x1e4e1da885e8f1f 0x1c7a171c23905c5 0x133c001471f898a)) (q (w 0x13462688002899f 0x52a001c4cd0005 0x13dc0a544cd89ea 0x13de27c814a89eb) (w 0x9120a5c4fb0295 0x14d412244f98a62 0xa9e2a182a6848b 0x13b2260c5cf0981))) (q (q (w 0x168427244ed8b72 0x13be2bc84ee89cb 0x13a2278c57909e1 0x14b427944e98a5a) (w 0x13ee2de857c89e7 0x13e2280c5bf0a01 0x16cc00144f98b7e 0x13d62d984f48007)) (q (w 0x13da296c5b30a65 0x166412244f78b32 0x14c62b8853c848b 0xeca267c571099d) (w 0x14ac27f43b38ae2 0x134629584d089ff 0x5a0a1c143002d 0x51400b41498292))))) (q (q (q (q (w 0x51e0a38016828b 0x5a295c649002d 0x183400b45338ca2 0x14f632a80168a6b) (w 0x5a2a1c64d002d 0x240a840178baa 0x3e00781508013 0x542009c01302a1)) (q (w 0x8ec1ef41518c72 0xf7611d83dc87bf 0xf7a1f0c23b07c1 0xfac1ee43df87d6) (w 0xf861f583e087bb 0xfa21f2c24307c9 0xfcc2dd43e987e6 0x15e618887328ae3))) (q (q (w 0x5420a4c2430291 0xacc22541518d5a 0x14ae358852a8afb 0x14d2299c6b90a65) (w 0x1af429e45358c2e 0x150e35a85428a7b 0x1ea200bc5dd002d 0xed439e45998462)) (q (w 0x158e1db85628b43 0x5da2d9c2010cad 0xa342e14177889a 0x16ee3e085468b73) (w 0x76a2dec10f0455 0x2dc23e45bf83ea 0x173e0bb84528b87 0x17560078009028d)))) (q (q (q (w 0x170e23d85c305fd 0xe0a306c3b90cc1 0x1f042e34639851a 0x1936146884a8c93) (w 0xba2288c4cf0a21 0xc4424146518566 0x414096431188fa 0xb041c0865580da)) (q (w 0x172c3a1854b0922 0x140c1e94733851a 0x197433382570756 0x112c2c1473d82ee) (w 0xbc019812e8b07 0x2c417f40338e32 0x1ea61ec84828e33 0x3c00980090fa9))) (q (q (w 0x724170847e8fd7 0x21c01387c88fdb 0x20fe06a812f0c8a 0x14a2425c879106d) (w 0xe0c1928529820a 0x8c037825b05c6 0x157416082bf00da 0x1d0c14687c10a9a)) (q (w 0xb1c16c85d70b8e 0x19ac14f862b0cca 0x5dc0db83d50676 0x213632f873d075a) (w 0x462429c2110941 0x19140438855800e 0x3a442fc12f0256 0x17cc429865706f2)))))) (q (q (q (q (q (w 0x12140db833b06c2 0x197416c82b30b6e 0x1cf4426866f0cce 0x72417087a890a7) (w 0xeb442983d48f53 0xacc43d48538e7a 0xeb44268853106e 0x37c0ff484d8e7a)) (q (w 0x107c0ea485383b2 0x127c0f480a103be 0x1c8c2da83250942 0x8ac0c987430aba) (w 0x22142db8485045a 0x197432c85c70ed6 0x19ac23386650cce 0x197c082873d02ee))) (q (q (w 0xe2c1c782e105ee 0x19841d182a90566 0x286337873d109a 0x213433083a307a9) (w 0xe8c42580a10e7a 0x28639e884d0cc2 0x1f54073826b0671 0x20bc1c58297022a)) (q (w 0x18341d1877505ee 0x2862e7873d0142 0x28439e82b705d1 0x28439e865107aa) (w 0x197433387708143 0x1cc13182c282ef 0x199c11087ea83ab 0x7a60dd887083bf)))) (q (q (q (w 0x1182131c17707a5 0x1182174c4bd087e 0x140c21f844d0e3a 0xc54391859b097a) (w 0xb1c32e866704ae 0x98c337817707aa 0x1946242846a8b9f 0x4ba2cbc3b30b2d)) (q (w 0x6ec045471d80fe 0x3c610380f10466 0xccc43780ad0fa9 0x1cf61c5838d00c2) (w 0x1836306877505e2 0x173c30683570ee9 0x5dc32e866704ae 0x96c061878e82ef))) (q (q (w 0xb0444083248b9f 0x159c2b2854b0ab2 0x6ec23245658706 0x1276103849d0466) (w 0x128a306c1c70465 0x127c2cd85b5093a 0x2fc095449d8b6a 0xda41314771820a)) (q (w 0x1974333825702ee 0x125422584bc82ef 0x1dd60db817684c7 0x12f2425c02f0671) (w 0xe543074497892e 0x1d0c3af83c5109b 0xb841974865859e 0x1fae33387ea90eb))))) (q (q (q (q (w 0xf1243cc84d0cc5 0x1d7c191837d0576 0x171c3a185590f82 0x8c13242bb8ede) (w 0x1e2e167878a910b 0xcca15dc2e70575 0x222e170888981ae 0xdfc16181050251)) (q (w 0x222419b82e104b2 0x222c326412981ae 0x4a61e18128911b 0x8cc1e1c21f0fd5) (w 0xb3c20b84650376 0x1d7c09483ca911f 0x171c3a187c10a9a 0x209618988248253))) (q (q (w 0x14ec4424891892e 0xefc27c82c1057e 0x96443a489386a2 0x225e385837d112b) (w 0xc0a44cc1750295 0x2c619b832f0162 0x226e08282e106fd 0xcda44ec44d0cd1)) (q (w 0x19a244fc25901ae 0x1364335844d111e 0x17cc19d85cb111a 0x223633787e306aa) (w 0x22161608885057d 0x1e2a3a3c26b0e8d 0x7c162488d911a 0x2232447c261064e)))) (q (q (q (w 0x78c245484d909a 0xbcc23d41e38946 0x78c24f488d8926 0xa8c15082be83c7) (w 0x13400f84d08547 0xbac00fc2c3057e 0x14b412d8323064e 0x15be1cf856d0ade)) (q (w 0x28c177801f0aa5 0xb3412d8323064e 0x8cc0e287ea8147 0x17ca2a9c1370bae) (w 0xf0e09a85530786 0x18ac32d86650ade 0x22861ce860e8adf 0x15343b785590ade))) (q (q (w 0xb3c3a1875f079a 0x14b42b6839e8adf 0xe7e32d86650786 0xe7a2b6c2e108f5) (w 0x196c2b780a31142 0x15343b785590c56 0xb3c3a1875f079a 0x28e426865f0fc6)) (q (w 0x28e051839b0c1d 0x11b423580a705d9 0xafc026829285db 0xf0c307439f8586) (w 0x1d7c16783cd0787 0x4132456f8e86 0x14ec2a08293073e 0xd4427c852d1126))))))) (q (q (q (q (q (q (w 0x10ac45083bf0696 0x618e865b0cca 0x35c19b826b0f01 0x19944498289071e) (w 0xcec18e83930cb6 0x15341aa85f30696 0x66a132c6690e86 0x11bc280814b039a)) (q (w 0x14ec298804b0346 0x10c4170849b083e 0x118423182c1110a 0xa7c15282a110a2) (w 0x1974000866b04ca 0xd4418e862b0cca 0x163c3b785a9077e 0x13643a1854d0b8e))) (q (q (w 0x28c337856f0b96 0x642686610726 0x118423282a50831 0x1994215804b882e) (w 0xcda0cdc66f0cb6 0xa8421641a384b2 0x110c44c4265854a 0x126c200846108ca)) (q (w 0x1e8c2a882ed0912 0x19ac1ed82650766 0x163c26c80010336 0x171c2e588290b52) (w 0x18ac32d86650ede 0xd4442680a3063a 0x19bc2b783bf0696 0x66e17b873c8003)))) (q (q (q (w 0xcec0cd80010cd9 0x19841c980a30ade 0x99c1974001909a 0x1d7c1e183ca8147) (w 0x600082cf0e86 0xcda0cdc299071d 0x2d4180429384d6 0x2cc0ff42a5871e)) (q (w 0x126e2aa8668877f 0x40a27cc25f064d 0x2c2280c1010f8e 0x2c2296c24d04ee) (w 0xf5a298c24d04ce 0xd3c2f9453b8a5a 0x4443ab878f093a 0x1964082862b0cca))) (q (q (w 0x15341bf837d03aa 0x171c3a187230f82 0xd3e3308393082e 0x5dc1598251092d) (w 0x1e3a2aac7b307aa 0xc94194833f04c2 0x414084812b017e 0x15643e0837f06fa)) (q (w 0x1994173876f0b8e 0xcfe138866f0c56 0xcfc32f835d0a75 0x1dcc1d2860f0cc2) (w 0x199c32e85550726 0xcfe33680010cc6 0x1c222aac29d071d 0xafc27d828b0b26))))) (q (q (q (q (w 0x19bc24d825f07c2 0x15be334833f08ce 0x15bc32f8875069d 0x105c2308465034e) (w 0x175c335844d0cd2 0xb1c16d82770e66 0xe4c138866f07ae 0x2843d983a50cc2)) (q (w 0x152c0008663067e 0x5821a7c5cb09b2 0x84c10880c709fe 0x128c20183270b02) (w 0x126c20b825f07c2 0x19bc215844d0cd2 0x20a42ac833f08ce 0xb8a0b0c76f0e2e))) (q (q (w 0x223c1c082c9021a 0x19ac146864d0e66 0xdbc32f85f302c2 0x152c1a7833b06ba) (w 0x171c2e585590f82 0x9c431586650ede 0xe94330860f0726 0x198c19f80a10f66)) (q (w 0x2a405e40018002 0xa4a054c1010206 0x9a4368416181ce 0x84e14c885b0faa) (w 0x1e8a149c2cf0b39 0xa84164c39f0a7e 0xb3c2e2834104be 0xbe4109433f8616)))) (q (q (q (w 0x199c1c6838f108a 0xc0e9846e8427 0x20ec0268541090a 0x9a438582c3073e) (w 0x196419b82e104b2 0x183c073886f073a 0x197c10987810032 0xf2c1e6833b067e)) (q (w 0x16a42a5875f059e 0x19a43b785cb0e86 0x196c3328667089a 0x10ac330866d0c56) (w 0x1402001c3c30002 0x175c2f9803f0446 0xf1409b81350676 0x1d0c3af82cf0796))) (q (q (w 0x661c9879d0c1e 0x4333865d0006 0x4b2001c6610cc6 0xa24409403f80da) (w 0x1361c6838f05c2 0xe3c144803f0581 0x774102403f8cc2 0x84e072816b03a7)) (q (w 0x196410988190cad 0xfc0828781022a 0x171c2e5876b0a96 0x197a01fc6610cda) (w 0xd4202833704be 0x195c072820502a6 0x196411581c903a2 0xf3408287810676)))))) (q (q (q (q (q (w 0x1dac2c7875f009a 0x171c3a188290b52 0xfc33483db0ede 0x1984335866d059e) (w 0xe00186630786 0xd6103833b0961 0x199c32e80190005 0xe33086630002)) (q (w 0x4c419b806d0e59 0xd8c1ac82568033 0x13602f819c807f 0x1c32098c2230465) (w 0xe2a19fc3130562 0x7dc0b642a5854a 0xcdc209803102fa 0x105425282e88063))) (q (q (w 0x7de22683e682db 0xba600184d70cc1 0xd3e3b785a908d5 0xd66152862d07a9) (w 0x199c41a83a306d2 0xba41af86610cba 0x12ca001c0030002 0x21e400142e98442)) (q (w 0x86c167801e86c7 0xd0419e809f0516 0xaec1bf837d0652 0x196c33282e704be) (w 0x12442ae854d0c56 0xaee33680030e86 0x165a1cfc1df0965 0xa7c384834d06a6)))) (q (q (q (w 0x4a412b81a70be6 0x1054213846508c2 0x196c33286670cba 0xb3c3c580010b36) (w 0x1fac1cf80030e46 0x2c2094c001092a 0x4a21cfc42904f6 0xd8c15d865f0856)) (q (w 0x4a6331844d0cd2 0x62441d824d073d 0xaec32f8129095a 0x198c226866906c6) (w 0xc1bc80010cce 0x93412881768253 0xaee16383d682ef 0xe7e2f980c90cad))) (q (q (w 0x11bc0e481eb0b65 0x54c05f8485094e 0x126e0c487ea8787 0x105420182e70786) (w 0x874112839e8787 0xca41e184b30fd6 0x1dbc2ae88290b52 0x1134334825f0e86)) (q (w 0x4336800305ce 0xde429d8774844b 0x4a4112865f0006 0xb9c44b865e8253) (w 0x1d0c326854d0922 0x4a4335828d0cda 0x8961b186630006 0x96412f80b10cbd))))) (q (q (q (q (w 0xe7e3b983d286c7 0x108c112865d0cce 0xe4c1e943c38002 0x89433682e70c9a) (w 0x128e094866b0006 0x1dcc12c886710f5 0x128c32f85310062 0xde433387430a9a)) (q (w 0x19ac146865d07d2 0xf0c25980030252 0x10b2018c001044a 0x163c15f83ff08aa) (w 0x1dbc2e3854d1052 0x19a41ed83630e86 0xa3411281770062 0xc1bc81290cd6))) (q (q (w 0x1dc41c140318cda 0x21940014129864a 0x14a20bbc0310676 0x5dc331422580da) (w 0xd8e173888282ef 0x197c44e83c38fbe 0xc419d817706be 0x128e000866d0006)) (q (w 0x1d0c2ae84910251 0xb9c251866b051a 0xcec0bb835f0cbe 0x433680030062) (w 0xc63ce88368007 0xf32094c2190965 0x183c2d185530ebe 0xcec25582cf02da)))) (q (q (q (w 0x5de0ef84ae82db 0x77e19d878b0cc5 0x77c1c9816d02ed 0x4001848f0cc6) (w 0x5b4247849a82db 0x12b20b6c0010006 0x2841b6848f0c7a 0x60b680010006)) (q (w 0x20ea001c1850851 0x12320b6c24d092a 0x5de235847103c2 0x2a20efc26304ad) (w 0x112424b42638306 0x9341d7442984ae 0x106c0ab840088d7 0xbec071833282af))) (q (q (w 0x125e17d83328837 0xf3224dc3b30b5d 0x12f2230c4611082 0x210423244a38afa) (w 0x13fe1738324894f 0x4aa294c2e70645 0x1da4116453181be 0xd7c1d182a48a77)) (q (w 0x1dcc214453f906a 0x15060e481fc8853 0x12b218cc31904ad 0x198a2a9c4bd067e) (w 0xdb43b9456f898e 0x19742cbc3d707aa 0x42b782ab0cce 0x63c26e822c8b47))))))))) (q (q (q (q (q (q (q (q (w 0xf9c1b1843d0abe 0xd8e336844d0cd2 0xd8c335828d0ac9 0xb9c32c860f021e) (w 0xd7c15982a90cbe 0x19b4261866f106a 0x197419d827f0142 0xd8e16380010cce)) (q (w 0x15bc2d1866107a6 0x12e425645658002 0x19742b287730502 0x15bc2d183630cce) (w 0x415586610002 0x158e064856286c7 0xf522b2c4c70001 0xaa4152456f874a))) (q (q (w 0x16ce41a835f06d2 0x168c13f80a10556 0x19742b28663074a 0x61b180010cce) (w 0xd8a155c5650cc5 0x6155800109ae 0x772155c2890b89 0xd8e0fe820301be)) (q (w 0x4bc0c1808d0c19 0x43c1bf408d8202 0x15961b0833689af 0x1e7c1aa80d70be9) (w 0xe022d1c3bd0d0e 0xd541e445d7851a 0x4c00786308c57 0x11ea31ec0090cfe)))) (q (q (q (w 0x20aa32cc315061a 0xc3438c465d8626 0x199614684328cc3 0x78a333c7bf0581) (w 0x19fc31e41e38936 0x18f610f82328937 0x60c42b4669838a 0xcda335c0970132)) (q (w 0x126a337c12f005e 0x1e741c646d1843e 0x1c5e21f84628e1b 0x6c238cc799035d) (w 0x384418450d8a1a 0x1cce073876c8e5b 0x120a0a3c0af028d 0x45c40e473d83b6))) (q (q (w 0x1cb4097812d01ce 0x1eea396c77b0fce 0x21440e875781c2 0x1dec3f3872d0106) (w 0x1dd613c826e8ed3 0x120a3c0c3390666 0xbdc39e478f85ee 0x45c08a881c8f77)) (q (w 0x38432047bf8fce 0x65c37147c781ce 0x1f7e073812e8fab 0x1a42265c1170995) (w 0x202411547d58faa 0x1fae10287f88fc7 0x56c404c44d0dc1 0x1da4331871b0362))))) (q (q (q (q (w 0x10f416987169027 0x166c25f844d07ce 0x1c5e3bd88271026 0x6bc3fac7f50451) (w 0x198c38b87f1032e 0x209c3fb87ff0ed2 0x1da438347178ef6 0x39c40e807b0fe3)) (q (w 0x1dec09580e10e5a 0x1ec2f186910e2e 0x38440e805d00b6 0x4ac07487f901ce) (w 0x1f9c396806d0ef6 0x1efc03f87f080b7 0x1faa38bc72d00b6 0x1dac11787fb0392))) (q (q (w 0x65c38b81af0a0a 0x41403687690cc6 0xbdc3fb802d0d22 0x49c3df802f0672) (w 0x1dec3f3872d00b6 0x1fae0ad81b08e2f 0x198c22688210e0e 0x8ac29287790ed2)) (q (w 0x1b8c0e987f903a2 0xce417b87f70e2e 0x1a4403f802d005e 0x41408a87bf024e) (w 0x1dec396806d00b6 0x17c202dc3b50fce 0x7fa093c5fb01c2 0x74c0b7817d03ba)))) (q (q (q (w 0x1c5e0df85da83ff 0x1bda396c1d108dd 0x169c23747698fc2 0x1efe0e881ec8ef7) (w 0xfae11d83eb0fdd 0x1dd23f3c0750361 0x1dd619c8333005e 0x7fe0ff802d03a5)) (q (w 0x68a3f8c7f50365 0x37c3ad41a38676 0x3407547f581ca 0x54c2a047f7800a) (w 0x1e6426e81ad0452 0x7f407281468ff3 0xc3c18047fb8406 0x204e0ad86e08fff))) (q (q (w 0x1c3240ec0d30ed9 0x1fba410c25705ea 0x48a031c06300ce 0x11b2084c1090172) (w 0x2dc0ed482b87b6 0x11f4420c47b1063 0x97c161484d891e 0x216e169846490af)) (q (w 0x1182284c5090365 0x1e52230c4c7059e 0x204c33d479582b6 0x219616985e29027) (w 0x2182433c2cf0581 0x207c2604861898e 0x3c0048532903f 0x70400448758de6)))))) (q (q (q (q (q (w 0x21ee0e0887490f3 0x18d2441c1c10ba9 0x221634a800f0012 0x34c447c085025d) (w 0x1e9608a87a49127 0x5c60dc845102e1 0x22122ddc5bb0581 0xc3c18148858026)) (q (w 0x2cc1024387870e 0xe44417829c840b 0x6040be81b8853b 0x6e634a801282fb) (w 0x183e30781350be5 0x225e2fb81350c25 0x17ba44cc57108f9 0x17f244ec62906aa))) (q (q (w 0x184a450c6db06aa 0xafa451c691072a 0xa3416048a5851a 0x5f402f81a0914f) (w 0xbec3c048a9825a 0x22b60be81709157 0x20ca457c2210011 0x1fc3eb48b1855a)) (q (w 0x1a02459c0e900f6 0xad403548b587b6 0x1fc15ac0950136 0x22e62268680916f) (w 0x3f245dc0750bb1 0x34c01e8101062e 0xa3c14582e28203 0xc5e0c180fc8517)))) (q (q (q (w 0xa7245ec1c102a1 0x8ca408c00d1022 0xb6c12b48bf8442 0xa140bf48c185b2) (w 0x11c20bfc4af0962 0x88425748c38b52 0x171c3e085d6918b 0x23260cb842e918f)) (q (w 0x216a465c7630361 0x8640fe48cd8b36 0xf6c39885ca919f 0x1a741a485f68e63) (w 0x1a1c1a485f491a3 0x235604082de91a7 0x17fa46bc1430ff5 0x1b9a46cc3430692))) (q (q (w 0x236646c860b068a 0x236e36083550bf5 0x70446ec2150465 0x37c102853091bf) (w 0xf4c1408318840b 0x100a18cc3d7036e 0x94416f440384be 0x236c36648e1849a)) (q (w 0x1f5c3ad48d991b2 0x238e05a833291b7 0x2396197827b10d5 0x239e37183450c0d) (w 0x112474c26f066d 0x4c2a148eb8506 0x88437788af001e 0x15e02b806a91db))))) (q (q (q (q (w 0xf5a477c1c50935 0xd7432e48f19066 0x33c06986308cbb 0xfa612183e891e7) (w 0x16a2b8c2430ae1 0xcac330411d823a 0xe1e05a83868cc3 0x1b423fac0e90fe9)) (q (w 0x35447946d1842e 0x175600985d491e7 0x1c7227fc3b709fd 0xee42dc48f581a6) (w 0x14b613f852c8b73 0xfaa230c3b508c1 0x131c42e43eb8282 0x21463c2885090bb))) (q (q (w 0x84a0b6c25502d9 0xee41e14213800e 0xc661fa83188787 0x20420bfc7e102fd) (w 0x130c43e4811822a 0x138e00284e290fb 0x1e2a2c8c3b90b21 0xcfc2d9478b898e)) (q (w 0x14fe1b4853e8b67 0x1272078c0ef01e1 0x5442ea449d8986 0x14a61db85288bab) (w 0x2172433c3b510cd 0x1c080485d876a 0x1e2e1da878a8203 0x12a326c3b90c99)))) (q (q (q (w 0x1a54442404b8986 0x212e015884a910b 0x100247bc44f1151 0x1442a48f987b6) (w 0x23ee2c083e090ab 0x23f60ee800702dd 0x5fa47fc02b0405 0x2d4241416982d2)) (q (w 0x5a60b4820282ff 0x14c2480c28910cd 0x4ba1dfc0df077e 0x5ec1b149038102) (w 0x1fec0b38142920b 0x1bec20b870282cf 0x3c009852a920f 0x14f243cc1c110f2))) (q (q (w 0x1bdc004800f0026 0x242e08b812c9213 0x1fd43d8490d8106 0x170a3adc00b0eb6) (w 0xa1c02347f5822e 0x3c0098148850f 0x50a487c3f30012 0x234c33b49118026)) (q (w 0x2e405d806291a7 0x11ea031c1250246 0xbdc43740b985ee 0x7de0fb843c824b) (w 0xce43d882791059 0xd2427f482d8666 0xb601688fe9227 0x23fe140827f0965))))))) (q (q (q (q (q (q (w 0x140248ac25f0809 0x245e11983d30306 0x8441a480c90e49 0x7be0e881ee8e4b) (w 0x49a462c8c5121d 0x17c2093c31d01ce 0x17c206fc0df01ca 0x24301800f0026)) (q (w 0x242a149198c06 0x246e3778013001e 0x247600980090289 0x1d41468667078d) (w 0x199e3888400878f 0x12ba388c7990e91 0xe541e3491f891e 0x184c348868f0bb6))) (q (q (w 0x1b3a1e3c05b0d32 0x65c3414921851a 0x13142ce49238ce2 0x17dc262862a924b) (w 0x5a315c05b0d22 0x1742493c535026e 0x1caa494c137026a 0xee4452492b898a)) (q (w 0x18e61dc8638914b 0x5a453c8a70d05 0x24295492d801e 0x24be375800f0026) (w 0xb0243ac01310e9 0x1bf23b1c1af0ec6 0xf1a498c68702b6 0x176c09b83bd05a2)))) (q (q (q (w 0x1c4426043c78c26 0x20bc416838c9267 0xa14382482d85ee 0x9fc382427b84f6) (w 0x73c0f9493584ee 0xba204fc09f126f 0x1d42f142e9884a 0x1cb6173872c9273)) (q (w 0xdc425883190965 0xa0c04780448633 0xfe41fa84ac811f 0x97c14686f89277) (w 0x1be249ec2c30582 0x1d24341893f82b6 0x113c02649418362 0xc541ba404d887a))) (q (q (w 0x14ee29d83809287 0x218a276c4ed0ae9 0x82c269457586a2 0x56c2004863841e) (w 0x2040964945882e 0x25261b884b0928f 0xbfa4a5c2cf0e55 0x15a217fc4830622)) (q (w 0x21624a6c1db015e 0xe5426b494f8566 0x1236183848c92a3 0xf4c1ea836b1181) (w 0xe34015878292a7 0x41431f812b025a 0x25560e885208f07 0x1e824abc7f70231))))) (q (q (q (q (w 0xb3c38f49598382 0x84402d84510d8e 0x18f42fd81350d9a 0x18644ac86770f42) (w 0x235447b495b8d82 0xf543d0863d09be 0x25644ad82330f66 0x170c0e886ca91ab)) (q (w 0x1ddc33b85710a42 0xeac36684b90986 0x256c34683a50c7e 0xe542ce48d591aa) (w 0x256445f87a091ef 0x109c25a48d591aa 0xdb425c87a10442 0x12d636286a10ee6))) (q (q (w 0x14740e7809f0a41 0x5540f6409f8982 0x5543ae4959841e 0x256e0c8819502b2) (w 0x207a4aec3510789 0x1b40d8481f832e 0x134447d815692bf 0x1df20abc1cf0eba)) (q (w 0x6ec0978233017e 0x1df60d981ad00da 0x4b43b581050459 0x6cc3be806d0a2a) (w 0x1dc40f9477d832e 0x141c3b587651032 0x1b2247dc1d10a0a 0xf644264961889a)))) (q (q (q (w 0x123c25784150802 0x19dc3b7882902b6 0x11b4246847092c7 0x134c27d85b107ba) (w 0xf8c426448d899a 0x259631e87a08b63 0x8940f882110bf6 0x8b40d681b30376)) (q (w 0x1f424b4c15b12cf 0x105c200496b804a 0x7c4431858107c2 0x6540c8815712d6) (w 0x18ec361869f12d2 0x65c4b3415782b6 0x82c4b587ee90c7 0x7b40f981950322))) (q (q (w 0x1b0c34f822912b2 0x55a0f6c15b0c76 0x20a443181ed03a2 0x27c3b587990a3a) (w 0x56c2e384c10ede 0x1e644318960813f 0x130428e85c70ed6 0x7b6262809f0d8e)) (q (w 0x17ec0d881bb12c9 0x82e0f98211044a 0x15fc1ef84431191 0x186408584cf0eba) (w 0x119c31d86c30d3e 0x113411686c9039e 0x18ec361869f12b6 0x73e0aa81590d8e)))))) (q (q (q (q (q (w 0x73c221c81f12c1 0x1dac04f86c703da 0x7b626285c70b1e 0x82e0e8820b0f7d) (w 0x52c1ee848908d9 0x41c30c43dd8afe 0x82c0ac83dd099e 0x8a44ac81950322)) (q (w 0x1b2c0e88819103e 0x169c3cc851d03da 0x27c2e384c10ed6 0x1a3431d86c30d3e) (w 0x16c46a865f0cee 0x41e36086cd098a 0x1e820f6c1bb0361 0xf764b1820b8442))) (q (q (w 0x24040fb84bb071d 0x894364818f0c7e 0x207c11481f3020a 0xf7436581d11032) (w 0x13042a6876b0a3a 0x19dc0ad87430b8e 0x10944624225898e 0x122624787a107bb)) (q (w 0x1ee23f7c48f1082 0x89436387ef0912 0x235432f805b0d82 0x110a244c1070d1a) (w 0x1b1c24486cb03a2 0x16c33b868d044a 0x41c26388d50cbe 0x1dc40f8405b8d82)))) (q (q (q (w 0x141c3b58765045a 0x47439141078a0a 0x19dc04f87ac844b 0x147c38781568887) (w 0x55e0e8871b0a26 0x110e364811d0885 0x41e0cb81070ef9 0x171c3b5858f039d)) (q (w 0x4740ad81d10d96 0x130c33b8443020e 0x73e08e84c0820f 0x172a083c1070d99) (w 0x6b43bc8443823a 0x81c11981bb035b 0x55c46685de8913 0x6ec36381c5082e))) (q (q (w 0x1b24119844d0f42 0x79c1038489032e 0x19dc34681070986 0x41e36688d50cbe) (w 0x1dac08e84c30b8d 0x47404f41578452 0x1b24261844d0d8e 0x1a3433b8157032e)) (q (w 0x41c36688d50cbe 0x1e0c1d2863e813f 0x6c40dd8965020f 0x55e082812d00da) (w 0xf541e9894f1121 0x23ec0ab4489874a 0x25220abc6770fc6 0xbf40ed45138446))))) (q (q (q (q (w 0xf943dc85c308f6 0x16dc22487a1084a 0x247c41a836d06d2 0x1b14247820b0f4e) (w 0x82e04f805b0d42 0xf4a38dc15b0919 0x1dda3bec371096a 0xf4c1b4862d054a)) (q (w 0x74408384b50a42 0x1df435086c50b2e 0x1afa3bbc6cb0cee 0x11bc2d982c106f6) (w 0x16a403a813300c6 0x177c242854b09e2 0x12bc29285270a46 0x22fc2128819038a))) (q (q (w 0x186408383d30442 0x1b0c34f84b50f42 0x165c16381d10c76 0x1df42fd86a10d8a) (w 0x1ddc25f86cb0cee 0x11341f48412896b 0x55425a86c6897f 0x7440ab815b02b2)) (q (w 0x1c6a0abc6cb0cee 0x2240d8874900ce 0x1de42d4813300ea 0x149429185df09ca) (w 0x41c3d08819038a 0x83411981bb0c32 0x17ec0ab82070412 0x7442cb82c70efa)))) (q (q (q (w 0x27c24c820b0d96 0x1a8431d86c50d86 0x235432f86770d1a 0x65c114405b80b6) (w 0x27e1ed847080cf 0x1e9c48f82850005 0x41e0a982008007 0xffa0abc4170e75)) (q (w 0xa3440d420184ba 0xb6441a83d28417 0xb6c3b9425d87aa 0x1d4216cc59704ba) (w 0x8543d044b585b6 0x7143d044e580b6 0x75a272c4e50466 0x29609f80a50a22))) (q (q (w 0x12ca0ebc25f0ff9 0x12c2213c257084e 0x3c48e44f18972 0x123c2e1451182a2) (w 0x16ce3ee86f28a4f 0x17aa31dc6f310e9 0x50c0fe465f80ea 0x21720a1c009001e)) (q (w 0x86a253c2cf094e 0x215a33bc39d0736 0x1cb2361c15b1196 0xd8a38dc8190fca) (w 0xfb424f472d82ca 0xa342f443f187e2 0x24009892c893f 0x125624a84b08e77)))))))) (q (q (q (q (q (q (q (w 0x14ba0a1c5d50285 0xb344ae44b184be 0x100e0ad8402859b 0x3c00480130a69) (w 0x44e08984ce8ea3 0x44a0a1c0130285 0x5b421341118222 0xb9617284ea8227)) (q (w 0x23e2213c475095d 0x7b4119447582b6 0x133e0e2888483db 0x100a3bbc3430941) (w 0x12143bb477d882e 0x10944874777840e 0xbfe2ea82fe8f07 0x80a3d6c2e10c99))) (q (q (w 0x50a3f7c17b01aa 0x65c3f8414382a2 0x8fc14c814c8fe3 0x4c48782fe9037) (w 0x3c004864085ff 0x247c1b146418026 0x19020b2c165084a 0xd5434e46418da6)) (q (w 0x1cee2f2873a9083 0x24a42f781390ba5 0x246409a87508273 0x210642085f690c7) (w 0x181243ac1c5117d 0x1d42f048cb868a 0x23340df81b0919b 0x4d431048d58bc2)))) (q (q (q (w 0x1ee2431c8631232 0x196247dc90f0baa 0x1e9c1428373121e 0x103c2414285923e) (w 0x101c2134373919e 0x4a42048704881f 0x102620883388253 0x12940fc832d0825)) (q (w 0xdcc20780b90252 0x5ac46d40b985ee 0x24488412983a6 0x19820e9c00f02a2) (w 0xa14101847b0172 0x1e9c212840b080e 0xdda05cc48f123e 0xce413c840d111a))) (q (q (w 0x198423d42858666 0xdda196c48f0f4e 0x9e6199833904f2 0x1a3a1b9c4170a6d) (w 0x1ce442d440b9146 0x6fc232440f837e 0x8ca208c41705ae 0x23f41b14427920a)) (q (w 0x207c2f4465990fe 0xc09846618bb6 0x109447d4739842e 0x1ce610b891f0e72) (w 0x1b223a8c6210ea1 0xd1434647a791ce 0xd1430c487f8bee 0x20340ce488d8bde))))) (q (q (q (q (w 0x203603d890a833b 0x5ae46b816b0ff5 0x4ba072c0e50e39 0x1a723fdc8b301d2) (w 0x1f74416462b8c56 0x21a451c2f7022e 0x5bc10248b380b2 0xa0c023416f800e)) (q (w 0x14f2023c0950132 0x4ba467c52b06e6 0x3a446bc12b1166 0x5bc0ff812e91b7) (w 0x1d42f648e781d2 0x62e0c5828691fb 0x49a013c027011d 0x35406f408f81ae))) (q (q (w 0x49e008875a81bf 0x215a143c6eb10f1 0xec44a843bb8776 0x1d6e10f89168763) (w 0xb322bac3b50ae9 0x130c20842cd898a 0x215e09f895a8823 0x24f20b2c21d02c9)) (q (w 0x4fc3ae421d876e 0x78e1f881e2876f 0x49a031c13300c5 0x13142ba4127802a) (w 0xb361da82cc8aeb 0x160a1dac3b90bad 0x131c25343b98926 0x136224804c894f)))) (q (q (q (w 0xc0418782510aa9 0x14a434f429d853a 0x14d2180c2350d6e 0x14c403d80df026a) (w 0x37e072812d0256 0x232298c00f02d5 0x8cc19d88d901aa 0x7ec05581dc811b)) (q (w 0x4e43cb80d50256 0x8cc0e2817b0306 0x2416b801683bb 0x5e3c38013001e) (w 0x6a41de808d1295 0x72408381b083f7 0x4bc290879900da 0x37c06a81050982))) (q (q (w 0x774306888510c6 0x6a411981bb03f6 0x2364431894a81bf 0xef406f8215042e) (w 0x544009853081bf 0xd8c0bd8659020f 0x37c10c87e10466 0x58c33040df8352)) (q (w 0x7760d4845282c7 0x58a0fdc1bf0e91 0x854119817b0a82 0x1c8c1c98573002e) (w 0x23200bc3c90e56 0x2372046c8d9042e 0x1fbc09c4163838a 0x4e2298c2330c1a)))))) (q (q (q (q (q (w 0x5c298c531042e 0x5e0d483bd011a 0x1754083877708f9 0x7743c583930f0e) (w 0x13944848343121e 0x5e06f801702c6 0xef404685311295 0x3c29541078352)) (q (w 0x12741c984170f0e 0x5bc16787230f16 0x41c07281631212 0x6a400b844d011a) (w 0x2e40014017877a 0x8643f082330e72 0x5e1de80df002e 0x1b542f084110db5))) (q (q (w 0x14840878624811b 0x8541df40b9903e 0x3a409788e703fe 0x9e412a801281bf) (w 0xefc05a8163042e 0x37c10981291166 0x4ac0978059063a 0xb43eb40e581d2)) (q (w 0x4ac0978059077e 0xbdc08c402d81d2 0x4bc02c87d71096 0x5ba083c0e90256) (w 0x39408382fb050a 0xb410b821501d2 0xef400b802d0432 0x1d43a440178352)))) (q (q (q (w 0x4a639b83ba81cb 0x9e603a81ff88ca 0x216a208c3a50b85 0x202437141298252) (w 0x65c0df85e88a63 0x5ae1df816a8a83 0xb7c1eb858706e9 0xa6c0fb43bf89be)) (q (w 0x1556468868c8537 0xa922c1c7b3077d 0x21641eb45878c5a 0x5c48286428baf) (w 0x97c36a46598466 0xeea330c32709fe 0x21cc2314737858e 0xf4a39cc43f0976))) (q (q (w 0x1dde1d2875d9122 0xb9c26b83930eb9 0x1f0439c87770c82 0x1d4439185c70b36) (w 0x109c3d088850c76 0x109e11981bb0cb2 0xe64027813d09d5 0xe0c06180c70b82)) (q (w 0x244c087830109ae 0x1dbc2ac834905ce 0x233a027c5c70f82 0x240078013089a) (w 0xe943bb87870896 0x1074243804f0c82 0xd2429b84a107da 0x2464442875109be))))) (q (q (q (q (w 0x24243d086430c76 0x109c1038215042e 0x5ec0e9404f802e 0x8643f0823306c6) (w 0xd241b9404f809e 0x31e16983ba8187 0x4f6371881f0d21 0x105c03a82d30251)) (q (w 0x1a3434e85db0d2e 0xdc03482e28253 0x1f04045808906fa 0x153c2a3804909d2) (w 0x1a3c14682c102d6 0x9c43d98393074a 0x1a342fb83bf0266 0x1a64319868b0d26))) (q (q (w 0xb4c41f85db00ea 0x58c0d485db0c26 0x5c09e81dd0376 0x8cc0bd855b0392) (w 0x2e436b4069842a 0x11dc3c440b9903e 0x1ecc2be88e10b6e 0x2e41d283d507a6)) (q (w 0x53c034881f0d6a 0x156c0e4813d02c6 0x854027823302f6 0x1d343204069802e) (w 0x41408783f90972 0x65c0e485c108fa 0x54448d8751103e 0x1a448788850c86)))) (q (q (q (w 0x178a034c04f002e 0x14c4389886504f2 0x43c36a40b98d82 0x1cdc1eb413d8c46) (w 0xc9c202833b0356 0x1fe431f813d04be 0x14842ac88290a96 0xf643b785cb0982)) (q (w 0x1ecc1d284b90b86 0x5ae09483bf049a 0x156431f84f90279 0x1320e9c76f0a42) (w 0x1e1440782df08f2 0xe9440d838f07aa 0x36419d836f03a6 0x2fc05c816b0eb6))) (q (q (w 0x156c10181c903b2 0x8cc0dd817b0252 0x5c0a7821502c6 0x13c034844d0856) (w 0x95420887868173 0x1cd421e40d987f2 0xc4423e84b70972 0x190c06c85110baa)) (q (w 0x5c03480b9121e 0xd0c348404f809e 0xd2430240698d1a 0x23ac08140b98d8e) (w 0xc3c43540d987ae 0x4a60df85e68207 0x135a0b5c10f0769 0x147c2b0822b0fda))))))) (q (q (q (q (q (q (w 0x221c419886a83a7 0x85439641d985ee 0xc0617b838a84f3 0x24ca188c40d0671) (w 0x28c12b4411837e 0x84e10988da8147 0x3a409581050b81 0x13a213c91b032e)) (q (w 0x41a06fc00101be 0xb4027416f82de 0x8540b744778002 0x402780df08ee) (w 0x5be1ed84b081bf 0x246c48483db0aed 0xa1c0e0863b0f42 0x37c22780df0466))) (q (q (w 0x9543fa8166850f 0x16640a8812d07f2 0xf9411981c1036a 0x37c143844f10a6) (w 0x2424061892e82cf 0x85c10a89190f42 0x190a061c167040e 0x59e3d089090686)) (q (w 0x8ca034c0690d39 0xb3c24e41b58382 0x1b6a23bc723050f 0x105c23b4479872a) (w 0x237c321892f1212 0x54c3e8447781be 0x85c19b820304b2 0x6342ea40dd81ba)))) (q (q (q (w 0x8f413d827d1106 0xccc0fa81f904de 0x1e3c09287050fba 0xed20fac41b05ee) (w 0x43c1ca885d0ece 0x1dbc41480dc83f3 0x24bc48483551232 0x11dc19d88df0c86)) (q (w 0x23e206ec0df0186 0xd8c48d863b02a6 0xe941d583028407 0xcdc19783d301c6) (w 0x14bc29b82590676 0x18ec10183db040e 0x1dbc41484171236 0xdcc103802c81c7))) (q (q (w 0x19040b587508407 0xcec1e981f50726 0x1d0c24880e30406 0x24bc48d88851212) (w 0x30c22783e511be 0x6e2061c0dd01be 0x13c10987fb084e 0x30c13c844d0002)) (q (w 0xbec204820481bb 0x13c06e80e9020e 0x30c22880c30002 0x30e16783ba809f) (w 0x23a206ec2f308fd 0x37e181824d061a 0x1e0204fc2e7013d 0x2cc0bf40df81be))))) (q (q (q (q (w 0x5fe189886a81c7 0x16da0dcc2eb05c9 0xe3a0fac24b0892 0x124c06e4203852e) (w 0x8161af893a81bb 0xcba109c2970715 0xa9210bc241047a 0x80a13cc251055a)) (q (w 0x84c4284203822e 0x214414c838a8427 0x20cc159889084f7 0x1f94238427d86be) (w 0x1bdc35e8256852f 0x1c72156c35f06ba 0xbdc44342e581ce 0xd5c3c384291066))) (q (q (w 0x94417a885085d7 0xc0e070849685eb 0x4ba0cdc1170335 0x19ba075c51701d6) (w 0x34c097440981ce 0x90400a873c884f 0x1ed440c44778486 0xac19b448783de)) (q (w 0x4743244497805e 0x43c29d44b1876a 0xdf225bc28d023a 0x65c03384330f52) (w 0x16342b0851f051a 0x125c04344c1823a 0x4740ad850889d3 0x47446386e289d7)))) (q (q (q (w 0x28e3ee80a289f3 0x76a284c2db07ad 0x40c460451f85f6 0x40ad88d505b6) (w 0x1b5436983d7089e 0x2bc2df4103823a 0x14c649d883a8a5f 0x156e23d851f08f9)) (q (w 0x20f445f4561868e 0xc3c39445778442 0x4742ce458d90d6 0x16fe02781da8b33) (w 0x22fa2b6c56d0c99 0xe4c3c545cb8382 0x226c09545d58676 0x4743a980d70eea))) (q (q (w 0x1e2a31fc5c70f82 0x87c0da46498676 0x193426b8624836b 0x3a439e4659823a) (w 0x1962337c3030666 0x196608e85c70f82 0x47436788a10791 0x1b8c0b5861c8d1b)) (q (w 0x964385861c8e3b 0xb841da832f021e 0x1d0c32c87c10a9a 0x1ca608e828d0b8e) (w 0xccc39e80af0905 0x11ae125846a8e5b 0x151608e85450c39 0xd2c430841908c9)))))) (q (q (q (q (q (w 0xb34167878b082e 0x18a430f86150c46 0x15cc2cd849109ae 0xb3608e87230e86) (w 0x130c23e82fb0b7d 0x1dcc1f987dd0dee 0x1ca43714419823a 0x103433745bf8f8a)) (q (w 0x4e42ce4615865e 0x4743e285bf059e 0x1b3c09c868c8b3b 0xcdc06b84e30b3a) (w 0x76c23e840d0292 0xc3c1d782b10572 0x13c1c981610c2a 0x167608e83030f8a))) (q (q (w 0x16741f281db08f9 0x4743e2804f0606 0x65c2c8459d8832 0x178446684108b23) (w 0x104608e86590dae 0x1b6a2dfc4c30e01 0x16fc2c886158986 0x22641ec80010822)) (q (w 0xcbc0ed82e108fa 0x1734460827701d2 0x93c126830307ae 0x147c23d40e9823a) (w 0x104622883e51132 0x11aa051c0a307c9 0x3a61c9859d01d2 0x1cb228fc06d0ea5)))) (q (q (q (w 0x12e407440a38146 0x10641fc825681d3 0x55a20cc3ab075a 0x4f431485d3037e) (w 0x1d0c248837f09ae 0x56c3334157823a 0x19e436a8103082e 0x1e6c2b541038db6)) (q (w 0x17b447e84d7037e 0x55c26186291262 0x12e423e83d90206 0x230413b832f05c2) (w 0x41eb81db058e 0xe4c181844d089e 0x3a420c824f0756 0x130c37e4103823a))) (q (q (w 0x1f14166854482af 0x2343a088d4859b 0x35c27187c6811b 0x1b540ad808d0b9a) (w 0xae416686cf0cf2 0xc3c1d7829f0562 0x113443582e105f6 0x10ac1c9810308d6)) (q (w 0x474074844f0002 0x130c16985ec811b 0x23420d810681d3 0x6244878560811b) (w 0x1dca046c08d091e 0x1eb4377410386ba 0x1f0438e41078fba 0xe4c08385c70206))))) (q (q (q (q (w 0xd7420c4107823a 0xb343e28106859b 0xf641004107811a 0x16d4414847b03c6) (w 0x1c8c3b78485060e 0x1c4c14f82e110fa 0x11341d785450dc2 0xc4c19d84670726)) (q (w 0xb343e286a70dce 0x41e08e808d020e 0x4ac17d831101c5 0x18fc0f1c0d70b9a) (w 0xddc08e83bd0f8a 0x234189839308d6 0x1b3a083c107077a 0x41c36981030baa))) (q (q (w 0x11441f24107811a 0x411581c90f72 0x14ec2b5819709ba 0x1874490810f076a) (w 0x80608e835f0dc6 0x74a166c4c10ae5 0x15cc1668625021e 0x4742cf41d3823a)) (q (w 0x74e0e982cd898e 0x8641f2832d02d1 0xc1e247841108a2 0x2188c3dd07c9) (w 0xe4c10081d3060e 0x234083848f0676 0x1e2c36741d3823a 0xd7c19d839303a6)))) (w 0x8ca0e9c107011a 0x1e2c32182210006 0xe4c226835f0676 0x2360e9808d020e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,1121529913314574513),(4,15302197383),(7,15302197387),(9,15302197395),(11,824229107063308335),(12,100953275899619970961358928),(15,8296332500252484392701897606357010),(19,114910240563337),(22,14429913271),(24,75264598451605360051028162),(25,14564376775),(26,136905572950073),(31,9187505488733838868674),(32,7822338328240803946633),(35,53198934853679317580349574),(37,61146942240142593863819813062277922882),(38,1058470171004977307),(39,136351723815006),(42,792727552393306248),(43,13691871373),(45,14362787926),(49,386577386038278509654456906192164514570246),(51,1414189110826254383),(52,1117015867252219962),(70,8966113035201688387643),(71,118207634554904),(79,111829881547431942942285874),(80,1094498417932353582),(81,4929204954915668785008088809226422),(82,282270278373146871828672757766),(84,972894080093855880),(88,8929206035155875692742),(92,8486466127797655748697),(97,1504258906900848654),(99,1504258906229186574),(108,557138306461838821665126088838),(110,133605092925618),(111,73148498570861897797746822),(113,133605830647955),(114,11142315338119512449041),(116,136349106577489),(117,963870386017124486),(120,82209907469565501607387150),(128,101166412406919),(129,8412728729038313152706),(132,85837127803393394184757267),(136,122407096840672632358789126),(137,616563661211435405371583692969),(142,95),(146,1094495120471548039),(147,13087727702),(148,1035907085977919535),(152,16711549081),(156,83572548182049),(158,1035947767908229147),(161,125356675096744),(162,873792345753075846),(163,873796744135131270),(164,124804368777350),(165,14905419600110310195234),(166,873791246241448070),(168,1597608),(171,136354877939814),(176,127008090284167),(177,12282306705),(178,136904701305001),(179,1117015867252867161),(180,9187577528183787217046),(181,12765628834750780629021),(182,136904634466517),(183,13208413755560050876503),(184,55012618834602977764950150),(187,112443752355270242096283730),(190,833262149740863630),(191,69521389057112789134934210),(196,136905573990569),(197,128103306305670),(205,129207382007947),(206,1425579),(207,128654538793098),(208,15704875146),(209,118207567044679),(214,576487143736950822),(218,11745435801),(219,15101264077),(220,19109680895795185690677187267669344262),(231,3539072),(234,12322888963682014994439),(235,13208332681419566800943),(236,4929207435027467398317500863676610),(237,12215279762),(238,15705358383),(239,75264266374178837206991042),(241,1094501717675532441),(244,466993),(246,1360188245690073102),(247,11437499272096421175318),(250,9003069579242119995586),(251,1090000867967975594),(252,3948040130969437732893),(253,11142315338119445094414),(255,38689463614354060921405454),(257,120960977576075),(258,136904567431383),(261,13355929156955450859567),(265,1053963273782313099),(267,14497276099),(269,15052993570294320398402),(270,100953940049925980071526414),(274,3383424),(290,14794739153262386675778),(302,9187505493132220842129),(305,7969948304130478252185),(306,1630361895557636173),(310,117661167575174),(311,126457260597382),(316,8929291605748087439565),(317,990912328639283339),(318,599231896087867831312895844546),(322,614091710252494891654266945686),(323,1855549573910241368),(325,247615514129579596624601300998),(329,576514084926357536),(331,1418697111117643826),(333,73148720008353628869181578),(334,73148646149317537614151818),(337,1504253958830006342),(338,8929215044004330766538),(339,124523344331401877609070604),(341,1504313882884972631),(342,8302012232500166361208),(346,792713258540810376),(349,15101263953),(356,454634856505791657618867499522093308493890),(358,193520556802136),(364,1121521666641903761),(369,2028466291749516060052333485178886),(370,14429593735),(372,136904701575337),(373,5030619481534273300991074023047362),(374,916177787583101432530488442964),(375,12470512453668838203410),(378,1094503367077224661),(383,1094500068408082600),(384,1094495670428688586),(385,133605160050835),(387,75264598442592662969663663),(392,1121530463339176105),(395,6789199049178161004692),(396,1121520015294005401),(397,14832279698),(406,9187573047676252913815),(410,972895731106103367),(415,1026942225639678146),(419,136905573990583),(423,4722888963654916227154),(428,599231896087867832412541731028),(433,133053256491174),(441,4722911475055714828344),(451,133055739748507),(463,1026944424595751106),(464,8412728729038447247554),(472,12765583798204147130397),(473,14942313105852063088706),(474,1558304301117038618),(475,2028404386284037923462673126735878),(476,1094503367412719820),(477,1504258906229702670),(479,9150598488137263153296),(481,4722884453457749278807),(483,70730203876443622646169647),(484,4722803383716721393696),(495,194621209362531),(496,194621209395299),(498,15705358563),(499,16242229475),(500,16242262243),(501,29922832695026112912244742),(504,1693423836756484184),(513,13208337187767973240879),(516,14497276039),(517,123159932805178),(519,576517933216686097),(528,13282196222757367775272),(531,10268819591),(532,614091408168631960482851913922),(545,3473536),(547,4722789871818260496410),(549,15906717900),(560,486445940870938656),(565,123160135155913),(570,108203104088588605979025455),(571,16309051574),(572,9150566911255912357917),(579,4243016880121228509206),(580,74962330067183109051793561),(581,1675403390463148084),(582,503637843795665278203456558679590902759458),(584,3514715),(586,136903694917816),(587,118761685377159),(589,12215189558),(590,1855549573910167632),(591,1053921483749416976),(592,4722911482202540408888),(593,134156123865297),(595,468427693734887456),(600,576519582350270490),(602,123708548259985),(603,3948017612971300962333),(607,1089998668676251814),(612,14351864145614343323654),(613,1008926723457204320),(614,14315123789751604543522),(615,11879456826),(616,15089733908562725388294),(617,15089887040847405711394),(618,3947868970543292301326),(619,104575551798932480008347677),(620,3481969),(621,2810167),(622,3547451),(623,1117016417008984216),(626,14362484822),(627,3514641),(628,7969961809429587419274),(629,4722830383870988599310),(630,2892057),(631,3514649),(632,136904030486712),(633,3547421),(634,14647165183078376472610),(635,14794739135668052885538),(636,70730425165314363635752986),(637,3187043),(638,11745312907),(639,12618090910408166268950),(640,995414277253963912),(641,70730573153664647000817858),(644,123709555286161),(646,38689463510749826800467982),(647,118211527385238),(648,15302221992),(649,136905574064281),(651,1204366),(654,3547447),(655,14429659151),(656,576512433309761562),(659,9187573047676253159636),(660,12618090910408166268998),(661,1035908187906162790),(662,1089990971021205705),(663,12416606359),(664,1121530463070650568),(665,1089951383434608754),(666,80273610948636),(667,4722911475605470642232),(668,11812544649),(670,1116972981198831736),(671,616567287988934789903635005634),(672,8633724777281293246507),(673,1053922586415644778),(676,2810191),(677,3481935),(678,3514703),(680,3187027),(681,75264635345095707097440450),(682,1117010365533331514),(683,2842967),(684,3449175),(685,1099011914909540534),(686,3514711),(688,9187577560622266253527),(689,2332704912893443004169322554933273),(690,1013428126947156118),(692,12013715603),(694,73753441131996094210474075),(695,15101288656),(696,1859759),(698,1585333595798052896),(699,16711876777),(700,136355885244595),(702,15906717905),(705,9150598491436737560720),(706,133606502310101),(707,599231895903395886976105873617),(710,569521335145023207765188346050),(711,3416427),(715,1121521666642018498),(716,576514084792041504),(720,436899747296002062),(721,9150404798711757217846),(723,3416435),(724,3449203),(728,1121529913650503862),(729,15369650290),(731,9003074082841747325122),(732,12322906983029065572432),(733,1562800753113382926),(734,1414180314733232157),(735,136355146375274),(736,576512433309696026),(737,9003105606939157643476),(738,1504258906900848714),(739,27918336094),(740,1728659),(741,16711540905),(742,14630961298),(743,16617195862012337758505627821839409158),(747,8412728721890614984857),(760,684627416971264024),(774,101166748074128),(775,783709904556113953),(778,136354072633434),(789,9150593950445526794272),(790,1026940026280878283),(792,819735405792378934),(794,80273610948666),(796,1558304301049856026),(797,16241721458),(798,11812544665),(800,14631108698),(801,15033761888),(802,1228939),(804,14563418204),(806,576519582350270546),(808,1666466560019808338),(810,221199),(814,68917073748282960992985282),(815,1089950282311655439),(816,846820508149126330986011484182),(818,1630361895557619754),(820,11342651537),(821,7674741834561635860620),(827,123314123386407213708361757),(865,255044061059643067450268180494),(872,12416393270),(898,1094495120471548102),(899,1008901983707070513),(900,1639370194860736556),(901,183624952004678),(902,8412701701392093954202),(903,3383655),(904,15975362285431414972430),(905,1117019166458323040),(906,9150621011629736509529),(907,79168729915439),(908,1950085030084952078),(909,35063091929836598069747738),(911,299612622926008835875686055961),(912,1693419988130259032),(914,38690090808156164995727385),(915,981904030208516242),(917,4722803383716452892704),(919,3481959),(920,38689869460746878073749542),(921,8265109701964690702432),(922,1026944424864284875),(925,11275468816),(926,1094498968359321746),(927,11142297321521979711530),(929,28723642462),(930,4722789852024635015190),(931,1040450275608043655),(932,11142315338119512449038),(933,38689611192819047526432838),(934,8412728728488691384474),(935,136905506832562),(936,1376284),(937,14429659278),(938,14429667481),(939,14698602643),(940,84672663699510),(941,123709555024025),(943,3514721),(944,125909182128248),(945,28412708573288342992797710),(946,3449143),(948,15369437304),(949,3416379),(950,1008886590141939808),(951,28186771550),(952,221207),(953,1026944424931295426),(954,1035946125889290383),(956,3481903),(957,1878064824006098994),(958,13208413748961638539311),(959,64080595611984007657504902),(960,1035946125889290374),(961,136904835916003),(962,14765744323),(963,1876188),(964,8302021240798932779202),(965,6510313560),(966,134155184251085),(967,1094498968963571890),(968,1507377),(969,38689205292379185883955232),(970,38689426680315922522431502),(972,3547439),(974,1026942225773822146),(975,9150593984536427307062),(976,14362673238),(977,14315123807345938333762),(978,14698094739),(979,8634085150470546735193),(981,16309330098),(982,950329897300754523),(983,96217603424395),(984,14430003350),(985,15101296841),(987,2176963526167573512214),(988,136905506963634),(989,8966135553749580955794),(990,3383631),(991,11437499272096421175334),(992,3416411),(993,136905507012824),(994,16644833409),(995,981902926401323098),(996,123707340300424),(997,14228349077),(998,8486484121853924925523),(999,8929260079443331440723),(1000,1612355193964904486),(1001,15101288649),(1002,1053965464549842987),(1004,14832328853),(1005,8634085096041432768608),(1007,14429569159),(1008,16711983288),(1009,2176968032516785356826),(1011,1360113478899384337),(1012,8486484158686758821927),(1013,11142297321521979711502),(1016,3947868971642804027406),(1017,11142315338119445266446),(1019,963870386017198219),(1022,13208332681418425950255),(1023,1089992620221554834),(1024,1661854653933207566),(1025,13872528070709252653112),(1026,1666466560019808306),(1027,15839494261),(1029,13651108582383788974135),(1030,14698029195),(1032,15705268371),(1033,8486511180284925698087),(1034,3481963),(1035,9150675061427435962580),(1036,1414193508872806426),(1038,8264830478787793731680),(1039,4722848419710780194863),(1040,73450656243286815922471066),(1041,14698438810),(1042,15839469781),(1043,1094495120404332698),(1044,3449191),(1045,13651113095330943262770),(1046,8966144560948835467414),(1047,120410617782426),(1048,14161461427),(1049,8412728726839155589314),(1050,9187505493132019597506),(1051,136905507045596),(1052,136903694680169),(1056,1116976276981882938),(1057,1094495120471548054),(1058,129207314784410),(1059,1121530462063894697),(1060,123709823754385),(1062,136905506963638),(1063,1099011915513651410),(1064,1053963273782313164),(1066,14631002247),(1067,247607957310063223079140941863),(1068,8412728726838417309849),(1069,1657395038596235281),(1070,193520556802080),(1071,119858445598864),(1072,202317388120161),(1073,92369178075169),(1074,123154966773841),(1075,183624952004622),(1076,4722789853673566847002),(1077,8486475169637500256450),(1078,38690090763120168722120729),(1079,118761685926023),(1080,1441849),(1082,16711491729),(1083,1950088878576943126),(1085,1089968428347965554),(1086,544999333499224152),(1087,963853889651286074),(1088,188431),(1090,1376314),(1091,1058469622188753101),(1092,118761685926041),(1093,118761685459027),(1094,963853889651286044),(1095,11745280135),(1096,1117025764334338265),(1097,11745304711),(1098,118761684885575),(1099,83569393745953),(1100,1099011912761753775),(1102,1116976276981882908),(1103,118761685459015),(1104,9150566928848098377817),(1105,1094495120403906699),(1106,1504261105521393734),(1107,827014675118119710667733123086),(1108,1053944029375701134),(1109,8966153565944704819334),(1110,55919534564749182701256838),(1111,136904499994759),(1112,71637267540893617756922050),(1114,8486321992267675230262),(1115,792713258272358535),(1116,129204830912566),(1117,819734300642893839),(1118,13087678639),(1119,16711549097),(1120,8412728724089973784721),(1121,1896078671618916402),(1122,136905574121699),(1124,13355929156955920621615),(1125,8486186877131357364311),(1126,981863889644150799),(1128,1116976276444995642),(1129,9150548930945954291766),(1131,95667579125894),(1132,1117015867252736089),(1135,12282355881),(1136,14295900304),(1137,972895727415115923),(1138,8597218685024632193218),(1142,136904902647914),(1143,100067437584438),(1144,8412728725739174199490),(1145,84122774093878),(1146,10268844167),(1147,38689205319406831364472861),(1148,13208386729564038815782),(1149,136905506980008),(1150,1116971880478531599),(1151,136903225057464),(1153,11745280145),(1155,1117025763930816617),(1156,16644374648),(1158,14698274955),(1159,1859752),(1162,1612345298024849446),(1164,11275534360),(1165,15704850538),(1167,136905507012792),(1168,1008926170479853643),(1169,1053942371987087403),(1170,4464548966684787605536),(1171,5387097863744826122273),(1173,4464548966684519170080),(1175,15436415078),(1178,1094495120404390089),(1179,11437247068317056942099),(1180,1008885487811026959),(1181,16711983320),(1183,8634112112688173015079),(1184,747786514375139103323181146126),(1185,9150688561780017922200),(1186,13208413748962376736815),(1187,11745312913),(1189,576514084926324768),(1190,1491123),(1193,8412728728487013326993),(1194,4722884448507799199770),(1195,65894353195201192243945618),(1199,1360165705768886310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261231,get4 s2261231 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261231 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc74046812708ed 0x179c0ad85d8811b 0x193419d888a820f 0x1a4434c862b0792) (w 0xb8419a4127823a 0x5fe187817e83a7 0xb02100c4c30c99 0x176c00080750576)) (q (w 0x80434e430f823a 0x152c284830f060e 0xb84146837d0ace 0x1a3c1c980a30d32) (w 0x40c3b983ab075a 0x216a051c11d0d2a 0x1c5c26184171002 0x2342ed80750d3a))) (q (q (w 0x80608e844f0002 0x123c4268847121d 0x113434b815b0402 0x28c22785090002) (w 0x19c434a87730206 0x15b2051c11d011a 0x17da100c69907ca 0x1a3c093813503c6)) (q (w 0x184c348869d098a 0x1c0688780824f 0x1eb4435873d06ee 0xe4c09383e502fe) (w 0x1a74262868f0d32 0x28c235808d0d22 0x12b42038560824f 0x1b4267809883c7)))) (q (q (q (w 0xcfc2d083c70572 0x8040f1833b007e 0x1a541c983070002 0x123c3478699051a) (w 0x49c08e808d098e 0x49e04680a30d22 0x221411981870139 0x1d4a0f1c1bb0e2e)) (q (w 0x16942fb879912be 0x78c2538465026a 0xae40ad8417059e 0x113c1d780010562) (w 0x1a74262839302fe 0x1a5c309846b0d22 0x49c08e808d089a 0x5fe04680a30ce2))) (q (q (w 0x13d408680bb0245 0x57c2c985950992 0x118420081a70e12 0x88448f8415094e) (w 0x13cc387810902e6 0x15ec2b9890f026a 0xfc1e285f7053e 0x184c298833b06ce)) (q (w 0x18cc34a839308d6 0x123c34486930d1e 0xb3c263869707b2 0x21342d8811d0d22) (w 0x28c093842b02fe 0x1dba051c08d0ce2 0xcec44440bb823a 0xb4c03a850c8213))))) (q (q (q (q (w 0x49e08e82928247 0x111a0afc2250ae5 0x604001417f823a 0xa342dd837c8303) (w 0x130c02741e3823a 0x234051811d0d3a 0xcb422783e48403 0x5c000816908a2)) (q (w 0xd1c0818691098e 0x80424786950432 0x5e08e808d0146 0x90c12084b908f5) (w 0x4741914017802e 0x28e08e83cc811b 0xf2a0b4c11d0701 0x4741e24201823a))) (q (q (w 0xae608e83268527 0xc92183c11d0651 0x4741c1430f823a 0xb0608e82c08647) (w 0xafa161c11d0585 0x47416242bf823a 0xc9608e83c8858b 0x1d12193c11d0e3d)) (q (w 0x4744364329823a 0xcbe08e84a0865b 0x1d0a19ac11d0b8d 0x47400f4347823a) (w 0xdde08e8868803f 0xa8a0eac11d03a9 0x47400c42a3823a 0xb2608e82c88033)))) (q (q (q (w 0x1caa000c11d0001 0x47426b437d823a 0xe0608e873086ff 0x21f21a7c11d069d) (w 0x4744534383823a 0xf1e08e8762878b 0x24aa1e4c11d0a41 0x47449243cb823a)) (q (w 0xf7608e881e879b 0x1e52208c11d11ed 0x4743614419823a 0x111e08e85c08837) (w 0xdca230c11d12a9 0x4742074373823a 0x128608e8660881f 0x13a253c11d0a6d))) (q (q (w 0x4744a5404f823a 0x1bc03982e2823b 0xa342dc82c50596 0x434052406f84be) (w 0x29608784d480e7 0x1b22086c55d0571 0x1afa10ec28d043a 0xf42165c6d50776)) (q (w 0xe9429643d189e2 0x135e12c82c28983 0x138e1468197078d 0x14ca278c2cf0145) (w 0xa4a27ac07f00f6 0x57e262834302be 0x131606980cf0a65 0x4c4163815f0e05)))))) (q (q (q (q (q (w 0x71431d40998132 0x14c1ca80990a1b 0x1b2c406812d0db2 0x17ac06b84c500f6) (w 0x189c09a81370c12 0x131610f863a8133 0x3fa290c0990255 0x1b641ca84c50c92)) (q (w 0x17ac27a80ab022a 0x14840978627026e 0x4d431340998132 0x1ca04cc0990c12) (w 0x9841458169021e 0x12440f082b9061e 0xcb41a3832f0aba 0x1b6434282110192))) (q (q (w 0x1c0c02782710d96 0xe4c3b98103074a 0xf5c1ea85970676 0x1adc37886b90de6) (w 0x182404c86e50c9e 0x111415340738c4e 0xbbc032828f0732 0x154426484f7048a)) (q (w 0x16ac2d68261014e 0x78424582b9061e 0xcbc2ae841f083a 0xcb41a38225094e) (w 0x1b2c34282110192 0xda41ab8703009e 0xc141d583d30676 0x1bcc03982c71182)))) (q (q (q (w 0x193c35b86f10d72 0x4cc2f580990dca 0x1c0a032c6090c4e 0x1ae437984c305b2) (w 0x17ac03280990dca 0x19630486270266 0x111c3cc88570361 0x197c039c1cf0792)) (q (w 0x362053c6b70de2 0x19b206cc0ff01a6 0x21ec08781c5014e 0x189c36c869b0c76) (w 0x1bcc38184c30912 0x131411981bb0d72 0x1a1406780990dca 0x36206ac06501aa))) (q (q (w 0x1d6c280831b0126 0x3541b883d307ae 0x1942628233019e 0x1402049c0990dca) (w 0xf4c1eb875b004e 0x60c3e580fc819f 0x4ac067836b0c76 0x13141198093025e)) (q (w 0x19603280990dca 0xdda049c2b303ed 0x135c1984099832e 0x356173817e819f) (w 0x8b206cc2e70645 0x23041ea40ff834a 0x7de20383e4834b 0xe7a147c10f0e35))))) (q (q (q (q (w 0x1d41e342a78a12 0xc1610b86a085df 0x110a18dc2e7060d 0x1574183433189b2) (w 0x87610e82c0873f 0x110a203c77b0669 0x4dc30c44458a96 0x135e27285df0d82)) (q (w 0x1f242fd81330c31 0x60c26b84e50bbe 0x16c3d082150466 0x136640a844289af) (w 0x1dca100c2d70401 0x95a25ac953096a 0x139642482f50f66 0x18e227ac211065d))) (q (q (w 0x19e434184f785ce 0x6cc2a087168a43 0xd0410d45338362 0x40c448421b867a) (w 0x130c40186808a6f 0x11142dc453b8d0e 0x151608781688a83 0x97c086c10d068d)) (q (w 0x159e04287de8ac3 0x10ca175c35d05d5 0x21dc0e7443389b2 0x75a2b6c15b09b3) (w 0x7441bb457b8e5e 0x8ec21686b286ef 0x144035442d846e 0x13c2028c09b013a)))) (q (q (q (w 0xdbc214406b9082 0xb3c193409b86d6 0xc9e2d4846c813b 0xc6a1b7c7db0dc1) (w 0xabc02b431b84be 0x24e154809280af 0x1b5a157c33108c9 0x11bc17386d91056)) (q (w 0x11b604982dc8663 0x2192237c3690929 0x183c3314495859e 0x164e0e182328b23) (w 0x126410c87690285 0x5ec0c083628287 0x165616982c286c7 0xd142cec0c90571))) (q (q (w 0x8cc0bd860c868b 0x168626189088b3f 0xd0c051416382c6 0x16ae069814c8b4b) (w 0x15bc18a827d06b1 0x4040a6435987a6 0x23d440685428b63 0xd5c15645bb8f4a)) (q (w 0x1706247847a855b 0x80a1dcc2510771 0x131c10042038746 0xe8e26384f08403) (w 0x9e20fac25303e9 0x85c4354279856e 0x13c610b88e4856f 0x26a026c2950099))))))) (q (q (q (q (q (q (w 0x8e40dc409b86e2 0x163610b858c8373 0xdca0fac24903e9 0x131c08e43738986) (w 0xbae1af82ea823b 0x2213ec3cf04f9 0x9ac0a445c7843e 0x228c4168339022a)) (q (w 0x22c41c745d585ee 0x187229bc3a50a6e 0x1f1402745df821e 0x17b2307c3a50bf7) (w 0x15e40fe46198986 0x85446f84bd0b3e 0x23842d082b30f12 0xf4c3d9816305be))) (q (q (w 0x17ec3c2804f0ade 0xe5c1d941fd8c1e 0x87416543998732 0x446f85a0843b) (w 0x13c0b1861900ea 0x15e626186288597 0x18a2cfc4c30d39 0x1e6427981b102ba)) (q (w 0xeec3d9854f0726 0x1f2436683bf0c16 0x15e40878619005a 0x11340ab818302e6) (w 0x3a42cf84e30b7e 0x8cc0dd85fb02c6 0x237c00082cb042a 0x1aec02781fd0c2a)))) (q (q (q (w 0x13c26186f50ca6 0xd8a016c04f0b42 0xb2027c02d0432 0x50c016406382ca) (w 0x50c031804e8287 0xb601682190466 0x13e2f187070fcd 0x1f3a031c445018d)) (q (w 0x50e20385a70662 0x21920aec11d0dcd 0x2720b1c2c110ce 0x97c046409d8422) (w 0xe3c3ff839082cb 0x7cc26d830683fb 0x10e02180a8842b 0x1812054c02d00b5))) (q (q (w 0x59418786810192 0xb2e170830e8433 0x51c05681490905 0x21bc14c8333071a) (w 0xb220a3c30105ee 0xa6615f82a1046e 0x2ce05a80b30e9d 0x1dca0ffc41703fd)) (q (w 0x53c10f88590086 0x14ea021c3ad0756 0x81c01686d111a6 0x1d40df841a8543) (w 0xd8e05886ca8663 0xb021c8c02d0d09 0x185c3b944db851a 0x1a2c3b944f38c42))))) (q (q (q (q (w 0x19a40a8453b8d2a 0x71402080508a9f 0x14624781888083 0xe0a0c4c197088d) (w 0x1dac40c4383890a 0x183e02888fa8bf7 0x1b5c35f816f0da9 0x155c1bf462b8db6)) (q (w 0x5a2abc2e709fe 0x1c4554633904e 0x18fe06485608c73 0x13ae0ca807709d5) (w 0x222327c0cb126d 0x139c3af82010242 0x24ec47d408985ae 0xd6c199405180a2))) (q (q (w 0xf6c34b412185e6 0x22d434142018d32 0xbce1a1837c85af 0xd6e1e48857088d) (w 0x1b820a1c1430669 0x169636386fd0b4a 0x14d2329c55d061d 0x1e0c4624659901a)) (q (w 0x149c0fa83e50cc3 0x149e41a8369091e 0x199e07380e10a79 0x20b42ea81150f75) (w 0x76c25c847e8bab 0xb4c03a84da8cdf 0x1a861af83d68d1b 0x52235fc0750bd1)))) (q (q (q (w 0x20bc07380e1022e 0x17561f982f70baa 0x18d2360c8cb0dc1 0x1b0e09684fd010a) (w 0x19ec2ff87250dcd 0x17ac19886ca8d9b 0x15dc0e282c704fa 0x1ae437988bf0b2e)) (q (w 0x1a14336844d0df6 0x1d6a384c63b005a 0x71432f470f86e2 0x8843c888bf09aa) (w 0x1bfc313863b021e 0x19b434d86d90e12 0x131c37284c30e06 0x81c1ad81f08e13))) (q (q (w 0x1cc0dd871b8466 0x217a039c1cf0a3a 0x43c32f8073017e 0x1a1437886b70c4e) (w 0x1c2436c869b005a 0x3141db471d8cda 0x18ec26281730c12 0xb434286f10d6e)) (q (w 0x111c1e481950322 0x189c087850d0466 0x1c6a286c6d90d36 0x1c0a38dc1cf0a3a) (w 0x83410786090632 0x6441db81f1040e 0x1ae422383c906b6 0xb434281cf0a3a)))))) (q (q (q (q (q (w 0x1e403b86b70de2 0x1bc435b850d00e6 0x189c087802d0d0a 0x19b438e86d90d36) (w 0x1044313420f8e12 0x1b9403282cf0633 0x83e36c8709041e 0x17ac32f8089014d)) (q (w 0x189c0dd863b038a 0xb434284c50466 0x1a6c3368065098e 0x1c0c2bb863a8113) (w 0xcec044860906aa 0x131c1a3806506fa 0xd842c34089859e 0xf544a983d311c2))) (q (q (w 0x29e1d286f30d72 0x71438184c30e35 0x18ec16f88350192 0x41413e82790d96) (w 0x1ecc3a683d3097a 0x1adc1d283590ade 0x1a1435c86f30de2 0x29c304869b005a)) (q (w 0x19b410780890dca 0x29e273808a8113 0x7c2107c44f0111 0xd242ce44c58422) (w 0x2240e0863a8a1b 0x161c45f863a8b0f 0xdee1bd82be8b3b 0xc6603284c70631)))) (q (q (q (w 0xa241c582f1102d 0x1c2a178c43f0de6 0x241c43082f1113e 0x110c2a582250b36) (w 0x1b642cc83930676 0x18241a186cb0632 0x131c1be870306aa 0x1674044845100ca)) (q (w 0x11440444065859e 0xcec1b987028113 0x1dcc31d83d3117e 0x22437d86b90de6) (w 0x1943728233040e 0xc6631f86ca85e3 0xd8a178c58705e1 0x22437d86d90b72))) (q (q (w 0x93437f87d306c7 0x9fc16383470a9a 0x19437282f104ee 0x23c419d83188b0f) (w 0x182404486fb07ae 0x194372824b0bae 0xbc42c386f30d72 0x165c26187028113)) (q (w 0x19437286b90de6 0xed4087869a8633 0x1b641b185470f82 0x1ecc1c983a50c4e) (w 0xc64163827f04ee 0x1bfc178824d0112 0x19610780650dca 0xe42044c2890a7d))))) (q (q (q (q (w 0x115c0d6406580ca 0x83e221872f11f2 0x17440ad81bf0245 0x113c42485f50142) (w 0xd740ec8017005a 0x130c30185f91066 0x18141af860b082e 0x17e430184288143)) (q (w 0xd7c1ab835d0142 0xbdc38640a1889a 0x48e1ae835f0a6e 0x41422881890be5) (w 0x2842fb86070246 0x182c26186030bf2 0x6fc271412386be 0x11442f9807505a6))) (q (q (w 0x17f42fb80a10c0e 0x20cc42485d10246 0xd7430185f90ee6 0x9fe22880008247) (w 0xcec1c1802d0ab5 0xf94302835f0c16 0xf52050c0a10246 0x17e41ae877304fa)) (q (w 0xf4c050c0a10c06 0xbc622288a48247 0xe8218cc44d0c0d 0xf4c1b1c017126a) (w 0xe0e05085f90c06 0xac615884c105bd 0x48c15885090ee5 0x2842fc86030706)))) (q (q (q (w 0xa4a091c0a107ae 0x1e3c032437b86f6 0xb943ab85f08707 0xe462ff8139101a) (w 0xb1c0dd84c7055d 0x10540c58097012a 0x181c26382f0812f 0x99c33582c708da)) (q (w 0x62e2ff84bf04b2 0x146c24883b50631 0xe540c5815303e6 0x17d403281d10bfe) (w 0x131c2b6418b805a 0xb42fa844f0be6 0x15ac26e85bc84cf 0xe541338607076a))) (q (q (w 0x181401685f503a2 0x2fc02f81050316 0x19404b85f7025e 0xb9403d812d00a6) (w 0x251430540978bfe 0xf642b8874f0be6 0x20a4170873d03b6 0x18142fa80bb02fe)) (q (w 0x62e0968105005a 0x62c22684b10c0d 0x17f41ca84c7012e 0x1ec09681050bfe) (w 0x33a04bc2e50be2 0xd1c3c5854d0676 0x4ac03680b5059e 0xe5404b80e1025e)))))))) (q (q (q (q (q (q (q (w 0x17f42ff84c70bde 0x131c33d40978722 0x62e26385fe819f 0x178c383892105dd) (w 0x99e00084950dc6 0xcc2177c4c70d9d 0x19ec2f186e1092a 0x19ec19885e28633)) (q (w 0xe4624a86630dc2 0x204c37084170d99 0x1f521d0c7c50dce 0xd7c0194445898e) (w 0x7ca019c2e9097e 0x1d940e887bf01e2 0x56c283850b09ce 0x19401986f91282))) (q (q (w 0x6142f4891f00ea 0x8cc48d81c502f6 0xb1c01686830f22 0x1ad42df86ef0b2e) (w 0x181c47684c70dc6 0x1832019c5bf0d32 0xdc425a83d30086 0x1b8c2df80330446)) (q (w 0x6a435a86ef098e 0x1fdc01580868067 0xae016812b025a 0x3c601981970b3d) (w 0x19402d82e703c5 0x176c3e180b100ea 0x1a3c460828104ee 0xe941d58773079e)))) (q (q (q (w 0xb1c34a868b0726 0x136c2a484fe82f7 0x32403282a50d1e 0xacc02d85f7106e) (w 0xd7c1b8862d00ea 0x176c47082df0676 0x5ec12e87b307a6 0x1a540788597058e)) (q (w 0x65c01689230d16 0x15ec28c40338066 0xce019844481e3 0x5ee01684c30d0d) (w 0xb4297856903b5 0xf541d6804083c7 0xa4136425d9182 0xb44a6418d831a))) (q (q (w 0x1cfc0f487be84db 0x149429187790eca 0x7a60ad81d10452 0x1d940d9888103e1) (w 0x9de29285230ef2 0x1e12222c48300c9 0x131c3484457874a 0x12c6263861c88db)) (q (w 0xb0616084590861 0x144c1b884b907a5 0x1de43c881ae8863 0x130601984598a4a) (w 0x208c41082b30061 0x43c0e882ef00ca 0x13041168229020a 0x10c4067846d0962))))) (q (q (q (q (w 0xb411187e111fe 0xe3c30a45138066 0x18b426a8105021e 0x1d6c0dd836b079e) (w 0x16842bc814f0c7a 0x144c3e285bf0b3e 0x18540dd80a486d7 0x16842bc856f0c7a)) (q (w 0x2963e285bf0b3e 0x7de3dc81f7123d 0x130411481d100ca 0x88c21880cf08da) (w 0xcc016836b014a 0x131c32140a584da 0x74422c822886d7 0xdac11081f700ca))) (q (q (w 0xcc01680cf08da 0x63425f445984da 0x6cc0d781530376 0x43c1ac8678831b) (w 0x744308802d0cea 0x194016822d0452 0xb4c04483c68983 0x13fc2ed87170d1e)) (q (w 0x17dc41a80c91092 0x1564260868b0ce2 0x63428285070ed6 0xdb403284b900b6) (w 0x7dc257833b06be 0xb40a7822105d2 0x1164052826d0066 0x96422f82c28113)))) (q (q (q (w 0x1de42a584bf035e 0x8a43f8852502a6 0x246c3dc806503a2 0x224442890f0936) (w 0x114c1368033005a 0x12ac30640898352 0x1dcc0ef81b71092 0x774212842302a2)) (q (w 0x6a422c808907ea 0xe9422b874c8113 0x1f14082810f0c2a 0x13540df8618814b) (w 0x16840a780a50b7e 0x636044859f0af2 0xe2c1e9830d04b9 0xa3430a83a508ae))) (q (q (w 0x20540c682c10512 0x29411685250a96 0x167c2d08579029e 0xcc04487c50b7e) (w 0x212403a86188113 0x11dc448418d8f8a 0xf4c0c6844b0a06 0x22401687870f66)) (q (w 0x12dc30a418d8f8a 0x167c0c68393074a 0x1f142bc85bf0066 0x12e41ac8118831b) (w 0x3ac3fb800b03ee 0xd7c28b812d025e 0x6142bb84af06e2 0x224036826d005a)))))) (q (q (q (q (q (w 0x8cc0c68221029e 0x165a0d7c18d0442 0x1f84237860d1182 0x148c3b281ef040e) (w 0x1ee403281d1045e 0x221424d8151121e 0x4b40978105017e 0xcc0d4802d035e)) (q (w 0x634044806d04da 0x6be0e2836a8067 0x6bc0efc8bf06d5 0x224263893883ef) (w 0xce0c6803303ee 0xc12044c4c70dc1 0x23ea0c6c05b06be 0x7de3dc848f0622))) (q (q (w 0x18f2117c4c70d51 0x1eac0fb426d8376 0x53c2d041f780ca 0x97c17382148583) (w 0x56c352818d0192 0x194358845703a2 0x1a2c0ed8483089a 0x5412082430066)) (q (w 0xada0c6c02d0cea 0x856120824706be 0x183a0c6c18d0bf1 0x10d425e8597079e) (w 0xb4426848f07e6 0x20d40ce80928587 0x165c01982c30352 0x144414d4311831a)))) (q (q (q (w 0xc442bb81b7001e 0x3e0c680330586 0x112441a84bb07a5 0x3e0c68033001e) (w 0x43c3f182070fc1 0x13cc442815b03a2 0x19fc3c386d30dd6 0x194007824f029e)) (q (w 0xcc016844d0586 0xe9425e400f831a 0x14fa14dc3f907ee 0xb641e988e10c5a) (w 0xa6c16183a50ade 0x634019800f0537 0x63626186bc801f 0x1682161c44d0065))) (q (q (w 0x130c3054311801e 0x294103848686db 0x29a1e3c17b0466 0x6c4200850b08b6) (w 0x13ec038803707c2 0x7141db84cd0c32 0x8cc35d86f50376 0x20a40f882070422)) (q (w 0x5cc019842b0eca 0x7440e5813f02b6 0xde0c8819502f6 0xedc0d880710c31) (w 0x1aec37a81bb038a 0x5cc10382110466 0x1c60c8819502f6 0x101422e80230361))))) (q (q (q (q (w 0x133427d83e10802 0x10ac35d86f5076e 0x72c09f815b0066 0x6440ca817b03a2) (w 0x7c428c872f0986 0x5cc01b850700e2 0x3c201bc17b02b6 0x16c24081f107b2)) (q (w 0x374249830d040e 0x71412e82a70466 0xc440a7818d005a 0x5ec161815702b6) (w 0x1e4439f4071801e 0x149413b8779040e 0x18640998037045a 0x7240e8806500e2))) (q (q (w 0xb0c0ab815b0f6e 0x15e42cf80a502f6 0xde0078311029e 0x1dd431c82f70b99) (w 0x81c3bc81ec80e3 0x74440c87e30a4a 0x4bc036807100ca 0xdc05f80c900b6)) (q (w 0x53c016859f014a 0x5ec161815702b6 0xdb400783110af2 0x9b420d400f801e) (w 0x10c1e9836100b6 0x186403a817b005a 0x3c16084b501d2 0x11342d08157031a)))) (q (q (q (w 0x3e00784310066 0x77a01bc22106d5 0x5c41b4071801e 0x12cc0c2836a814f) (w 0x112401b803f01bb 0x3c117803307ee 0x37601b80dc81d3 0x82429183eb064d)) (q (w 0x6440ca80c50182 0x7a43db87e30456 0x12c4236810f03a2 0xb400780cf02b6) (w 0x5cc0c284af090a 0x3741b3836b0316 0x29c032800f006e 0x1134044807101d2))) (q (q (w 0x1c600782ef0066 0x44a044c04d1089 0xf9a01fc7e1007e 0x92c22480890062) (w 0xdc1b587e1007e 0xcc226800f045e 0x131c1c8403180e2 0x16c0d48233035e)) (q (w 0x3c01b8031005a 0x3c3e28033089a 0xc62278000801f 0xa3c02d4033801e) (w 0x12141ac835f0c82 0xb7c3b984bd036e 0x165c03288ff0afa 0xdac22887e10006))))))) (q (q (q (q (q (q (w 0x8c445e85a10ea2 0x401681c10386 0x20d2001c033001e 0xf4c1ea84a90f1a) (w 0x72444c40378f0e 0x137440c822b00ca 0x190408783b50ad6 0x1d441c984b9074a)) (q (w 0x4019891b02a2 0xdc1194071801e 0xde0a8800300e2 0xde01b8003117d) (w 0x1ecc1df878f0e4d 0x76c44c84b907a6 0x90422883e5005a 0x172400780010066))) (q (q (w 0xcc12083b904ba 0xdc2d0863d029e 0x18e42c140718006 0x1cf412e84b90a5e) (w 0xee423b847b0906 0x11441f2814f005a 0x8cc019800f0002 0xdc2d0863d00e2)) (q (w 0x1dd445440718006 0xf1c05f80c900b6 0x8cc2bc836d08a2 0x18f40a78033005a) (w 0x3c00080370b42 0x29e03880650006 0x55c40c83db052d 0x15e42df8451014a)))) (q (q (q (w 0x53c019800f0002 0x1940e880370b42 0xce05382e100e2 0xc01981df0f8a) (w 0x70445f817a8007 0x401680030936 0x172c4424003801e 0x167c001800f0002)) (q (w 0x11f403240038006 0xb447788ba801f 0xde00185608067 0x192038c2d30661) (w 0xc1a340a58c72 0x33e00182ae814f 0xddc0e881ab09b1 0x1d408340dd8006))) (q (q (w 0x41405f80dc81d3 0x3c6036812d025e 0x192089c2f700c9 0x1204032413f88fe) (w 0x5ee1f1806482af 0x1920c2c46707d1 0xc051418b88e6 0x63624780648147)) (q (w 0x1920d5c2fd00c9 0xc23141af85f6 0x77e0018292836f 0xf9a0f6c00308c9) (w 0xc192422188ce 0x8c60018792845f 0xcb212ec0030651 0xc3a5426d8006))))) (q (q (q (q (w 0xa3e2c2806484ef 0x2c2149c3b900c9 0xc11240b188ce 0xa5e001832e844b) (w 0x2ea0e7c003039d 0xc19a40bb8006 0xb060018442855f 0x192161c0030c99)) (q (w 0x119c15242ef8e0a 0xbde233852c854b 0xf0a17dc5c300c9 0x119c21442fd8006) (w 0xc9623388908623 0xdf2193c7bb00c9 0x119c1c343298006 0xcbe0018380865b))) (q (q (w 0x216a198c003069d 0x1ee403243358006 0xd3e44c8064868f 0x1662092c12500c9) (w 0x1cf4032436b8006 0xdde00183c886db 0x1921bec93500c9 0x119c2444381905a)) (q (w 0xee600183dc870f 0x6b21e1c0030821 0xc1f841ad8006 0xf260018418878f) (w 0x11821e7c003088d 0xc20743dd8006 0xf9e427806487c7 0x129a0ecc1d900c9)))) (q (q (q (w 0xa1403243e98006 0x9e62338278850b 0x9f206fc46701bd 0x38c032427d88ce) (w 0x5e00b806481c7 0x19217ac2f500c9 0xc0bf43018602 0xfae23b806482ff)) (q (w 0x192181c30300c9 0xc06a41818302 0xfc623384be81ab 0x19214ec4670539) (w 0x170403242ff85fe 0x1006272806487eb 0x10ca035c00300d5 0xc2a044058006))) (q (q (w 0x436001810c881f 0xd62049c4670125 0x119c04d435988ce 0x101e00184068137) (w 0x192031c00300c5 0x119c0fe44118f56 0x2ce059806483fb 0x192093c003024d)) (q (w 0x18cc0324147828e 0x7fe00181fe8833 0x13d204cc0030131 0xc275441b8006) (w 0x1096001871a8847 0xd6a0c4c0030311 0x19bc032435b8006 0x10c600184f88853)))))) (q (q (q (q (q (w 0x50a219c0030b49 0x1920a1c4670006 0x210c032405180a2 0x4860908064886b) (w 0x192039c00300e5 0x149c03244438baa 0xbce00182f2888f 0xbc2107c003041d)) (q (w 0xd8c03242f18006 0xac623382b080cb 0x1b9a001c00306f5 0x1f04157436388f2) (w 0x116620b88f886f7 0x1a6434b84750ce1 0x117608e869088b7 0xa5a22fc1d10131))) (q (q (w 0x4d41174461890a 0xd9433d85f50c22 0xd9619d839306ba 0xcec1c9878b0cf5) (w 0x19d412b83ad08c7 0xcb419983130cfe 0xc4e196833306ca 0x35433c856f08c5)) (q (w 0xe4c082831300b6 0xc4e33f8675067e 0xeb4081885912ad 0x2b4324867b074a) (w 0xe4c33f86750626 0xcb608780d48627 0x8bc09a87590be9 0x19fc18981030cf6)))) (q (q (q (w 0xc7419d83930cea 0xcec08e43138c22 0xc4c13e83d486cb 0xd92231c6750cfe) (w 0x1844231867b026a 0xf043c881b688cb 0xc9421f86d1023a 0x15cc2cd8313059a)) (q (w 0x11942fa8367044a 0xb3619d84630cf6 0x18c2189c2250ae5 0x176447a87a5101a) (w 0xd9e09a81370bea 0x18441ca867906ca 0xcec1b3822e86cb 0xa921b3c3650c22))) (q (q (w 0x94612882950752 0xd9c33c832d0ce1 0xb3402d861106ca 0x19f42e785f4852b) (w 0x9602d80250c5e 0x364012809b0a41 0x19c4196810f072e 0x157424884ff0a52)) (q (w 0x19d433f8679014e 0xb3402d86110676 0xa92012c2950cf6 0x1d3204dc38b061a) (w 0x26c33a867f0712 0xa5433d8025074a 0xda43c440d9859a 0x19ec01280d90cea))))) (q (q (q (q (w 0x1fc1df42a5852a 0x454318812f0f66 0xa94192827910b2 0x19fc06c838d00c2) (w 0x941d2809b0cea 0x2fc16682950cf6 0x126c01d809481b3 0x23840db807f0376)) (q (w 0x18c42b78789058e 0xb841c6827b022a 0x29c2cd855d061e 0x15c21f8279044a) (w 0x16c19d8675064a 0x19ec01283a50136 0x15e06c82cd052a 0x40cc80770365))) (q (q (w 0xfc40dc845102a6 0x964130825b061e 0x434340855d0f32 0xdc25280a7039e) (w 0x9e412884bd0d06 0x36402b8835053e 0xa5433d8025074a 0x19d433f862f0cfa)) (q (w 0x96166805b0676 0x13fc02bc5590175 0x51c1ab82dc80ef 0x44c154885104ae) (w 0x19ea03fc30106fa 0x19fc3b98611026a 0x4d430840d98cea 0x2304020849a821b)))) (q (q (q (w 0x19ec30881330bb2 0x364125824d021a 0x36633a867f0bea 0x43636888ef0465) (w 0x4dc33d80430935 0x36433a810d0bb2 0xf640ab40d98c22 0x105c119827703c6)) (q (w 0xf9c34088ef04be 0xa3c149805b087e 0x944198315061a 0x21240d28687058e) (w 0x19ec16c83d5054e 0x19d433f8611026a 0x43608685f501b2 0x19e422684e30d05))) (q (q (w 0x23cc0ff82030d02 0x6ec32b88d70066 0x126c11981b50202 0x16c34386710da2) (w 0xb1c42c836106e2 0x17d433d83d507a6 0x17643088133026e 0x19d433f80d9021a)) (q (w 0x11401384268067 0x88c1eb85010506 0x4fa013c70f06e2 0x15dc24d40458392) (w 0x43641c81ec81b3 0x4fe348840b06d5 0xf220ccc2c702bd 0xd8c31441b380ea))))))))) (q (q (q (q (q (q (q (q (w 0x1b3a0e4c36b05e6 0x43c36d41e38bbe 0x74434741ff8c52 0x1da101c25d00ee) (w 0x384399424b81ea 0x3543b88076849b 0xa9c19d883309ae 0x155a128c3ad0726)) (q (w 0x43c064856301ea 0x221408783dc81eb 0xcc0a7862104b7 0x84412e4261805a) (w 0x1ec405880bf055a 0x3d429d423d847a 0xb4019839309ae 0x8f40e8853a84ef))) (q (q (w 0x91c1d283ad0756 0x91c30b85f904ee 0xb4019826104a2 0x8440648202847b) (w 0xcec41986db09ae 0x1a942fe82a705b2 0xb4019823d0da6 0x17f2101c3ad074a)) (q (w 0x8f62f0861b0266 0xcc26b80f50bb5 0x23c207ac133005a 0x1dcc07a825185ee) (w 0xe4c09985e50bba 0x3d61d2823d075a 0x18841d283ad04a1 0x94607a84f30c2e)))) (q (q (q (w 0x744064824b04b9 0x3d412884d70c26 0x80c11e802d0066 0xcb42fb40f5874a) (w 0x3d409185ef09ae 0xe941c98203047a 0x80e103825c81eb 0x8f609a888d0f15)) (q (w 0x8f417287570a69 0x3d41c9846b101a 0x4141bb423d826a 0x946095824b83a2) (w 0x98609a80e10c26 0x71404ac5390129 0x1ec096805310c6 0xcc17282610a6a))) (q (q (w 0x21c2130c135005a 0x218c0f78277838a 0x184c27f855f0a3a 0x98426b888d0192) (w 0x185c11e879d0c36 0xb401981350c42 0x7141018232847b 0x32434881d10c86)) (q (w 0x8f4016803309ae 0x1d5c3b6420381ea 0x1e02130c2e5101a 0x2d42188279889a) (w 0x9343b6812b020a 0x9ee13086cf05ca 0xcc2c880dd00e5 0x37635386dd005a))))) (q (q (q (q (w 0x70c141c8ad0465 0x17c34880bf01ba 0x1ec096812f020a 0x8f410182e504f6) (w 0x17e07a802d0726 0x22fc02081990c15 0xe9c1d48863038a 0x135c2fb832d0bfa)) (q (w 0x17e42ff85ef012e 0x17e07a839300be 0x178c2ff81330c39 0x3d402f80dd8272) (w 0x4b402e881c80bf 0x78c3d281fd0256 0x1a4202ec691020a 0xcc02f805d07ba))) (q (q (w 0x87c321405d805a 0x190c3ec831681eb 0x35c09580f50466 0x1d4202ec05f00ba) (w 0x77a07ac73b026e 0x140419d84950626 0xe4c11980f50306 0x176a0c1c05d00be)) (q (w 0x3d20ccc613026e 0x17c02e8183043e 0xd8419684d680bb 0x1d6c35286170d16) (w 0xe9402f83930086 0x10e0d4805d038e 0x135c17083611111 0x2214087832d02fe)))) (q (q (q (w 0x40da86410ea2 0x1741d283930086 0x96c3a8404380be 0xcc021863d0c82) (w 0x17c02e83a5005a 0x1760c284128087 0xe0c07180af0701 0x38e33f80af864e)) (q (w 0x76433d82cf0461 0x964134826b07ca 0x19fc33a80330672 0xc0414480e30226) (w 0x5fe07381250676 0x1840bf81150c61 0x1860898301071a 0x49a022c4850089))) (q (q (w 0x197433d83930066 0x49e33f80610cea 0x106405681170c61 0x10d420683e50876) (w 0x184093812505de 0xcc08e406181c6 0xb4419440e38cf6 0x49e2d480ba824b)) (q (w 0x117201ec03d01f9 0x18d207ec69110fe 0x12720bfc115022e 0x6ac0ed4183844a) (w 0x16ca0c2c4110b66 0x10a0d5c4111062 0x7661c9885d128e 0x113421e82ab125d)))))) (q (q (q (q (q (w 0x76400083b90dde 0x152c0828229031e 0xb041bb857309ba 0x1e1c0e88225039e) (w 0x19fc1fb83f30356 0x53c3d0802d0d2a 0x1e2c19d82b683bf 0x1bbc226843d070a)) (q (w 0x63c0ec80010772 0x15cc26e81050452 0xfcc11281cf07ba 0x6ac0e883f7049e) (w 0xe4c34a802d0cfe 0x9543c383bd075e 0x1e820ecc1df04a6 0x89c0f882050192))) (q (q (w 0x1b7c33f814f040e 0x77e301802d03b2 0x1f4406782bd0791 0x56c3b48791082e) (w 0x433f80bb1052 0x159436241fd805a 0x105c3e8840304b2 0x77c0f88761017e)) (q (w 0x147441481fd040e 0x19fc0ad81cf0176 0xb40ec86df0002 0x7f60e883b883bf) (w 0xb433f86950356 0x1bac22686ef0002 0x77e22881ab83be 0x80e0d581c30569)))) (q (q (q (w 0xf5c3de833b0939 0x179416f82d30b2a 0x1401780290406 0x94c127825904de) (w 0x1b7c10286f7082e 0x53c0ef892f03b2 0xf5c19d8182800b 0x93c2f282df05a6)) (q (w 0x1b7c10286f704a6 0x1540b8402983b2 0x36c07d877f00fa 0x70c113856501a2) (w 0x105c00280290b26 0x1ab412a8253049e 0x81437b81ab005a 0x77c49781d90dbe))) (q (q (w 0xa628f8005829e 0x41419583dd0b65 0xf5c096812f0d2a 0xa4113859305be) (w 0x19fc129814f049e 0x1b7c10281ab005a 0x16002806d03b2 0xcec15c80bf1205)) (q (w 0x6ac063873b07ae 0xb1c12f80bb0ab2 0x1e840ef892f0776 0x1b7c160854b029e) (w 0xbea014c00503b2 0x9541fc83f3030a 0xda017c005005a 0x4bc1eb80bf0676))))) (q (q (q (q (w 0x1b7c129824f05be 0x24bc00287a103b2 0xa4036814f03be 0x4141ee8694800b) (w 0xbc016867f128e 0x29a002c1ab000a 0x7444614029873e 0x14ac31a83db0176)) (q (w 0x3a438c402f8a86 0x95a02ac1ad039e 0x143b9407d800a 0x346002874c818f) (w 0x1cd2074c0051065 0x1442c40fb800a 0x4e0028012829f 0x16da004c0050011))) (q (q (w 0x1419f4171800a 0x61600283108307 0x165a0d5c0050aa5 0x1446041ad800a) (w 0x77e00288ae83b3 0x1442101c005070d 0x1413e4205800a 0x40e00281028453)) (q (w 0xa9a118c00505fd 0x140d2423d800a 0x93e002858c834b 0x1002129c00511e1) (w 0x1425a4255800a 0x96e002835884af 0x111a134c0050b8d 0x1416c426b800a)))) (q (q (q (w 0x196002806484df 0x2ba03fc00500fd 0x1432e40af800a 0x9ee06484c4800b) (w 0x4b413ec1050311 0x2044490428f80da 0x21404081630eda 0x29c2a6806d0106)) (q (w 0x22a432140838dc6 0x70432140858466 0x20e041808502c7 0x142042c1630465) (w 0x65c20241638676 0x1a2411d82370002 0x8e411d880a852b 0x8d43fe4127824e))) (q (q (w 0x15bc353429f8476 0x195419142a5858e 0x29c2a58491058a 0x8dc11a86a30582) (w 0xa9415f42a78472 0xa7c2c4854d0e16 0xa9c057817b0d5e 0x196c0f28237046a)) (q (w 0x1a2409382950d66 0xcec15d86a6824f 0x152c046870b057e 0x8d405d82c10ab2) (w 0x49c34f8239046e 0x1154227842c824f 0x152c40a83ff057e 0x8d405d82c11052))))))) (q (q (q (q (q (q (w 0x1abc093823b046e 0x19ca093c12708a2 0xd2093c127005a 0x101c12e8077090a) (w 0xffc0e98470806b 0x113401f800882f7 0x74e42480e8807f 0x15bc0f2c22907a5)) (q (w 0x24543234229874a 0x1b1a11ac13b0282 0x1941e942378d82 0x94c1d683d48473) (w 0x94e09384d08477 0x912025c1270095 0x49c1d94245824e 0xa7e09387a2852b))) (q (q (w 0x7a152c1270991 0x49c164401f824e 0xaa609383b6854f 0x442155c1270ced) (w 0x49c10d4111824e 0xae609383988437 0xd6a15dc1270849 0x49c03942bd824e)) (q (w 0xd8411c83d680e7 0xa5c022825c824f 0x8e601688ee808b 0x1e2214bc02d03b5) (w 0x115c10142bf88ae 0x1600282ea8407 0xe32075c02d01d5 0x68c3e842c18226)))) (q (q (q (w 0xa8c10d41a386e6 0x7e065831f003e 0x110421082950b15 0x5e60f681b702f2) (w 0x97405384690ca5 0x86e10880c90836 0x67e2268451033d 0xfaa164c44f0341)) (q (w 0x7a431842cd805a 0xb2400082cd005a 0x14ac0a2818f0c6a 0x1d5c32c4145833e) (w 0x41415d419f85ca 0xd3c05f812d0002 0x14d414b85cd00f6 0x7a6309861f0c2e))) (q (q (w 0x6bc15a82850ee9 0x61c0f4800d01c2 0x218c24281c50466 0x18a4172819f0836) (w 0x4d41de8139113a 0x942006c02d0066 0x184c0f78187817e 0x18a410881cf0a3a)) (q (w 0xb40198135001a 0x1efc07781f2801b 0x164c00040ef83a2 0x3443a8750833f) (w 0x3ba006c139026a 0x4e2077c51d02b6 0x3600683bd012e 0x190a04bc1230bfd))))) (q (q (q (q (w 0x25402341af838a 0x1ec0968053035e 0x187409985e305ca 0xa12023c00d012e) (w 0x14e05a80a50166 0x14c22f82790dc5 0x4ac04080b50002 0x11c126876d025e)) (q (w 0xb94130869103c6 0xcc30e81330bc6 0x11e0068097005a 0x14e11e810303a5) (w 0x73a03dc119002a 0x150c226852b01de 0x5fc0a480af08be 0x1ec08280330eae))) (q (q (w 0x11c0068097005a 0xcac222407b85ca 0x14d204ac01707a6 0x1f1c04a83dd021e) (w 0xa5c17286350292 0xd7c1e8409581c2 0x844119853d0122 0x2bc0e8825d040e)) (q (w 0x3840a48635012a 0x1ec095812d017e 0x3404b802d0066 0x14a03dc2e5008e) (w 0x1ee023807b0022 0x106a048c21106e5 0x18a404ac171090a 0xd741af80e90566)))) (q (q (q (w 0x192052c23b0676 0x2941e980438086 0x11c01680330476 0x296006809700f6) (w 0x10e1e9804307ad 0x17b411d82b30129 0xcec1ae835f01d2 0xcc05281330086)) (q (w 0x25c03d8047005a 0x4cc30b4043801a 0x25c02180958bba 0xaa2021c07b001a) (w 0x8ac1e78191032a 0x17b203dc1cf09ba 0xc12052c6290266 0x2ce124831d055a))) (q (q (w 0x164c0e180811159 0x540058145005a 0x25c04a80ef8022 0x10e0218001001a) (w 0xf5c021805f00c9 0x8ea02fc04707a6 0x106a032c0470086 0xacc04ac33b100e)) (q (w 0x3a405280650306 0xb4019805f06be 0x10c023800d012e 0x36023804300a6) (w 0x7c2021c1d307a5 0x11e0ad81a3017e 0x36c134803d0011 0x17e2278082807b)))))) (q (q (q (q (q (w 0x1b8c3488711039d 0x6d407a805e80cb 0x1c05e803c80bf 0x1ec4093805f010e) (w 0x1d4c02c80d70242 0xc5a003c00d0eaa 0x2ac009863d043e 0x9a408080088027)) (q (w 0x1d543a98059010e 0x8a42654009801a 0x4c0a88119124e 0x1c00481b51126) (w 0x1d543a9805901ae 0xe0c08c4007801a 0x52431a81db07ba 0xcc00382e50026))) (q (q (w 0x1d4c02c80d7005a 0x1e0068755020a 0x262ca849f0589 0x16ec36b83950f15) (w 0x4dc2f481350c0e 0x21d448d400d8c4a 0x17a400683430e02 0x1c26b8625026e)) (q (w 0x1b5c1ca836b001b 0x18942dd82cf007b 0x17a4006812480bf 0x6ec086405f80be) (w 0x246a043c2230262 0x2d42a140a58aee 0x22243aa849700b2 0x1c041a186c90ea6)))) (q (q (q (w 0x16602f833b014a 0xa240f983fd0e15 0xb841c780bf08e2 0x17e10981170f5e) (w 0x189412c839d054d 0xde437680e7066e 0xbe40708332814b 0x17c05285430157)) (q (w 0x29c2a6869903a2 0x73c28e82af0b4e 0xb3c006836b0726 0x11442b886f9015e) (w 0xd3419d802d0d06 0x181c1de87a706a6 0x3408e405f80b2 0xf4312405f80be))) (q (q (w 0x17e02f803d859e 0x341de87a70239 0x3cc08e40a580b2 0x56c0e887bf03e6) (w 0x341f286f9015e 0x164303802d0d06 0x73c28e8699014a 0x123205ac05f0002)) (q (w 0x12cc20a80cf037a 0x7bc103820d0412 0x6416080bf03a2 0x2ac0b08543022e) (w 0xb3c42e833b0726 0x147405a83fb0746 0x73c2b9854d0b4e 0x192c11280a7055e))))) (q (q (q (q (w 0xb4341800d0dda 0x424c80590c0e 0x6634c80a500be 0x8942b9800d10b9) (w 0x6600c803c814b 0x1a6408581950459 0x9cc155876b04a6 0xf2c1f4822f055e)) (q (w 0x400686ed0c96 0x1c041aa821100be 0x30406286250032 0x164303802d0d06) (w 0x122c0f0825c807b 0x3e202fc2950b5e 0x9cc13a80a309da 0xd5410883e900be))) (q (q (w 0x181c00c8701007a 0x34016868300b2 0x18941ce839b0dda 0x6438083550836) (w 0xb434180590c0e 0x643808355045e 0x17e00680590c0e 0x1dac07b811f1031)) (q (w 0x7bc28d851509de 0xf402f80a50d32 0x1c0410883550c4a 0x1a0c02c86070032) (w 0xcba006c00d005a 0x1a0200cc0210046 0xda010c67905fa 0x156425040238192)))) (q (q (q (w 0x8601080bb0192 0x38a01ec2d50651 0x1a422e40598f3e 0xa60dc802880bf) (w 0x1bf438082cf081d 0x97c00140a38db6 0x1b6c37e82cf02ca 0xf8412985808007)) (q (w 0x2ae1e386f4814b 0x218205ac8951149 0x15ba05ec3ed07de 0xe9422b825b0946) (w 0xd2c1a8804a8183 0xd2c02540c58b36 0xb3c08e885d0aea 0x69c217404b817a))) (q (q (w 0x95c2f340db8326 0x51a073c6e10c0a 0xe8c42e833b0726 0x47406283cc81e7) (w 0x62c02640c5844a 0x1902026c88703ea 0x12b2081c91b05e2 0xb84328410b89e2)) (q (w 0x2086c2b70a62 0x86c2fb411f8106 0x105412c83f08243 0x6c419a859502a6) (w 0xb7a092c7170bb6 0x1b8a093c3d50f66 0x6d4497400d801a 0x2960a080a48263)))))))) (q (q (q (q (q (q (w 0x55a01ec3510079 0xc6c34741338872 0x15e02b81418d2e 0x51e34b80710bb5) (w 0x1a5c2fb80910d39 0x5261c9836a8123 0x19a0a8c4cf0465 0x238c095406783a2)) (q (w 0x7440c381f282af 0xfd405b829682cb 0xa3c3f940b7868e 0x22120b8c1cf0f32) (w 0x31419d869d0aee 0x1a4c34b845d059e 0x199c447853c8307 0x97c05e8298830f))) (q (q (w 0xd0419e82cf10ba 0x1d5c204852a8317 0x24ba0c8c11d0676 0x1e94111852b0202) (w 0x66c0c88433046e 0x474167885d0726 0x594227800102b6 0x73c3af851d0306)) (q (w 0x132a0c1c42b014e 0x97405f812b111e 0x204c0008085040e 0x7440e7851d02ca) (w 0x21601681830d22 0x14ac31a815b02c9 0x66c24a81488307 0x204c0184149901a)))) (q (q (q (w 0x73c28e802d02ca 0x210422e41918d22 0x66e205885c8327 0x5941ee815b0279) (w 0x113c000819b0347 0x73c28e80a70ebe 0xb3c0e44085810a 0x1a3c3f481648337)) (q (w 0x69e0e7851d005a 0x5fa042c0850321 0x2120c8c12b111e 0xd0c08e4085889a) (w 0x56c0c88000835f 0x1a740c9845901ae 0x4242f841918d2e 0x14ac170809d023a))) (q (q (w 0x24340c38567005e 0x13740c880670002 0x3405d8829039e 0x92c14e4109810a) (w 0x17c229890d030f 0x42604288110212 0xb3c0c9851f09b5 0x27404741918d1e)) (q (w 0x23e06f852b0a7a 0xcec04780e102ad 0x13f2047c567023a 0x19c000808f0496) (w 0x1374053854d0322 0x28a047c00d039e 0x42404780a9035e 0x19c000408f810a))))) (q (q (q (q (w 0x42c1708176813b 0x2d417640a38932 0x16b405184850662 0x9c414f82450aa2) (w 0xcec1858265021a 0x80422e82cf10ba 0x29c3af854d0d26 0xabc2c780bb0b52)) (q (w 0x201408540a3863a 0xbc29582e107b6 0xbe2b38757121a 0x5b405882590205) (w 0xb3c19d8577005e 0x405d85a9023a 0x137405181d100ce 0x214006808f039e))) (q (q (w 0x24344088186805f 0xa4400c80288147 0x21741a0801f0546 0xb3c12f85c50186) (w 0x1534349869708ba 0x20a411a80a70ebe 0xeec0bc40198176 0x8cc09681bb00da)) (q (w 0x7bc1ee8207020a 0x21741858341003e 0x153408e82cf017a 0x73c28e80a70ebe) (w 0x8d400c82250b36 0x23c24c802f0152 0x21405d8829001a 0x65c10788c88033)))) (q (q (q (w 0x1b841b780011026 0x3401686910106 0x21400c82af0b1e 0x1d543a3817e8033) (w 0x64c02f81910676 0x19c13f402988ba 0xa40e784dd005f 0x34053854d0032)) (q (w 0x4940004029810a 0x4b4361880d00da 0x4fc3ab817f0c6a 0x1e64053854d02c2) (w 0x17e112859b039e 0xcec02f808701f9 0x8942cd845d059e 0x1374017800c80bf))) (q (q (w 0x214014805f039e 0x20c04e40198032 0x73c26e80190d22 0x2a200cc085001a) (w 0x13a2014c0f30316 0x19a406b87530c8a 0x12c19d8715125e 0x29c3af842b023a)) (q (w 0x2a422782250b36 0xa41b1404b835e 0x166c2a6842b0786 0x1d7c42e82cf044a) (w 0x57437e8629014e 0x13a014c0190096 0x190c409804704ee 0x1b84016844f0002)))))) (q (q (q (q (q (w 0x12e0da8642808f 0x100c28680010bfe 0x1b8402380a904be 0x20a401486e70e26) (w 0x2ec2ae87990a3a 0xc02014c0a7039e 0x44c3ab843b0852 0x190a023c02d015e)) (q (w 0xb402583910cd2 0x243c0c088be8097 0x64014804f816e 0xe4c42e4029889a) (w 0x44c1f2844310a2 0x87c131405f815e 0xca419d81670c7a 0x236408e4085859e))) (q (q (w 0x21741c982f5010a 0xb4053875f00be 0xa4408829703ee 0x7e444e405f8032) (w 0x1732035c8a100d6 0xc0c035808581ae 0x1d7c006811d0676 0x66c054406b814e)) (q (w 0x1984027408780d6 0x21a047c0b7031a 0x64014808f00be 0x178c03a806480bf) (w 0x22da032c0010e0e 0x20343b6803b8076 0x78c0c4409d9022 0x19432181c5013a)))) (q (q (q (w 0x17c34880830002 0x472014c029001a 0x77c01f405f82c6 0x18c406280890d0e) (w 0x11343ab86810442 0xfe016842b0cfa 0xfc054818b1171 0x5242a6875f0b36)) (q (w 0x10ac07180a7044a 0xb4014867b059e 0xf0c308403f86f2 0x19ec167803f0cf2) (w 0x1a1a01fc02d0052 0x19ec33e805f018a 0xfc226802d0d02 0xb4014867b059e))) (q (q (w 0x36c0a5403f8856 0x33c14a81cd02ea 0x105c01e845902f6 0x19f434380590b46) (w 0x16a441480250c5e 0x994071830b0176 0xb3c1b582af0b1e 0x1a0416b80d90cf6)) (q (w 0xf60168025001a 0x168c0b086450c61 0xb4071867b00b2 0x164174849a80b3) (w 0xb40128811007a 0x19e40fc8610807b 0x19ec0068671007a 0xf6014803f005a))))) (q (q (q (q (w 0xbcc054806100d5 0x19ec167808f0d0e 0xa401f803d005a 0x7bc00f80a88053) (w 0x6ec1198207042e 0x153428e859b036e 0x73c112836b0676 0x1aac31b811d014e)) (q (w 0x10fc22282cf0d16 0x904121843d052e 0x440a286a9047e 0x7e01480150016) (w 0x9040478851010d 0x1aa442e83930492 0xa400f80a70ebe 0x6fc3f540198032))) (q (q (w 0x7e2e9862300ea 0x4a01ec25f0a19 0x4e042875501ae 0xfe3458257028d) (w 0x2a422780010346 0x80c0e7851d0026 0xe9400283d280b3 0xbdc127400588ae)) (q (w 0xdcc19d83d707a6 0xef402c80970422 0x7fc1ee405f800a 0x612002c0050d3a) (w 0x8ec05f88e10a1e 0x1a5c35881ef00a6 0x1474002821100be 0x1641de8097039e)))) (q (q (q (w 0x12f421b809a800b 0x115c1d283d304b6 0x594468821880bf 0x69c173802d02b6) (w 0x73c28e80a70aba 0x1bf41a4821a80d7 0x402f806b0c0a 0x16400280a9089e)) (q (w 0x17b40ea807a800b 0x2442a686f503fe 0x1bf202cc0a70836 0x243c0b980590836) (w 0x7d42248485087a 0xd5c07482c701f6 0x67419d83610142 0xf4c1ea80430002))) (w 0x11c00b844f07d6 0x21c005005a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,58492969225639655408986755856090202199),(2,9150643532931307298871),(3,1761313),(4,12323478962721729855502),(6,15705309290),(7,134155586650226),(9,14631493785),(11,121510666362994),(12,15032836128),(15,11142869327603392962588),(16,69521278227975674916429849),(17,463919145969704985),(18,119309226369078),(19,1121520017105690768),(20,15033974816),(21,963865988104913040),(22,183),(23,11585595673032620728375),(24,1925166),(25,12214255649),(26,616528899539132577154924429334),(27,56630755123222),(29,792726452881670279),(30,12618117938602932887577),(31,69521536351772922480091183),(32,7822356348138549485713),(33,9150643532931308118071),(34,63473070155292609173970966),(37,1035951069865967703),(38,8670983144969929449586),(39,16711991410),(40,16711876722),(41,123709488119953),(42,8486322008206633984042),(43,8486484121852918054934),(45,14362787926),(46,8634121188616502034547),(48,986406528108871734),(49,56630687440910),(50,1053965469785129056),(51,11585073251074577981487),(52,1117015867252219962),(55,55497439296893703018447289698463531025),(56,463918594066341905),(57,30225322453890246868385806),(59,517963990832963606),(62,116561924391106),(63,8117553798962124177522),(70,1540279456911474758),(71,2039922),(72,9150620972043022581815),(73,1058460825155879027),(74,8707854114014062108697),(75,118207701319704),(76,481917599077490714),(79,111829881547431942942285874),(81,70730241085226626746638391),(82,4206335084793312657414),(83,428),(84,1753174),(85,206724829847640),(87,1017933926738870386),(89,123709488128120),(92,8486466127797655748697),(93,420),(96,128657961738355),(97,1504258906900848654),(99,123709890822338),(104,1013430877135847578),(106,517964540790104090),(110,123155504037921),(114,11142315338119512449041),(115,8486376028315639283728),(116,1013429227600052418),(117,117657945882758),(119,13087662225),(120,517946396431998991),(122,92368641204257),(127,1414190210337841178),(128,101166412406919),(131,8486322008206566809616),(136,14942272559708702466054),(143,128657893621806),(144,45943645775384087848501303),(145,123709487775768),(147,123709823746192),(148,1035907085977919535),(152,126455582498918),(153,73753219811644692762083442),(156,83572548182049),(158,1035947767908229147),(160,103371644061172647355432982),(161,70730646931578211273465906),(166,873791246241448070),(167,1013429226861772953),(168,12349218874),(175,544988887400505424),(178,1396179110363324454),(179,1117015867252867161),(180,1558296054712582170),(181,12765628834750780629021),(183,13208413755560050876503),(184,58827831894054),(190,833262149740863630),(191,120406926213178),(193,767592342978634451561765855279),(196,58827831894042),(204,79171347234849),(206,1425579),(207,12349218862),(208,15704875146),(210,1013430876666085521),(211,8486484121853119356975),(213,9187577556774378152130),(214,136904298856642),(217,463901001410535441),(218,11745435801),(219,202317387923504),(231,432),(235,13208332681419566800943),(236,1013426478418247825),(237,12215279762),(238,15705358383),(242,8302025743298847064179),(246,202317119488048),(250,134156191015117),(253,11142315338119445094414),(254,517972784979566639),(255,1117012562408857627),(258,1401000),(261,13355929156955450859567),(266,1121522766153703619),(268,103371643899063401802555474),(269,4464630028179209642009),(270,100953940049995807582715918),(274,413),(280,119861130100850),(282,196828017123363),(284,11879456822),(285,123709488234690),(286,123709555228817),(298,70730462473201303583596658),(299,123708078497937),(307,70730425570681214542282794),(308,12416393351),(309,75263934287747865564954738),(310,544983387359035417),(311,136904298741905),(317,11437526309087280939033),(318,85219332284463),(319,1892398),(321,6715407572583371096198),(323,1855549573910241368),(325,247615514129579596624601300998),(329,128657961689202),(333,1121525514932805826),(336,13873068562595370704950),(338,1751918947952836614),(343,416),(344,8302030246898474025075),(348,14942313110800872046621),(350,3689614557359649382426),(351,1013430327245963474),(353,58830046847058),(357,1540347076943732758),(369,2028466291749516060052333485178886),(372,136904701575337),(379,981902930294153331),(387,1540278906820018198),(391,1540279456911474710),(396,69521499588920502886522927),(406,4243165518152532975645),(410,202317119225873),(418,12618009843414642122777),(438,1017928976721657970),(443,3959832602),(445,347),(447,12765561280206010277917),(464,614087780985137541250898649135),(472,12765583798204147130397),(474,1558304301117038618),(476,58827831918639),(479,9150598488137263153296),(482,100953939833753197487767566),(487,3959767066),(494,63225878470682),(495,194621209362531),(497,6979706897),(498,15705358563),(500,66527433523256),(501,13087719538),(506,136904365981810),(513,13208337187767973240879),(517,123159932805178),(519,481941791085092944),(525,544999332492271641),(529,463903200903553035),(549,15906717900),(555,15101288643),(557,886435798775101724901966823471),(560,134698295296056),(581,1675403390463148084),(584,3514715),(586,15033565265),(589,12215189558),(590,1855549573910167632),(617,15089887040847405711394),(619,14362001441),(621,1504261105521393678),(622,3547451),(623,1117016417008984216),(627,3514641),(631,3514649),(633,123709890822172),(635,12765664871794137030682),(644,123709555286161),(646,12618117929805699014681),(654,3547447),(661,1035908187906162790),(665,11142887342001365499918),(670,1116972981198831736),(674,12765561280205473407005),(678,3514703),(679,13087482001),(682,1117010365533331514),(684,3449175),(686,3514711),(691,14429839495),(695,15101288656),(711,3416427),(714,183623139598350),(724,3449203),(725,7158097893059105800330),(728,7158165455849743597706),(765,1878064270491967514),(789,886440030163260558108099764314),(794,80273610948666),(798,11812544665),(800,14631108698),(807,11437373171306787553299),(818,1630361895557619754),(820,11342651537),(838,1504261105521123345),(848,136904298914000),(863,1053921484755820559),(872,12416393270),(907,79168729915439),(912,1693419988130259032),(925,11275468816),(932,11142315338119512449038),(941,123709555024025),(958,13208413748961638539311),(965,6510313560),(972,3547439),(978,14698094739),(985,15101296841),(992,3416411),(998,8486484121853924925523),(1000,1612355193964904486),(1030,14698029195),(1032,15705268371),(1042,15839469781),(1044,3449191),(1066,14631002247),(1082,16711491729),(1087,963853889651286074),(1090,1376314),(1099,83569393745953),(1108,1053944029375701134),(1110,55919534564749182701256838),(1126,981863889644150799),(1132,1117015867252736089),(1146,10268844167),(1150,1116971880478531599),(1156,16644374648),(1158,14698274955),(1159,1859752),(1164,11275534360),(1165,15704850538),(1175,15436415078),(1183,8634112112688173015079),(1185,9150688561780017922200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261231 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x209418681330715 0x76c0a7807d1286 0x1ecc0688115009a 0xb422b83a507a6) (w 0x1363ad8230808f 0x53c0fa84850e41 0x8942da804d0676 0x17b40388030809b)) (q (w 0x10c02380a9009a 0x1382026c257000a 0x6c01c80cb054a 0x1cc0ca841d083e) (w 0x1d402a81ed0116 0x166c09880010252 0xb4c053822509ce 0x191c37486fd027a))) (q (q (w 0x95c02685e70d2e 0x11c1f580a901da 0x64002802d0086 0x29403c80728037) (w 0x7fc211864f0192 0xfb43e8869d0c16 0x40ad840303ae 0x1474414825f089e)) (q (w 0x2a421581cf0176 0x5a415c85ae8073 0x74184828b0916 0x3e407b821904f6) (w 0x1574248851d083a 0x73c0e583e909de 0x9b4108841b014e 0x1b5409e80b90192)))) (q (q (q (w 0x191c37486050dfa 0x6c01c86970c46 0xb402180a9008e 0x59200dc019000a) (w 0x137428e8067127e 0x5bc484401d839e 0x10e09881b51236 0x10c000801d007d)) (q (w 0x2ec41480130152 0xbdc06340438182 0x8ea02ac23b0182 0xed437c405983ca) (w 0x16202fc6d5027a 0x105c22d405580aa 0xb400e86970d3a 0x13ca00ec0bb1052))) (q (q (w 0x49c14683930a8a 0x1a2c35286b501de 0x189202cc2470492 0xf4c1c9832d0586) (w 0xb9c10c833b0aaa 0x16402a80a90c56 0x304021801d0002 0x20a405384910aba)) (q (w 0x4c200ec02d0176 0xb84046845304be 0x2a419d82bf06ea 0xe9405783d30f66) (w 0xb4053855d07ca 0x63c14140438526 0x136c1e781c100da 0x1b6c0ff87011212))))) (q (q (q (q (w 0xb1c04882b3012a 0x25c2b3833b01d2 0x114c1f583d307aa 0x15341de80170026) (w 0x74021802d014e 0x1904169840e8027 0x6d4098891b0e76 0x5c435f853280ab)) (q (w 0x392035c1cf0f32 0x56c08386f90252 0x154000803f00d6 0xfe01681cf0f32) (w 0xfe01f854f04ad 0x181a03cc5550121 0xdfa03dc7010a1a 0x17bc2fe85d100de))) (q (q (w 0x1bc2f640838c02 0x143418386f50db6 0x97c03d80830192 0xcec011891880df) (w 0x1bc28482db0082 0x9c43d9839300be 0xf4358402380fa 0x1e401185f90d7a)) (q (w 0x8e01f84df046a 0xa4c02180130152 0x15742488829003a 0x6c05380bb0a9a) (w 0x9ac02840138032 0xf622b829a8037 0x14c1e982b100a1 0xfe10a86a106be)))) (q (q (q (w 0x9e1b8802707a5 0x49c049844f0339 0x69c08280d480a3 0xe4c22780010056) (w 0xfc054803d00a2 0x6c1378027035a 0xc200dc03f007a 0x4400a83eb0306)) (q (w 0x73c28e801b0016 0x43c2fd400b805a 0x842f785f70bfa 0x4601683d30676) (w 0x6e2fb80c90281 0x31c22582810355 0x12141578011075a 0x2a400d81d10286))) (q (q (w 0x3042ae826f004e 0x29c0d6803f011e 0x27c05440118016 0x1a9405986b503a2) (w 0x304008868b0d62 0x2c05d85a9011e 0x4e00c80130932 0x6e34b877d0d39)) (q (w 0x8605d88290ef9 0x8601080710bd9 0x75c01b80cd0149 0x70c00040378846) (w 0x176c38b81b2807b 0xf4a028c15b02ca 0x17e1af86a10562 0x1be096885501d5)))))) (q (q (q (q (q (w 0x1a72022c2cb0089 0x1c605485550242 0x203dc1c10001 0x6a40e3407d8102) (w 0x20e45480008103 0x2042c8ad0001 0x6d4000408782fa 0x22e0d482668113)) (q (w 0x192015c1a90055 0x28c00040658352 0x2460988000811b 0x2049c90d0001) (w 0x154000405980b2 0x15600384d68003 0x14f204ac63d01e9 0x20343d288f50efa))) (q (q (w 0x25c46c8036812f 0x20a400d81650c9e 0x1c0e780bb0a3a 0x840ad801900aa) (w 0xc4215801900aa 0x1e9447a852a8037 0x4d43114037901a 0x4dc31140978c0a)) (q (w 0x1b8404b80370bce 0xa1a00dc0190036 0x59c4848417044a 0x154003804b0cd2) (w 0x1df4001404b8032 0x15cc2ac88290a9a 0xe8411280bb014e 0x12c010400391b2)))) (q (q (q (w 0x154003802d0006 0xe5431140038032 0x1bf436a83430f16 0xc400d80030dc2) (w 0x2212001c01900aa 0x73c28e804f02ca 0x25a00dc00302b6 0xc400d86e1006e)) (q (w 0x86001801910ea 0xde0e7851d00a1 0xdc2f38137003d 0x840188319009e) (w 0x1540e78799005a 0x24ba010c0030032 0xc01888750036 0x1a5c1d8801e8037))) (q (q (w 0x13c0d380370f9a 0x84018801b0632 0x73c15787990f82 0xc00c8055005a) (w 0x17dc069817e8007 0x1b41a2812d025e 0x6e34880c304be 0x1a5a010c2e70069)) (q (w 0x34c113401b8036 0x67c042812f010e 0xd6016803d00fa 0x59c24e84170121) (w 0x37424a80891212 0x1c0d08225006a 0xde00c80930006 0x153400d808d011d))))) (q (q (q (q (w 0xdc05d80a70ab2 0xc00c8055000e 0x20c10280348037 0x4e201ac07d033e) (w 0x47c02a80350002 0x600180190036 0x41405f83dd00ad 0x874036812d025e)) (q (w 0x1c000808f059e 0x6c053854d023e 0x774001801900aa 0xe22680018006) (w 0xdda000c27f0001 0x23d431a401b8236 0xde3d28199101a 0x2fc095810509ed))) (q (q (w 0xdc02a868f00ee 0x19c034869100e2 0x73c15784dd0f82 0x4001800d000e) (w 0xdc44b403d8032 0x79c23040378d22 0x59c48783b9001e 0x532007c0071212)) (q (w 0x203400781c50076 0x20408b85aa801f 0x1d24036812d025e 0x254032403b8376) (w 0x5c400780dd0076 0x76c0e78799006e 0x64000800d1022 0xf4001802d07d6)))) (q (q (q (w 0xb3c205815e801f 0xee02a86910d3a 0xee40ff81eb0089 0x236411982070312) (w 0x15641188669038a 0xc3a022c1710176 0x1074220804905c6 0x2b408c80bf07da)) (q (w 0x4bc0f681b70686 0x1b446688fd025a 0x4e404a81bb0e92 0x11424a808b00aa) (w 0x5c40cb813b02b2 0x166c3cc85590076 0x3c11281cf0176 0xc0068055000e))) (q (q (w 0x3e01e80190002 0x340478067006d 0xc00781cf09ba 0x21fa01bc0190002) (w 0x102c0a8878b0446 0x3c00386910332 0x23a00cc0370032 0x73c26e801900ce)) (q (w 0x4001800d001e 0x19d401980288003 0x1e2000c02d0002 0x1c0008697009a) (w 0x6c1bf40038026 0x1cc0d881eb0642 0x1b5409e80750b2a 0x39c00f86e90252))))))) (q (q (q (q (q (w 0xef40768257009a 0x1c002804700aa 0x153401880010026 0x73c3cc80a70922) (w 0x324039400d8006 0x1ba409e860500da 0xc006803900de 0x1c002804700aa)) (q (w 0x113401880010026 0x113400880008007 0x141f540038006 0x11340018001005a) (w 0xc00580008007 0x10c0114003889a 0x15742a6801d0526 0x2ec41480a70922))) (q (q (w 0x15400380010006 0x9a408040058026 0x1fc1df817f110a 0x15bc12a80d10f66) (w 0x1e00080c1074a 0x1c2005c27f0009 0x1a342ed825700a6 0x4053854d0016)) (q (w 0x3634780030d32 0x76426f80410461 0x176c12b800f80a6 0x3413f82930d1a) (w 0x153434c80070d1e 0x40018005014e 0x41405582bc800f 0xf4c068806b0676)))) (q (q (q (w 0x3041d2827f04aa 0xc00282250b6a 0x172006c0070002 0x6fc19a8259082a) (w 0x16a004c5e90012 0x14c19d86070436 0x1b5c004823d04ae 0x2c07880670e02)) (q (w 0x8942cd816502a6 0x137428e80a70a9a 0xc002802d039e 0x2600680070002) (w 0x1b5c312810f0579 0x7ec2f040138dda 0x72c2694019919a 0x1604088809901fe))) (q (q (w 0x19941f783df0afe 0x4c0cb80190416 0x1ac09d815902aa 0x73c26e879904ae) (w 0x1c1fd82af0b1e 0x14004827f001a 0x7fa00cc0010006 0x12f415e84850836)) (q (w 0x49c19d82b30156 0x5c091823b07a6 0x4a00bc2250b6a 0x1ac00b802b04fa) (w 0x9fc1498019001e 0xc003800d0012 0x2a002c0050002 0x1a2c35a836d00ce))))) (q (q (q (q (w 0x141218241002a 0xb400181cf09ba 0x1a3c346827e800b 0x153406086990bb6) (w 0x9bc008808f014e 0x1e0008003000a 0x1b5c30380c90041 0x137400381d1005e)) (q (w 0x30402f81cf00b6 0x9bc0088027011e 0x14000802d0006 0xfd40fe8058800f) (w 0x1a2c120824308ae 0x1405384910d6a 0xe0008003000e 0x14c15082390465))) (q (q (w 0x8941f185b50bb2 0x1a0420b86750062 0x4001802d0d0e 0x3040b58678800b) (w 0x184401283d30726 0x20a003c02d0d06 0x1ec1e2823300da 0x10c24d82d30cf2)) (q (w 0x1c2a680350bb2 0xb433880a70922 0x77400280010006 0x43c0c44005800a) (w 0x16c03a80628013 0x9bc018803f0bb2 0x1434080010cea 0x19e2005c003005a)))) (q (q (q (w 0x304163805b081e 0x19d404781ad007e 0x1a0c00286810002 0x16001802d0016) (w 0xdec003400b889a 0x45c36885b0800f 0x69406883bf0936 0xe9440880610f66)) (q (w 0x36149802d0cea 0x3433c80090d05 0x1c002861104fe 0xc01686710016) (w 0xb424d40018002 0x23c016802505d2 0x180050002 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h79 h80 h94 h95 h96 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2261231 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1391 u123 123),(R (R Z2616 u55 55) u59 59),Z3932⟩,⟨(R u79 Z334 79),(R u98 Z1837 98),(R Z2963 u125 125),Z4044⟩,⟨(R Z616 u80 80),Z2114,Z3519,Z4160⟩,⟨(R u82 Z1007 82),(R Z2300 u61 61),Z3774,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z100 1),(R u96 Z1438 96),Z2671,(R Z3954 u78 78)⟩,⟨(R u1 Z420 1),(R u34 Z1910 34),(R Z3094 u59 59),Z4082⟩,⟨Z680,Z2185,Z3591,Z680⟩,⟨(R (R Z1074 u86 86) u93 93),Z2356,Z3830,(R (R Z1074 u86 86) u93 93)⟩⟩,⟨⟨Z186,(R u98 (R u65 Z1694 65) 98),(R u56 Z2756 56),Z3998⟩,⟨Z515,(R (R u39 Z1982 39) u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4115⟩,⟨(R u18 (R u1 Z840 1) 18),Z2228,Z3665,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u96 Z1213 96),Z2450,Z3875,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1764 39),(R u56 (R Z2880 u55 55) 56),Z4024⟩,⟨(R u79 Z551 79),Z2064,Z3351,Z4135⟩,⟨Z938,Z2256,Z3733,Z938⟩,⟨(R u18 Z1297 18),Z2513,Z3908,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1397,(R u119 Z2626 119),Z3937⟩,⟨Z377,Z1852,Z2969,(R Z4051 u93 93)⟩,⟨Z625,(R u34 Z2126 34),Z3540,Z625⟩,⟨(R u82 Z1011 82),Z2320,Z3791,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2696 u120 120),(R Z3959 u78 78)⟩,⟨(R u65 Z434 65),(R u98 Z1932 98),Z3113,Z4086⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z2196 u59 59),Z3596,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1129,(R u126 Z2363 126),Z3837,Z1129⟩⟩,⟨⟨Z194,(R u98 Z1731 98),(R u126 Z2787 126),Z4006⟩,⟨Z522,(R u56 (R u39 Z2014 39) 56),Z3317,Z4119⟩,⟨(R u82 (R u65 Z866 65) 82),Z2233,Z3683,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,Z2458,Z3883,Z1235⟩⟩,⟨⟨Z262,Z1781,Z2922,Z4028⟩,⟨(R u79 Z557 79),Z2077,Z3399,Z4141⟩,⟨Z961,Z2261,Z3739,Z961⟩,⟨Z1344,Z2539,Z3913,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1404,(R u119 Z2639 119),(R Z3944 u78 78)⟩,⟨Z389,(R u39 Z1868 39),Z2994,(R Z4056 u93 93)⟩,⟨Z637,(R u98 Z2151 98),Z3560,Z637⟩,⟨Z1025,(R (R Z2328 u111 111) u125 125),Z3806,Z1025⟩⟩,⟨⟨(R u65 Z128 65),(R u96 (R u94 Z1643 94) 96),(R (R Z2724 u55 55) u61 61),Z3984⟩,⟨(R u65 Z447 65),(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),Z4092⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2218 u111 111),Z3633,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u63 Z2385 63),Z3849,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1739 98),(R u127 (R u119 Z2850 119) 127),Z4012⟩,⟨Z542,(R u39 Z2020 39),Z3327,Z4125⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2240,Z3697,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨Z1248,(R (R Z2482 u111 111) u128 128),Z3895,Z1248⟩⟩,⟨⟨Z306,Z1799,(R (R Z2938 u59 59) u61 61),(R Z4034 u93 93)⟩,⟨Z573,Z2091,Z3456,Z4147⟩,⟨Z967,Z2268,Z3756,Z967⟩,⟨(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3921,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1427 96),(R u56 Z2653 56),(R Z3950 u78 78)⟩,⟨(R Z403 u80 80),Z1898,Z3071,(R Z4060 u93 93)⟩,⟨(R (R Z669 u78 78) u93 93),(R u98 Z2160 98),Z3577,(R (R Z669 u78 78) u93 93)⟩,⟨Z1039,Z2338,Z3823,Z1039⟩⟩,⟨⟨(R Z165 u2 2),(R u34 (R u1 Z1668 1) 34),Z2732,Z3992⟩,⟨Z460,(R u98 Z1949 98),(R u126 (R u94 Z3222 94) 126),Z4098⟩,⟨Z795,(R (R Z2222 u111 111) u123 123),Z3641,Z795⟩,⟨(R Z1176 u95 95),(R u63 (R u39 Z2396 39) 63),Z3861,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1746,(R u56 Z2873 56),(R Z4018 u93 93)⟩,⟨Z546,Z2052,Z3335,Z4130⟩,⟨Z934,Z2252,Z3719,Z934⟩,⟨Z1277,Z2488,Z3901,Z1277⟩⟩,⟨⟨(R u39 Z319 39),(R u98 Z1827 98),Z2958,Z4040⟩,⟨Z590,Z2103,Z3493,Z4153⟩,⟨(R u18 Z985 18),Z2276,Z3763,(R u18 Z985 18)⟩,⟨Z1381,(R u98 (R u82 Z2587 82) 98),Z3927,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3933⟩,⟨(R u79 Z340 79),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),Z4045⟩,⟨(R Z617 u80 80),Z2115,Z3536,Z4165⟩,⟨(R u82 Z1008 82),(R Z2302 u61 61),Z3784,(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z101 1),(R u96 Z1439 96),Z2681,(R Z3955 u78 78)⟩,⟨(R u1 Z421 1),(R u34 Z1916 34),(R Z3096 u59 59),Z4083⟩,⟨(R Z694 u30 30),(R Z2191 u59 59),Z3593,(R Z694 u30 30)⟩,⟨(R u18 Z1077 18),Z2357,Z3831,(R u18 Z1077 18)⟩⟩,⟨⟨Z187,(R u98 (R u65 Z1695 65) 98),(R u56 Z2757 56),Z4000⟩,⟨Z516,(R (R u39 Z1983 39) u55 55),(R u63 (R u56 Z3269 56) 63),Z4116⟩,⟨(R u82 (R u65 Z859 65) 82),Z2229,Z3671,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1216 96),Z2453,Z3880,(R u96 Z1216 96)⟩⟩,⟨⟨Z249,(R u39 Z1765 39),(R u56 (R Z2883 u55 55) 56),Z4025⟩,⟨Z554,Z2065,Z3392,Z4136⟩,⟨Z951,Z2257,Z3735,Z951⟩,⟨(R u18 Z1303 18),Z2525,Z3909,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1398,(R u119 Z2627 119),Z3938⟩,⟨Z378,(R u39 Z1854 39),(R Z2990 u62 62),(R Z4052 u93 93)⟩,⟨Z626,(R u34 Z2128 34),Z3542,Z626⟩,⟨(R u82 Z1012 82),(R (R Z2323 u111 111) u125 125),Z3799,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2700,Z3981⟩,⟨(R u65 Z437 65),(R u98 Z1936 98),Z3117,Z4089⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2200,Z3613,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1141,(R u126 Z2367 126),Z3842,Z1141⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1735 98),(R (R Z2802 u86 86) u120 120),Z4007⟩,⟨Z528,(R u39 Z2015 39),Z3318,Z4121⟩,⟨(R u18 (R Z900 u2 2) 18),Z2235,Z3684,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1236,Z2459,Z3884,Z1236⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),Z1792,(R (R Z2933 u59 59) u61 61),Z4029⟩,⟨Z562,Z2080,Z3432,Z4142⟩,⟨Z963,Z2262,Z3741,Z963⟩,⟨Z1355,(R u34 (R u18 Z2551 18) 34),Z3915,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1414,(R Z2644 u123 123),(R (R Z3945 u78 78) u93 93)⟩,⟨Z398,Z1877,(R u126 Z2997 126),(R Z4057 u93 93)⟩,⟨Z638,(R u98 Z2154 98),Z3572,Z638⟩,⟨Z1032,Z2329,Z3810,Z1032⟩⟩,⟨⟨(R u65 Z129 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),(R Z3985 u93 93)⟩,⟨(R u65 Z449 65),(R u98 Z1943 98),(R (R Z3122 u123 123) u128 128),Z4093⟩,⟨Z788,(R (R Z2219 u111 111) u123 123),Z3635,Z788⟩,⟨(R (R Z1155 u31 31) u55 55),(R u63 Z2388 63),Z3854,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1740 98),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4013⟩,⟨(R u79 Z543 79),(R u56 (R u39 Z2021 39) 56),Z3328,Z4126⟩,⟨Z917,Z2241,Z3706,Z917⟩,⟨Z1254,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3896 u78 78),Z1254⟩⟩,⟨⟨(R u39 Z307 39),(R u34 Z1811 34),Z2946,Z4036⟩,⟨Z575,Z2093,Z3458,Z4148⟩,⟨Z970,Z2271,Z3758,Z970⟩,⟨(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3922,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1428,Z2656,(R Z3951 u78 78)⟩,⟨(R Z404 u80 80),(R Z1900 u103 103),Z3085,(R Z4062 u93 93)⟩,⟨Z675,(R u98 Z2161 98),Z3578,Z675⟩,⟨Z1044,Z2342,Z3826,Z1044⟩⟩,⟨⟨Z173,(R u34 (R u1 Z1669 1) 34),(R u119 Z2738 119),Z3995⟩,⟨Z471,(R u39 Z1959 39),(R u126 (R u94 Z3223 94) 126),Z4099⟩,⟨(R u18 (R u1 Z833 1) 18),Z2223,Z3644,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,(R u63 (R u39 Z2399 39) 63),Z3864,Z1182⟩⟩,⟨⟨(R u65 Z232 65),(R u39 Z1751 39),(R u56 Z2876 56),Z4020⟩,⟨Z547,Z2055,Z3337,Z4131⟩,⟨Z935,Z2253,Z3721,Z935⟩,⟨(R (R Z1282 u90 90) u93 93),Z2499,(R Z3902 u93 93),(R (R Z1282 u90 90) u93 93)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z4041⟩,⟨Z599,Z2106,Z3495,Z4155⟩,⟨(R u82 Z997 82),Z2281,Z3764,(R u82 Z997 82)⟩,⟨(R Z1388 u95 95),Z2594,Z3929,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3934⟩,⟨(R u79 Z343 79),(R u98 Z1839 98),Z2965,Z4047⟩,⟨Z618,Z2117,Z3538,Z618⟩,⟨(R u82 Z1009 82),Z2307,Z3787,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z103 1),Z1440,Z2682,(R Z3956 u78 78)⟩,⟨(R u1 Z423 1),(R u34 Z1922 34),Z3111,Z4084⟩,⟨(R Z695 u30 30),(R Z2193 u59 59),Z3594,(R Z695 u30 30)⟩,⟨(R u18 Z1083 18),(R u126 Z2358 126),Z3832,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R Z1729 u2 2) 34),(R u56 Z2769 56),Z4004⟩,⟨Z520,(R (R u39 Z1984 39) u55 55),(R u63 Z3270 63),Z4117⟩,⟨(R u82 (R u65 Z862 65) 82),Z2230,Z3680,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1225 96),Z2456,Z3881,(R u96 Z1225 96)⟩⟩,⟨⟨Z255,Z1770,(R u56 (R Z2884 u55 55) 56),Z4026⟩,⟨(R u79 Z555 79),Z2067,Z3395,Z4138⟩,⟨Z952,Z2258,Z3737,Z952⟩,⟨Z1341,Z2537,Z3911,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1402,(R u119 Z2632 119),(R Z3942 u78 78)⟩,⟨Z385,(R u39 Z1866 39),(R Z2991 u62 62),(R Z4054 u93 93)⟩,⟨Z627,(R u98 Z2145 98),Z3543,Z627⟩,⟨Z1021,(R (R Z2325 u111 111) u125 125),Z3801,Z1021⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3982⟩,⟨(R u65 Z443 65),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z4090⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2205,Z3620,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u126 Z2369 126),Z3847,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1736 98),(R u127 (R u119 Z2843 119) 127),Z4008⟩,⟨Z532,(R u39 Z2016 39),Z3321,Z4122⟩,⟨(R u82 Z901 82),Z2236,Z3686,(R u82 Z901 82)⟩,⟨Z1242,Z2460,Z3885,Z1242⟩⟩,⟨⟨Z300,(R Z1794 u103 103),(R (R Z2934 u59 59) u61 61),Z4031⟩,⟨Z565,Z2086,Z3434,Z4143⟩,⟨Z964,Z2266,Z3745,Z964⟩,⟨(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3916,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1425 96),Z2647,(R Z3947 u78 78)⟩,⟨(R Z400 u80 80),Z1886,(R u126 Z3003 126),(R Z4058 u93 93)⟩,⟨(R u79 Z657 79),(R u98 Z2157 98),Z3574,(R u79 Z657 79)⟩,⟨Z1037,Z2333,Z3813,Z1037⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1663 1) 34),(R u119 Z2727 119),(R Z3986 u93 93)⟩,⟨(R u65 Z450 65),(R u98 Z1944 98),(R Z3123 u128 128),Z4094⟩,⟨Z790,(R Z2220 u123 123),Z3637,Z790⟩,⟨(R u119 Z1165 119),(R u63 (R u39 Z2390 39) 63),Z3858,(R u119 Z1165 119)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1742 98),(R u56 Z2871 56),Z4014⟩,⟨(R u79 Z544 79),(R u56 Z2028 56),Z3331,Z4127⟩,⟨Z922,Z2242,Z3716,Z922⟩,⟨Z1259,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3899,Z1259⟩⟩,⟨⟨(R u39 Z310 39),(R u34 Z1815 34),Z2947,Z4037⟩,⟨Z584,Z2096,Z3488,Z4149⟩,⟨(R u18 Z971 18),Z2273,Z3760,(R u18 Z971 18)⟩,⟨Z1370,(R u98 (R u82 Z2583 82) 98),Z3923,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1429,(R u56 Z2664 56),(R Z3952 u78 78)⟩,⟨(R Z405 u80 80),(R Z1901 u103 103),Z3086,(R Z4063 u93 93)⟩,⟨Z676,Z2170,Z3579,Z676⟩,⟨(R (R Z1070 u86 86) u93 93),Z2344,Z3828,(R (R Z1070 u86 86) u93 93)⟩⟩,⟨⟨Z175,(R u98 (R u65 Z1689 65) 98),(R Z2751 u125 125),Z3996⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R u39 Z1965 39),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4100⟩,⟨(R u18 (R u1 Z836 1) 18),Z2224,Z3649,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u56 Z1186 56),Z2435,Z3866,(R u56 Z1186 56)⟩⟩,⟨⟨(R u65 Z233 65),(R u39 Z1752 39),(R u56 Z2877 56),Z4021⟩,⟨Z548,(R (R Z2058 u103 103) u120 120),Z3339,Z4133⟩,⟨Z936,Z2254,Z3722,Z936⟩,⟨(R (R Z1286 u90 90) u93 93),Z2511,Z3905,(R (R Z1286 u90 90) u93 93)⟩⟩,⟨⟨Z329,(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z4042⟩,⟨(R Z612 u80 80),Z2109,Z3496,Z4156⟩,⟨(R u82 Z998 82),(R Z2297 u61 61),Z3765,(R u82 Z998 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2610,Z3930,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1394,(R u119 Z2621 119),Z3935⟩,⟨(R Z349 u103 103),(R u98 Z1841 98),Z2968,Z4048⟩,⟨Z624,(R u34 Z2125 34),Z3539,Z624⟩,⟨(R u82 Z1010 82),Z2309,Z3789,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1444 u90 90),Z2693,(R Z3958 u78 78)⟩,⟨(R u1 Z426 1),Z1929,Z3112,Z4085⟩,⟨(R u79 Z761 79),(R Z2195 u59 59),Z3595,(R u79 Z761 79)⟩,⟨(R u18 Z1089 18),(R u126 Z2361 126),Z3835,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1730 98),(R Z2778 u62 62),Z4005⟩,⟨Z521,Z2011,(R u63 (R u56 Z3272 56) 63),Z4118⟩,⟨(R u82 (R u65 Z864 65) 82),Z2231,Z3682,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1231 u86 86) u120 120),Z2457,Z3882,(R (R Z1231 u86 86) u120 120)⟩⟩,⟨⟨Z261,Z1780,Z2912,Z4027⟩,⟨(R u79 Z556 79),Z2076,Z3397,Z4139⟩,⟨Z960,Z2259,Z3738,Z960⟩,⟨Z1343,Z2538,Z3912,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1403,(R u119 Z2633 119),(R Z3943 u78 78)⟩,⟨Z386,(R u39 Z1867 39),(R u126 Z2992 126),(R Z4055 u93 93)⟩,⟨Z628,(R u98 Z2148 98),Z3553,Z628⟩,⟨Z1023,(R (R Z2326 u111 111) u125 125),Z3803,Z1023⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1473 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3983⟩,⟨(R u65 Z446 65),(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),Z4091⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2217 u111 111) u123 123),Z3632,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2377 u78 78),Z3848,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1737 98),(R u127 (R u119 Z2847 119) 127),Z4011⟩,⟨(R u79 Z539 79),(R u56 (R u39 Z2019 39) 56),Z3325,Z4124⟩,⟨(R u82 Z909 82),Z2239,Z3688,(R u82 Z909 82)⟩,⟨Z1247,Z2472,Z3886,Z1247⟩⟩,⟨⟨(R u39 Z304 39),(R Z1795 u103 103),(R (R Z2935 u59 59) u61 61),Z4032⟩,⟨Z571,Z2089,Z3437,Z4144⟩,⟨Z966,Z2267,Z3749,Z966⟩,⟨(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),(R Z3918 u78 78),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 Z1426 96),(R u56 Z2652 56),(R Z3948 u78 78)⟩,⟨(R Z401 u80 80),Z1887,(R Z3015 u90 90),(R Z4059 u93 93)⟩,⟨(R u79 Z659 79),(R u98 Z2158 98),Z3575,(R u79 Z659 79)⟩,⟨Z1038,Z2336,Z3816,Z1038⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1666 1) 34),(R u119 Z2729 119),Z3990⟩,⟨(R u65 Z452 65),(R u98 Z1948 98),(R u126 (R u94 Z3221 94) 126),Z4097⟩,⟨Z792,(R (R Z2221 u111 111) u123 123),Z3639,Z792⟩,⟨(R u119 Z1174 119),(R u63 Z2394 63),Z3860,(R u119 Z1174 119)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 (R Z1745 u66 66) 98),(R u56 Z2872 56),Z4017⟩,⟨(R u79 Z545 79),(R u56 Z2031 56),Z3333,Z4128⟩,⟨Z926,Z2250,Z3718,Z926⟩,⟨Z1260,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3900,Z1260⟩⟩,⟨⟨(R u39 Z316 39),(R u98 Z1826 98),Z2948,Z4039⟩,⟨Z588,Z2102,Z3491,Z4150⟩,⟨(R u18 Z974 18),Z2275,Z3762,(R u18 Z974 18)⟩,⟨Z1375,(R u98 (R u82 Z2586 82) 98),(R Z3924 u93 93),Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1437 96),(R u56 Z2665 56),(R Z3953 u78 78)⟩,⟨(R u1 Z417 1),Z1905,(R Z3092 u59 59),Z4081⟩,⟨Z678,Z2179,Z3589,Z678⟩,⟨(R Z1072 u86 86),(R Z2354 u62 62),Z3829,(R Z1072 u86 86)⟩⟩,⟨⟨Z185,(R u98 (R u65 Z1692 65) 98),Z2753,Z3997⟩,⟨Z512,(R (R u39 Z1979 39) u55 55),(R u63 Z3235 63),Z4114⟩,⟨(R u18 (R u1 Z838 1) 18),Z2226,Z3661,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u56 Z1192 56),Z2446,Z3868,(R u56 Z1192 56)⟩⟩,⟨⟨(R u65 Z237 65),(R u39 Z1763 39),(R u56 Z2879 56),Z4023⟩,⟨(R u79 Z550 79),(R (R Z2060 u103 103) u120 120),Z3341,Z4134⟩,⟨Z937,Z2255,Z3724,Z937⟩,⟨(R u18 Z1290 18),Z2512,Z3907,(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),Z4043⟩,⟨(R Z614 u80 80),Z2112,Z3506,Z4159⟩,⟨(R u82 Z1000 82),(R Z2299 u61 61),Z3773,(R u82 Z1000 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3931,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
