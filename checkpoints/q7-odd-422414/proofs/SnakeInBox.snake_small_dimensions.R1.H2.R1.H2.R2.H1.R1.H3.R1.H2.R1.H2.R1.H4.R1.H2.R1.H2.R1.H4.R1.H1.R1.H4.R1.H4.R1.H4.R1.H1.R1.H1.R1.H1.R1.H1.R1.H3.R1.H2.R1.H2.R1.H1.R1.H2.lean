import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2577052 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15704342629) (lf 90119) (lf 90119)) (lf 96218610196615) (lf 7315529805) (lf 8389566579)) (node (lf 2080514063) (lf 1433647) (lf 16443449557) (lf 3162419)) (node (lf 30238650327059) (lf 12685058227) (lf 139103322218701) (lf 15369175064)) (node (lf 18144022454287) (lf 491552) (lf 58830449360938) (lf 102266258800686))) (node (node (node (lf 2617368583) (lf 138554572243056) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 4966629390) (lf 1990839)) (node (lf 711647915559436422) (lf 96218677297294) (lf 729161) (lf 3293523)) (node (lf 819742003734659206) (lf 12416639155) (lf 123709823844560) (lf 827420)) (node (lf 2214846493) (lf 1679561) (lf 110016824868412175078228012) (lf 123157516910646))) (node (node (lf 110510650499207) (lf 90067113590792198824411146) (lf 132505178579089) (lf 139104664527069)) (node (lf 936845489248256136) (lf 132503030849705) (lf 50583642390554) (lf 3252619)) (node (lf 17044376608787) (lf 32989308665882) (lf 1941733) (lf 10604027934)) (node (lf 6509830161) (lf 5436416071) (lf 62129722499121) (lf 133053390143546))) (node (node (lf 13624254603) (lf 3288703019) (lf 102158438020455122562727954) (lf 3350935)) (node (lf 12013756563) (lf 102816619602099) (lf 51133398229021) (lf 126453501706256)) (node (lf 120407194820755) (lf 8389107771) (lf 7047274537) (lf 14631067738)) (node (lf 1876137) (lf 7181393995) (lf 1990771) (lf 14630559834)))) (node (node (node (node (lf 1204359) (lf 16241279077) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 15906480331) (lf 8389566549)) (node (lf 3154239499) (lf 25841409253391) (lf 5973368855) (lf 3277117)) (node (lf 2080563207) (lf 12416622741) (lf 53332555800657) (lf 133051108442136)) (node (lf 17594266632206) (lf 614467) (lf 129207851638955) (lf 123156980039726))) (node (node (lf 2582715319200744800263) (lf 12416524425) (lf 6510223433) (lf 7785480280)) (node (lf 26940249612303) (lf 62125695688745) (lf 5973385241) (lf 3318163)) (node (lf 101715094462601) (lf 12282388631) (lf 106994141352965631956762658) (lf 16107044892)) (node (lf 2214846481) (lf 1876173) (lf 132507057873069) (lf 128655075131446))) (node (node (lf 110512261243017) (lf 129204361732267) (lf 132506252353681) (lf 139104597409980)) (node (lf 1812127763) (lf 797232803100295312) (lf 120960977617098) (lf 9663905808)) (node (lf 50029725442067) (lf 103916399648923) (lf 56631493189671) (lf 131951999451166)) (node (lf 417827) (lf 7047094345) (lf 62129655382064) (lf 1876035))) (node (node (lf 11476885643) (lf 3288702989) (lf 1089987672217763986) (lf 3244315)) (node (lf 46732801187861) (lf 133603213631667) (lf 68725987057741) (lf 138548129792016)) (node (lf 120409073868947) (lf 8389107765) (lf 132506789404873) (lf 1335397)) (node (lf 1026919682631073954) (lf 99740291233316286277107722) (lf 63779392733234) (lf 131956025983066)))) (node (node (node (node (lf 1335435) (lf 128658296356966) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 14027432077) (lf 139104664576213)) (node (lf 3154370575) (lf 25841342136334) (lf 5906251798) (lf 3227973)) (node (lf 87421443301523) (lf 16443154581) (lf 53332488683552) (lf 1335324)) (node (lf 87421510402190) (lf 1663171) (lf 129207784521898) (lf 128654538260526))) (node (node (lf 10134610055) (lf 1400875) (lf 6510223377) (lf 2072701)) (node (lf 44533509398537) (lf 7583703085) (lf 123709622493337) (lf 3211625)) (node (lf 119309428007049) (lf 101717107875993) (lf 8929260084949279064226) (lf 10940039198)) (node (lf 2214830105) (lf 598087) (lf 139104396091565) (lf 13087752250))) (node (node (lf 1138699) (lf 129205167055019) (lf 6107603027) (lf 3162371)) (node (lf 5570256915) (lf 32439284441139) (lf 1810525) (lf 95667175669776)) (node (lf 32437673615371) (lf 103366643826858) (lf 56631426072614) (lf 11678277678)) (node (lf 1466531) (lf 14564335817) (lf 132507057660081) (lf 15436636262))) (node (node (lf 95117487743115) (lf 12684992683) (lf 7852433491) (lf 3260709)) (node (lf 1237015) (lf 8929043885775664726162) (lf 105180088500219139439820828) (lf 10939990040)) (node (lf 981886983751221386) (lf 68723570810909) (lf 1080992018976014504) (lf 15704809578)) (node (lf 56628540153895) (lf 981896882577490058) (lf 16443662547) (lf 15369764960)))) (node (node (node (node (lf 873787397950750854) (lf 131957099724906) (lf 873787397950750854) (lf 873787397950750854)) (lf 7046832169) (lf 5033746447) (lf 1135041812513980596)) (node (lf 96216999387271) (lf 96218744414351) (lf 729173) (lf 3244363)) (node (lf 100615582834823) (lf 3691397158) (lf 123709823844560) (lf 548892)) (node (lf 10671538318) (lf 11953940565911115726914) (lf 68726792478765) (lf 102266795671606))) (node (node (lf 13355901063) (lf 32438747488267) (lf 62128917192721) (lf 68727262249052)) (node (lf 792713258540826760) (lf 91882494582086001678942224) (lf 1794139) (lf 3309933)) (node (lf 7969822186296669536392) (lf 33539064487963) (lf 893029) (lf 10603749406)) (node (lf 6509830173) (lf 127007083520135) (lf 9298226494919463764140) (lf 15369453626))) (node (node (lf 2885902347) (lf 8633859947400709554314) (lf 7718264915) (lf 3260675)) (node (lf 12013707411) (lf 63225878470707) (lf 53332555816989) (lf 119856431841296)) (node (lf 50031738707979) (lf 1548349) (lf 1044962122311188646) (lf 12483584058)) (node (lf 1417379) (lf 14564270217) (lf 1085497268139327664) (lf 16241279043))) (node (node (lf 17043571204107) (lf 15906250925) (lf 14564368595) (lf 3211559)) (node (lf 30238650343447) (lf 7852171315) (lf 139103322218715) (lf 13087473688)) (node (lf 3394471143134332141580) (lf 103916332548268) (lf 58830516477995) (lf 16241680498)) (node (lf 56628540137479) (lf 5436448843) (lf 16309313715) (lf 133055940280416))))) (node (node (node (node (node (lf 155655) (lf 15705350250) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 7315628109) (lf 7852679253)) (node (lf 3154255887) (lf 26941189349415) (lf 16443482325) (lf 3277107)) (node (lf 2080563219) (lf 12148170901) (lf 1008927827197329612) (lf 126454038577176)) (node (lf 18144022421519) (lf 4026925088) (lf 130307900334283) (lf 11677491246))) (node (node (node (lf 4764852231) (lf 138554706460786) (lf 4764852231) (lf 4764852231)) (lf 12416589993) (lf 1712209) (lf 1892535)) (node (lf 783705509597364358) (lf 1450033) (lf 729113) (lf 3342675)) (node (lf 1253401) (lf 12416639143) (lf 1859683) (lf 1875996)) (node (lf 53328528793629) (lf 1745097) (lf 110016824881924623227781164) (lf 12214640694))) (node (node (lf 110511187370119) (lf 90068884478223274941366282) (lf 132506252353737) (lf 139104664395965)) (node (lf 936845489248239752) (lf 132503030849681) (lf 50033282596890) (lf 3187075)) (node (lf 17044376608779) (lf 32989308600346) (lf 2007269) (lf 15369224222)) (node (lf 1335331) (lf 5973286983) (lf 62129454063665) (lf 138550948364346))) (node (node (lf 10403045515) (lf 4094009387) (lf 133605361361107) (lf 3178765)) (node (lf 14161240211) (lf 102816485367955) (lf 68725718605853) (lf 128652524994576)) (node (lf 102815008776331) (lf 68723570860085) (lf 7584161865) (lf 15033172003)) (node (lf 1482925) (lf 6107521035) (lf 64329148555347) (lf 15369715802)))) (node (node (node (node (lf 1335431) (lf 16242221170) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 13758980237) (lf 8389566517)) (node (lf 25840603750407) (lf 26391433527334) (lf 5973270551) (lf 3350935)) (node (lf 3691241495) (lf 16443187381) (lf 53332555735073) (lf 138548666662936)) (node (lf 17594266599438) (lf 680003) (lf 129758144512202) (lf 11677769774))) (node (node (lf 9597689991) (lf 15637881001) (lf 7583965257) (lf 950376)) (node (lf 44532435656719) (lf 3288719377) (lf 6510288969) (lf 3162467)) (node (lf 119307280507017) (lf 12282290327) (lf 106994141370980030466244642) (lf 16241279004)) (node (lf 53328528793617) (lf 1876181) (lf 139104127639757) (lf 131953610063926))) (node (node (lf 900812294115631238) (lf 102815948431499) (lf 1008921229187940496) (lf 139104597278908)) (node (lf 3422740499) (lf 1080961229026328744) (lf 120960977617050) (lf 86871082516496)) (node (lf 50031738724379) (lf 103916399583387) (lf 57181517660230) (lf 133051511095326)) (node (lf 811043) (lf 7047159881) (lf 62129386946608) (lf 1597541))) (node (node (lf 13624369291) (lf 7315267629) (lf 1744981) (lf 3178789)) (node (lf 10182981059645284720658) (lf 133603213598867) (lf 53332555702301) (lf 10200776728)) (node (lf 120409073868939) (lf 4094009373) (lf 132506789404841) (lf 15435874339)) (node (lf 1368103) (lf 129207314784459) (lf 63779392602162) (lf 133055537627226)))) (node (node (node (node (lf 1597579) (lf 131956831289446) (lf 1597579) (lf 1597579)) (lf 1384489) (lf 15906611405) (lf 139104664576181)) (node (lf 87420906365067) (lf 97318524510375) (lf 5906153494) (lf 3260741)) (node (lf 100615582834835) (lf 9002857885867424759956) (lf 53332488618016) (lf 11677319196)) (node (lf 87421510402190) (lf 1728707) (lf 1941613) (lf 131953073193006))) (node (node (lf 11208351879) (lf 32438747504683) (lf 7583965201) (lf 68727329366109)) (node (lf 44533509529617) (lf 3288670225) (lf 123709622395033) (lf 3342697)) (node (lf 828746454143238280) (lf 101717040857256) (lf 8929278099347788546210) (lf 95668115193886)) (node (lf 53328528777241) (lf 843847) (lf 139104127393965) (lf 119859250413626))) (node (node (lf 1812062219) (lf 129204361715851) (lf 7718215763) (lf 3187075)) (node (lf 5570453523) (lf 63225610018867) (lf 53332555817045) (lf 100065222246416)) (node (lf 50029859659787) (lf 103366643826842) (lf 15638257891) (lf 12214255651)) (node (lf 1859747) (lf 15638077641) (lf 132506789224625) (lf 15705071722))) (node (node (lf 112711552868493) (lf 15906218155) (lf 6241853525) (lf 3309861)) (node (lf 17044108140563) (lf 8929061900174174208146) (lf 105181121517887267174711324) (lf 95667712540696)) (node (lf 33537319477275) (lf 95509714816837451367415836) (lf 1925227) (lf 16107044899)) (node (lf 30239724199943) (lf 1053954476615417994) (lf 16443662515) (lf 126458870415456)))) (node (node (node (node (lf 1105927) (lf 133056611369066) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 5369315398) (lf 1103514964915290292)) (node (lf 96217938927759) (lf 96768768688294) (lf 6510288969) (lf 3293515)) (node (lf 100615985488019) (lf 3691397142) (lf 15101296856) (lf 1597468)) (node (lf 87421510402190) (lf 1646787) (lf 68727060930637) (lf 12214362166))) (node (node (lf 7305658333200028598407) (lf 58827831894059) (lf 101553901350691461164236816) (lf 68727262249020)) (node (lf 936828446616682632) (lf 97318524526737) (lf 51133398278219) (lf 3342701)) (node (lf 972878684850667656) (lf 33539064422427) (lf 958565) (lf 13087522846)) (node (lf 2214797329) (lf 126457260597442) (lf 9298240007367613317292) (lf 126456320278586))) (node (node (lf 5033385995) (lf 8633913990596238000266) (lf 6107586579) (lf 3285391)) (node (lf 10403111059) (lf 63225878437907) (lf 68725718605909) (lf 123154966773776)) (node (lf 85231410240267290920763402) (lf 4094124085) (lf 1908841) (lf 1597475)) (node (lf 1482915) (lf 1663051) (lf 132506990543024) (lf 16241942642))) (node (node (lf 1140973579) (lf 12684992653) (lf 14832804051) (lf 3162411)) (node (lf 2080579607) (lf 4094074901) (lf 139103053766869) (lf 119856968712216)) (node (lf 3394471143134332092428) (lf 138551150149804) (lf 59380809351242) (lf 16912449571)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 16309182643) (lf 138553498501216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044965) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127004935774343) (lf 14027432139) (lf 7852679221)) (node (lf 25840603750411) (lf 26941189349391) (lf 14832803989) (lf 3309875)) (node (lf 3691175955) (lf 16443154611) (lf 1135028616763703500) (lf 128653061865496)) (node (lf 17044242358287) (lf 393248) (lf 130307900334251) (lf 13087653934))) (node (node (lf 2617434119) (lf 11879653513) (lf 6510223437) (lf 16242229430)) (node (lf 783713206178758790) (lf 3288719405) (lf 6510288981) (lf 3244381)) (node (lf 396334361072549908) (lf 100617327796375) (lf 63229100089443) (lf 15435874332)) (node (lf 18144022437905) (lf 1876169) (lf 139104396091627) (lf 15369420854))) (node (node (lf 92919001391241) (lf 90068884532266470469812234) (lf 123709085524113) (lf 139104127525053)) (node (lf 1204243) (lf 132503030833297) (lf 121510733439131) (lf 3219847)) (node (lf 32437673631771) (lf 32438948806682) (lf 1892455) (lf 126454441230366)) (node (lf 319523) (lf 7047028807) (lf 62129655578704) (lf 14631329882))) (node (node (lf 11476787339) (lf 7315234859) (lf 133605361344659) (lf 3277077)) (node (lf 14161436819) (lf 133603213615283) (lf 68725987057749) (lf 131951059927056)) (node (lf 120407194820747) (lf 68723570860061) (lf 7584161833) (lf 15033720928)) (node (lf 1876141) (lf 7181262859) (lf 64329148424243) (lf 126458467762266)))) (node (node (node (node (lf 1597575) (lf 16912449637) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 14832771277) (lf 7852433461)) (node (lf 2080497671) (lf 26391433527310) (lf 5570617367) (lf 3178821)) (node (lf 3691175943) (lf 12685058197) (lf 53332287299617) (lf 10603446300)) (node (lf 17044175241230) (lf 811075) (lf 129758144512170) (lf 15369355310))) (node (node (lf 10134560903) (lf 15637749897) (lf 5436416017) (lf 950360)) (node (lf 44533509398543) (lf 7583703087) (lf 53332287234073) (lf 3309923)) (node (lf 119309428007063) (lf 828762948696850582) (lf 133606435250403) (lf 16912449564)) (node (lf 6509830175) (lf 1026937276964864194) (lf 139104127639725) (lf 133053121708086))) (node (node (lf 900812294652502150) (lf 129205167038635) (lf 1080978823225868432) (lf 139104060407996)) (node (lf 5570224147) (lf 1080961228892078224) (lf 120960977551514) (lf 9663963152)) (node (lf 32437673615379) (lf 102816351084699) (lf 57181517660198) (lf 138549069316126)) (node (lf 1368227) (lf 14027399367) (lf 132507057856721) (lf 1876163))) (node (node (lf 13624500363) (lf 7315365933) (lf 5973385299) (lf 3195173)) (node (lf 117108257235091) (lf 6863008549520194945170) (lf 68725987057693) (lf 86871619387416)) (node (lf 837756402512576650) (lf 8389107757) (lf 132506789159081) (lf 15436374118)) (node (lf 30239724216359) (lf 129207314768011) (lf 63228495937586) (lf 138553095848026)))) (node (node (node (node (lf 1335443) (lf 133056342933606) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 14832738445) (lf 139104664330421)) (node (lf 96216999387275) (lf 97318524510351) (lf 5503500310) (lf 3293509)) (node (lf 87421443301511) (lf 1499191) (lf 53332220182560) (lf 12214255644)) (node (lf 10671571094) (lf 1859779) (lf 68727060930667) (lf 133052584837166))) (node (node (lf 13355835527) (lf 58827026571307) (lf 62128917192781) (lf 68727329366077)) (node (lf 114908697059465) (lf 7583703081) (lf 123159866671304) (lf 3178861)) (node (lf 972861642219094152) (lf 1531963) (lf 827491) (lf 100066161770526)) (node (lf 2214830097) (lf 581639) (lf 9298240007368016167116) (lf 123157785346106))) (node (node (lf 2885804043) (lf 129205167022219) (lf 63228026200147) (lf 3195139)) (node (lf 10134659219) (lf 63225475784723) (lf 53332555817037) (lf 102264245534736)) (node (lf 50031738740763) (lf 103366643761306) (lf 15638257831) (lf 12215148598)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 132506990739664) (lf 16107044931))) (node (node (lf 112161729912970) (lf 12685025453) (lf 7852466261) (lf 3326245)) (node (lf 1677910035) (lf 1482805) (lf 123709890978005) (lf 100065759117336)) (node (lf 51129505521691) (lf 139100906021045) (lf 59930565173323) (lf 16107462768)) (node (lf 56628540203047) (lf 1053962173196812426) (lf 134706483585203) (lf 128657893703776)))) (node (node (node (node (lf 1006706695) (lf 138554169589866) (lf 1006706695) (lf 1006706695)) (lf 12416524455) (lf 5369315342) (lf 1135041811574325428)) (node (lf 96217938911371) (lf 96768768688270) (lf 794713) (lf 3211601)) (node (lf 100615985488007) (lf 3691298838) (lf 15101296848) (lf 14630469660)) (node (lf 18144022470681) (lf 1679555) (lf 68727060930605) (lf 13087719478))) (node (node (lf 84122371432583) (lf 58827026554891) (lf 132506252353741) (lf 68727262117948)) (node (lf 7674638247921714299016) (lf 132503030849709) (lf 50583642456138) (lf 3285391)) (node (lf 972878684850651272) (lf 32439015923739) (lf 1876195) (lf 119857371365406)) (node (lf 53328528744465) (lf 109964519030918) (lf 1974385) (lf 128655343566906))) (node (node (lf 5033517067) (lf 8633913991695749628042) (lf 7718199315) (lf 3293443)) (node (lf 12013723795) (lf 92484965266054652776169490) (lf 51133398294557) (lf 9664503824)) (node (lf 85232590957988797898440714) (lf 4094124077) (lf 7584161895) (lf 1597603)) (node (lf 1417385) (lf 6107537483) (lf 132506722107568) (lf 16913031292))) (node (node (lf 17043571204103) (lf 15906349229) (lf 16443416787) (lf 3309867)) (node (lf 1677910023) (lf 7852236853) (lf 139103053766861) (lf 123155503644696)) (node (lf 1302559) (lf 4094042145) (lf 59380809351210) (lf 16912769148)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 1099011914909499570) (lf 15435874405))))) (node (node (node (node (node (lf 1138823) (lf 16108003440) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 14832738507) (lf 68727329415253)) (node (lf 2080497675) (lf 26941189316623) (lf 9003002018649834406036) (lf 3326259)) (node (lf 30238650327047) (lf 12685090997) (lf 1843297) (lf 131951596797976)) (node (lf 17594266632214) (lf 581699) (lf 130307900137643) (lf 119858445107246))) (node (node (lf 4764917767) (lf 15637815465) (lf 7583965261) (lf 7852597337)) (node (lf 1187857) (lf 3288719401) (lf 53332287332377) (lf 3342685)) (node (lf 396334361072549896) (lf 12282388647) (lf 106993846205060452603936802) (lf 15704342556)) (node (lf 2214846489) (lf 1745101) (lf 132507057873101) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 102816082665643) (lf 132505178546321) (lf 139104597410012)) (node (lf 1812111379) (lf 132503030800529) (lf 121510733373595) (lf 83572547584016)) (node (lf 50029859676187) (lf 103916399648939) (lf 57731273482279) (lf 128653464518686)) (node (lf 352291) (lf 5973352521) (lf 62129655578672) (lf 15033983072))) (node (node (lf 13624270987) (lf 4094042157) (lf 981901281160872082) (lf 3277079)) (node (lf 7748434236364146507923) (lf 102816619585683) (lf 53332555767837) (lf 133050571571216)) (node (lf 120409073901723) (lf 4094074909) (lf 108807456308923179341512744) (lf 1876003)) (node (lf 1876149) (lf 58829979607051) (lf 63779392733266) (lf 128657491050586)))) (node (node (node (node (lf 1204363) (lf 16913309820) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 15906513101) (lf 112434676543674628493180980)) (node (lf 3154239495) (lf 26391433494542) (lf 5906251846) (lf 3195205)) (node (lf 84022336846697872777953286) (lf 16443220149) (lf 53332488683600) (lf 286748)) (node (lf 87421577519247) (lf 1630403) (lf 129758144315562) (lf 126455514972206))) (node (node (lf 11208302727) (lf 8560118009301034123400) (lf 7584096337) (lf 852056)) (node (lf 44533509398541) (lf 3288702993) (lf 6510288921) (lf 3342691)) (node (lf 119309428007061) (lf 101717107974297) (lf 8634112179769926238370) (lf 10603487262)) (node (lf 18143888220177) (lf 1630279) (lf 139104396091597) (lf 138550679928886))) (node (node (lf 900812294652559497) (lf 102816082649227) (lf 1728595) (lf 1139544861982818492)) (node (lf 3422773267) (lf 1466419) (lf 120410617757850) (lf 10939924496)) (node (lf 50029859659795) (lf 846779546229620890) (lf 57181517430822) (lf 11677319203)) (node (lf 1400995) (lf 14564270279) (lf 132507057856689) (lf 15435874371))) (node (node (lf 9887797121270329483274) (lf 11879686315) (lf 6241820755) (lf 3227941)) (node (lf 116560313360530) (lf 8929061901273753084066) (lf 68725718491165) (lf 10200834072)) (node (lf 981871590588432522) (lf 8389107741) (lf 1049465172316979368) (lf 15704342563)) (node (lf 56628003282983) (lf 1053962173263995074) (lf 16443662563) (lf 15033213024)))) (node (node (node (node (lf 1597587) (lf 138553901154406) (lf 1597587) (lf 1597587)) (lf 3288670217) (lf 5436432399) (lf 1135041812513980628)) (node (lf 87420906365063) (lf 97318524477583) (lf 1777753) (lf 3342661)) (node (lf 100615985504407) (lf 30239992635415) (lf 123709823844560) (lf 12482723868)) (node (lf 10671571086) (lf 696393) (lf 62129722712109) (lf 138550143057966))) (node (node (lf 11208417415) (lf 58827831877675) (lf 62128917192777) (lf 68727329235005)) (node (lf 114910844559497) (lf 7583703057) (lf 119311240331416) (lf 3244397)) (node (lf 972878684850667668) (lf 33539064487979) (lf 860261) (lf 102265185058846)) (node (lf 53328528777233) (lf 6912794631) (lf 8855504637150434525356) (lf 12483076154))) (node (node (lf 5033287691) (lf 6862972516324592599178) (lf 63227623530515) (lf 3227907)) (node (lf 10403094675) (lf 32439284424723) (lf 68725987057755) (lf 13087408144)) (node (lf 50031738707987) (lf 102816283967642) (lf 15504007335) (lf 12482723875)) (node (lf 1384611) (lf 15638143177) (lf 132506990739632) (lf 16107724912))) (node (node (lf 1171471) (lf 11879686285) (lf 7852499029) (lf 3162407)) (node (lf 17044108140551) (lf 4094074931) (lf 123709890977997) (lf 102264782405656)) (node (lf 51131384602653) (lf 139100906021037) (lf 59930564976683) (lf 16241279011)) (node (lf 56628003266567) (lf 1679437) (lf 16309313747) (lf 131956428636256)))) (node (node (node (node (lf 1543626759) (lf 133057014022256) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 5369282574) (lf 1990887)) (node (lf 96217938911367) (lf 96768768655502) (lf 6510288921) (lf 3162451)) (node (lf 819738705199775878) (lf 30239925518358) (lf 15101264080) (lf 15033171996)) (node (lf 18144022470673) (lf 1745091) (lf 110016382146554406048989228) (lf 119858981978166))) (node (node (lf 92918464454791) (lf 58827831861259) (lf 123709085556881) (lf 68726725247036)) (node (lf 936845489248256140) (lf 97318524493969) (lf 50583642456090) (lf 3342709)) (node (lf 1269787) (lf 32989308665898) (lf 1908965) (lf 123155906297886)) (node (lf 6509830169) (lf 1646665) (lf 62129722695729) (lf 131953878499386))) (node (node (lf 10403029131) (lf 1417261) (lf 63228026183699) (lf 3326211)) (node (lf 14161207443) (lf 92487031319405306755432466) (lf 68725718605901) (lf 15369109520)) (node (lf 102815008776339) (lf 4094124061) (lf 7047274569) (lf 14630469667)) (node (lf 1482921) (lf 7181279307) (lf 1085497268139327664) (lf 123159932829786))) (node (node (lf 25840603766799) (lf 15906218125) (lf 14832836821) (lf 3211569)) (node (lf 3691192343) (lf 12416622771) (lf 139103322218709) (lf 10201374744)) (node (lf 18144022454295) (lf 491568) (lf 59380809154602) (lf 100067235512366)) (node (lf 100617059377319) (lf 6241787981) (lf 2007157) (lf 15436914790))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b42412c5390b41 0x106a413c2b7055a 0xe342a54829885e 0x72c2a6482b870e) (w 0xf441d6482d838a 0x20c641385ca905f 0x1c1a419c55d0fe5 0x61a41ac7f7095e)) (q (w 0x4fc1a9483782aa 0x20ee2ae86289073 0x1ada41ec405105d 0xe642d086910d82) (w 0x20fe12882a08b43 0xe12420c1f50515 0x13643944843855a 0xd7c39448458fd2))) (q (q (w 0xe041af871c908f 0x1ccc12887369093 0xe441ca858a9097 0x213e0aa8188909b) (w 0xa32418c55d1061 0x6a436d48518476 0xbac00c4853835a 0x1b0c340485583a2)) (q (w 0x215e1b0837e8d03 0x171a42cc30b0c39 0x20e2154c2a90aca 0x9cc324483986b2) (w 0xd841c0485b84e2 0x175242fc1ad10bb 0x11e441e48618b4a 0x1334265851b0a3a)))) (q (q (q (w 0x1a94360869090c7 0x162a278c4f10732 0x12cc28f48658b4a 0x21a604e801890cf) (w 0x21ae3bf879d0eaa 0x1df43ee88690f2d 0x21b6221851e90d3 0x1d863e287610031)) (q (w 0x21be3be87dd0031 0x1d963b287c70031 0x1d663d887590031 0x19d41cc86610d2d) (w 0x140427f83ac90e3 0x4c00b816c90e7 0x21de0b2801890eb 0xe4c264487982c2))) (q (q (w 0x150c323487b8722 0x36c090487d8a82 0x1e743aa801890ff 0x220627e83ac8eab) (w 0x1a0a441c49d0f41 0x196e33882df0cb6 0x1922442c68d0731 0x7a2443c5410a86)) (q (w 0x19d23bec80f0efa 0x65a330c1d50cc2 0x4440ca4675813a 0x66a445c15f1113) (w 0x93c3b2488d82ce 0x57c3b0488f8f12 0xa6a448c16702c6 0x2740cd489384a2))))) (q (q (q (q (w 0x9442c7489582c6 0x1eac2218872912f 0x22663ce87a50f5e 0xc3444dc48501dd) (w 0x227e22c87e4913b 0xd7c39648a1902a 0xdbc1c148a386c2 0x1eec1af8724914b)) (q (w 0x1cac1af87c0914f 0x1c4c1b787969153 0x1c9c1b7881c9157 0x22be2ae854e915b) (w 0x1d1a44dc0d71135 0x22ce3a588b18a4a 0x1f7a45ac5250fe9 0xa7245bc71f028e))) (q (q (w 0x73410748b9849e 0x175c1e9856e841f 0x51439248bb8bb6 0x177245ec7bb0e8a) (w 0x1f7a45fc3d107ae 0x230638f87fb09c6 0x65c08a811110ed 0x8ec1a148778332)) (q (w 0xe12462c3651187 0x103c2dc48c78556 0x78411585dd0bae 0x7740f183329193) (w 0x233603281969197 0x16e2467c5db103d 0xc1c1a948d18a82 0x1b0c32848d385fe)))) (q (q (q (w 0x754002866b11ab 0x8d611a823d11af 0x18b211ec55b0c55 0x25c36c48d98c06) (w 0xa4246dc1671122 0xf6402548dd8476 0x2386300874c91bf 0x194632986510009)) (q (w 0x1d92329c6010bd5 0x9bc12d48e382c2 0xe02472c2a1053e 0x73c15048e786b2) (w 0x239647288e9839a 0x1542475c1670995 0x14f429848ed83ea 0x13b431c48ef83a6))) (q (q (w 0x1a4035859091e3 0x176c1e9844a91e7 0x19c2c848f58bae 0x157431748f780ca) (w 0x23ee2d2858c91f3 0x191a47ec35f0701 0x188c29848ff8b4a 0x13ec44045318c42)) (q (w 0x240606f81949103 0x240e0f1861b10b5 0x962482c4810c35 0x17fc32549039206) (w 0x24260b484ca920f 0x242e326830f0c8d 0x243613982790539 0x243e13882750539)))))) (q (q (q (q (q (w 0x842488c21b0539 0xa74150821b006e 0x239403482a09227 0x245e16c8340922b) (w 0x246627d84630991 0x193248dc47d08d1 0x15a42ea491d8b26 0x24860b38356923f)) (q (w 0x133a491c4830c99 0x652492c3910726 0x1b0c34f4927827e 0x152a494c68d0d3f) (w 0x156c2ac492b8ab6 0x24be1ec80c2925b 0x24c63c982ab0dc9 0x24c2499c281055a))) (q (q (w 0x165431f4827904e 0x24d62ca85c89263 0xeb249bc4f70759 0x78c166493988fe) (w 0x176c113856e9277 0x13d449b493d8baa 0x24fe251862c926f 0x624a0c2530541)) (q (w 0x1a32378c6f90de2 0x1a361cc800511aa 0x235616882d711ad 0x1876321830f0c39) (w 0xeb20ebc1d70031 0x24c0cb46438886 0x147c206851a9287 0xe841d384b7128b)))) (q (q (q (w 0x65c06d8198928f 0x252e17483569293 0x146a438c87103a9 0x191a4a6c51d07a2) (w 0x7d4381494f8902 0x14be29e852e92a3 0x254e27e83eb0999 0x7524aac4f90c95)) (q (w 0x101c265465b8cb6 0xd240b64957899e 0x3ec0c3495981c2 0x2576300862c92b7) (w 0x257e1ee83e30d19 0xfca4b0c36f0701 0x258e26584c900d6 0xd4a2dcc4130b71))) (q (q (w 0x16241ab496582ce 0x25a62ca857a92cf 0x25ae0c684170981 0x25b622d84510d19) (w 0x25be25984b10759 0xa8c4b8c55b0bb9 0x190a4b9c3850c5e 0x51c2604643887a)) (q (w 0xc3c1a8497587c2 0x5140c34977860a 0x1b1c0cf86ea92f3 0x2fc015804c92f7) (w 0x135c260404d8186 0x244648882a092fb 0x162a4bfc2290095 0x10bc2e449818b56))))) (q (q (q (q (w 0x261621785129307 0x62a4c3c0930321 0x10bc2e249898102 0x263621485149317) (w 0x1c4a4c7c21b041d 0x13b428849918346 0x215413982569327 0x265e26c8712932b)) (q (w 0xe624ccc4d70a21 0x264428846978d2e 0x42c249499189a2 0x152a4cec7331337) (w 0x1e3c3c9899f8aba 0x164403289949343 0x15744c549958bf2 0x66407884929347))) (q (q (w 0x269e12a8854934b 0x10a41f1810d12d9 0x1084249848f084a 0x1e0c4d28077083e) (w 0x266c399878b0e9e 0x18843bf89a98766 0x108c28f49ab893a 0x1204241851a935b)) (q (w 0xbb40078256935f 0x21cc3258301068e 0x17f42c882730b76 0x26ce29189a09363) (w 0x1e143c687511362 0x23cc0cb49b5874e 0x16444ca89a704ae 0x108c20d49958bfa)))) (q (q (q (w 0x12c44af89b78a3e 0x4342a586f30abe 0x1e0c249810501fe 0xecc235878b0e9e) (w 0x1ccc4ca89b98a46 0x26bc4da85a91336 0x1e144d587890766 0x18843bf878f0f0e)) (q (w 0x148c4cf49bb8ea2 0x1e343a887931362 0xd124d8c3a70f0a 0x269c3998781028e) (w 0x16444ca82cf0462 0x26563c287510bfa 0x1254046845b12bd 0x51c4b5818d0836))) (q (q (w 0x1e2c3a787830216 0x189c2a5496b8766 0x16a44ca85230c72 0x120c38987971362) (w 0x125c28d84d109fe 0x26ac3c486211376 0x1e3c2c987870766 0x1e2424e8990932b)) (q (w 0x21e4264873309ea 0x1e143a88995099e 0x164c26b86389323 0x265630887970bfe) (w 0x108c4d3c3b30835 0x1e3c4ca87890a2e 0x120c240878707b6 0x26ae28d8788932b))))))) (q (q (q (q (q (q (w 0x5544be49b1893a 0x3743c081950e66 0x1d4400c885501c2 0x65c399497d8f0a) (w 0x23cc03383b31336 0xf6c3c7897d1377 0x25f6310877f0b06 0x1e5c2d288f90f25)) (q (w 0x1e1c3c4878f12fa 0x26442c189950bfa 0x26f607f831a92fb 0x18fc4dfc3650e25) (w 0x1bcc258848709a2 0x215406c8781137a 0x1e143a889bb0032 0x18842fe82cf0efe))) (q (q (w 0x108c2e249bb8f1e 0x26f437984b10a2e 0x16943c9855d0efe 0x25f44dd879710e6) (w 0x18843c785930f1a 0x26542fe82cf0f0a 0x26da4bec9910b06 0x12743c483db0766)) (q (w 0x26443c7897d092e 0x1d4443c899c92fb 0xd9431f48798f0a 0x17f442a8781132b) (w 0x1e1426884830e26 0x26c624b89b0936f 0x21e64db84cb10f2 0x184426580e10bf9)))) (q (q (q (w 0xecc43c879709f6 0x1dfc4be83ed0032 0x1d444c885830c42 0x21e63c785930f0a) (w 0x1e4a4bec1bf0a21 0x1c4a4c8c7891346 0x26ac3cb859311e2 0x17fc24086110906)) (q (w 0x1dfc4d4878e91e3 0x1e1c3c4849d0c42 0x1e3c1d989b49347 0x26a64d188f10c42) (w 0xc6c4dac0f10329 0x1644167834d136f 0x26e4310877f0bfa 0x1dfc1d9899b0e66))) (q (q (w 0x26e42c849bb8c42 0x26a42d489bb04ae 0x1dfc003878f0ea2 0x1e1c43c88f10c42) (w 0xac09a49a99346 0x25ac39981150332 0x146c26884850e26 0x125c25184a10de6)) (q (w 0x1dfc3c7846b1352 0x268c3c388790c42 0x1c1d3878507e2 0x164c4c8496b90f2) (w 0xd3412b49918f1e 0x1e024d1c5f90b22 0x18fc1ac836506a2 0x16a44d185fd0b0a))))) (q (q (q (q (w 0x13d43cb87131322 0x133c264891909a2 0x23c400385930ea2 0x14722c2c96b10f2) (w 0x125c28d49198846 0x108403b88769323 0x266c4de87330de6 0x1dfc3c28751093a)) (q (w 0x1dfc0b3899c90ef 0x121c25886f2933b 0x26741768303137a 0x1e2427a84cb1322) (w 0x17f416783b310ee 0x25ac2c283db0b06 0x24310877f11e2 0x187c3a8878f10f2))) (q (q (w 0x262c28e878885db 0x104c2c9878f0aba 0xeb42d38793081e 0x187c3c6878505da) (w 0x121e1d9848e85db 0x145a2c1c10b030d 0xe622c2c413081e 0x26c424346918d22)) (q (w 0x262a3a8c78f0826 0x1e3c3c9855d0b26 0xeb423c847b1356 0x113c3c2878d0ea2) (w 0x121a3a8c61f05da 0x11ec4d5878f093a 0x1d442d383ad08f2 0x1e34176844f0c3e)))) (q (q (q (w 0xf6c2c742ed8f0a 0x41424a47518462 0x132243cc96d12be 0x143a478c3eb09ee) (w 0x3c40cc496b885e 0x107c03b89a4933b 0x55426049a38766 0x1a5634a8398934b)) (q (w 0x1c4a4d4c26b0b41 0x24a41cc49ab8372 0x5ac267492988c2 0x26e6085831a9363) (w 0x26ee3c7883b0f25 0xfc24e0c4fb0c8d 0x270e2c6858b00da 0x3342af84251251))) (q (q (w 0x124c247854b0836 0x108c28c49298766 0x271e27f8646938b 0x191c3cb49c98c22) (w 0x272e28784d109ae 0x1e1425c89b31385 0x26ce3c783b3074e 0xcfa4e6c3b31335)) (q (w 0x16342fe8231059e 0x1e041b289a10a46 0x273439981670e26 0x1e1c27a84cb1322) (w 0x1e5c310877f1366 0x1e3c1d982ed138e 0xf8c1ee88789367 0x154420d855f03f2)))))) (q (q (q (q (q (w 0x12e44e185230a96 0x1e143c5874f0f06 0x11ac1d386210efe 0xf6c20d48798766) (w 0x1e1c27a84c9139b 0x26cc49e842310f2 0xbb43c7878d0766 0x147423f851e90f3)) (q (w 0x1e4c21789ca9367 0x1e2424e82ed139f 0x108c4e549d190f2 0xbb43c689d1127a) (w 0x274643c8789093a 0x1e3c4e9c3b31341 0xf6c167887693ab 0x148c43bc58b0bfa))) (q (q (w 0x18843c783b313aa 0x1e1c43c878905da 0x134428749d793a2 0x148c49483db0992) (w 0x11ac2f0878b0f06 0x652494c49d0f0e 0x24a443b49d981ba 0x1e3c1d987870c42)) (q (w 0x27444eb893d0846 0xbb43c688790f12 0x2644206851e90ef 0x10ac4424879892e) (w 0x1ccc35589a30d86 0x26844cd86090a56 0x1e2c3a787831376 0x24a63c9878f0766)))) (q (q (q (w 0x24a24d1c8730c8d 0xfdc3bf857310f2 0x26ec321893c9377 0xbb42f089a30f2e) (w 0x1e1443b83ad0c42 0x148c4e949bb8f1a 0x273c3c383eb0b16 0x272c3c349cf8f1e)) (q (w 0x108c202840d0992 0x1e2424e89cf127a 0x1e3443b83ad1376 0x20ea43bc2ed0f0a) (w 0x1e4c4d783ad10f2 0x17fc3c787850f1a 0x26bc321487990ee 0x1e143c68879127a))) (q (q (w 0x20a243cc2ed10ee 0x17fc41d48298766 0x108c1ed89a6935f 0x12744d78793127a) (w 0x17bc2c588790f12 0x1e3c176878d10ee 0x2040c448778c3e 0x26be04086d090f3)) (q (w 0x14ba477c39511dd 0x744179452f83a6 0x8360e6820c85e7 0x119a30bc5430c2d) (w 0x150c30d44678726 0x14ce0e985328c37 0xef21ddc38f0775 0x74417843bd871e))))) (q (q (q (q (w 0x95e0e7825685e3 0x96212dc1cf04b5 0xe441f84259839e 0x11a61c9846887e3) (w 0x1862108c1cd0421 0x74417746198a86 0x21662a1885885df 0x16da12ec1cf04b9)) (q (w 0xe441f945b78a82 0xfbe1c883ee87e7 0x20f21fac39107e9 0x14fc2b8483d8722) (w 0x16ee2a085ba8ae3 0x15ba2dac5410b69 0xe4c48d456f8a7e 0x24162a189049237))) (q (q (w 0x1872298c1d30a61 0x71c121461d8906 0x159e29b85668487 0xfa2307c53b0c1d) (w 0x71c12243e98712 0xb7e0e482de848b 0x168a16ec1c905b9 0x14e42cf45a38a72)) (q (w 0x11861c584608b3f 0x7f2120c1c70481 0x7140fd41fd838a 0x14a60e5852883f7) (w 0x14aa293c1cb0a4d 0x2744a0452b8396 0x23a647489129283 0x257a11ac1c70469)))) (q (q (q (w 0xe2c4b649138712 0x240e0e7890292bf 0x1232ec65d0009 0x1954002465f8cbe) (w 0x195e32b80048cab 0x752002c6590009 0x19b40ea46598cd6 0x19b633781d48cd7)) (q (w 0x752337c67103a9 0x1a3c1cc41d58ce6 0xe6634983988ce3 0x19da339c6c30d55) (w 0x1b0c33d46778d86 0x195636286548cf7 0x19c2335c6c50cd5 0x1b0432b46718d8a))) (q (q (w 0x19b6360866c8caf 0x12347c6c10d21 0x1af433740058d7a 0xe6635e83988cdf) (w 0x1a82348c6a90d35 0x1aa432e46938d52 0x1a5635486948cbb 0x197a343c68b0d0d)) (q (w 0x73400c465f8d16 0x76e0ed8018839b 0x620e9c1d30031 0x73c00c41c38386) (w 0x7460e88018839f 0x620ecc1d90031 0x1cc400c468b8ed2 0x1a863b680188d37)))))))) (q (q (q (q (q (q (q (w 0x62354c7790031 0x1c4400c46ab8eea 0x1b063b880188d7b 0x7a200cc6cf0031) (w 0x440f4400b8016 0x5600a81e88023 0x14a20f4c75d03d1 0xe342934529871a)) (q (w 0x14ae1c6852a8a4f 0x149a294c5350a51 0x14d429545278a6a 0x1b0e1ca852e8a57) (w 0x14c2299c53d0a65 0x150c30e4531872a 0x74e1ca81d28c3b 0x1a2a0e1c75b0385))) (q (q (w 0x1f340f4468b8f96 0x1a6e39d869a83d3 0x1aa2350c7d10d41 0x1f5c35546a98fb6) (w 0x1af638d86bc8d57 0x62360c7d30d81 0x17dc4e140198dae 0x1e343c283ad08c6)) (q (w 0x1a52362c87705da 0x1082367c4a10932 0x1c462618495030a 0x24a2398c6ad0a55) (w 0x1014203893d1322 0x1dfc4d1858b0f2e 0xfdc31085f10bee 0x17843c687850d8a)))) (q (q (q (w 0x187c43b82ed0ae6 0x1b161f089a685db 0x164c2ca89a30f2d 0x1e343c2855d0b8a) (w 0x1b123aec2ed0f22 0x15bc2ee47698846 0x24f4468827903ba 0x4400581d08edb)) (q (w 0x10f43ae87928ee3 0x134428e475d8846 0x1de61f084c28eeb 0x21c23e6c3e10979) (w 0x47a43bc55f0ac2 0x26fc31e49298062 0x268e034825892db 0xd5c1a9827104b1))) (q (q (w 0x26ee00780e3134f 0x20e631e8839097d 0x18ec261833b0afd 0x1a1632e86849387) (w 0x1e1c17687690f21 0x1e341d6878f1366 0xbb44b149cb8f0a 0x1e341d684f508c6)) (q (w 0x257a4e5c9cb0f0a 0x12f40fc842b00a6 0x153c2e284210982 0x16542ae83e10766) (w 0x103449e87970f26 0x1e14268841310e6 0x1e3c3a7878b0f1a 0x272c1fb86210efe))))) (q (q (q (q (w 0x273e17687910f0e 0x1e3c4e787690a39 0xbb617687910f0e 0x1d723b4c5af1279) (w 0x13dc20284c90be2 0x272c17684f70a3a 0x4fc0cb42ed8f1e 0x25d426080770e66)) (q (w 0x23423aec3e1083a 0x272e2ea85dd04f2 0x192c4e7c27d0b6d 0x19824e3c9c713a3) (w 0xec434649d386da 0x137c4af49d7876a 0x65c09f84c10986 0x1dc040807b0e66))) (q (q (w 0x107436883b50762 0x147421184490836 0x107203dc74f0f16 0x26be2118449135e) (w 0x1aba4edc4e312e9 0x19412c49dd8cbe 0x2786151838493bf 0xec44af49e38bb6)) (q (w 0x279e21985c893cb 0x6624f4c00902e1 0x10cc20e49eb80ee 0x24c43c949ed8102) (w 0x258438949ef8f22 0x27ce0d8871293e3 0x113c26549f193e2 0x187c17649f5827e)))) (q (q (q (w 0x27de22f891285db 0x22ae26888ab0c79 0x1e5c17687950c02 0x1e143c683ad09fe) (w 0x27ee4d983ac93f3 0x18e24fec3650c79 0x15d625e85e70aea 0x20e641c82cf0bd5)) (q (w 0x192a4ffc5930b15 0xdbc31e4a0188fa 0x16ea501c60109c6 0x27e428d4a0584e6) (w 0x282601981cc940f 0x194420e80530985 0x3d407e86591226 0x124415882b50ac6))) (q (q (w 0x18b4302837f0b8a 0x11643a787830f16 0x191c1ac85930846 0x18b430087970c96) (w 0x1e4c4fc846b1366 0x12c43798481092e 0x1e143c683ad140e 0x192a07ac2ed0f2a)) (q (w 0xec448940fd91ce 0x1e5a506c3b51417 0x1b440dd895d01fa 0x120437989b30892) (w 0xeb450384970962 0x1e544fc87850f1a 0x1ae207ac0f505da 0x9b435cc59f0d2a)))))) (q (q (q (q (q (w 0x19ac35885668da3 0x27764ee85268d63 0x6624fcc44d0a2d 0x59c2664a0f812e) (w 0xd644f983809423 0x27c64f8879712aa 0x188c3bf82d91379 0x106c3c083b30f1e)) (q (w 0x108c4d7873302ce 0x13241ed84cb0a3a 0x12044f886f2935f 0x3d43c38a070962) (w 0x3d63c2878d075a 0x21c24f9c4e313f9 0x191a4fec59d0b36 0x4fc26649d193a2))) (q (q (w 0x51c27184be940f 0x2856187864c9427 0x3d2187c30f0c35 0xb3c1a94a17928a) (w 0x156c3144a19827e 0x286e30085a70baa 0x180450ec4970c59 0x28861768795143f)) (q (w 0xc3e323830f0c99 0x1e5c280851d081e 0x3d41d382ed1442 0x101c2c54a21942e) (w 0x28962ad862e9447 0x1aea513c0770325 0x26ac2884a298cc2 0x253e23f894e9457)))) (q (q (q (w 0x6fc1c04a2d861e 0x28c62b2862a945f 0x167a519c5950c71 0x8f42ea459f8d6e) (w 0x265c24e8a2a847b 0x176c1e985d6932f 0x124c00f8420946b 0x14b42c54a37876a)) (q (w 0x28e630f878e8a5b 0x187c3ca4a3b8f2a 0xffc1fd841a947b 0x15c00f865e947f) (w 0x25ca520c41f0836 0x3342304a438846 0x28ea522c48f0926 0x142c5214a3b92ba))) (q (q (w 0x11745204a43893a 0x1a3c1d8848f0926 0x1a9e27986a50d4e 0x1a8a4d5c9ab0a29) (w 0x124c06684611482 0x290c4d54a41891e 0x18cc31449ab893a 0x157451d4a438b8a)) (q (w 0x28ee3c9842f1486 0x1e0c3c581b90d4d 0x13ac38946a78e9e 0x28f421785150d4e) (w 0x12744d58a3b0f26 0x1a9427946a7932e 0x1a9c3c744f38d1e 0x123c2f18a408d4b))))) (q (q (q (q (w 0x15141d9883b1342 0x265c3a787830d4a 0x26ac3c9842f093a 0x178c23b862c8bc7) (w 0x1ab429345e3893a 0x172c20189a88d4b 0x3f2353c55d0b8a 0xfec2bd49978bfe)) (q (w 0x178c51549a18806 0x180451945e3893a 0xd5c1bb82589353 0x28ae2f7858c9357) (w 0xbc251dc4230ba9 0xd5c51ec3550602 0xf441eb88609487 0x29261eb85d4948f))) (q (q (w 0x292e26680e308d1 0xe9c27b83eb11e2 0x12cc4d786f291e3 0x1e343c286430a2e) (w 0x25bc28d49af8746 0x1e343c289f10de6 0x25b24f8c5e30f12 0x2936300896d89a2)) (q (w 0x1e243c6878510c5 0x293e23480e30bc6 0xe8c30b8a4d13e1 0x178c3c488f101ea) (w 0x286a30bc7970f2a 0x3d421e8a17092e 0x1e224f8c5e30f12 0x147250bc5e31442)))) (q (q (q (w 0x253450b4a1b8c86 0x18f2510c5e30f12 0x13442f584bf0672 0x185c3c384591442) (w 0x185e3cb87950c02 0x1e343c283a71435 0x29362f187891443 0x3d44b183a3149d)) (q (w 0x178c3c48785149a 0x16544df863a949b 0x1e543008a4d0f26 0x1e54300896d0f22) (w 0x165403d879292db 0xf843e689c309a2 0x1e444b6878708b2 0x18042f187890c2e))) (q (q (w 0x1ee3c087970f2a 0x286a30bc2b510ad 0x178c3c4878d0f0a 0x2534176496d8746) (w 0x147a4dfc5e30f12 0x18fc2c985d507ae 0x1e343c2864306ca 0x1c4c26882ed0746)) (q (w 0x178c3c4807b137e 0x27524e1c7810f2e 0x1a54356852b0c3e 0x18fc31e859b0c12) (w 0x270c3c989ef0ae6 0x26fc268871306ca 0x1e043cb87830f16 0x1ec17683bf0bc2))))))) (q (q (q (q (q (q (w 0xe0a03dc5e30f12 0x18843bf478186c2 0x12cc24986f301fe 0x1e3c1d9851f092e) (w 0x1e343c286430c3e 0x178c3c482ed0746 0x26fe4f887948de7 0x1f324e1ca2101e9)) (q (w 0x13dc3c389ef88b2 0x26fc3c889c309a2 0x1e542f1878901ea 0x1e2452789ae937f) (w 0x22ac1d187950bc6 0x1e5c4df87950c02 0x25b426888389157 0x1804455878708b2))) (q (q (w 0x1e5c03d89bf0f2a 0x3944dd407b8de6 0x236241cc4690de7 0x166c0ea89fd0d9e) (w 0x18e4389826d06e2 0x28c44a684d10c7a 0x1e4c3a787830f16 0xefc3cb87950c02)) (q (w 0x1ec2f18789142e 0x1e0e1d9849286e3 0x1e5e317855d1471 0x28e2455c793092e) (w 0x147c21184451062 0x1e2417687931156 0x1ee1b8807b0bc6 0x18244fe82b506fd)))) (q (q (q (w 0xdc631f863d0c16 0x16442c5824d0b75 0x109c2cd85c49063 0x103c1d3830e9157) (w 0x3d64a6851d01ea 0x244a46cca4710d9 0x124424a8499076a 0x524399819501e2)) (q (w 0x12fc25e813f028e 0xefc3a7878b08b2 0x21cc27c87130f0e 0x1e343c280f509a2) (w 0x1e542f1878900f6 0x5262d7830e81eb 0x38c3a7c3f30999 0x1e164b18469001e))) (q (q (w 0x6543c780f10f05 0x25d409f87330c3e 0x125c3c883e10982 0x1c4c268886d11b2) (w 0xbb44a684f90f0e 0x1ec2f1878901ea 0xf7435a88248e67 0xecc295841b0ce6)) (q (w 0x178403d863113aa 0x172c135878f01ea 0x187c3c7855d0b8a 0x134428f84230eba) (w 0x253427c87870e26 0x178c3c480f505da 0x1ee399879300f6 0x125c3c9879701e9))))) (q (q (q (q (w 0x3ba03dc73300f6 0x35609d813d01aa 0x281207ac9970c59 0xbb62c585910826) (w 0x12522f1c2a30705 0x20ba389c45d0206 0x1752399c47f081a 0x292c264475d8b4e)) (q (w 0x1e261f589808f0f 0x1e2e2d683770c99 0xd441aa80e105e1 0x196433d82408f1b) (w 0x1e1c41e851c8f1f 0x1e4e13782c88f23 0x27da3cbc64310c1 0x1164243482588aa))) (q (q (w 0x1d76321875c905f 0x132241ec27d0c95 0x281a4b6c4130812 0xba41a9498189a2) (w 0x26be2d88648932f 0x19fa4ddc27304ad 0xc3a15cc2b90cd6 0x12d2187c3ad0b56)) (q (w 0x19fe2d28a47129e 0x19824dfc6010c79 0x15324e1c2b1056a 0x62a4eac56103e2) (w 0x101c49c49f18216 0x291c4a783ac93ef 0xe9c25a4a058b4a 0x1ac0cb44b58742)))) (q (q (q (w 0x285e0858836940f 0x132a510c2eb06ad 0x1a0c16e4a398692 0x293624e85149497) (w 0x273a0a4c3a70291 0x273e3258647081e 0xe12527c3a70b6d 0x170e28a862f0b86)) (q (w 0x123a528c4590921 0x46c0ca4a5388b2 0xc3e439830e94ab 0x192252bc8730a35) (w 0x13e428e4a598c26 0x297627c851a94b7 0x66252fc2790c91 0x10bc2e54a61822e))) (q (q (w 0x182c30489fc94c7 0x299e0a584be94cb 0x29a60d081970e69 0x28a535c24f06a9) (w 0x9441ab4a6d8502 0x29c603481ce94df 0x1302539c36f0f5d 0x15944fe4a7587c2)) (q (w 0x9541ab49fd8ac6 0x29e6257851094ef 0x196253dc3690701 0xe0253ec2a5054e) (w 0xa9c0ea4a7f86b6 0x59c2674a81854a 0x2a1618083569507 0x443aa4a8786aa)))))) (q (q (q (q (q (w 0x1c52544c7a5002a 0x18042f34a7394e6 0x2a3621886d29517 0xa6a544c00b1511) (w 0x26414f4a8f8aaa 0x2a4e161829c9523 0xa7254ac25106a9 0x2a5e12888970ba2)) (q (w 0x192a54cc2bd0539 0x38c2644a9b8602 0x96c14d4a9d899a 0x2a86161829e953f) (w 0x1892551c3e10b01 0x1d52552c52f0bfa 0xfc2553c16302be 0x2aa62c8858d0812))) (q (q (w 0xd4a544c7a51511 0x80c14d4aab85d6 0xd540708350955b 0x2ac613a85da955f) (w 0x2a363bf809b1519 0x622559c61f0f59 0x22042654ab5828e 0x2ae616c85e8956f)) (q (w 0x74255dc30505e1 0x22ea55ec0dd0062 0x1fea55fc1dd057a 0xc041bd496992d2) (w 0x2b0e06e81d09583 0x2392562c24f1485 0x7341504ac7840e 0x6d41c14ac9839e)))) (q (q (q (w 0x5944714acb86be 0x16444dd858a91c7 0x7dc0f788d69377 0x2b3e16c85ea959b) (w 0xc62568c5930b1d 0x14d446b4ad385b2 0x26ac1a94ad5871a 0x2b5e1188ad09357)) (q (w 0x26c4234847b0999 0x1c007811e95b3 0x2b7623d846895b7 0x2ada56fc1f50fe5) (w 0x2ada570c3ad08c6 0x24941d184fb1402 0x25c6211897089f7 0xd8e1688363067d))) (q (q (w 0x1932500c0d70329 0x18043f645b38b66 0x2b9629285e895c7 0x2b9e2c684090b21) (w 0x2ba604180910d95 0x172a575c3b3083d 0x2440c54aed8866 0x2bc60fa828e95df)) (q (w 0x1b6a56fcadf0f41 0x42c2484af38866 0x2bde1b7871e95eb 0x2be61f584f70999) (w 0x1efc3a481450e51 0x2bf60a2871e95f7 0x107257fc5a90b19 0xd8419f4b01885e))))) (q (q (q (q (w 0x90432e867c9607 0x4400586a88483 0x73c14d4b059016 0x7340f480110016) (w 0x1d62583c0110016 0x2c263dc80110016 0x662583c1e9160d 0x2c3608a8b0b813e)) (q (w 0x1eaa587c1611111 0x2c4621184330bb6 0x2822589c0630141 0x282614e829b00c6) (w 0x2c2258ac459097d 0x19343d74b09802a 0xd5258bc4d109c6 0x2abc5044b1982c6))) (q (q (w 0x2c1e00a8b069637 0x1d1258dcb1b06a9 0x4434d4b1d8766 0x1d0c00a87430016) (w 0x1924241861a963f 0xd42591c64d1643 0x10cc3654b258642 0x177420788d0964f)) (q (w 0x57c0cd4b298bae 0x27c0ed4b2b8222 0xb9c1a94b2d813a 0x2cc608b8194965f) (w 0x2aa2599c0e5099d 0xc1c1a84b358a62 0x88c10e829a966f 0x16b4590878a9673)))) (q (q (q (w 0xddc3c6478b86ee 0x119e23d84669643 0x2cee267895707e5 0x248c30d4b3d81ca) (w 0x20f641e86469247 0x2cfe150824911c9 0x16325a0c5b1157d 0x66a5a1c2490b5a)) (q (w 0x243c1aa4b45813e 0xbfc59b4b47848e 0x18664918618966f 0x248e26b84d90e59) (w 0x1ed40b1815f0ec9 0x2d2e21986aa9693 0x1bea5a6c3a70895 0x190c2ee4b4f895e))) (q (q (w 0x2d4e2d285d696a3 0x2d5633086af0a51 0x10725abc3e10835 0x1a412d4b5987c2) (w 0x26c04e801896b7 0x10c428a4b5d813e 0x2d860b3835496bf 0x248c38e84ed0fd9)) (q (w 0x1ba430086e69247 0x65c032835496c7 0x25142824b6582c6 0x2af41a94b678a36) (w 0x104403a4abd832e 0x2af2208c0b90182 0xf744af4abd96ca 0x104c2db4b6987c6))))))))) (q (q (q (q (q (q (q (q (w 0x2db61ba835096d7 0x6525b7c163032d 0x9445544b719586 0x2a9630f8aa496e7) (w 0x240600789011675 0x2dd61d083a30a09 0x2532460c9231181 0x187c2974b7596ea)) (q (w 0x38c55785fd04a2 0x1d1a297c0171556 0x2dac3254b778b2a 0x2de61858b6b8c92) (w 0x119a5bdc4d11321 0x2a42233c5fd098a 0x73c58f84c58402 0x2df639d8247049e))) (q (q (w 0xa6c04c80950399 0x2df639d8b7d053a 0x134427188630e79 0x1a6a5bfc7430e76) (w 0xeb25c0c099012a 0xa7a21fc43f088a 0x140a5c1c031006e 0x120c20688731102)) (q (w 0x2e1e1248afe970b 0x171a5a6c3a31699 0x2e2e1568b898aba 0x2e3616282c7163d) (w 0x28562d28a1511fd 0x2e163248b850c99 0x145a5c7c0770539 0x108c28a4b918c86)))) (q (q (q (w 0x2e562d286489727 0xeb25cbc3e10e79 0xf5c2b84b99888e 0x2e7611d857c9737) (w 0x183a5cfc4d70e79 0x14942a84ba18d7e 0x2e9625186f69747 0x11325d3c4a30de9)) (q (w 0xf4c2b84ba98136 0x2eae25186f087a7 0x2eb60f2827d1175 0x2ebe24e84a30df9) (w 0x11325d8c3b30a9d 0x145c5d9c3a3074e 0x5840b281cc976b 0x2ee61f0881c976f))) (q (q (w 0x12a5ddc0650535 0x2eec14f4bbd87aa 0xe844b7886c9777 0x2f0630f874a977f) (w 0x2f0e1138221053d 0xb9c0cd829906ad 0x27445c4bc58236 0xd541278ac2978f)) (q (w 0x70439f4bc986a6 0x1eaa429c8530d96 0x18403a4bcb885e 0x2f36118858e80c3) (w 0x2f3e34b80850cbd 0x1d525e8c6150759 0x14ca5e9c111022a 0x14f42984533872a))))) (q (q (q (q (w 0x16e62a085b88a63 0x2f4a4fbc39113ed 0x18444e04bd3822e 0x1dc600a87709383) (w 0x2d025eac115141d 0x72c56a4b4183ca 0x1e2e0f1878a95ab 0x9025ebc87b12c5)) (q (w 0xeac27d4241838e 0x264e0dc899289f7 0x27f2480c1611201 0x14e453249fd8a6e) (w 0x2b360e28acc94cb 0x1e1243bc53710ed 0x1b41f8478590f6 0x1dc25ecc58b0b1a))) (q (q (w 0xbac297477183d2 0x2afe0f28abe8a5f 0xe0a562c00f1589 0x9cc2db4bdb86be) (w 0x2c263dc8b0897bb 0x5b6003800902d9 0x132a559cab30f4d 0x14942a64bdf89a2)) (q (w 0x27a600389e897c3 0x1b225f1c4310dd1 0xe844684be58862 0x2f9e195819a91a3) (w 0x29525f4c40507e1 0x15042eb4beb82c2 0x7fc45d4bed8a7e 0x23442b74bef8412)))) (q (q (q (w 0x2fc60348a0891a3 0x205a5f9c4d11231 0x2d744874bf58aba 0x2fe626c86d897ef) (w 0x27e25fdc3b3115d 0x27e61d183a708f6 0x16342c5806d04ad 0x46c08e8ac884af)) (q (w 0x2ffe04d819897fb 0x16ea600c365137d 0x2052601c58d15ce 0x15744084c058aba) (w 0x302600a8ac8980f 0x302e3fc8a510fbd 0x1932606c0db06a5 0x11642f34c0f8b62))) (q (q (w 0x16c430c89ae9823 0x304e27c864c935f 0x203e4058601101d 0x5443786011609) (w 0x203e407800b0022 0x74a582c2510b19 0x14f40058011002a 0x305e1708770982b)) (q (w 0x1b9a60cc0150399 0x180440f4c1b8866 0x19bc3444c1d9042 0x1a26470874a8cdf) (w 0x5a448480e506a5 0xd54035816e9213 0x15743154c1f955e 0x5a459983529843)))))) (q (q (q (q (q (w 0x165444b87a89667 0x94458d4c238b26 0xe441ce8830984b 0x50432f4831872a) (w 0x188434441418286 0x309e1f689b08d13 0x5ea614c0990541 0xba41a8406f80de)) (q (w 0x30b631188ee9857 0x2de2617c9c30d2d 0x128c5284b7983c6 0x2c8c527861a9863) (w 0x131c60f4a4f96d6 0x293c13c8b22983f 0x300c13c858c9867 0x2c9e59385ca986b))) (q (q (w 0x2f7a468c8d11651 0x5a45044bdf889e 0x30e61d98550986f 0xc72520c3b31481) (w 0xb6418d4c3b81fe 0x30fe1ba8352987b 0x54008800b0d81 0x2c0e74c419006)) (q (w 0x51438e4c43802a 0x311e0c4884f188b 0x1f7a624c5250fc9 0x5546224c4b87c2) (w 0x7ac118829a988b 0x313e0fa854e989b 0x31463da8a790ded 0x29e63fc8a790e11)))) (q (q (q (w 0x1af43b284d90ec1 0x6dc0d986c698a7 0x52c0aa870c98ab 0x31660a3871698af) (w 0x316e37b80fb0e6d 0x317608580fb0de9 0x6262fcb590f51 0x2c3504c618022)) (q (w 0x318e3ff8011002a 0xecc632c0910841 0x31a6085831c98cf 0x1cfa635c3b30841) (w 0xb5c18f4c6d8122 0x31c622c8ace98df 0x31ce1ea80b50095 0x10741d983e11021))) (q (q (w 0x215c40e4c75883e 0x1c0c0d3874498ef 0x31ee04d8a9298f3 0x1a5263ec201053d) (w 0xda44e94c7f89ca 0x2af655e819493a7 0x146626884970a31 0x320627484e50d2d)) (q (w 0x2632641c3ed0b21 0x13a463f498d8956 0x18043058b5498ff 0x321601281fa96ab) (w 0x321e31586350b8d 0x1712644c09b032d 0x100c2d04c8b87fe 0x3236129829c8b43))))) (q (q (q (q (w 0xa7a45cc0951171 0x5443284c8f840e 0x167e336859e9923 0x176a336c5950af9) (w 0x6b41c04c938892 0x2bb615b8aec992b 0x144264bc077053d 0x41c3284c99975e)) (q (w 0x32762b58b529937 0x2202617c435185d 0x103c4b74c9f946a 0x328e33b86589943) (w 0x146c28e84b1087d 0x329e26c8512994b 0xeb2654c2ad10ad 0x32ae2ed88bf0826))) (q (q (w 0x3242656c1ed0631 0x32be32c8c91829a 0x143a64dc1011935 0x8ec19f4cb18956) (w 0x32d629585509967 0x75429386050bd1 0x21432e4cb78d5a 0x16942ed40858116)) (q (w 0x32ee224851c9973 0x32f621184970a3d 0x119a655c47f1955 0x28b2233c5fd01c6) (w 0x13e428e851b1942 0x32fe16185da9943 0x330613782790b1d 0x25ca220c4411731)))) (q (q (q (w 0x14942f64b939726 0x2a7e5dd8a9e9733 0xd641c14cc383fe 0x331e223891e998b) (w 0x18ac31784750c1d 0x28a651485a29993 0x111e2b484470bb9 0x19841fe86bb0b45)) (q (w 0x172a35dcb9d0b02 0x27ac4284ccb8aba 0x152c1e18628999b 0x16942d5844c999f) (w 0x15b62b683ac8b57 0x219a660c0671981 0x18043964cd1888a 0x11643294cd38e56))) (q (q (w 0x335e4cc879e99ab 0x572342c68505bd 0x2f20aec6570cd2 0xe2c24a4cd98846) (w 0xa7c03d4cdb870e 0x1dc0f5828719bb 0x33c3424cdf8546 0xacc1c246858392)) (q (w 0xdce337837299c3 0x572337c3b311d9 0x30a20aec087011a 0xaac1c148ed84a2) (w 0x338e24e85109853 0x2932672cbe51499 0x33942768ce797c6 0x10bc3724ce599c6))))))) (q (q (q (q (q (q (w 0x51c0c34ce98862 0x91c15d829c99d7 0x33be048873499db 0x1bb266bccd70f5d) (w 0x2bba678cc5d01fe 0xab41c14cf381f6 0x7a40088c4299eb 0xfe40458bce9887)) (q (w 0x130455a845f08da 0x144c28883c7097e 0x17aa045c14709b2 0x1b9a22fc4d1120e) (w 0xddc60749078106 0x260e1568982979f 0x1b62607c3ed0b1d 0x1d3267bc6e909ae))) (q (q (w 0xdbc4104b9f973e 0x18c0b74cf98e52 0x1ca40a387e899f7 0x13ac273869699fb) (w 0x12f4068865089cf 0x23c04484170982 0x14ec29b862889d7 0x3406085879e99ff)) (q (w 0x1b42681c14f0d19 0x1b4631c863d0802 0x135428983f90981 0x1c004816e9a0b) (w 0x4460b8c3e9a0f 0x342e4e98c809a13 0x3186005801518c1 0x1b22686c3050ee1)))) (q (q (q (w 0x19a40ad4d0f86be 0x704364415b8cae 0xecc4cf46698372 0x344e089869a9a23) (w 0x12fa658c4291961 0x2ec268ac4c1104a 0x12743174bb183ea 0x11fc24281349a2f)) (q (w 0x346e04b81909a33 0x1af268ec1c10705 0x347e008800b002a 0x348641389870d55) (w 0x1aaa691c1b917b5 0x3496008800b002a 0x349e16c84590bd9 0x1dcc40287d510e1))) (q (q (w 0x175c13e8b289a53 0x207426b87e68baf 0x4c1c889ba9a57 0x56432e4d2d872a) (w 0x114c346415782ae 0xf7c21481f702b3 0x1c4c5d1848f07ca 0xecc24e8c6715d6)) (q (w 0x29440bf84be8e27 0xf9c2614d2f88b2 0x9bc62143e782a6 0x7d45f04d31844e) (w 0x27b61f089ec9a67 0x34d63dd8c210f7d 0x1d2269bc55d1761 0x8ec40c4d3995de))))) (q (q (q (q (w 0x213c3a64d3b8f7e 0xfb40eb4d3d8f86 0x6fc3834d3f8722 0x6b40df86ec9a83) (w 0x4400587609a87 0x201c6924015802a 0x35161d988129a4b 0x1b1a00ac7e30029)) (q (w 0x14442898431095e 0x10c45fc8be49a8f 0x2fe636f8c6097cb 0x315437581bd0d91) (w 0x3156257870a837b 0x145428884d717c5 0x3186217880697c7 0x2f8c6a384d718a9))) (q (q (w 0x31562d2825697c7 0x2f8c67b8b4f16bd 0x34f43f64b4f9a8e 0x1f0c0aa87ec97c7) (w 0x34f621886e699ef 0x351e410895d103d 0x334c6a4c83b0e49 0x1f0c11d881c99a7)) (q (w 0x353612a85909a97 0x440f4800b1831 0x297e52f8b6a9833 0x2ca26a7c30505e5) (w 0x10bc3a44d518ad6 0x1c5c0a387b29aa7 0x206460e8ae49aab 0x22c3f44d57903e)))) (q (q (q (w 0x1dcc402881f0e52 0x13b44d4408b8faa 0x347e3918d1e9ab3 0x24c6adc165032d) (w 0x281e0498a069abb 0x1aaa507c11d141d 0x31ca6afc6a111f2 0xc546784c738056)) (q (w 0x2de61838b7899e3 0x30323aec3a90eb9 0xe6c5df4c0d81ba 0x22ee5f688ba977f) (w 0x26ba4e3c4ff138d 0x11e44fc49af83c6 0x1e3e0e3878e93f3 0x1ae25e2c15f1789))) (q (q (w 0x72c5aa46b98a72 0x167e29c859e96ab 0x28a22d0c5390b41 0x72446a4a298a72) (w 0x307e60f835491ab 0x2efa3aec39d0eb9 0x18444e343a5874a 0x2d5629d8b54938f)) (q (w 0x33aa5dfcbed1955 0x10c420e4cab8346 0x35860338ad899d7 0x358e08e811b039d) (w 0x1d3a6abcd571025 0x2cec234847b074e 0x24fa6b0cd610e9f 0x1fa26b2c707183a)))))) (q (q (q (q (q (w 0x5245e84d679712 0x2f460f388810c96 0x9626b4c5ff16d5 0x16543fa4d6b84de) (w 0x24145da861a9adb 0x25e25dac4f912aa 0x13444e2497981f6 0x147c4d984b69adf)) (q (w 0x35ce4a3844d1ae3 0x1c5a6bac3f10b1d 0x2fd26bbc7b309c6 0x1b226bcc62f12ba) (w 0x23044df41a5834a 0x67c55a4d7b8ff6 0x1b9c3f5872b00fe 0x1344652407f8e96))) (q (q (w 0x25ee4bd86ec9afb 0x35fe3a4819d0e51 0x13dc21f896f0a3d 0x69227bcca509ea) (w 0x286a0cec97b033a 0x1f920d2c51b0962 0x36062498a510766 0x24926c1c42315d5)) (q (w 0x10cc575487590ea 0x147c497804c9b0b 0x24be13e8c02809b 0x1f926c3c13f14e9) (w 0x224a6c4c7250296 0xb9c0e84d8b83fe 0x363e24e87b49b1b 0x20c612888311635)))) (q (q (q (w 0x3012525c0051495 0x1c0a6bcc62f1af2 0x234445d4d918946 0x147c5de813c91a3) (w 0x35e66bc8d46977b 0x1c0c39289790e89 0x12743fd49798f76 0x2eb65d688d09b27)) (q (w 0x1e3a6bfcd7f0e0d 0x35dc4df4d9580ba 0x36662718c009b2f 0x1b2a6b3cd670fc9) (w 0x6744bd870d035e 0x6be2928d10833b 0x65a4bdc49d0fed 0x2546464bb7976e))) (q (q (w 0x366e0e78c029a23 0x1aaa6cec42f15d5 0x87c1074d9f9086 0x2dbe04e8b6e841f) (w 0xb9c08d8bc50659 0x36860e08b5c978b 0x2f165e288950d55 0x334e2e181b919a5)) (q (w 0x351a6d1c1b90e51 0x210c03d4cd399a6 0x188424e8cd29b4b 0x298e2ae8a6299a7) (w 0x369e1aa83771a11 0x342244ec89d0271 0x170a684cda70496 0x6fc3754da7893a))))) (q (q (q (q (w 0x293a6d4cda70372 0xd4c12a824b05c2 0x2b0c1ab424b86aa 0xd4c17381ce9b57) (w 0x2cc43864dad86aa 0x36940d681b91b52 0x36be0b1870c9b53 0x1af2689c1171a25)) (q (w 0x36bc3868db182be 0x36940dc81ad1b52 0xd541ac8a2e9b53 0x30c43f48ad900da) (w 0x36be0078621103e 0x32ae3f48cab0e51 0x1a5a6d7c0f11b5d 0x197c26a84d30abe))) (q (q (w 0x3cc07b897d0c5e 0x1f543b987e91956 0x25f2655c051100a 0x25f603684cd09a2) (w 0x25f41aa83591929 0x36bc0ca87491956 0x204c28388350e0e 0x45c69c497d9b52)) (q (w 0x3472655c07b01e2 0x3484372824b06b2 0x334c6d4800f130e 0x244389424b8c42) (w 0x1dcc56c83ed1032 0x207c00788050faa 0x188412587490116 0x204c03d897d1956)))) (q (q (q (w 0x336428a424b9b52 0x1d41c18933014a 0x222c3a4808b12a6 0xcb4310898f041e) (w 0x28bc38383310226 0x25ec1ac83771886 0x36b44d58357187e 0x92c355801705ce)) (q (w 0x201c669807b0a0e 0x188404540a59b52 0x58c0b5808b8e92 0x57c045420f80f6) (w 0x29410786ab02d2 0x36a46d18da900f6 0x1a6c68981948117 0x45c37540a58de2))) (q (q (w 0x1c941568a62841f 0x92e6d2807b0372 0x1ca2389c8450a21 0x92c4bec7bf11fa) (w 0x584422408b8116 0x92c6d1808a930f 0x92e1298c828117 0xd5a4c7c49d11f1)) (q (w 0x1c32531c25105ce 0x1d12641c1b9035a 0x6fc0524cab835a 0x4dc46f8132814b) (w 0x334e0dc872491bf 0x1a6a66ccda7131e 0x25ec3c14d1d835a 0x141c04e819b01e2)))))))) (q (q (q (q (q (q (q (w 0x25ec28a4d219026 0x46c0cd809b19d2 0x22c2838d210d56 0x25ec2884d2199b2) (w 0x2bc0bc4d398a0e 0x1b941af8d23194e 0x28bc383811717fe 0x1ca43f4884506be)) (q (w 0x4fc0b181650f7e 0x1aac4c38ce2815f 0x33640458d21015e 0x2b605683848117) (w 0x1c4c265844f090d 0x204c24e851109a2 0x211469c40af99b2 0x5e60578cd902d6))) (q (q (w 0x1efc394835f1929 0x22c3a48179130f 0x5a4389417999b2 0x5e4355897b130e) (w 0x336404587490a0e 0x22e66c8da3015e 0x2be0e481cb0bd9 0x7420bcc4591731)) (q (w 0x9441ab85910722 0x20bc392471394c6 0x12745c949878e56 0xeb2531c08b145f) (w 0x9c44d747698ed2 0xfc25c9cc5511f6 0x7fc14d4b99880e 0x16a455f4cd98582)))) (q (q (q (w 0x23ec1388c548b53 0x1b40078ad8957f 0x1b64928b611b5a 0x26aa535ca6b1b59) (w 0x134407a4ad983a2 0x191464f4d218a22 0x2a6a691cbed193f 0x25743f64a9b860a)) (q (w 0x368e24e8d209a73 0x369608b89430379 0x2926d4ca750e8d 0x5f452a81951b4a) (w 0x58c0dc8db0814b 0x6e40df820e9b4b 0x1c72107c0630332 0x298c24e81b9130e))) (q (q (w 0x6e435e49878c42 0x2fac052820f1b5b 0x83e2928aa2814b 0x298c4c380a51905) (w 0x56622e8158814b 0x2bb24c3c3070659 0x93c1ab4a638aba 0x36ce17389aa9b5f)) (q (w 0x1e1a6dac4f90b75 0x1db2204c3a70812 0x17523b6c9cb0a7e 0xd5a4e5c53f0a82) (w 0xab42e34db78652 0x36ee15b83849b73 0x2f5a6dec1b50d8d 0x14726dfc3a708c6))))) (q (q (q (q (w 0x6ec3644dc1926e 0x36f43754dc38362 0x366e0ec8d9a9b7b 0x366a6e2c36f137d) (w 0x9dc03a4d9b83a6 0x279a13bc0bb0182 0xdbc49849e7856e 0x1c5446287989b8f)) (q (w 0x2bb437148c58f52 0x57c0b186aa9b93 0x36fe49b8dbe9b97 0x373647988f7032d) (w 0x4d409d830901dd 0x37462d28bd89b9f 0x36f24eec38d13b9 0x6c438b4dbd9b86))) (q (q (w 0x6843644dc38dee 0x1f343a34dd38352 0x55425f4dd58e7a 0x37660d687f49baf) (w 0x1cf26edc1c10db1 0x37643a34ddd835a 0x1bec0d8871c9bb3 0x37860d0871c9bbf)) (q (w 0x69c3754de38e7a 0x1bf40dd86da9bcb 0x7d414841bd837a 0x37766ee87de9bcf) (w 0x24f26f4ca750fe9 0x147a6f5c40d0826 0x7c418e4ded888a 0x2dde5bb87489bdf)))) (q (q (q (w 0x1fda6f2c1a11bc9 0x20c00c4d6d9ada 0x37ce21787e89be3 0x13026fac2a317d9) (w 0x1fd438f8c4b0296 0x1c7c0d0873e9bef 0xb0c2234df99906 0x37ee2d28a34888f)) (q (w 0xdfa6fec1b50db1 0x267c3a24dff855a 0x380e62b83409c03 0x1444287842f1a81) (w 0x1bb40d8870c9a83 0x6843964e059bca 0x1c9c50987469c0f 0x1b4a704c4bd07c2))) (q (q (w 0x1dc2705c6e103ea 0x3542706c2e5048e 0x38341a94d5183ba 0x82c5484e0d86aa) (w 0xb141638b089523 0x384642a89a69c1f 0x15c2709c2c118f9 0x35b43fd4e159786)) (q (w 0x385e12781ce9adb 0xe0415183591635 0x104c20388969c33 0x204c0fa87aa9c37) (w 0x1c340da86ca9c3b 0x386670c83849c3f 0x388639481b90fed 0x30aa5cbcb970e8d)))))) (q (q (q (q (q (w 0x387a4cbc99700d2 0x147c2248e1f9ba6 0x74401882a09c47 0x1ea712c2e7064a) (w 0x1dc0418e27853a 0x317467887349c53 0xe5429e86429c57 0x38be2e9851e9c5b)) (q (w 0x38c614e80330421 0x3162719caeb0fc9 0x1a5a62cc187106e 0x147a253c4a7095a) (w 0x24420f44ad977e 0x109426a85129c6b 0x38e61b7872a9c6f 0x5140c44e3b9046))) (q (q (w 0x11bc068868c9c7b 0x2ac62d88ab09c7f 0x3cc09280c7030d 0x7541ad837e818f) (w 0x7cc11982390cba 0x3906147828d03da 0x390e04b80930d51 0x143a722c1b90e55)) (q (w 0x4443544e47893a 0x2440c64e49822a 0x4d439980c29c97 0x393e5df851c9c9b) (w 0x226e28d889b0269 0x1b9a53bc16314ed 0x1cac25981b51bda 0x1fe43ed880b10e6)))) (q (q (q (w 0xd841b84e519c8a 0x1b9c0da872a9ca7 0x206c56889949cab 0x1a40b189310f82) (w 0xdbc2688943140e 0x39444118e550e56 0x2ffc6ff8794940f 0x1cac1b78a071c92)) (q (w 0x281e72888231caa 0x281c3a581a10e55 0x2b46151837e940f 0x25bc1b784130bb6) (w 0x207c224851f0e56 0x39444118e55140e 0x39143fc87db1016 0x2fc60078bf0940f))) (q (q (w 0x1fe43ed880b1949 0x281e72a8a071c8a 0x281c38481b10e55 0x39161288910940f) (w 0x1aa2724c23b0689 0x307c2c74e5181b6 0x22541948a768b1f 0x2cea60fc53116e6)) (q (w 0xa8272ac16901be 0xc9460b829b1982 0x24440084cc1849e 0x1da272bc24f168e) (w 0xe9c21e875d0ad6 0x15b43cb475d8742 0x396622c84c28ed3 0x30a72dc3070c95))))) (q (q (q (q (w 0x302213dc27504f6 0x146a008c0110016 0x38c414d4c09926e 0x397616c87be9c63) (w 0x168a72fc2a100f5 0x14c45524e618d6a 0x9941a14aa58bfa 0x13e43c24e6384da)) (q (w 0x399e28081489ccb 0x295a734c1a719e5 0x20fc03d4ded9bda 0x3be07781349cd7) (w 0x2f5a436c86d14ad 0x1ea2d7c5af0b4a 0x21343e94a5791d2 0x4c00b80189cdb))) (q (q (w 0x145c211841c9cdf 0x34260b18d089ce3 0x1c7a739c4590929 0x2e1273ac7b511fa) (w 0x2f6273bc5a5109a 0x230a73cc58b080a 0xb3c4dc4e7b8296 0x38661288e189cfb)) (q (w 0x375273fc06b1731 0x117e3a5845908be 0x1fe25f845900fd 0x136c26183e71a05) (w 0x1f341da83b109be 0x179a1f3c3e10e22 0x1602681c53b0a6a 0xf9a6eac1c70396)))) (q (q (q (w 0x11643888d03070e 0x12521f3c3e11baa 0x1c46261818d0832 0x302681c55711dd) (w 0xdfa6eac099007a 0x15ac2ee4e8186b2 0xe8c1e880ee9d07 0x77c0f182ca81df)) (q (w 0xe8e01a83bc8597 0x18ea1dec0910311 0x337c18e43d18b2a 0x35a61ac8d689d0b) (w 0x21ca743c0e505e1 0x2bc2744cca519a2 0xb3c18c4e8b8106 0x3a3e065865a9d1b))) (q (q (w 0xe0418c831d05ee 0x3a461c282b50562 0x3082749c2f70cb5 0x25dc3244e958bfe) (w 0x15a45a8497786ea 0x1ac274bc87309fe 0xf341d146b18432 0x80c741829f0ab2)) (q (w 0x4fc26043a38ad6 0x3a661f0857e879b 0x502077c3d501dd 0x3a6e0c4818b020e) (w 0x268e1a989a306a1 0xdea74ec4d70a25 0x57c0504e9f83be 0x3a8614e8bf11412))))))) (q (q (q (q (q (q (w 0x1ea43bcc4590ef1 0x3a963d68ea38f3e 0x1cf43a387790e95 0x17462e8851c8ef3) (w 0x33423680570d19 0x7c6828a67134a 0xf1c0a281870312 0x1e9a4d2c5130a22)) (q (w 0x109c34b4ea791f2 0x14cc2ac4ea98856 0x2f0c1e94eab8c3e 0x144a756c5590ba6) (w 0x24441084eaf89da 0x23cc7524eb18542 0xa8447485570c3e 0x66409f816500d2))) (q (q (w 0x23a64a48755032e 0x252638a8bdb0f31 0x3a642c98b1714e9 0x59c1a587a90f3e) (w 0x4fc0d88949107e 0xa8c08a86f5032e 0xdc15082311706 0x23a60cc871511d2)) (q (w 0x1b4c38a82a31595 0x1d540af87990136 0x2526474809f013a 0x1eac2118e4f10d9) (w 0x1e743d28d8515d6 0x1d443d44b178f4e 0x29d426083430b26 0x1ebc27183650c7e)))) (q (q (q (w 0x1d463cf813f162e 0x14744a685ab1459 0x3a9453384d10a36 0x16ae3cf87ad08b2) (w 0x187c3d68d990f5e 0x1e643cf89490ea2 0x1c5409f815f02c2 0x27c04e875500ee)) (q (w 0x1d46474809b0da6 0x16ae0a584b90b55 0x1eb42d58d990f5d 0x16ae3c187a70c3e) (w 0x1e9c30f89bf0f59 0x13e43d783650f06 0x16ac3cf886309a2 0x654078879d0f4a))) (q (q (w 0x164c5888c5e8b57 0x1ea4480879f1d32 0xd5c5378231052a 0x1c545d385ab0f32) (w 0x2b0c04d86d300ee 0x1d440ca8bd30f3a 0x23a404f809d0eaa 0x1d462328b3a8b57)) (q (w 0x1bd2431c2b70f01 0x170c3d548e99862 0x6cc5c184af0586 0x2f4c38a87550dea) (w 0x32246ae819901b6 0x25262d587a10136 0x1e844a48b5f0da5 0x6dc38a4a678b56))))) (q (q (q (q (w 0x2c5e2d587a11623 0x2c344358d5b0ea9 0x299c25786f5161e 0xa044a486d3162e) (w 0x2c52435c5ab0f42 0x4fc38a894989b2 0x19d45e9819494cf 0x1e7c2d587a114ce)) (q (w 0x299c0ca4b1790d6 0x1e7c58b88e901e2 0x21ae2d587a110d6 0x220c30f87830f4d) (w 0x21ae2d5886b0f5a 0x1e841408a8d0331 0x23a643580f10b56 0x21ae43580f117fd))) (q (q (w 0x21ac3698b110a29 0x16ac3d0888311d2 0x99c17d88d68b57 0x31c0928217003a) (w 0x760c58127070a 0x18e2063c3610c7d 0x110c49b41258c02 0x85e2d28896824f)) (q (w 0x23f217dc95f091d 0x297c58d486b8342 0x206429285e90bfe 0x207c477806b0b22) (w 0xd4461586ab059e 0x29ac1048813155e 0x179a035c2070fae 0x207c3f484590a4a)))) (q (q (q (w 0x1aac31085ff02d2 0x91c127881916d6 0x824409806b04a2 0x1ae10387d714d6) (w 0x1ac1ba83771a49 0x113c2f3406b83fe 0x2064355852501ce 0x204c1ab8a6f049e)) (q (w 0x61c24685e681cf 0x300c40c85251746 0x684073813f0696 0x207c60e8bc50e92) (w 0xc3439486210a62 0x201c60b8d25060e 0x1ac10381ff03d6 0x1fa2073c2091026))) (q (q (w 0x243c61b8077156a 0x68413882750fae 0x81c6e587490e52 0x2ffc372448d81ce) (w 0x1ca40d081b50e92 0x23a6193835691af 0x39e0738271091a 0x39c10387d714d5)) (q (w 0x91c1938350891b 0x1a41a8490f81ce 0x188458a881e94cf 0x5a43f484e3151b) (w 0x243c60b8a670d56 0x1ac41081ff100e 0x1234394813f01ce 0x6a4662406b840e)))))) (q (q (q (q (q (w 0xa8c3a486e514d6 0xa6c44a809500c6 0x1c03587d70542 0x9d469240e7849e) (w 0x1236183829b1672 0x355a44acb250659 0x224c14d8347149e 0x30cc6ab4893859e)) (q (w 0x1dc1ed8c6a921f 0x243c41f82510b22 0xe0a533c8ef1026 0x27c588c7490352) (w 0x299c1ac83470542 0x224c15182bf0dca 0x243a449c2cf03ba 0xa6c13a82790b1a))) (q (q (w 0x23bc4498d25048e 0xb3c03586210c46 0x39c17386ab05c2 0xcb4246889481cf) (w 0xe02246c06b01ce 0x3492449c35911ae 0x293a44ac32f0662 0x128c6a388d796f2)) (q (w 0x91c44988950e0e 0x39c196848d04a2 0xe02035c06b0c42 0x62c0c38053003a) (w 0x1dcc3ea8749034e 0x372c6d7401d900a 0x1ac08d811d0d56 0x12360d3818a81cf)))) (q (q (q (w 0x1ca43a481a1030d 0x3c40738357027e 0x2c4437240e780d6 0x389404a82a3013a) (w 0x39c19282a10536 0x39e03587d706b2 0x1ac073832906a1 0x1f560d0872881cf)) (q (w 0xcac14f82a30706 0x93c6b183590e92 0x224e03587d701ce 0x1aac089848d0e0d) (w 0x3c444980770062 0x1f5c1278d630e92 0x72089c0e700d6 0x1aac08c87070946))) (q (q (w 0x3c4194835301b6 0x1ac3eb824f1ac6 0x1c9a00ec0e70226 0x1cf2035c81d09c6) (w 0x39e52984931a02 0x44e3d98de31091 0x1eb43a58a0713e1 0x2126201859e891b)) (q (w 0x224e53b82551479 0x17c41a9861d0995 0x19142dc45f18be6 0x18042f445b984fa) (w 0x225624588ae8c8b 0x243e0ee85b11175 0xa2a51ec2d90689 0xee42ac4a67855a))))) (q (q (q (q (w 0x2c461608aac8773 0x124c24a846d08c1 0x2c5e1ad81d488c3 0x326c1a0835b0cb1) (w 0x2c9646a831b030a 0x3c0b486f31675 0x4e602181388de7 0x2d7e65c822710c1)) (q (w 0x172a5bcc0c50cbd 0x38467d4bc5980a 0x4dc1ec8938980b 0x19c5f449398266) (w 0x12c4259830e97d3 0x2c6612a8b18861f 0x1ea615c55d189d 0xf6c4c04c318122))) (q (q (w 0x2efe3998bbe9303 0xa6c627c2bd0ee1 0x1d2262fc2e119b2 0x69c39f4b27964e) (w 0x1fca67dcd430dfa 0x2f7c24848b5916a 0xab449a4bdf8a22 0x356e1d98e729a87)) (q (w 0x16ca030c40b00c1 0x1f9a205c50106ee 0x36e22d9c7eb15ca 0x16ca572c7f71ada) (w 0x163a2d9c5eb08b2 0x2e7c39f458f84aa 0x33a457987f69b5f 0x1d1445985e895e7)))) (q (q (q (w 0xdbc36448b38e96 0x389604086d299d3 0x2c1a727c0ff0925 0xd2c61b4cc39986) (w 0xe8e16083a29d4b 0x2d42590c1e31641 0x22fc5c8456d8ada 0x2c842db48bf875a)) (q (w 0x4740cd4b5197ba 0x1e42759c167013e 0x66a240c51b0902 0x4646894791981a) (w 0x36c60b18db09a27 0x271a57fc24d15fd 0x13f40a449c7874e 0x2fc60098bf089fb))) (q (q (w 0x3952204c4130811 0x3c6d94e55801e 0x1d4600787509b67 0x24f25dfcbed177d) (w 0x221c5c24eb59396 0x37ae1d08dea970b 0x1d723b4c1e10ed1 0x7a4008475d8752)) (q (w 0x1ac629b86b08023 0x1b22dacb510b69 0xe2c71f406d82c6 0x38fe0b18e5696a3) (w 0x224a0acc38b02b1 0x37dc3ef4893801e 0x37ae1d48dea9bef 0x1d7272bc1a91311)))))))))) (q (q (q (q (q (q (w 0x27471f475d873a 0x163e58c858e9c7f 0x27c22f8c5f10bf9 0x4545a24eb78102) (w 0x2a941ca85fc968b 0xddc1ba8c14954b 0x3aee15286b09d73 0x1a1602980210d09)) (q (w 0x160c63489b906ce 0x325a75ec38113e2 0x18842044c978546 0x28144b14ebf8b6e) (w 0x21f450d843d08f2 0x22ba4b1ca5b10f6 0x31d47194ec199be 0x2fe40408b1e9c67))) (q (q (w 0x1d1458e88ae9d87 0x335439e4ec58e92 0x3b2604186e49d8f 0x22821f7c40507dd) (w 0x1dc2202c5eb0b66 0x16ec5ec45b39536 0x176c69885d48b77 0x169e57385a71cf2)) (q (w 0x228637d80f90f3d 0x622698c2491c61 0xfd2623cc471aaa 0x3c0504d5580ce) (w 0x51c38a40a18012 0x2ee65dc87ec9cf3 0x6ae0d584310a25 0x18aa765c1810839)))) (q (q (q (w 0x1d12766c7f71066 0x13644d24ecf9842 0x3b4662b8342934b 0x1b2a2d3c5a71ba1) (w 0x1d22769c749056e 0xdbc3e14ed58122 0x1ac2451c8a30e2e 0xb046274ed790ee)) (q (w 0x133456e84ce989f 0x30b62f08c2c95bb 0x3ab62c482931d59 0x3b663d3810b0e89) (w 0x12443d380ff0e05 0x113c2484edb890e 0x1c7c0da86da9dbb 0x1dc2104edf8cd2))) (q (q (w 0x123c1d98ed89dc3 0x209c1c14ee38922 0x14542148c809dcb 0xd7c7014c818a22) (w 0x9a40bd4ee78e1a 0x1a5c332866101d6 0xafc58f40eb8732 0x1d0c744417b8576)) (q (w 0x9a67028df90e76 0x26fa09ec4850279 0x1d0c3a58ca509a2 0x21621ccc74d0e76) (w 0x35c09a81330962 0xe64555852f181a 0x1143a6870d06de 0x7741bd817b16fa))))) (q (q (q (q (w 0x15f2134c2691bf2 0x100c278439996aa 0x38ac251878289e3 0x1d1c70d8ca48a5f) (w 0x4dc271896f1262 0x5a406d80d70e7a 0x2df43a6873b0e86 0x26fc3a546658e92)) (q (w 0x19945bf8a2110b3 0x2c7c5be874d048e 0x9ec098851e8ccb 0x21fc06e835684f7) (w 0x12c407681351a26 0x199413d843f016a 0x2df467680091926 0xd6439d87431172))) (q (q (w 0x2c7c1bb827d048e 0x2d67028df90e1a 0x164c649889716ed 0x134449b8b990c7e) (w 0x1cec3a18ca519a2 0xdd43a683591172 0x2d67028df9016a 0x184039807107e5)) (q (w 0x24dc484869a80c3 0x2fc02380951aaa 0x30943a18dd50186 0x12c428d40478e76) (w 0x111421f83ef126e 0x30943a18061008e 0x111460440478e76 0x24c2030c73b0e86)))) (q (q (q (w 0x18439e807189c6 0x1d24744874d06de 0x1d0c21f84490962 0x1ce39d8c250e8e) (w 0x1d2464985930c7d 0x1d1c1b784e31262 0x25639d8c250e7a 0x1d0c04a8e890e99)) (q (w 0x22e434d40958e76 0x1cc6ea80951666 0x37e438680b5008e 0x77c13440479c0a) (w 0x33446e040739c0a 0x2d639d8743012b 0x2d421f84b100c1 0x1d0c3a380710e7a))) (q (q (w 0x1d341b787490e76 0x1d2c47085e880c3 0xd4429182cf05ca 0xa04030884b1806) (w 0xaec1618e89066a 0x1863a1873b02f6 0x35f2038c20b0541 0x18205ac73b0e86)) (q (w 0x37e402382a31d02 0x11e0398e050e1a 0x1bb2030c0f10635 0x371c3a440738a5e) (w 0x1c34439874d09a2 0x2162076c7430e76 0x21cc3a6861f09a2 0x1d341b787430e76)))))) (q (q (q (q (q (w 0x1d0c39d870d10e6 0x1d342688dc482f7 0x1d0c39d88730e1a 0x2b5c4ca42698e96) (w 0x2a5c39b83651da2 0x1dc04183db00f6 0x2bac20d86cb0e8e 0x1c3421184490d8a)) (q (w 0x9ec6f589fa84f7 0x1d340bd8745163a 0x1cec49b873d10e6 0x3ad213dc4d10e86) (w 0x188439a427d8826 0x1d240bd87451856 0x2e021f7c26904f6 0x1b2c75483e316f2))) (q (q (w 0x11ac6c2841f0842 0x386c41f83ad00ee 0x1cbc39c873b0e86 0x17446a452f8e82) (w 0x380c4ca8e630982 0x1cdc1b28c571da2 0x7ac0f881f90a5e 0x1ec3108735115e)) (q (w 0x1d0439c8b1d07de 0x1c3449b873d09a2 0x1d343a4817b0e8a 0x9ec3a1873b10e6) (w 0x3b43a3417b84d2 0xbb2076c27b02f6 0x106c2a583db0a46 0x1d0c0d0872282f7)))) (q (q (q (w 0x9ee5d38ea684d3 0x343a176c08315d5 0x27b43d443ef8102 0x4d2297c7ab0da6) (w 0xd4209dc13b0612 0x1c5a184c355180a 0x21ca332c14718ae 0x1eca3a1c7230e36)) (q (w 0x1c6a332cc450cca 0x21e4369484b8342 0x2b2a42cc1870216 0x128c4b9487f8556) (w 0x242629385e6912f 0x1da62d289c90ed1 0x1cf43a58b1d1ce5 0x27b61608c9c932b))) (q (q (w 0x27ee04881a11569 0x2a5e3a487e90e52 0x1ca249fc93f0df5 0x20ec3a24ad79a92) (w 0x2b5e56b81a10e92 0x3802230c3b508c1 0x1d225bcc749163a 0x5e44094b7d8faa)) (q (w 0x17225bfc7e91032 0x241428d4b81855a 0x35d25ccc1e3107a 0x102c2d6824d0b1e) (w 0x102e5cc84f906ee 0x163e1bb81e31645 0x1dbc40881f71049 0x1304147881b1002))))) (q (q (w 0x236c15684bf14ea 0x1ec71984330856 0x16b60cc8077027e 0x16b440f8b150fd1) (w 0x5bc19483270536 0x4fc1a88aaf09a2 0x2ad4393432986aa 0x29d474480911bca)) (q (w 0xab46b3807f08be 0x1344486807b152e 0x4c09f8351059e 0xca4684835500c6) (w 0x163c2c9827904e6 0xddc5cc84f90816 0x3fc1dd03ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,8412526041763293757582),(10,981883686357368922),(12,657604719695413264),(14,1080966727188471920),(35,6899870500373311791134),(38,68009751991583457846370444),(48,10133889074),(53,1135035756072116315),(54,599229174639565999459586367622),(55,44531004028663239178086170507574640650),(56,1040427732599685255),(57,819742003801415710),(61,1425454),(63,626470808745962211166515552429),(66,122406174417886809864421391),(69,1080990366688133217),(74,68917073739269712880279697),(80,86871284777103),(82,126456119214177),(86,44532368547855),(87,7718191139),(90,8301746486032793837598),(99,68726725247035),(106,7969948304130679447688),(115,8043600158138682769478),(117,613067066593211500511471382748047497704131291957579415570),(118,1013431425616298014),(119,7711644345302009430162),(122,139102985584672),(126,139104597278752),(137,119859250970714),(146,68727195140188),(147,72846193360510446223368386),(156,65289410679054060817121415),(157,972877035583225992),(158,8154433775209471484040),(160,123615100178952994481725446),(164,1139543762806735053),(171,122407096840672632358789126),(172,284756435243629658348332335110),(173,1338782645162543749576811622776838),(174,1825580289944514910987658006249487),(182,102265185853575),(188,517972787932651570),(189,623994324019973603642296631366),(206,86871620321313),(210,8892357587952868016281),(213,53332488216593),(215,63229502775399),(222,123155504037921),(225,80273610948643),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(234,14905419600110310195234),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(244,107214464712872),(253,10847144907794660253702),(254,10847144912192706764806),(262,819750800968704134),(263,517972787932651562),(264,1035927981128999046),(267,9335137998013403193519),(282,2170465435547780508135207559380998),(286,132506990542964),(288,163425616307353245215308726278),(289,10994736874783114616842),(290,10994736881380184383498),(293,1058470171944280203),(299,8707921672960638042284),(300,1053937981860438154),(301,1053944578930204810),(302,1053944579064422538),(308,15369224225),(315,7674764348711280656520),(317,1035927980054814774),(318,8892366592952294285512),(340,62129655111721),(348,2271877479334687806636249575604240),(357,131953543487662),(366,11289668611578937106450),(367,11289920815357093109778),(374,56630217924625),(375,1089973376620331187),(376,1089971177462849682),(377,1089973376486105234),(381,2028466292051489242523460824023046),(388,8043627195683057156239),(391,626470808561485763232178651289),(433,562982392705753130),(440,309519165665512367493443190818),(441,2515266397298923014271456770277404),(460,309520374886547457787579154472),(465,1085494518957334697),(466,132506252288153),(476,8560329705973458714759),(477,15436677319),(478,25840670990362),(486,85218325913674),(488,563013732679901244),(489,131957033410728),(499,563013182521303071),(500,12175328519691929477130),(503,648551885405675535),(504,119860459298954),(505,128656552321162),(506,128657491845258),(514,73148646198859329988091954),(516,133056813555917),(520,6494028612805793497224),(543,8412728724089973784721),(544,8892357580805304238225),(547,1085494517279613073),(560,12470512453664676921351),(563,9003105606939358675099),(564,133055135768722),(576,9039994592586930815195),(579,6912933970),(582,1089971175985922062),(595,123314123386405014953541657),(598,8892344074954157342896),(602,15034163405),(610,792729753027223687),(627,123314123386407213708361757),(629,963145159215549239614530404367),(632,2211030263823540322784191168659484),(633,2515266406971510306941989988876316),(635,8412728727937257513105),(637,1139531116543705242),(638,1139543762806726861),(652,123709017530457),(659,194620672491619),(660,194621209362531),(661,194621209395299),(662,1094504467595583690),(663,72544183072838549678506015),(664,1859767),(665,16242262243),(691,13282160193960348811304),(694,596756016009261034817843495081),(695,128108541313192),(696,131957033337000),(698,37783212025555049519997010),(705,30238717501466),(706,130307229155533),(719,277331515939561726010775109666),(720,307042076882487431396084695084),(721,13429788193594314162220),(723,76473450479740095230066868),(724,1085496718249025709),(725,100067303481398),(727,9335137999114123043026),(729,9335079442970366541992),(730,73148867591322213893497014),(731,1080994218401956012),(732,130307833176253),(733,76171182131347190468673708),(737,62128917250080),(744,1085497817425477809),(747,9298244509318241558704),(753,11878760480),(760,73450582456313818746601626),(775,13724936101522781667380),(779,68727060521001),(780,1103514965451964596),(781,134706416484532),(782,16443482301),(801,8892357587952331268290),(802,68727195058226),(808,14351864145614343323654),(809,68727194927154),(810,14499438098204019736582),(811,14647012050793696149510),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(818,981886983951605787),(820,9664471073),(821,14499591230488700059682),(822,563012083009732650),(823,56631425949743),(824,14499591248083033849922),(825,3187043),(826,96217939001483),(827,3186983),(829,3186987),(831,1139543212648300761),(832,3186995),(834,282270278373146871829478203407),(835,3350835),(836,1135007722015465502),(837,80273610948709),(838,2028448957264014187361744988487686),(839,14647165200672710262850),(840,3318091),(841,3318099),(842,14942313105852063088706),(843,15052993570294320398402),(845,711649014735487006),(847,3187027),(848,1035908187906162790),(850,222108463186019),(851,20605326109425830526890306145717125186),(852,1089951383434608754),(853,1080944184179867760),(856,277330306866150144393750085666),(860,277331515939597768003812868140),(861,1382798666589732142444542366306068702817484834),(862,80273610948636),(864,1053922586415644778),(865,15705358563),(866,58830785044560),(871,1824012830639751234),(872,20771540470983943131799324541116284994),(888,684627416971264024),(889,1053962721878720659),(904,409872648148041750),(905,581900129672843494267743715462),(920,222109000089699),(921,1026942225639678146),(929,1139534415615557660),(935,8929278094395086880906),(936,1094503367009583251),(938,819735405792378934),(940,837749804301860922),(942,9335137998014946844841),(944,981864992377716826),(946,1008886590141939808),(948,626471111014333120970506125481),(950,76171219020333936612573384),(952,1026919683100868776),(954,15101198429),(956,8929278093845598552090),(958,1135006073687965820),(960,68723436552224),(961,6912933910),(962,8929278094949205311692),(963,1089992070801293514),(964,1139539913509396685),(965,1139543762403811501),(966,8929070911221921120426),(967,247605539200129040543652315146),(968,6936818032266620067982),(969,797232803033186448),(971,626470506330048875623198916802),(998,58830046847058),(1002,131948911796255),(1031,9298248983227028275317),(1043,131953073455153),(1044,62129319977034),(1045,6980165699),(1046,6980165667),(1047,63228831555672),(1048,76171182131326297667141807),(1049,1035951067181686880),(1050,1080987066072694873),(1051,409860003831472150),(1052,8929278090550621724846),(1053,63779258556504),(1054,139104597278893),(1055,1058448728514674830),(1056,463901001410535466),(1057,7583686688),(1058,1080983764853334109),(1059,131948912025659),(1060,277331515939638287204440408098),(1061,13086498847),(1062,15839617219),(1063,409860003831472142),(1064,481917598943272974),(1065,123155906691105),(1066,8965991420966902775942),(1067,8389091376),(1068,819734299166367770),(1069,139104596893867),(1070,8389091360),(1071,68725986779167),(1072,1139543212648366288),(1073,563012079787966481),(1074,1139543212648317130),(1075,123709018415257),(1076,76168193357941247314985006),(1077,3959676957),(1078,9335137994166656237762),(1079,1134987379708313724),(1080,2028448957264014187371642338213922),(1081,9335079445721964413122),(1082,120409610993822),(1083,259998541189180248672323338274),(1084,17594266632209),(1085,14765744323),(1086,16980418780),(1087,32438747373585),(1088,9335079443522806939842),(1089,123157516853302),(1090,14315123807345938333762),(1091,16980418748),(1092,87421510426771),(1093,102815008759955),(1094,986391133402873998),(1095,67706745750898610778406958),(1096,842260551895662682),(1097,73148682898672905106964619),(1098,508963388714696727),(1099,132505110052889),(1100,68010231755555856700014646),(1101,68010047157495888950247560),(1102,547234786332095277797200773256),(1103,1035947768780996691),(1104,8043600154838469697559),(1105,16912957501),(1106,68722698223645),(1107,126456320278589),(1108,133053390143549),(1109,68727060889677),(1110,138554169442365),(1111,62129319755814),(1112,8633787858466026315806),(1113,73148646198826344638726174),(1114,8634112177563386011744),(1115,1008926169741123611),(1116,842269899086766219),(1117,1085497268004847784),(1118,1035930179480633371),(1119,596756016009297068013580206256),(1120,138553499271261),(1121,481918149437284378),(1122,70729023455975081955942426),(1123,3154378769),(1124,76171219020309195453202601),(1125,12416630957),(1126,94018915745931),(1127,8929287095548503801968),(1128,76171219020333934464827560),(1129,102816753819802),(1130,2028404386284037923462673126735878),(1131,76473487395749536770498732),(1132,1139543212648308937),(1134,481917598876090382),(1135,55616786497414924738887814),(1136,1134993975368638494),(1137,8265127720761850642528),(1138,8633913992245169733770),(1139,1548320),(1140,842273747042099354),(1141,990912328639144095),(1142,8670811983992216232071),(1143,16242229475),(1144,1090000317541212365),(1145,129207784136843),(1146,8892393616199057277072),(1147,129207784038539),(1148,7584145496),(1149,1139543212648317098),(1150,3959685149),(1151,1139544862318485724),(1152,128657558593683),(1153,626470808524592267935048097930),(1154,134706416525492),(1155,1089950282311655439),(1156,13060817284972170494034),(1157,139104060407989),(1159,1139543212312363181),(1160,96218677321870),(1161,247615514018863101733507317766),(1162,8633913992245169840270),(1163,517946946456313882),(1164,15101296721),(1165,134706416476306),(1166,139102986403949),(1167,1085497268072218825),(1168,986391134678106271),(1169,138553095626845),(1170,14698438810),(1171,10671538203),(1172,819738705199775887),(1173,128100017651782),(1174,1040455772025438313),(1175,76171182140359338062487722),(1176,563012083009683516),(1177,131951059410991),(1178,563012083009585200),(1179,8412728729038447247554),(1180,564567458592812495182448738452),(1181,1080963428250878096),(1182,8892393619499203035336),(1183,119856968925274),(1184,1058442130840871051),(1185,87421510361227),(1186,15101264077),(1187,15101173912),(1188,517967289568698394),(1189,1094477526070542490),(1190,15101296841),(1191,139104060383445),(1192,8486186851289478258712),(1193,1139539913039519898),(1194,1139544861244612796),(1195,120410617782426),(1196,851278746468180106),(1197,17594266632217),(1198,8389550168),(1199,247615513981974117185715519494),(1200,8388870173),(1201,9335137992517053276377),(1202,986391685037965471),(1203,8670992143371883397274),(1204,76170591286032248228020298),(1205,62128917282904),(1206,130306826453197),(1207,8412728726838417309849),(1208,132502963167313),(1209,132505110511648),(1210,481935743770681373),(1211,1139540460647653546),(1212,8486340030308704632864),(1213,131956428636249),(1214,131953878499360),(1215,900821639964467334),(1216,120402764980251),(1217,62129655521327),(1218,62128917282848),(1219,6973693518111768363158),(1220,17594266599441),(1221,62129655578721),(1222,6510157856),(1223,7584145505),(1224,15101296729),(1225,68725987016733),(1226,8929260079447089070102),(1227,1094478076094898315),(1228,563003285842886688),(1229,48383209693215),(1230,10671472663),(1231,62129319985222),(1232,58830449516621),(1233,8633923006042299809964),(1234,2028481148238286038349670804348957),(1235,8633918497494601515146),(1236,563013182924087388),(1237,76473192009122789901680778),(1238,15101263953),(1239,1139543762806472877),(1240,986403780672577675),(1241,15101239504),(1242,10671570967),(1243,87421509623858),(1244,3691397151),(1245,8670987639222433071242),(1246,3691397145),(1247,68727195009084),(1248,1139544312226996437),(1249,15089945614031377539106),(1250,123709823844433),(1251,9335147007963584798933),(1252,1139544312227045589),(1253,16175112400),(1254,13623754822),(1255,9335151511563212128465),(1256,9335151511563212128460),(1257,15089999657227509891106),(1258,56631425949737),(1259,247613398103512853256054390794),(1260,98416962257043),(1261,563008783400558621),(1262,32040297801453765893636102),(1263,1053937981860438159),(1264,1450016),(1265,132506990542880),(1266,247615513981974116635959705606),(1267,7584186385),(1268,119859250946183),(1269,10671538191),(1270,9335137998015349252265),(1271,63229099999323),(1272,30238717501454),(1273,563013731203112989),(1274,120960976576539),(1275,1026942225639629000),(1276,1080987619922960528),(1277,50030933434397),(1278,309519165997612314212440637474),(1279,129207784521837),(1280,87421241958547),(1281,68727195000861),(1282,76473450479740094625972418),(1283,16241279009),(1284,7158129430352400441490),(1285,247615514018863101183751503878),(1286,30226503176130749656219666),(1287,100615985438855),(1288,990912328102273183),(1289,562999986703556637),(1290,1139543212648267957),(1291,409860005374984223),(1292,103366642786331),(1293,8892357587952868163778),(1294,1777780),(1295,14563647603),(1296,1094477525197996179),(1297,1062978719844114637),(1298,1908824),(1299,87421510402063),(1300,307042983687456028022492430370),(1301,1103515515208163498),(1302,1139543762471190745),(1303,16174030880),(1304,7785553961),(1305,563013732679901276),(1306,132506990485680),(1307,5906186247),(1308,8117553796212002873523),(1309,132506990739537),(1310,517946396431958042),(1311,6241755206),(1312,282281462117732075598034518050),(1313,8929066404872709161106),(1314,12470512453669106647110),(1315,1139543212648243401),(1316,1085497267132694729),(1317,1338782651207984607975840436797446),(1318,6510215200),(1319,76473487395749536770457772),(1320,63228026224662),(1321,63228026224710),(1322,100615985512595),(1323,8486322022507198136366),(1324,1139544312226742453),(1325,139103322202320),(1326,139103322202328),(1327,9335151511563211866289),(1328,100615985504398),(1329,7584145425),(1330,309520375071023889232731373602),(1331,62125561430054),(1332,6715308475241841565725),(1333,58639839069354977142194310),(1334,648596970684858415),(1335,1058448728716075162),(1336,873792346357121158),(1337,138550679412790),(1338,58830046847002),(1339,1058448728715944075),(1340,8929233021562488848416),(1341,8389042208),(1342,14315123789751940145186),(1343,3959857184),(1344,14905419600110645796898),(1345,986403780672577695),(1346,851283146058317978),(1347,102816485294234),(1348,819754099772031030),(1349,68727195058258),(1350,8855261375691219492890),(1351,1049465718582927530),(1352,1040428282691068039),(1353,1085463728873414798),(1354,1058449279075868826),(1356,1085463729074946190),(1357,139102986346675),(1358,120960977551507),(1359,8633913992795529773222),(1360,1085463728604979342),(1361,58830449500202),(1362,1099011915446370482),(1363,6899902026121131114550),(1364,1058470171877130378),(1365,1094478076094660755),(1366,1040428282691272873),(1367,103366643761299),(1368,1139543210836074669),(1369,100063209373750),(1370,409845160357371918),(1371,76472970792326687394119834),(1372,522480785270726711),(1373,1103514961828012178),(1374,873801694353547418),(1375,76473450479738993235148974),(1376,138551150141612),(1377,873796744135131270),(1378,8929066404873044705419),(1379,70729023460506175280332935),(1380,7158124910807975280774),(1381,32438814482449),(1382,2089335797133173826439968242941962),(1383,522480784196984887),(1384,1450044),(1385,63225878470694),(1386,29922832695026112912244742),(1387,8855473070164083933217),(1388,5132029044302060292531397067882630),(1389,100065759912075),(1390,1089991519904153746),(1391,8486511180284925698087),(1392,626471110534645705914879328410),(1393,1135026960717471834),(1394,76171182126842483678380079),(1395,129207784546474),(1396,86871082655759),(1397,6912868366),(1398,7584153617),(1399,25840670990358),(1400,463901001410535438),(1401,131956428898385),(1402,48384014999583),(1403,123153691705405),(1404,1058469622188712090),(1405,1080966175754420251),(1406,1008859097048801307),(1407,1085496717980688557),(1408,62128917135374),(1409,68723436568618),(1410,1062978719843836079),(1411,8412526042313250930856),(1412,837768498281513018),(1413,96217938968711),(1414,96217938993287),(1415,120407194804371),(1416,1085494515534741673),(1417,711653962940539014),(1418,63228093358106),(1419,122105197404644304371384354),(1420,1058449279075737739),(1421,7158183480145401471146),(1422,126454440976414),(1423,810742502202261534),(1424,9335142475223409205418),(1425,1139543762470928564),(1426,136123914096138964260731154650329780404230),(1427,8855148803293526229022),(1428,9298244509318241452204),(1429,842260551761551502),(1430,7158151948349799022735),(1431,846779546565034131),(1432,100615985512601),(1433,986399381686542483),(1434,8670996655217579475082),(1435,102816753819818),(1436,101716571013289),(1437,1053962723422060682),(1438,8634062613231090950282),(1439,6862977020473640075402),(1440,1139543212312354989),(1441,1139539913509036205),(1442,788217356300263559),(1443,842269349196808334),(1444,8264857502583775559738),(1445,8855094756801476435985),(1446,123159598211216),(1447,9298140881440928964640),(1448,2028471242300489109506482273075206),(1449,1139543212648366256),(1450,4612212995665527406632),(1451,58829979648070),(1452,58829979648014),(1453,1053944578930204827),(1454,788217355763310608),(1455,1139543212648169641),(1456,986391685037899935),(1457,1135040156668960784),(1458,103366643671179),(1459,1135030815786991828),(1460,30226503171627150095958022),(1461,9335151511563211866284),(1462,1139513522210095274),(1463,102816082550923),(1464,7158142932354115649670),(1465,8670987648018593210506),(1466,138553566380233),(1467,8855491084563197567006),(1468,1080990365010116638),(1469,15100256345),(1470,131951999451169),(1471,72544183289052015333605426),(1472,62129655382063),(1473,96768768532615),(1474,9335115465721481019580),(1475,1085496717980590253),(1476,62129655570480),(1477,62129655570479),(1478,8892141388778314014750),(1479,96768768688143),(1480,72846193360509896266252482),(1481,76473487400253688703828142),(1482,1139544862318485692),(1483,1053962170175938590),(1485,131957033476264),(1486,486447590205251631),(1487,9298140884736309698590),(1488,15053101674829869383732),(1489,517972787932479526),(1490,102264782659642),(1491,100065759404086),(1492,72543260834744847966658703),(1493,684627416971264089),(1494,76171219020333935337275560),(1495,15033630809),(1496,57181517307951),(1497,131955691233424),(1498,626470808745939689869910900880),(1499,8080547694432385876102),(1500,1135035763588563019),(1501,96768768655499),(1502,557138306461838821665126088838),(1503,1085489020795371696),(1504,127004197142558),(1505,128104850071694),(1506,8929260022269464936496),(1507,842269899086880907),(1508,58639839069350577686372486),(1509,1080963972637270070),(1510,129758144315435),(1511,1139543211641364653),(1512,626470808782806145974608036021),(1513,716156463526002742),(1514,87421443252359),(1515,1053963273782313164),(1516,1062978719844090060),(1517,32438814507037),(1518,1080994218401956011),(1519,8080367511959618453526),(1520,517972787999858726),(1521,76170370253894175802261518),(1522,981863890114289745),(1523,824250551701291150),(1524,119860794843279),(1525,120408805466259),(1526,16175112368),(1527,72846488521905530851418279),(1528,96768768565387),(1529,15100256337),(1530,1135033558256984169),(1531,6973657484915427655696),(1532,810742502202146832),(1533,7584145446),(1534,58639654547857848767987850),(1535,96217938968721),(1536,563013181514407965),(1539,1053968764226060393),(1540,8412728727938734293186),(1541,8929233057845164572694),(1542,103366643605651),(1543,1062978719373934731),(1544,63779392733275),(1545,1139540463198101692),(1546,124806650757288),(1547,8412557571359201657000),(1548,1026919682631073959),(1549,1089950282312196177),(1550,1135040163111411824),(1551,8670951602178875580575),(1552,7785554023),(1553,500184299868763656465291255862),(1554,8670843516337842946223),(1555,1058466323049701515),(1556,32988503212049),(1558,15235211379),(1559,18777373921608059924081185396179214370),(1560,11677196303),(1561,76473487395749536770457777),(1562,9298240006267967250602),(1563,66195846802871445708161179),(1564,6913015846),(1565,3691298841),(1566,63225878470678),(1567,1139513522210095258),(1568,1053941280395296874),(1569,1026919682631098536),(1571,981886975495888910),(1572,8486484121854260568154),(1573,1008926170479853643),(1574,96768767647783),(1575,8892357563211104788655),(1576,8264979098121628237856),(1577,8265123210014256840797),(1578,76473450479738993033724076),(1580,837719560617713686),(1581,837756402310529047),(1582,100065758928919),(1583,596756014607177867081553363110),(1584,131956764057681),(1585,1035926881885814886),(1586,40686628233247),(1587,56629815271455),(1588,3691298847),(1589,6912819214),(1590,1008893184392421391),(1591,265742617134940179),(1592,522480784800964663),(1593,114910240563337),(1594,1053968762749452302),(1595,1135035756071837744),(1596,1035914785915191329),(1597,1085463728873529489),(1598,792729753027199111),(1599,122408351372412926619615298),(1600,123315045737123898165051424),(1601,10603995169),(1602,10847144907794660253719),(1603,563012082808102960),(1604,96217939001489),(1605,508966138500849741),(1606,1058442681200525451),(1607,824255500577259655),(1608,117570471193471488694116358),(1609,1085497267669303441),(1610,6510051359),(1611,96218407903247),(1612,1008889885925015584),(1613,117570471175457090184601610),(1614,9335137998015349260457),(1615,626470506071744914045481230512),(1616,76473487341701395520176281),(1617,10884029392041627942946),(1618,8412728728487013326993),(1619,436899197002973213),(1620,68727060521007),(1621,1035914782559707169),(1622,30239925592105),(1623,16616688732437931716369072554770653190),(1624,6510313545),(1625,481918149437308975),(1626,13060808272824911839270),(1627,8194378238124608294704079677227042),(1628,1139543212648169648),(1629,132506252443793),(1630,15100223569),(1631,1085497266528444561),(1632,4766930814040091064588401508540555),(1633,579424854020289055635369484460),(1634,12683968544),(1635,1085497268072161425),(1636,1675407238754009140),(1637,62129319837744),(1638,5866740214211574890543),(1639,522474738292637769),(1640,123708548259985),(1641,126450683093025),(1642,68727195000882),(1643,76170370235846239772393504),(1644,1085468127255675049),(1645,548886),(1646,96768164479022),(1647,3288653839),(1648,2751725585),(1649,6510313504),(1650,138548129570848),(1651,1134986279256858656),(1652,79173226307600),(1653,53331280142350),(1654,842269349196734606),(1655,819741997224288271),(1656,86871619592215),(1657,25840670990361),(1658,62126433886240),(1659,9298140900131283918875),(1660,138554572144701),(1661,123155906756641),(1662,1080983764852793371),(1663,827480),(1664,981884780364947479),(1665,16242204839),(1666,436899196801646618),(1667,119857371897991),(1669,2535548817784198423396314847182882),(1670,1103507265045233832),(1672,1058442681200550027),(1674,284756435575738605669514952710),(1675,852065),(1676,995412625906122888),(1677,716157013214765191),(1678,5829828728713110102049),(1679,98967590600732),(1680,139094731194400),(1681,76473450416684750496833712),(1682,1080962878159519856),(1683,517967839324758071),(1684,594245071879327059109264850984),(1685,9298212975316300472413),(1686,129205704016046),(1687,4243165518152599871519),(1688,71032878224385271357874344),(1689,4243233079294842822703),(1690,1080990366889312314),(1691,62129319632943),(1692,1135026960583049304),(1693,8855491099955487432747),(1694,1089950282312065105),(1695,8670956114573656211590),(1696,1080947479962943576),(1697,563012083009585199),(1698,131956831289415),(1699,1135040163111370840),(1701,9298212957725321977899),(1702,1058470170803527819),(1703,1103514962096447634),(1704,9298244509318174343337),(1705,1080950778497736734),(1707,76171255940845882294796338),(1708,4612203994514123923485),(1709,63228831555606),(1710,120407194738827),(1711,8855473063568490938456),(1712,73148646149302694207176847),(1713,7158160953350030549130),(1714,1135040163111698544),(1715,8855473103148895911984),(1716,9335133493862006169661),(1717,1053939631262097546),(1718,9298240005718076661856),(1719,123709554401361),(1720,123709018407064),(1721,1080987619050061968),(1723,981886981737521210),(1724,1135040163112337496),(1725,9298167939320630739004),(1727,1080950782188978209),(1728,1035947768780881942),(1729,14026596366),(1730,62129319321614),(1731,85219332554843),(1732,1035947767908229147),(1733,8670811988390934077609),(1734,7158178974346951868550),(1735,123157785288762),(1736,126454038577241),(1737,138553498501209),(1738,247610677356250354299502420008),(1739,8043618154395250163770),(1740,563013181447299101),(1741,76171182131329593450250374),(1742,62129319976974),(1743,8855094756801476157472),(1744,6457076578413041164321),(1745,16979337248),(1746,6899798441129268748321),(1747,7584096288),(1748,8633787845820836724762),(1749,58639802099289691528446086),(1750,657601420891791393),(1751,9298167939323516395550),(1752,842260551895662620),(1753,76473192009125538680750227),(1754,72544293947000115701579948),(1755,842273747041992855),(1756,62129655578671),(1757,7583563793),(1758,10201727009),(1759,601709589665870997346227650754),(1761,102264782405665),(1763,563012083009683485),(1764,1053921485226066024),(1765,8855279415932480438384),(1766,129207784169611),(1767,7969948287086235893896),(1768,9335137998015014060236),(1769,9663946783),(1771,414381199000559647),(1772,1053965468711075873),(1773,981863890114265121),(1774,1008926173902356513),(1775,119856968712225),(1776,119852807495711),(1777,119857371365409),(1779,463901001343385614),(1780,8634085085595334041626),(1782,9335079445721628819601),(1783,56628540153878),(1784,5387097863744825712655),(1785,1080983763846643793),(1786,16175112241),(1787,8634085152665811779643),(1788,15033679905),(1789,1139543212648112304),(1790,981863889644036125),(1791,7583793199),(1794,10604445729),(1795,138546786869279),(1796,8633787863962846191698),(1797,8486322008206566809616),(1798,73450656103665879947215002),(1799,8892168412026620747834),(1800,601709588411321238805166506118),(1801,1085463728806281351),(1802,1080992017096761486),(1803,7158178969948368552070),(1804,1058452577610752032),(1806,8855473083357954695207),(1807,10604380193),(1808,131956428636193),(1809,1085491219751223329),(1810,819734300642762767),(1811,96768432914478),(1812,96768431890447),(1813,100066162573335),(1814,1085492319867273425),(1815,1085495618402189489),(1816,8486322025807343861928),(1817,1053968771272278030),(1818,43985163116575),(1819,53332421484576),(1820,133049296502845),(1821,138554706378813),(1822,265729972281516046),(1823,8412557569709665673355),(1824,2028404386284037909953523109478414),(1825,8928940284290255675506),(1826,1058448728514699406),(1827,6510313552),(1828,481917599077490714),(1829,25840603840534),(1830,37887480772766443021092091777892057224),(1831,48383209693209),(1832,8928922272640055427186),(1833,309519165665512367493443182626),(1834,1053962721878532243),(1835,2080555025),(1836,63228026109978),(1837,1139544860908789941),(1838,8855274888140710928435),(1839,93469629595694),(1840,14315231909132372639788),(1842,76473487368722993284546764),(1843,1139543762806776013),(1844,3154370585),(1845,1058448727910498350),(1846,15839289450),(1847,107212048482320),(1848,1013430876933537806),(1850,123157785346080),(1851,76473450479740094089068732),(1852,819705163584626715),(1853,3948013092329243402269),(1854,12012937247),(1855,121510666264731),(1857,1085494517749383337),(1858,30239858278415),(1859,1089987120515678387),(1860,9335079445720152088721),(1861,463901001410535441),(1862,12012937254),(1863,2312442300355490579888528234397719),(1864,282284484801080869710603763744),(1865,2312442301262406305528384630046738),(1866,16442597479),(1867,626470506182456906985476997296),(1868,59380809293866),(1869,1012654901440759694338514198542),(1870,563003285842821152),(1871,138551150084265),(1872,480377259018836667924221132934),(1873,8634058111278113013786),(1874,66195846811884692344004763),(1876,15053052125886106181698),(1877,1053969871657287846),(1878,4766938248330156740082952647827598),(1879,563003285104230429),(1880,8486322025257252274310),(1881,8080516178032161185927),(1882,1085497268005109960),(1883,30238717501457),(1884,1139535512979595432),(1885,277330306866150144393750110242),(1886,34456821090473678244929565),(1887,8855504637149830373548),(1888,508963387439718415),(1889,6641602578040927420431),(1890,1080990365009625118),(1891,8043492053605683707934),(1892,1080943082922696719),(1893,360328654334713883),(1894,1080990369439449184),(1895,1035914783499362334),(1897,1080950781651591198),(1898,1080950779504091151),(1899,18611321801994104493192790222855045154),(1900,1035927980457377815),(1901,1035927980054610002),(1902,14160691222),(1903,15033565217),(1904,9597173830),(1905,1035927980457263186),(1906,1080959577744703520),(1907,711618772863434782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577052,get4 s2577052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e63f381af0fc9 0xddc4d7862300fd 0xf4c28f407f8c42 0x128c37643299736) (w 0x102e1858e5a87a7 0x117e0a5835f0685 0x163e2888be50a29 0x9441ca83910b21)) (q (w 0x379a412ce190b5b 0x31ba46dc2390112 0x25bc52e490d820a 0xfe4200857a94bb) (w 0x1bac0dc86fc952f 0x6fc0d8871e9733 0x14943dd4b9b9732 0x8ec4204be58f7a))) (q (q (w 0x2c340888a709807 0x29c65ff8c8918f6 0x2d7e65c8b5f0591 0x3742602c85514dd) (w 0x143a511c5a51446 0x144c0c0841f0786 0x122c18e4c2b8852 0x135c723448b8c5e)) (q (w 0x315e5f7829e988b 0x1fdc3fa88b512d1 0x205c1b7872492d3 0x16ce43e85b298df) (w 0x14d43f08c111011 0x33543744c118a76 0x3b1c3a64d098db2 0x1b840bc86e29a1f)))) (q (q (q (w 0x1cf40bc87469a27 0x209c1c24d498e8a 0x1d3467b895a904f 0xadc565495b8e16) (w 0x355646386da99ef 0xbce196862105e5 0x81c12382bd0535 0x35f60d086bc9aeb)) (q (w 0x147c652841512dd 0x10ac0f78a64882b 0xecc57588af1716 0x24f43928ad70e52) (w 0x7be38c870f0a5a 0x54c6328a3713c9 0x1c9c7048a7507c2 0x2446978a0703de))) (q (q (w 0x3344387872104d2 0x381428f84971c3e 0x334460441ef9bf2 0x24f676584c08a5b) (w 0x1c942ae83b302f5 0x24f41f087270c3e 0x9a46fc871b1d12 0x13443868e1f1c0a)) (q (w 0x329428f84230e52 0x387c70282690e36 0x5ee6fc8e231bc6 0x24f65378ac11529) (w 0x18e249dc1df1275 0x1a5c304862d08e6 0x171c2b1837f13a6 0xdfc2df863a93cb))))) (q (q (q (q (w 0x46c08e86bc9583 0x302624e895c95af 0xbdc65b4dc18e3e 0x18ac610856513fa) (w 0x166c34a859d0c02 0x1c3c39089bf024a 0x27f63008a330e32 0x149a6e2c5630c55)) (q (w 0x28c432c867314c6 0x1c8c5b3852d0d92 0xbdc38787210e36 0x11b437585eb0bce) (w 0x37144fe846b0952 0x125c4df81250b3a 0x18043188a3312ba 0x287c28d41259b82))) (q (q (w 0x494254c4d108d7 0x24bc2c641259b82 0x7c444a862e8b3b 0x258a44ac55d1bde) (w 0x93c542492f89f2 0x2d624b1cbc91c7e 0x287e21989fd8106 0x2422518c2b70dc5)) (q (w 0x197448986ad0c0e 0x642303c3e307c2 0x64604f811513d2 0x71c0e58aa30edd) (w 0x1e8461d86fc9213 0x61c03e8c909467 0x72c2be407d8316 0x58c3544a85838e)))) (q (q (q (w 0x146628c8a749793 0x20c2657ca7f195d 0x1676128859d186a 0x20c604f809d0d51) (w 0x65a61acd630329 0x222c7218bd51792 0x3706502886c9793 0x1aa26e2c2311551)) (q (w 0x24dc0d24dd1961e 0x210c3ca41a5874a 0x3b5a6f2c1bf1bab 0x99c23b83c9084a) (w 0x18b4317851505fa 0x1ddc1c08a79070a 0x12bc0df85070fb2 0x29e63848de50e12))) (q (q (w 0x1f6c256c4ad0a39 0xa8c2248a790ff2 0x210c1c286e7103e 0x1fe43ca8a07118e) (w 0x3a2471d4a7994f2 0x202c46383810dce 0x281c53c87950fb6 0x61c06684c29bcb)) (q (w 0x37565038dd49bd7 0x1ba6f5c14f1bd5 0x2a0433180e906ce 0x1974328869709ce) (w 0xf0401384250282 0xa940488c65083a 0x3aa037c1430192 0x29ec1b7863d08ea)))))) (q (q (q (q (q (w 0x22046fd883881d3 0x30ac21280e91046 0x134423d85110a26 0x1bc1ed84cd099e) (w 0x51c71e87eb0f82 0xa9c09f80c90e56 0x2bbc1c281890546 0x20243ec87770122)) (q (w 0x48c3ca87db1016 0x29e46f28a070ff2 0x1be6ea881f014e 0x3a61d9849d0925) (w 0x3ae26783db0839 0x1e520a0c13f0311 0x1bc3738a07118e 0x2d7c55889ae80df))) (q (q (w 0x1fe4653872a8287 0xf062118de5140e 0x29e45ea8d5d1ba1 0x3aa23ac06f0e96) (w 0x1caa075cb0f08d2 0x3ac0b387c11596 0x29e46f28907169a 0xaac211806f0e96)) (q (w 0xf043f584750dce 0x30a437340eb8f2a 0x281c71c83808783 0x1cac73d87c08cc7) (w 0x32e4373881b1792 0x1d2c53c82a30556 0x198c41180eb00de 0x281c67a881f0fd6)))) (q (q (q (w 0x1f0650383830f2a 0x1e543e084750781 0x247441143c1940e 0x13441e083590cc6) (w 0x11d446386e68f83 0x22a223ac795140e 0x1bc3a58a791792 0x241c5ac406f8782)) (q (w 0x1fac6f287f91a7a 0x206c23a879500de 0x144c3e08b808783 0xf040a1881f0872) (w 0x198c411806f0dce 0x37943fc8a0701d6 0x27845c1406f8f2a 0xf0631187ac81d7))) (q (q (w 0x1bc3ed8e191151 0xce418d4439940e 0x1f6c40589628673 0x178c6c5447580de) (w 0x29bc52183591982 0x93c007880b152a 0xc441f479580de 0x36c5374037806e)) (q (w 0xdc3ed86a91586 0x1e563ca87c180de 0x18c4798d03107d 0x281c03787c10f2a) (w 0x3c450381868f2b 0x1f060b1874b027e 0x2f1c37389890e95 0x1eb241cc06f1172))))) (q (q (q (q (w 0x3c41678325063e 0x33141a7490783d6 0x62c03b82a1120e 0x20e415184750e96) (w 0x1f04037824f01e2 0x1f6c6d5434f940e 0x11d61a786a901b6 0x2d642118c1b119d)) (q (w 0x1f0640d8e990b26 0x1fac11880db1912 0xd3c35487951caa 0x11d4037829500ee) (w 0x281c03b818b0e96 0x36c0cb447581e2 0x61c0a3872a9073 0x1d2c23a8838919f))) (q (q (w 0x281c72a87eb119e 0xd3c354879501e2 0x62c3428186869f 0x3ac03744758fb2) (w 0xc72075ca07069e 0x155c5c3434f81e2 0x1aa62c98cbe8d0b 0x393a3cac42f1d5d)) (q (w 0x327c47f47d98946 0x233e263890a9073 0x176a483cdfb1ced 0x2c82485ca35170a) (w 0x205248ec24700fe 0x2dac2ff86231842 0x11d418d49638b7a 0x258c3d68e9101f2)))) (q (q (q (w 0x3ac5ff874b123a 0x1cac454835f06ce 0xadc3738e890e12 0x20243bb8439070a) (w 0xd6403787db1016 0x11d625d841a81f3 0x12ee22d81030e21 0x2932388ca070701)) (q (w 0x274c1c04777940e 0x258e50383849013 0x345a53cc6230149 0x10bc40f85dd0ab6) (w 0x258c15187770846 0x129417e88708eef 0x18bc3158267078e 0x82405248718702))) (q (q (w 0x241c65c4209840e 0x1a16342829a9563 0x1c425a6c20b11d9 0xaf434244398872) (w 0x1c467338dc08d0b 0xe02342c2490d09 0xe1219cc1870672 0x1eb4246810b1d0a)) (q (w 0x1236311817d140e 0x65c0378bf11ca1 0x12343a582990332 0x22a25afc06f0416) (w 0xe0407f87091116 0x2d7c14e8831063a 0x1d2c0378a0703d6 0x24043f54b5f891a))))))) (q (q (q (q (q (q (w 0x20c404d82310f82 0x2d7c14f829b00ee 0x12343a5843900de 0xa8c4b1406f8782) (w 0xc54312806f80de 0x281c24b89728783 0x281c45483808873 0x3e607c8380891b)) (q (w 0x1c223e0c4a301e9 0x2043a587c114c2 0x20545038aeb00ee 0xf043d6842300de) (w 0x202c3ed844310e6 0x1ddc3fc84490dce 0x2f147608aea8783 0x108c1d983c1103e))) (q (q (w 0x3e21e0c06f102a 0x3e63bb87f9140e 0x108409f8a270e95 0xf8453a89750766) (w 0x20544778a231036 0x1fac39584d100de 0x3ac3bb87f909f2 0x1bc07c881e80df)) (q (w 0x1ddc3fc8517091a 0xf0421c406f8782 0x1be07c881f00de 0x1be03786631045) (w 0x17b2075c4a30925 0x194434782d508ae 0x168c51486b50d6e 0x8c13582190b7e)))) (q (q (q (w 0xa4414583c500ae 0x14942c083fd17c2 0x5d40b989be81f3 0xf0630083d085ab) (w 0x12da21cc2b70d8d 0x115e2d28a47129e 0x1344375814b14e9 0x296c38286fb0a3a)) (q (w 0xcfa246c70708ae 0x198e16c8ad3189a 0x106a30fc61f00dd 0x125424d850d16d2) (w 0xa2a24dc3b30f06 0x2212347c34306fa 0x143a269c4d309aa 0x116430f447588ea))) (q (q (w 0x2b4c141833e89ab 0x164c063450f85b2 0x28f44fa85ea8d6f 0x145439f46e785b2) (w 0x1cae08a80ee8e13 0x1eaa3a5cadf1465 0x1bea3bbc70701fe 0x124c24a84590946)) (q (w 0x1bf407f8c0a8f5b 0x3842f98aba8fb7 0x1fae497886c8be7 0x132a3fcc5431a19) (w 0x13e443d480b89f2 0x206e6df806e902b 0x26ea40fc8d5067d 0x17bc03748238502))))) (q (q (q (q (w 0x20c651586468bdf 0x1602454c0811b09 0x19d211fc23f07ca 0x10cc176492f82ca) (w 0x1f3431985e685db 0x1ba319c3e10af6 0x3b4c1c2494f9442 0x387c13484f692c7)) (q (w 0x25d66fc89739c0a 0x212c29681a102f5 0x37e470f82691c0a 0x158c250862e82f7) (w 0x2d41b783710a5b 0x1cbc3a48e890e9a 0x1c3439d87410e72 0x381470f826902f6))) (q (q (w 0x3b465240b59bf2 0x387c134873b02f7 0x38146fc80b50966 0x281e2b1862e93eb) (w 0x18b42b2863513c9 0x18b2510c37d190e 0x1a5c1bf89c30c16 0x281c510837109b6)) (q (w 0x2df438787190e42 0xfdc04a8de30342 0x3a244b7843f1c0e 0x125c25889f51096) (w 0x381470f8269016a 0x270c1bf40959bf2 0xe940bd40b58d2e 0x387c134817b8e76)))) (q (q (q (w 0x37e404a8e050e33 0xb0c0f7807a93eb 0x25bc1fb84130bb6 0x329471184d113ee) (w 0x6943968de3074a 0x27d442581a11d12 0x2542248e0504d2 0x118204ace1f1bf2)) (q (w 0x3fc5cc40038006 0x1d3442b873683df 0x7240e2831e84d3 0x1186603881887ef) (w 0x18e24fac4591515 0x130a2cdc4df0b36 0x12ea4fbc15307c6 0x283420e44bb829e))) (q (q (w 0x2886048873a941b 0x1ba310c62100dd 0x184c03742e585ca 0x17f62fe806e8c27) (w 0x1ba30dc5e10c35 0x1784299485590aa 0x17de2fb806e8a67 0xbc22fcc5f900dd)) (q (w 0x184403742f18bc2 0x118e231806e8c23 0x1ba234c5e108d1 0x17ec037446588ca) (w 0x17d62fa806e8bf7 0x1ba312c5e10c49 0x178417742e985d2 0xbae175806e85df)))))) (q (q (q (q (q (w 0x246a481c5e11205 0x1784477491b8bc2 0x24162f0890491df 0x1ba4e4c9c900dd) (w 0x270403749c7938e 0x1e162f087849383 0x23c23c3c5e10f0d 0x178451648f18bc2)) (q (w 0x5262f08148944f 0x2b12515cae100dd 0x178430c4a2d8bc2 0x119e233806e8c33) (w 0x1e2a519caab00dd 0x17845b1478b8bc2 0x26be2f089ae948f 0x203a545c5e11839))) (q (q (w 0x1784591480f8bc2 0x293e2f08a4e9557 0x3282562c5e11865 0x17846b24ae18bc2) (w 0x2d7e2f08d789647 0x2ed25b1c5e11a8d 0x17845e84b858bc2 0x2ed62f08d56970f)) (q (w 0x10225c9c5e11725 0x178427e44098bc2 0x1b62f0806c89fb 0x1ba4cbc99700dd) (w 0x38440374bc59c1a 0x2f462f08e669793 0x1d3a4a5c94b00dd 0x1784732474f8bc2)))) (q (q (q (w 0x1e362f0878c980f 0x2aea552caa500dd 0x1d440374abb8bc2 0x1de62f087788ea3) (w 0x16d2449c5e11125 0x178452145b58bc2 0x12062f084809487 0x22ca187c5e1061d)) (q (w 0x17c403748b38bc2 0x2c862f08b208be3 0x1ba56ec5e115b9 0x17844ca47698ed2) (w 0x50e2f08142932b 0x3042202c5e10809 0x30140374c0b8bc2 0x30462f08d4e980b))) (q (q (w 0x247260dc5e11d0d 0x1784388491d8bc2 0x235e2f088d68e23 0x1ba3edc5e10fb5) (w 0x20c40374a5994b2 0x17862f08d609063 0x1efa037c09500dd 0x20cc5764095908e)) (q (w 0x1ae1f0806a908f 0xd52464c1dd1191 0x25a2519ca331c2e 0x138c53a49699896) (w 0x30a60da8384983b 0x3ac2615c6010c55 0x30ce003809d04a6 0x78c12d8a9b06a5))))) (q (q (q (q (w 0x327e292857c989b 0x312674c8c490af9 0x1ea2650c49d0fbd 0x188c6804ca79d32) (w 0x1ef45d187ba997f 0x1eec69987989983 0x10dc6174d038f7a 0x34362688510985f)) (q (w 0x1ed2699c1bf1731 0x1e8269ec7bf0b86 0x1eaa6a3c7ab0b86 0xb647244d4f987a) (w 0x2a942ff862c9aaf 0x35964ae87ae9ac3 0x12d2658ccb11a29 0x52c58a4d158a02))) (q (q (w 0x2f5c23c87848297 0x134428384b50cfe 0x1eac38a84d90f3e 0x1d5225ac4970b86) (w 0x1b4c5ea8b0f1aba 0x6cc0db87350dea 0x13643cf84b50346 0x6e428841b38e2a)) (q (w 0x6ce38a84970366 0x1bd40dbce890da5 0x1e743d281b1036a 0x1eac2c989e6896b) (w 0x21cc3698bd1144e 0x1e94259896f1d12 0x19fe0d987a10f3a 0xa8c15b8bbf0f55)))) (q (q (q (w 0x1bd43ce83850f82 0x1c540d987a1096a 0x32ec3d54bbf8cfe 0x52c1af84d119ea) (w 0x65404b8aa69af3 0x1ec6bc87990332 0x38ac5df86d317fe 0x294425a80f10cfe)) (q (w 0x6cc3d0879f092e 0x11e43c344b58e2a 0x25bc37a44c98992 0x1e9451387c10812) (w 0x6cc3d084f90f3a 0x1bd438a81b1096a 0x13e4513840912de 0x1e940d987a1096a))) (q (q (w 0x27c03d41b38f3a 0x12d64938b148813 0x6ce24b81b31ac9 0x18044df84f10c75) (w 0x19fe0d8871489e3 0x1e82493cccb1565 0x1e940dc81b5036e 0x1bd20dbc7150f3a)) (q (w 0xd0a0dbc1b70cfe 0x1ebc3cc88c5179a 0x10545688e4c8cff 0x1ccc096812f0262) (w 0x4b63ce87a5194a 0x6dc3d7836f15a1 0x17c4a1412f8e2a 0x34645e980930172)))))))) (q (q (q (q (q (q (q (w 0x13dc0968b67194a 0x6c437a87a50f3a 0x1cd40db87af06de 0x1e840da86d30342) (w 0x2e609787150372 0x11463981290331 0xdbc096851f0172 0x1cd40d886f50f5e)) (q (w 0x6d436981b70342 0x2e638a81b90f42 0x4a61d384851271 0x2c543bf82ad124d) (w 0x29a4034813f053a 0x2dc6398bd30f56 0x26cc09484230892 0x13dc3cf8ca509a2))) (q (q (w 0x1e840d087350f3a 0x11405c87a50372 0x6c437a81b50da6 0x2a9c33f40458e2a) (w 0x2ffc0ca877f027e 0x2d9c20384130256 0xdbc01e80450a0a 0x6e43d084f7194a)) (q (w 0x1e940da86d30f3a 0x68439a81b10dea 0x1160db87af0e2a 0x2f4c3aa8a010265) (w 0x6c437a8093012e 0x68439a81b50da6 0x1a602280b90e2a 0x2de399813d087d)))) (q (q (q (w 0x1a405b84150175 0x1b4c65280b9008a 0x6c40da87a10dea 0x1e743d287150372) (w 0x1a61838332808b 0x1eba05bcb8f00f5 0x3b7c1c240b990ba 0x28d427c82a3058a)) (q (w 0x4a60f288810b62 0x3ad4095c4231c8d 0x4a43e3839b0c3e 0x4a62d884d109f2) (w 0x9d4096c61f121d 0x16c4094864d025f 0xaf4745807a8253 0x1fac3da41318546))) (q (q (w 0x1ec438b83810372 0x1ec287837e827b 0xd6413a8662853b 0xd6414e8129135e) (w 0x144a14ec129135e 0x220438d87c70372 0x4f2199c4d109f2 0xddc1ac81e5053a)) (q (w 0x1632094c129135e 0x363c316413d8aa6 0x2b3a14ec31b05b2 0x18b414e8d8f0912) (w 0x1ed214ec1e510da 0x20f42688e471bee 0x3b7c16285db0846 0x79443681290b62))))) (q (q (q (q (w 0x26ba14ec29d0bfe 0xeb41eb85df04ea 0x794399847f1a2a 0xa74482883d0b62) (w 0xddc555429d83c6 0x4f4487437783c6 0x26bc13a827116a6 0x4f62d88377053a)) (q (w 0x1ec0da8bf70e75 0xd64659871b1096 0xa762d88e6d002e 0xa7432784d10f99) (w 0x1ec430d845905b2 0x4f41cf87c51cda 0x16c41bb812903c6 0x4c430f87f2827b))) (q (q (w 0x17fc316849d0db6 0x4b409e85b10c92 0xb140964131827a 0x39ba098c13d0262) (w 0x1d0c006829d836a 0x110c3218449058b 0x140416283ac86ef 0xddc50e851e858b)) (q (w 0x19242ff86110262 0x4f42d881e50c9a 0x1ed2097c13d025e 0x1be2098c7170372) (w 0x1cda09ec71b0362 0x38c21bbcc6915a6 0x26ba1d3c1dd048e 0x4b41ebc12f11ce)))) (q (q (q (w 0xa8c0978382825b 0x122418e412d825a 0x2d04316807b03ea 0x39b430f86a10f9a) (w 0x3400980170f8a 0x193426883d70252 0x4b41ac86490bfe 0x17fc11e43d78b62)) (q (w 0x192424183d70c86 0x4b41ac81e50c9a 0x10344f1423d8b62 0x1924241823d0a06) (w 0x4bc09683590c9a 0x3462096c5b10252 0x4be242813712fe 0x8f618d8c850631))) (q (q (w 0x1af21ebcd1d0f8d 0x143a203c7650346 0x1bbc489440d86fa 0x3fc29b8603097a) (w 0x18bc3168105021a 0x35c41df845914a2 0x1c8a20ac51f092e 0x2e6a23fc7010362)) (q (w 0x4fc58a4415882a 0x24c56b84b4890b 0x2ec02f8196896b 0x121452a405f84ee) (w 0x24c25a81b10de2 0x10540228a0f00be 0x11fc6f683d9087e 0x36f45cd813d1c0a)))))) (q (q (q (q (q (w 0x140423f88731bbe 0x4f45cd84ff09f2 0x277c0cb405f89a2 0x58c5168a771486) (w 0x219c39581d68177 0x13fc0f082c50736 0x2fe40da8d1e882b 0x2cc417880ba890b)) (q (w 0x17c445841502c6 0x1efa05dc4851dbe 0x24cc18d82d90b92 0x19244a0859300f6) (w 0x3c407744b596d6 0xde4211800f096a 0x44444d819486f3 0x186c1bc84150a03))) (q (q (w 0x2ec198821d036e 0x219c1d2804901aa 0x12140f082c50966 0x12676f84ff00be) (w 0x2ee1068b2d1919 0xb340348b6b096a 0x2ea034c1db03be 0x2dac25a81db03be)) (q (w 0xb340348bbd061a 0x2ef2034c1db03be 0x2ee0ef830b0622 0xe6c21183a500d1) (w 0x45c0db811101e2 0xf5409d81150176 0x79c16284b310ce 0x17c76f804909fe)))) (q (q (q (w 0x1a41ba8b6480d3 0x4ec08a811103b6 0xe6c259886707aa 0x17c02481e7058a) (w 0x762024cedf09fe 0x1caa034c1e30a02 0x45c46540bb8012 0x2ec034800f01de)) (q (w 0x12cc43383d501aa 0x78c0f282c50736 0x3b7c27f805f0092 0x68407640499c3e) (w 0x12402f8cd10e86 0x4c00b83d680d3 0x1a46fc40bb801a 0x3be66987f281ab))) (q (q (w 0x4ee22984770bcd 0x27404f8da10ec9 0x8760228d46836f 0xb1607f8a511a71) (w 0x28b21bcc95d0e15 0x7043b243d582c6 0x27c03843d78032 0x1e8468687c080e3)) (q (w 0x286472c4415808a 0xdd43b083e10632 0xe4c1c881e91506 0x114e0f581cd0d82) (w 0x57c55782990f21 0x2cac23f83808967 0x3a341ab447f8532 0xd641ba8c1908fe))))) (q (q (q (q (w 0xf54229815f0966 0x2a1c60c445383d6 0x2c140e6854102be 0x155c22982510b5a) (w 0x16ac1ea82030416 0x2dc453744538c46 0x11fe2d683d502be 0x7440e9892116e5)) (q (w 0x9442d6807108fe 0x1af223fc62307aa 0x12d604f8b5d1852 0x5c0af8b7106ad) (w 0xf541518295096a 0x237c5d54501813e 0x18b41a9815f031e 0x17fc188830503be))) (q (q (w 0xd6446b8b6b149e 0xf84360418f8702 0x57c44883059cb2 0x27bc3b04311827e) (w 0x313417184d10d82 0x2d2a281c37506a6 0x1d840f48b590746 0x14cc70b86c116ba)) (q (w 0x2bca2d8c09f00ee 0x13442ed8a270a2e 0x2d643e685930846 0x1c722e4c4591d32) (w 0x1b641d1818f036a 0x14cc31183d5002a 0x1baa00ac09b013e 0x63c0da81bb1116)))) (q (q (q (w 0xf543718c410746 0x26c04f85330c46 0x140c2d880150b92 0x1dc280829b0462) (w 0xf5404f83110136 0x24042f040158c46 0xf5404f8311002a 0xb0400840158c46)) (q (w 0xa7a0c7c887158a 0x11fc00a850193c2 0xb0c19445b188a6 0x77c6de8b9b0ab2) (w 0xc440c781150072 0xf540cb81990696 0xa7c15085330c46 0x114c23f80150b62))) (q (q (w 0x33543b0401580f6 0x63e18888690bc2 0xb3c0c780171579 0xa6c128831106a6) (w 0x63e04e809f002a 0x22446d88a0310d1 0x27c1aa8aaf07ab 0x63e00a818f052a)) (q (w 0x114e1ab89d91485 0x188c229815f07a9 0x12d21eac09f002a 0x1b045ac83810166) (w 0x1dc5ae85e10ec2 0xd2c1ac809d013e 0x222c6de445384a2 0xd641ea84530702))))))) (q (q (q (q (q (q (w 0x24f20c7c09b031e 0x1df21eac5ad1d42 0x2a1c6928c410782 0xd641ea83111652) (w 0xd545b9831087ab 0x155c2aa83d516c2 0x80c04d809d013e 0x540c782970532)) (q (w 0x2b242d68310831f 0x57c0b1834b00e2 0xc440cb4297832e 0xa7c5e3820b0623) (w 0x7321eac37f0546 0x20fc58c84b300e2 0xf54229c2510b5a 0xc743aa43d5852e))) (q (q (w 0x66407884b303d6 0x223a23fcb6f0416 0x2cac08a886f1812 0xebc51285588967) (w 0x12cc5d784938926 0xa8412784530a66 0x156471783288967 0xb3c4b287ad075e)) (q (w 0x124c24b8ba70636 0x124c08a83108927 0x77c22985330966 0x3c4150824f053e) (w 0x1c8a188c47f0332 0x1df4008847f86de 0x303401c81d68927 0x1564127838f0332)))) (q (q (q (w 0x124c1018bc31222 0x114c29983d50622 0x5600a818f052e 0x1d6201cc07b0c46) (w 0x2c520c7c16102ca 0x1b14401429789c6 0x15041d4853d17b2 0xf5621183118fc6)) (q (w 0x1e0a229c4f910f9 0x11fc4df449381fe 0x7940f0877d09a2 0xf5428f44b383ce) (w 0x11fc3be43d5892e 0x11fe0f381e103ca 0x12d61bf8df5100d 0x79430f8c6311f2))) (q (q (w 0x29922aac1e703c2 0x12d43e48767112a 0x18fc31e85550942 0x318c268877d08fe) (w 0x79c0f081e50c3e 0x11fe25986210f4a 0xe458f899115e9 0x79c22c8c710f72)) (q (w 0xc5431281e503c2 0x11fc235877c8967 0x11ae0f281e103ce 0x187c631899111f1) (w 0x79c0f281e108d6 0x27343c3446b88fe 0x188c63183110766 0x7940f081e70c42))))) (q (q (q (q (w 0x1754211847f0756 0x11ac40385410a7e 0x284442b87b8896b 0x2bac20d8ec307b6) (w 0x7840f383110766 0x14fc2ea842303ca 0xc465f682a30a82 0x20c1d78ead00f5)) (q (w 0x163420e841b00ee 0x14f43c3878507b6 0x108c2a083ab0752 0x27f440143ab8c3e) (w 0xeac3f18bd90966 0xc443ff861f101e 0x7843be83a90a7a 0x2fb423f81e703ca))) (q (q (w 0x175422486df0846 0x11ac40385410a7e 0x27ba188c4b50f4a 0x114c3f1887d09a2) (w 0x14f45ec88030622 0xc4422985410752 0xd641ea85548753 0x318c2a085430c92)) (q (w 0x114c0f081e703ca 0x7861d4861f0622 0x1fc20f2c595193d 0x108c4e581e118c2) (w 0x78452687f083cf 0x20242b0862a8623 0x79e0f383108753 0x7843f881b90e45)))) (q (q (q (w 0x134432741e183ce 0xc4624b848683cf 0x3a221d5cc2f0a25 0x1efa1eac1e1102a) (w 0x210c3a4441b9086 0x11ae16c865288a7 0x18ac31786011b25 0x11466b87a088ff)) (q (w 0xeb2162c379058a 0x784439437983c2 0x12ce0f08902875b 0x190a25ac1e11101) (w 0x7844b7453d83c2 0x2e0f0800a8a7f 0x1e5a2a0c1e11409 0x78450d454383c2))) (q (q (w 0x16c60f087708aab 0x2ada2e4c1e11455 0x78421f45e183c2 0x18460f08b90887f) (w 0x2c1a31fc1e11669 0x78460b464383c2 0x19fe0f08bee8c9f 0x329236fc1e115c1)) (q (w 0x784621470183c2 0x1cae0f08bc48e47 0x1102399c1e1126d 0x784008444183c2) (w 0x1d9e0f08dec8023 0x3a5a3b8c1e110d9 0x784744477d83c2 0x1e1e0f089388eff)))))) (q (q (q (q (q (w 0x15b2093c1e1024d 0x784661456d83c2 0x1e5e0f08c188f23 0x12023d2c1e118bd) (w 0x784187448183c2 0x1ee60f08a5c861f 0x169a3e4c1e1189d 0x78448345a783c2)) (q (w 0x1fc60f08c568fc7 0x20e20d2c1e10349 0x78427b47ff83c2 0x200e0f0881a89ef) (w 0x5ea403c1e1117d 0x7843f5417b83c2 0x1c460f087108fd7 0xcca407c1e11561))) (q (q (w 0x232446841e183c2 0xd6473e83528667 0x20e6506841e9037 0x203a41ec10b19b5) (w 0xe141c082a306b2 0xe24770819890d3 0x1ce466d80f1070e 0x17ec2654389907a)) (q (w 0x18843cd473989f2 0x325c0c5483d8712 0x189c247486d870a 0xe341c385e71056) (w 0x188c3e7883d0716 0x7321c3c3890f36 0x92c2d6871302d2 0x190428b4389840e)))) (q (q (q (w 0x21c0a981888717 0x110622085da871b 0x1c4e15b81a90709 0xd423cdc01d0f7d) (w 0x181435847cf930e 0x144a415c62f0c5a 0xa9c330483d884a 0x2b246184873854a)) (q (w 0x84243ec0770d36 0xbc2108c83f1c8a 0x2a1c00848819536 0x221e1288e45168e) (w 0x34c2447c4c70c99 0x70436b41dd83ba 0x3b4c59348958f8e 0xe1c1be83aa9137))) (q (q (w 0xac415a837309b2 0xab41538a288757 0x6c447e44d984d6 0x208442e87be917f) (w 0x23c0448650918b 0xd443df48c9870e 0x23241488231066e 0xb3c06582f714fa)) (q (w 0x387418e8319070a 0x210c40287730f56 0x31a2465c38106b2 0x42c0c58385050e) (w 0x157e2af8cce91bf 0x2b2481ca231429 0xf845ab84210156 0x14c51f868c815b))))) (q (q (q (q (w 0x244c21084bd0986 0xe1c22c84a10932 0x72c61c876a8d1b 0x326c2694907838a) (w 0x14542888429071a 0x240c2d3490f870e 0x249e1c389d68b4f 0x24de005864f16d9)) (q (w 0x58449ccb7d12f9 0x13dc372496f82d2 0x35fc0d1819f0fee 0x61a0cfc7290e92) (w 0x1d24085819f15f6 0x187c409497f802e 0x2c3c38384a30f06 0x25fc4b7819501e2))) (q (q (w 0x17c24bfc6210f56 0x5c004885512ce 0x25bc23284cf12fe 0x25bc0078b3b001e) (w 0x1acc2b3496788ca 0x25457d834092ff 0x261e5f582cf0f7e 0x25bc4ab87870995)) (q (w 0x3c00b8ac301b2 0xbbc17f80e50012 0x3502177c98712ce 0x208217fc7f7106a) (w 0xbfc40587291802 0x25bc3df84cb09a2 0xbbe177896701ca 0x1ea17fc195033d)))) (q (q (q (w 0x239c3c64787904a 0x27c241ac967104b 0x20d24abc7491daa 0xbbc17f82e705c6) (w 0x25bc004800f1586 0x6544ab4835802e 0xbfc41a825100f6 0x1eac00480171586)) (q (w 0x3940078b3b05ce 0x2062177c2ef12de 0xbbc1a942ff90a2 0x1ca2177c8e712de) (w 0x67a41ac7070362 0x5c17788351116 0xbbe2928818833f 0x22a4abc19f1271))) (q (q (w 0x2fac4ab49878c46 0x6540788d4e9323 0x67c3df899112de 0x28a0cfc95712ce) (w 0x3c00b80090efe 0x67c54687e88147 0x38ca4abc889027e 0x2fa4207845f179a)) (q (w 0x188c28e8ba90846 0x138c41080a3129a 0x66403b895709a2 0x4443f489870fee) (w 0x67c0048dcb0f7e 0x20e2051c8890e52 0x1fdc28e842313d6 0x314268884509ba))))))))) (q (q (q (q (q (q (q (q (w 0x4443f488050ee6 0x17f226ec729033e 0xd9431e85230bfe 0x1dfc03d88210cde) (w 0x7e465a436597fe 0x10b44428b690ce6 0xd9437289eb15d6 0xf74493861f1026)) (q (w 0x11442608a7507c6 0x31400b814b097e 0x4443f488050ee6 0x1efc07180e1027e) (w 0x1ca40cf80091b96 0x137405187ab1112 0x38844be40a3870e 0x244448dcb0146))) (q (q (w 0x1c1c45f87288147 0x7d461d40e18146 0x57c473835281c7 0x245b880e10f7e) (w 0x1efc0af800f002e 0x28c38381b101c2 0x231c03d40a38e52 0x52e61e87be81c3)) (q (w 0x28c3a48cfd030d 0x42c0518b7d033e 0x284a1b2c0a30e92 0x1ca43f4882108b2) (w 0xf76051819f0e92 0x3821f1c0a31271 0x1dfc37283e3003a 0x1d2400b80fb0e0e)))) (q (q (q (w 0x28c1b287ab16fa 0x1d2467e818707ba 0x3860518b7d033e 0x1b3a07dc3870469) (w 0xe1c32b419f870e 0x161c38004846b 0x197a1b2c3870cb9 0xe1c35343dd870e)) (q (w 0x10b61c384f287c7 0x2212228c3870d29 0xe1c34b44bf870e 0x13ce1c3867089bb) (w 0x1952328c3870ca1 0xe1c1b84655870e 0x195e1c38a6486e3 0x2b32120c3870481))) (q (q (w 0xe1c43b465d870e 0x19c61c386b88cbf 0x290234ac38718fd 0xe1c0424697870e) (w 0x1a9e1c38c9a810b 0x324235cc38711a9 0xe1c2d046cf870e 0x139e1c384e68b43)) (q (w 0x1b42275c38709d5 0xe1c0ae46d1870e 0x55e1c3815682bb 0x129a0adc38702b5) (w 0xe1c72944a7870e 0x22161c38e4090ef 0x3a6a444c3871649 0xe1c75448d5870e))))) (q (q (q (q (w 0x255e1c389a49273 0x32024b3c3871d79 0xe1c4f2496f870e 0x26961c38cae9323) (w 0x292a303c3870c0d 0xe1c03e49af870e 0x21c61c3887080fb 0x342a07cc38701f1)) (q (w 0xe1c40f49cb870e 0x134e1c384d2903f 0x13c205ac3870169 0x387418e4387870e) (w 0x197a278c7ab00f6 0x6d439449cd86da 0x19960be866493af 0x1ee23f5c8150fd5))) (q (q (w 0x369464147b9902a 0x1b7e40a86de93b3 0x255a036c06d132d 0xcec14641a38346) (w 0x6244abc3830677 0x277e0a28342932f 0x1ac2276c4ed0c79 0xe1421482fd04ce)) (q (w 0x2934316862f192a 0x170c41049e5835a 0x280632884be93fb 0x280e3a681ad0ff5) (w 0x902502c12f0a35 0xf84551857b04ca 0x2836472807a84cb 0x284615580830519)))) (q (q (q (w 0x2932509c13f0779 0x17942484a198862 0x3fc2f2c62d0636 0x28760b188a29437) (w 0x69c2ae8c870e15 0xe141bf826918f2 0xab4647807a9447 0x9a2511ca230546)) (q (w 0x39a437b4a259da6 0x28d604c8aa09457 0x2906003853116e5 0x1cdc525cee70e79) (w 0xb3c2d98069188e 0x674623896280d3 0x1a4196832f14bb 0x28940ce8c4680d3))) (q (q (w 0x22a43cd4a25865e 0x2f8c5818ec70f76 0xcb41678e1f1a12 0x1dc0058069144a) (w 0x924118809f0132 0x81c31180070c7e 0x2972034ca410062 0x1a40ef82f30662)) (q (w 0x81c04f809900ee 0x1a652080090062 0x1ecc3dd8c5b1ab5 0xcc40ce895b10ba) (w 0x18ea198c1df05e6 0x2f8c4518c470d12 0xcc445d85931c3e 0x18fc14a80690b4e)))))) (q (q (q (q (q (w 0x81c004800711de 0x188c04f809900ee 0x1a631080311482 0x622198c9f908d1) (w 0x108458e83b3117a 0x5b456e83db08d3 0x188c03480091c3e 0x1dc04c809f0c42)) (q (w 0x1e943e7800a813f 0x5b61038d7519b2 0x2c03f8c2d0b39 0x5b449d86211672) (w 0x94414d80990062 0x2e1231fc207013e 0x167419884f91472 0x18fc311832d11de))) (q (q (w 0x188414d816d1276 0x264034809f04a2 0x1a610380090062 0xa7c17982230021) (w 0x5b65118b22813f 0xc2c4aa86230c42 0x24ec5ff832f060e 0x240038b3f013e)) (q (w 0x5b2111c207053e 0x304418084f712aa 0x88c311832d0c42 0x27c49d8bff001a) (w 0x2441f8007167e 0x5b61038069053e 0xeec01d803d128d 0x24ec111c5bb0742)))) (q (q (q (w 0x240038b3f013e 0x20fc2988623053e 0xbce0b6820700d2 0x20bc62d8dd707a5) (w 0x359c4bc87ad08b2 0x164c020803b075e 0x192426883ad00be 0xc04179877f0b66)) (q (w 0x3419686211822 0x24ec5ff81df0546 0x240038b3f013e 0x20fc0b68623053e) (w 0xe12020c20700d2 0x1884111840b00be 0x188c020832f0a62 0xa7c151893b02da))) (q (q (w 0x20fc0038b3f013e 0x106004820700d2 0x35c41ec83cf0075 0x228c1c1416d8a3e) (w 0x28d415181991c3e 0x81c020883f053e 0x2cfc04f890300d2 0x188431188ef000e)) (q (w 0x1a441f80090082 0x292475a4223840e 0xbce28b84c90b0e 0xeec01d81a5009d) (w 0xa8400682f30886 0x88c3118a3503be 0x240038b3f013e 0x18841038069107e))))) (q (q (q (q (w 0xc0c09c403b8082 0x34197853f065a 0x49c399816d040e 0x188411188f10076) (w 0x34004809f0082 0x1a4003883f167e 0x125c6c0403b840e 0x81c03485008083)) (q (w 0xec08c811d1c0a 0x15f42a38cc88077 0x198426c86bf193e 0x168a027c36106b6) (w 0x151c2398b9d0c7a 0x12fc306862b0c5a 0x33c328865d0d6a 0xd02034ccb31186))) (q (q (w 0x196204fc33f00b2 0x6b43a441278ca2 0x5b670a85588273 0x1a5a111c1ad0e6d) (w 0x31144cd872f12ba 0x1cea150c3b3093a 0xbce078810b0336 0xc7c179813f1479)) (q (w 0x73c16c823103d6 0xa7c2e7858a85e7 0xe6c0b6855911ca 0x74c1798391071e) (w 0x1d643aa861f039e 0xa7e615886e82db 0x74c1c8855b10ca 0x1cec5768b5c85e7)))) (q (q (q (w 0x1d643558c3d0216 0x4b414f43018ab6 0x156c18082f304b6 0x74c0b682990ab2) (w 0x5b618a81cf071e 0x5b412ec9bb04b9 0x5b60e7839103a6 0x5b414cc6230f39)) (q (w 0x15620b6c61f039e 0x944432820d0ae2 0xa7e2688b14841b 0x5bc40a80bb0b05) (w 0x4fc30f80150d36 0x9641408755187e 0x188c0ef820d03c6 0x73c1cd838f0722))) (q (q (w 0x140a05dc16d03a6 0x2ec172834d124a 0xe6c0e981df041a 0x188c0e78391071e) (w 0x22745d540bb82da 0x124452789d1092e 0x15ac115822d0216 0x542ac869b0242)) (q (w 0x74c14085ad0406 0x186c3aa839d071e 0x171a090c1e9073e 0xab414581eb125a) (w 0x162c43285930d56 0x216c090807b0966 0x8c430f861b08b2 0xe441cf838f03a6))))))) (q (q (q (q (q (q (w 0x188c0e7876102da 0x320c2c140bb8176 0x1a6c3b28925027e 0xe4c05d8a83102a) (w 0x1d540b681cf0722 0x212c2c140bb8c46 0x1d54492813f0243 0x5b4541869b0c46)) (q (w 0x5b60e783910726 0x1f4a0b7c4e30d79 0xe442ba863913fe 0x116430081d302de) (w 0x5b430f886f0ec2 0x327a05dc0bb039e 0x26746ad40f981f2 0x2884541876102db))) (q (q (w 0xe4c6f3816f80ee 0x8c43aa839100f6 0xe4412e80bb0d42 0x38d20f4c1d3039e) (w 0xecc3b0882f197a 0x8364258a128407 0x80e34d8203124a 0xab4279869d0875)) (q (w 0x107c508828d07f2 0x20bc24c84a10842 0x80c54187610766 0xe441c9868b0a0e) (w 0x8ae05287648407 0xe4412e81e90406 0x2ec350807b03a6 0x9740b78231039e)))) (q (q (q (w 0x73c1c8839303a6 0x5be05d86a100f6 0x18843aa82311bcd 0x1ec05d86a102de) (w 0x108c2ef87d683d3 0x2ec436288290ab6 0x2a0c3b0876507c2 0x1aaa101c3910726)) (q (w 0x80c649822d9a6e 0x9cc0f48a211be2 0x1ec36082591ad6 0xe4412e86210eaa) (w 0x1a840b781d3039e 0x116c24a41e98176 0x2a0c1b28761020a 0x70c5108089011e))) (q (q (w 0x19bc39883910726 0x1d540f485730766 0x74c1c8825d0c42 0x2ec350807b02de) (w 0x18843aa8de7039e 0x2ec350807b02de 0xd7c35e416f8462 0x1d640aa81e98686)) (q (w 0x8c410787d304a2 0x2ec350816f039e 0x257c24a42038ec2 0xecc3c18401078e) (w 0x16b43608e990d8a 0x8c40c281550f62 0x5bc0e7868b0386 0x21c04680bb0d42))))) (q (q (q (q (w 0x42c310879c830b 0x1d840e78185030e 0x2ffc36b41858406 0x3a452680f10862) (w 0x2ec350816f039e 0x3a60e781850e76 0x4fc3c18b7b14e9 0x1b040cc819701e2)) (q (w 0x73c0b787610b5a 0x65a0e1c0bb0d42 0x70e3e381c302e2 0x61439d807701d2) (w 0x36b40e140e9839e 0x6160748077039e 0x1a6a0e1c1eb0639 0x3a607481851afa))) (q (q (w 0x1af20c2c84b0d35 0x80e40a886f12c2 0x105c3eb86a90afd 0x13440f089850846) (w 0x8c44b087dd10f6 0x1d9436086bd0736 0x1b5c0c285ad0406 0x3a434d816f0102)) (q (w 0x21d40744185839e 0x7a20c2c185039e 0x1d641188925027e 0xe4c0c281e19506) (w 0x3a60e780e90722 0x73c1c8839303c1 0x4fc4258188830b 0x1a6c074892503c3)))) (q (q (q (w 0x31aa0c2c1cf030a 0x2ec35081e987c2 0x73c2d686c101d2 0x2ee0c2876102de) (w 0x2ec3ac845f0d79 0x2ee11881850ec2 0x3a63838d450fb1 0x1eaa0b7c253181d)) (q (w 0x5c05d42039cba 0x9762a385e884a7 0x1372139c6b10c55 0xfec28942f39386) (w 0x3a0a180c425083a 0xbdc1c04303858e 0x129425f430785ba 0xc2e1c686a7121e))) (q (q (w 0xd6c1ae82150571 0xcc61c083850632 0x1ae21c7c0f11879 0xd041a182330472) (w 0x26fc2718124873f 0xebe56f831c8743 0x49639681250e51 0x1ed21ddcadf0515)) (q (w 0x1fca1e3c7f510a2 0x1fca1e7c6e10382 0x88c3da43fb9956 0x100645189168447) (w 0x1ea205c0bb1551 0x381c3a6443b98f6 0x12ce0d0812488b7 0x1cea264c2c300f5)))))) (q (q (q (q (q (w 0x2b0431544d99096 0x122e245854e89e7 0xfa2280c1b90e4d 0xc2a11ac2350d32) (w 0x145e41b85039c6e 0x18ba2a7c13f17bd 0x16022acc51512e2 0x1f7a2b5c05900b6)) (q (w 0x15c638e87ed1326 0x1ea2bac2bd00f5 0x2d1c03d4247848e 0x171e291892a8b77) (w 0x2c9a2e7ce4500f5 0x221c03d45df8ab6 0x1e7c73c81868c1b 0x18e675d86288c37))) (q (q (w 0x18fe3a2882f0e79 0x10a4522869f097d 0x144428a8a3f09ca 0x1a2e54c807a8d13) (w 0x21c0c4805b18d5 0x28fc214848702b2 0x1e0c28885150212 0x1edc3ab81598766)) (q (w 0x20140ac44299b1e 0x241c6d3849d1026 0xe4405d85908d2f 0x10a439b4699802e) (w 0xaf615e83a68853 0x2dfa1d3c5c31025 0x10dc28a469d8406 0x1a7e53e8384886f)))) (q (q (q (w 0x1d343a384590c65 0x1f0a319c8b10e7a 0x1aa63f687af142e 0x125c0bf829f0a41) (w 0x148622c8a53092a 0x1b5e0e381c50521 0x87216ac2d5052d 0x363c69e421d9106)) (q (w 0x1d562c18ea28e63 0x1e843cc81a30e29 0x42c68087a30ea6 0x7720d1c665030e) (w 0x10bc36247598576 0x121c1d984748f37 0x2bcc28a83cf1bb6 0x1a263d1868888eb))) (q (q (w 0x1d323e7cca30479 0xf74357483f90ba 0x54c4af452b8a56 0x22764518380910f) (w 0x188c0be8df90345 0x1e644c6830a8347 0xcc2454ce370f6e 0xdb4139433185b2)) (q (w 0x239642e87fa84e7 0x180c31549038f6a 0xf7435984dd0ace 0x3192495c2a7004a) (w 0x1a441b283e9004e 0xfa6148833d196e 0x3162348c8a90f69 0x188c454c7990216))))) (q (q (q (q (w 0x256e4518d96925b 0x188c0aa88690ea9 0x34ba496c89d125a 0x147428f84d1092e) (w 0x5f44968e1f0892 0x21ac38a41a38346 0x44c0d1861e925b 0x15043b8411382fa)) (q (w 0x68e2d28bd1109a 0x2c5a426c95d0f85 0xd941c08ce106ba 0x25e61608e8292e3) (w 0xc6c74e82d30755 0x10bc1c286910702 0x1e643da87bf094a 0xeae3db87571a7a))) (q (q (w 0x52c28b84ab121d 0x44c3d58773100a 0x44c31183ab1b4e 0x21c15a88888297) (w 0xd74083884f070a 0x1fdc16c89170636 0x52c3d087630fde 0x188c08983ab02aa)) (q (w 0x1fa46d387de8297 0x1eaa0a5c1130296 0x42c49641558b06 0xeae31188a9106e) (w 0x228428bc77f0db1 0x217461e87130fda 0x1ecc3f486230f3e 0x44c0a583ab0f8a)))) (q (q (q (w 0x52c08987d48297 0xeae0858c3c8227 0x5f41118623008a 0x294a348c14b0447) (w 0x1ab40cf8365076a 0x166c25d89f70a4e 0x1f0c30083e713ea 0x1d5c36a86f70efe)) (q (w 0x30f422c87b10f6e 0x1f5608581a70352 0x42c3ea8c3d0f65 0x44c3488623008a) (w 0x44e30f814b0a8a 0x5440a6892b07d1 0xa9415386d70316 0x52e4c68301077a))) (q (q (w 0x53621284e90a25 0x17821f4c4a712dd 0x37ec1bc87ff08fa 0x52a212c4fd101e) (w 0x13a42cf414b901a 0x180453d89bf0c76 0xa9c152814b06c2 0x18ea0a5c6d712ae)) (q (w 0x180453d89bf1092 0xa9c15287fb06c2 0x24436b89570296 0x129e25a8a148297) (w 0x6ac25582b31395 0x1edc4268385192a 0x6ae3da87c30eae 0x13f42d289e111e9)))))))) (q (q (q (q (q (q (q (w 0x6ae08986d50356 0x1eba159c3650cf9 0x21740d543ab8756 0x188c0d588690756) (w 0x52e0a583bc8357 0x28547078c9d1611 0x16940948cc7096a 0xda413941298f62)) (q (w 0x1d5c42683810956 0x4a41c287c30c02 0x44c2a287990f6a 0x4a60d586230b7a) (w 0x2d4c54485531685 0xef403d82c313da 0xd64265813f122e 0x23fc50a864d08fa))) (q (q (w 0x169466384b506f2 0x9ce0be887509fa 0xd6c15c821515a5 0x1dec05385bd06ba) (w 0x217c1c28381101a 0x15cc25c814b0172 0x188c0d5812904e6 0x23942a281130b7a)) (q (w 0x188c0d5812904e6 0x4a639880b98226 0x1eac2c1817d15f5 0x52e05c86231b4e) (w 0xd741ad82b50f9d 0xb644218381070a 0x188c139c7a10357 0x52c3fb87630fde)))) (q (q (q (w 0x2e62a280b90252 0x4a60fe80590521 0x279205cc0b90c3d 0x170c24e80910dae) (w 0x42c2f2414b893a 0x228c4df87c2896b 0x167e26884f909d3 0x1c522f0c8691139)) (q (w 0x2e9407a467d91fa 0x395c36a889d07aa 0x3d63cc810b0b3e 0x19f42cfc10b0671) (w 0x2e4089862301ea 0x187c11180b98c3e 0x11461e86d481eb 0x3d443a89728d23))) (q (q (w 0x2e60be80b90226 0x3d62688ce31ce9 0x3d23eacd8f1099 0xcc207ac17d1bf2) (w 0x21743d7877b101a 0x1e1423e80fc8663 0xcc207ec4fd17ae 0x23940a58a4d0862)) (q (w 0x16f431180fd0faa 0x3d405c81130a8a 0x139c1b389c281eb 0x1b3c1de823c81fb) (w 0x41c10a86590cee 0xce4569835d06b6 0x1eac10183850702 0x262a0a5c773100a))))) (q (q (q (q (w 0x52a101c5370a72 0x9ca11ec5451b4e 0x52c11e87630fde 0x151407a86230e62) (w 0x1394135867081eb 0x3d611180f48297 0x263426e84a512dd 0x188c0224223829a)) (q (w 0x3d607a861e847b 0x7ea139c1070315 0x1a8c33b80031bfe 0xac415a89c30cb2) (w 0x153c0c3400386fe 0x71453387728663 0x1b5c3678a7c88fb 0x296a272c18912ae))) (q (q (w 0x13e43f58481139e 0x109c15489908903 0x1f0c1568d430b2a 0x153e3db87bd0f7e) (w 0x2e407a84810225 0x1f0a338c61f113a 0x1a8e3de87bf0782 0x30f43d884f70ded)) (q (w 0x6a40d380450d22 0x19c431180450216 0x3d630f811301ea 0x3962089cde90fbd) (w 0x2b1a0d3c7df1896 0x1fd20d4c0a5000e 0x2046754671834e 0x2941048a350daa)))) (q (q (q (w 0xe0a348c7b50f32 0x1fc415182c307de 0x3d40be846900ee 0x2e4c2d2858b07b6) (w 0x277a161c0f511de 0x1a44161871506be 0x23ec2c5823107b6 0x3d447785a51726)) (q (w 0x1ed421487ba8587 0x7dc03443ef82fa 0x8ec46e898d009e 0x1c9c39082a5054e) (w 0x54418086d7132e 0xef404888bd028a 0xef457e80f502fa 0x1c8424e8158809f))) (q (q (w 0x1a60be88bd028a 0x1a40c480770351 0x1542034c0f5120e 0xecc5ed8e3d19be) (w 0x1a445a87f30e3e 0xfbc2de804f00f6 0x178a027c0f50586 0x13c496406986b2)) (q (w 0x1b9a027c0f507de 0x139c41e41518bfe 0xd9c0ea866108a2 0x181417b85e88353) (w 0x99c25281a906e6 0xe044c68d2113aa 0x1ed43dd8be5070a 0xb0e31887b70eae)))))) (q (q (q (q (q (w 0x7e411f8101024d 0xce41ad835d03e2 0x1c841c083190a4a 0xb6439287270e1e) (w 0x13c43482c310d6 0x12941f1404f81ea 0x10bc2e18985131a 0x13c34b42c38406)) (q (w 0x24e42e2404f81ea 0x13c73a43398b26 0x1dac0d587a6809f 0x88a0d5c8130ffa) (w 0x1f0c3dd86010752 0x3d402787b70eae 0x82451a8ce68753 0x29fc27243e3814a))) (q (q (w 0x20341f1807b0122 0x18ea1f7c0a50036 0xd843c0863d0296 0x26341f78601029a) (w 0x21e20a5c5bd0ae6 0x7d415c86590d9e 0xd6c1ae81f9042a 0x1dec16c83810632)) (q (w 0x217440b87af101a 0x16f41d4814b070a 0x13c48180f5009e 0x129425586d08297) (w 0xea626b8e9d1332 0x1eec1f7c55d1855 0x2082214c7bf0f86 0x217c2b988170586)))) (q (q (q (w 0x52c02780f50852 0x1fdc1f787fa88d3 0x3d40a584690fe6 0x1a1c111414b809e) (w 0x197c54b851287df 0x18ac1b689cb094a 0xb741c089d5109a 0x157c2f480d307de)) (q (w 0x2f9430085e714f6 0x1d5c3de87c30f76 0xa942d143ef8f6e 0x24436789970d6a) (w 0x2e742c083fd077a 0x6c1f1807b1a96 0x14943bd85bd014a 0xfbc1d58817103a))) (q (q (w 0xeae07a804f0296 0xf8e11b85990af9 0x52c1f7885f0755 0x11fa1d5c0f5009e) (w 0x2174234c82117ea 0x13c07a83ef0756 0x13e02789030296 0x52e11b826b0af9)) (q (w 0x13a11bc21517c1 0x1e40c441a38346 0x3dc07989a506ca 0x75432c82b900fa) (w 0x3ce0d1889c80fb 0x13e427d853f0c21 0x21e4623813f09fa 0x1dfc36a80f78102))))) (q (q (q (q (w 0x36542bd41a38f62 0x2f842c98561193e 0x1edc54f81eb0cfe 0xae2135c2810f7a) (w 0x1e644ea810b1312 0x16f438b836704d6 0x99c15187570f6e 0x9aa1d5c281070a)) (q (w 0xeaa135c79105ea 0xeae5f287bb1682 0x68c1d58a2b00f5 0x3cc027838106b2) (w 0x3dc36441a381ea 0x1b2207bc71b0efe 0x158411b43ab8efe 0x1c3c39086eb00fa))) (q (q (w 0xe142de87270e4a 0x1aea03ec0f70502 0x1c3c39085250476 0x1ec15387270e4a) (w 0xd6c1ae838500fa 0x16f4027835906be 0xe040d180f501e6 0xce4324407d913a)) (q (w 0x17fc30286030cc2 0xe1469a82b1056a 0x15743ab87b706b2 0x3d43dd807d0f7e) (w 0x128c47c40f38702 0xd7c39280950dd6 0x1c6c38983aa81ef 0xe041af80f7012a)))) (q (q (q (w 0x3cc02780f500fa 0x11842e58818809f 0x13e027889c80fb 0x13e02786311139) (w 0x348204ac75d0ed1 0x1842079c5071b1e 0x13e422784630622 0x249407987b51016)) (q (w 0x3ce07a87bb009e 0x3de2838d8f11f1 0xe041ac8e9512a9 0x3cc3df80f70f6a) (w 0x3ce07a87c30f76 0x13c310859f0e29 0x199409f80f3028a 0x254c6fd85c881e7))) (q (q (w 0x198435f8cc881ef 0x1c0c3bf86e0828b 0x263417d41a38fe6 0x21c3d088831a0a) (w 0x1d4c3ce877f0766 0x160c42c8ed90f46 0x7c0be8d011c56 0x13c31081870312)) (q (w 0x1e44b8423781ea 0xbee027862080f3 0x8da188c5830439 0xbec354423781e6) (w 0x171c4304237846e 0x125c47c43398b4e 0xfbe08587988757 0x21c4c6846f1401))))))) (q (q (q (q (q (w 0xffc671817d1dc6 0x1e844418a4d19c6 0x1d4c03c86d307aa 0x38ac2c181030f46) (w 0xfbc0be8189003e 0x8dc17d80f3030e 0x42c3d7407981ea 0x3cc17d818700f2)) (q (w 0x26604c807a80f3 0x3ce6f78e930635 0x29ec0428a810709 0xfe402d8234810b) (w 0x42411acaeb0842 0x14ec29c863a846f 0x62c067815c87df 0x37bc749415d8636))) (q (q (w 0xe0418d836d019e 0x13c03c810b07f3 0x3d43dd87570f6e 0x1e642c182fb0f32) (w 0x13e03c885d05f6 0x12ec6ad81090d19 0x1c9203cc82f0766 0x3d402782fb8342)) (q (w 0x11bc03c8de088df 0x3d40278c0b120e 0x1e0c250895e88df 0x31ac0c1808d010e) (w 0x5f403744d78986 0xf8451f84d689cb 0x139226bc3b314ea 0x13ca237c04f08de)))) (q (q (q (w 0x1dfc3e144e58c16 0x13ce3d886d50dee 0x13ee027817d1bf1 0x25ca2a8c6210089) (w 0x13ec0be84d989b2 0xe12027c46f009e 0x234139417d856a 0x10ac213895e84e7)) (q (w 0x3154137880e88df 0x61a137cabf11f6 0x1e2447a415d82ba 0x25b432344fb8b4a) (w 0x17b42ff844f13a2 0x19b43bd457b8bd2 0x15f60e381cb0ede 0x168e28a89991be5))) (q (q (w 0x17a2198c49d0661 0x14041e345c795c6 0x286c37b43c790a2 0x14744a6844c8b93) (w 0xcee0c0833a8c23 0x22ba280c5010fe9 0x41c0fc818b0046 0x41e0e5852a8047)) (q (w 0x2c0221bc4ab086d 0x12ae043818900b6 0xe5400680130d31 0x1eec6ad87b28a57) (w 0x7d461d86f68c8f 0x1eec17686d48ccb 0x1eec47c87be8cdb 0x4344ee8d268cff))))) (w 0xd23 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18943791104790258308029276292460593174),(2,1805962143481282566),(5,98967590600839),(8,810744151738220686),(10,571984822147315738251050770478),(12,657604719695413264),(14,1080966727188471920),(17,4169428061658695327751),(27,1058448728514551943),(28,8523238029752802369582),(29,1058469619772547207),(32,1035947775626207254),(34,12214255649),(35,6899870500373311791134),(36,1139532211424223265),(38,68009751991583457846370444),(39,1523743),(47,1139532211961094177),(48,10133889074),(52,12685025312),(53,1135035755199684683),(54,66195625441946408410243206),(55,10604134433),(56,1040427732599824519),(57,819742003801415710),(60,4243215062696504606751),(61,1425454),(62,8855491124144340860976),(63,1139534413333717165),(66,309515234700982517364443725839),(69,1080990366688133217),(74,76473450479738443814740082),(76,79724190687278),(79,32989308665867),(80,86871284777103),(81,131952066846832),(82,126456119214177),(86,58829979566097),(87,7718191139),(90,279804675123381625397900116002),(91,96768432128015),(92,129208119935007),(93,94018043199622),(99,68726725247035),(106,1139532212363747361),(112,1080987615492989040),(113,56628540203033),(115,8043600158138682769478),(116,1080990364607578167),(117,4697825302),(118,1013431425616298014),(119,126458870415393),(121,18943588275730673426828129971967541266),(122,15503671327),(123,626470506329990310133056618610),(124,20605366676720917908702815054700265506),(125,264949393471234821048244518918),(126,2292159902540378378306198247325725),(131,4206335084793312657414),(137,8634085152665811779610),(144,107206074949658),(146,138554572169244),(147,247603725516224686323537100806),(148,5963280979563838061115823297224710),(149,14026547292),(150,139104395567159),(151,547234787217611050929297162374),(152,123157785034785),(156,1080950779504500769),(157,63228496027733),(158,13087473697),(160,85214298890254),(161,76473450479729096623521907),(162,307043587966006480991041159202),(164,1139543211641512051),(165,481939040158228525),(166,68725986926624),(168,74054824005140013426073642),(170,8855256872087565099034),(171,14942272559708702466054),(172,284757342565278252214606102559),(173,143611321533501596293037899782),(174,222846738525047849694523523094),(182,716150413795844187),(183,1062978719373975691),(188,517972787932651570),(189,8892344040315849678878),(190,7583637536),(194,986382336437338246),(199,8080511661237051899962),(200,8043618181885994410119),(206,86871620321313),(207,222657816240204),(209,76473044466653610939449360),(210,1085491219952844953),(211,8265123192969745924122),(212,16617317549038692138726618013760749597),(213,72544035498870017821728800),(215,63229502775399),(217,119309226369078),(219,8264929562377642434593),(222,123155504037921),(225,11207630870),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(234,14905419600110310195234),(235,873791246241448070),(236,873793445264703622),(237,873797843311214726),(238,8671005642625155195053),(240,107212785836046),(242,4612203994514123972650),(243,1139544861982556253),(244,58830785044494),(247,1008889883105959959),(253,10847144907794660253702),(254,10847144912192706764806),(257,7584129121),(260,100617059360865),(262,107212785967135),(263,517972787932651562),(264,71032878246906568029356166),(267,9335137998013403193519),(270,131956429209654),(273,1837537374155579424),(277,8486511180838037700742),(278,72540936247717696440295471),(282,2150190460838583491911745569669126),(283,17614360255189675965759039053645365262),(286,15502589985),(287,58830449238027),(288,17531121683048928624328710),(289,10994736874783114616842),(290,10994736881380184383498),(291,102815948431406),(293,1058470171944280203),(297,107213860454534),(299,8707921672960638042284),(300,1053937981860438154),(301,1053944578930204810),(302,4280162596789036662823),(306,264948790447220592726694248454),(308,1135009371282341918),(309,2687558331626641105721408750447708930564374572),(311,9335137998015013798062),(313,30238717501447),(315,7674764348711280656520),(316,8634112174264851243098),(317,1035927980054814774),(318,8892366592952294285512),(331,563013181447053338),(332,15503745078),(334,878281101167304733),(335,121503753134106),(336,47757182024720373359706167),(340,62129655111721),(345,1346594981489491974),(348,2271877479334687806636249575604240),(350,8892366574258851537069),(353,4575301495318890946592),(354,76170591758951444411998296),(357,131953543487662),(362,563013181447086109),(366,11289668611578937106450),(367,11289920815357093109778),(370,102816485367922),(372,102816619585650),(373,102816350888050),(374,62129319567377),(375,8855491060922825105507),(376,819754100241612915),(377,279804675123381625397363220514),(381,126450682568735),(383,72544182757539843632652302),(384,53331481591822),(385,1085494517749325969),(386,70727547518295753483837466),(387,11289668611578869841938),(388,8043627195683057156239),(389,16617317566371062020419462410365296663),(391,76473229073769164979773555),(392,8855446061754821632026),(404,131957033541800),(408,986341646855823382),(409,76171219020333935068840108),(412,76473450479734596463026246),(413,18438295681122415493242907),(423,10133889062),(433,562982392705753130),(434,1823976541990764550),(440,37783101277528365172490274),(441,2515266397298923014271456770277404),(443,837756399827476518),(444,116561924391106),(451,2535585956892182111054665594929180),(452,71032730817071915745009831),(453,9335156013512968044752),(454,50029926801419),(455,83020845899831),(460,309520374886547457787579154472),(463,247606143921333798935885725702),(464,563013182923956284),(465,1085494518957334697),(466,132506252288153),(467,8855473039376483287072),(468,309520072802662002024380063776),(469,14563549287),(470,1139534415615557826),(471,69521499588894111855665174),(476,8560329705973458714759),(477,69521499588894111385903146),(478,25840670990362),(480,563013182924087356),(483,579423645093910922075975196686),(486,85218325913674),(487,1035951069262037025),(488,563013732679901244),(489,86871619870750),(490,1139534415480955025),(491,8264798949741574537249),(494,1841990940500246534),(497,563008783870550061),(499,563013182521303071),(500,123315045737123897359466521),(503,8389435452),(504,119860459298954),(505,128656552321162),(506,128657491845258),(507,3691274262),(508,20771499883880000182899046885772976150),(509,1035951070201561121),(512,9297996745906183397402),(514,8634112174264918368306),(515,8264798946442770391071),(516,87420772081710),(517,8670987648015841443974),(518,4243016879571070214177),(520,6494028612805793497224),(522,9335061407675028258841),(525,1080966169043001376),(530,626470506329990310133056618611),(532,9298240003516503318586),(534,307039356319764441765379637276),(539,62128917127200),(540,684626315781218328),(541,1085460979356147758),(543,1013426478418247825),(544,8892393609601316421777),(547,1085494517279613073),(552,1824012830304206920),(553,1080950775141892126),(555,1139543212648243352),(557,138549069316129),(559,50031738830877),(560,1080992568865276009),(561,120410819158130),(562,120410684416114),(563,9003029042994028437618),(564,9298240003519053529203),(565,563013180843319351),(567,279804675381667572573282582534),(570,72544035688077829839003736),(574,131944549793827),(575,138553498427496),(576,1139539363686473843),(578,810742502202146849),(579,6912933970),(581,57181517307942),(582,626465669962579502272872931352),(585,56630754861081),(589,255045874817356898918243418118),(595,76473450479735145682714805),(596,123703447674973),(597,508960086354550795),(598,1085491219214647472),(601,1135039055210487839),(602,63227824627743),(605,6107160595),(607,1747451636638908488),(610,792729753027223687),(612,132503030603822),(617,14315123814493904920648),(618,15502893139),(619,264950301936685116531574824986),(620,123709756260385),(622,1837523629186318408),(626,68727060529205),(627,15052993577442286829597),(628,1135009368397021242),(629,117571430568304349263708175),(630,563013731605774365),(632,8855473083362115977238),(633,8301872570873602572304),(635,1013430325701976209),(637,626470506330021851826008490128),(638,1139543211574403187),(640,128657893703713),(641,2028481148238507381264156809486359),(647,4243021385370123509807),(651,76472860107349846261448720),(652,8301971640721771012122),(656,68009751716821543875256351),(659,194620672491619),(660,194621209362531),(661,1925315),(662,925769),(663,72544183072838549678506015),(664,1859767),(665,15705333875),(670,1085491219483205826),(671,1013429226861772953),(672,9335137998014409965762),(673,76473450479742294186164418),(679,76171182126821589870043170),(680,7650852897),(682,1085491220020101314),(684,1085464273729814560),(687,63778587426889),(691,13282160193960348811304),(693,58830448975883),(694,72846082621489861283414185),(695,128108541313192),(696,1135030266030145624),(698,132503030833198),(701,626470204061646435667772457010),(702,138554169499683),(705,30238717501466),(706,130307229155533),(711,981863890114248736),(717,563013732679770189),(718,9298240006267967332527),(719,32439284269087),(720,37480722275694266527842348),(721,8855419008825338560544),(723,1139543212648317146),(724,1085496718249025709),(725,100067303481398),(726,129205704024239),(727,9335137999114123043026),(728,98968060395688),(729,1139531664017686696),(730,72544293987523164351414387),(731,1080994218401956012),(732,130307833176253),(733,842268248410013742),(737,62128917250080),(739,9298140861096876785714),(740,6862873405791138168887),(743,1058448728111824942),(744,1085497817425477809),(747,9298244509318241558704),(751,8855486580964844765214),(752,132506923253792),(753,11878760480),(754,63227824627734),(759,16443531378),(760,68312389427989571186147442),(761,134702389682331),(762,134704335839346),(763,15235440754),(764,15235178610),(765,14161436786),(766,1099002567986659442),(771,170160293181962034983775755310433935966214),(774,1058448727105191982),(775,13724936101522781667380),(776,1080987620392665232),(777,139104664068210),(779,68727060521001),(780,1103511663695790195),(781,8043600100958507622422),(782,16443482301),(783,1892466),(784,1499250),(786,15436529779),(793,76170960693819721980370974),(796,2353036843423249045777239150813218),(799,8486484145494297346078),(801,810744701695393960),(802,68727195058226),(803,8486484160887459889174),(807,842273747646120104),(808,1751918947952836614),(809,68727194927154),(810,1769933346462318598),(811,37783248910037095853391906),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,255045873156951779398740230154),(815,31738103172507353634668578),(816,15089887040847405711394),(817,6494042107106497617975),(818,6862873399192055111727),(820,9664471073),(821,14499591230488700059682),(822,8486340022609505632303),(823,56631425949743),(824,8634085152667086880794),(825,3187043),(826,96217939001483),(827,3186983),(829,3186987),(830,100059517992992),(831,1080990366889082938),(832,3186995),(834,1085496718316134573),(835,3350835),(836,3691708067332390294966705320280096),(837,1085462629361762350),(838,284756435538836109223329415174),(839,2176927492972508094490),(840,19109802627393426003634491163785969674),(841,3318099),(842,14942425704640249831496),(845,711649014735487006),(846,594281949503914148650256588912),(847,14315123789751805820960),(848,1035908187906162790),(849,76171182126821593695354938),(850,222108463186019),(851,14351814606019314769930),(853,1080944184179867760),(856,277330306866150144393750085666),(859,130300517253179),(860,247605841542286926641138581510),(862,80273610948636),(864,1053922586415644778),(865,15705358563),(866,58830785044560),(875,3154403342),(879,1139534415480954995),(888,684627416971264024),(889,1053962721878720659),(896,1013430875457790097),(900,8264852962146884255774),(904,9335137998014946754675),(908,8892344040315848761374),(913,98967590625448),(917,6936818041063652671602),(920,1080987068353953824),(921,1013431426891710658),(924,9335065931621728469106),(929,1139534415615557660),(933,8486511180288684195887),(935,8634062599486658658419),(936,1053962719663906930),(938,70730204047590300332580890),(940,8671005642625088069777),(944,981864992377716826),(946,1008886590141939808),(947,1139534415279964305),(950,76171219020333936612573384),(952,1139543211977146562),(954,15101198429),(955,1080963976328511511),(956,8634058098083973283866),(958,76473450461724047117402288),(959,1139534413803233425),(960,68723436552224),(961,6912933910),(963,129205165998112),(965,1139539910891774067),(966,6936818044912748806259),(967,247605539200129040543652315146),(969,797232803033186448),(970,563012082338103325),(971,98967590600871),(973,508965588677959771),(978,72844680538322124993282214),(982,981868289368571926),(988,1139534415481372825),(992,139102985125913),(996,1085466478256726191),(998,58830046847058),(999,2069053384204976165587689490677794),(1004,4698071065),(1005,67707889363445742870134839),(1009,9335137998013872963760),(1013,139104395993307),(1020,134702188298408),(1025,70730462468694405824397426),(1027,72846082657523057020125360),(1028,15089999657226100555808),(1029,1139534415481421978),(1034,139103322202307),(1037,842257796807712799),(1039,2028389531003566467373077434023942),(1041,8670987639222432776239),(1042,6899902037667009683488),(1043,131953073455136),(1044,62129319977034),(1045,284760062722118820233354772514),(1046,6980165667),(1047,63228831555672),(1048,9335115480016474161266),(1049,1035951067181686880),(1050,131951596797985),(1052,30226503176133495952130062),(1053,63779258556504),(1055,1134993971475644446),(1056,463901001410535466),(1057,7583686688),(1058,1080983764853334109),(1059,1035951067181613073),(1061,13086498847),(1062,1135009368396988474),(1064,481917598943272974),(1065,123155906691105),(1066,7158178972145177116786),(1067,8389091376),(1068,819734299166367770),(1069,139104596893867),(1070,8389091360),(1072,1139543212648366288),(1073,563012079787966481),(1074,1139543212648317130),(1075,123709018415257),(1076,139104396075040),(1078,788221196402679830),(1079,1134987379708313724),(1080,2109618216107070640640704792248352),(1081,15089887040847741313058),(1083,37783101277528365172482082),(1085,14765744323),(1086,7158048349614041513999),(1087,32438747373585),(1088,9335043393282626437235),(1089,123157516853302),(1090,247605841542273417491121324046),(1091,2028466290540331967985382945153030),(1093,102815008759955),(1094,986391133402873998),(1095,9335115471219240435867),(1096,842260551895662682),(1097,71031291804385585078034547),(1098,123158389719073),(1099,132505110052889),(1100,68010231755555856700014646),(1101,1080950781652041758),(1102,16912957472),(1103,1035947768780996691),(1105,16912957501),(1106,68722698223645),(1107,126456320278589),(1109,68727060889677),(1110,138554169442365),(1111,62129319755814),(1112,8633787858466026315806),(1113,70730646661362233630933022),(1114,8634112177563386011744),(1115,1008926169741123611),(1116,842269899086766219),(1117,1085497268004847784),(1119,3959660569),(1120,138553499271261),(1121,481918149437284378),(1122,1135039059975864352),(1123,3154378769),(1124,1751926095852224527),(1125,1080990366620311584),(1126,94018915745931),(1127,9335115471219240378523),(1128,76171219020333934464827560),(1129,102816753819802),(1130,123614694350583922761637902),(1131,76473413581726355199197299),(1132,1139543212648308937),(1133,463903200903553035),(1135,30239724142623),(1136,1134993975368638494),(1137,8265127720761850642528),(1139,1548320),(1140,842273747042099354),(1141,990912328639144095),(1142,8670811983992216232071),(1143,15436898419),(1144,1058469622188712051),(1145,129207784136843),(1147,129207784038539),(1148,7584145496),(1149,1139543212648317098),(1150,3959685149),(1151,1139544862318485724),(1152,128657558593683),(1153,1135030263882711072),(1154,134704738500723),(1155,1884195),(1156,15704219683),(1157,9335137998562622144688),(1158,32439284318227),(1160,96218677321870),(1161,247615514018863101733507317766),(1162,8633913992245169840270),(1164,15101296721),(1165,134704335569011),(1166,9335065914029274144883),(1167,1085497268072218825),(1168,986391134678106271),(1169,138553095626845),(1171,30226244885682719197118474),(1172,819738705199775887),(1175,120408268595339),(1176,563012083009683516),(1177,131951059410991),(1178,563012083009585200),(1179,76471457997162163891142791),(1181,131953543487632),(1182,9298217461878128738458),(1183,119856968925274),(1184,1058442130840871051),(1185,87421510361227),(1186,15101264077),(1187,15101173912),(1188,517967289568698394),(1189,842273747041992818),(1190,15101296841),(1191,842266599142613106),(1192,8486186851289478258712),(1194,1139544861244612796),(1196,851278746468180106),(1197,9298140900131351715898),(1198,8389550168),(1199,247615513981974117185715519494),(1200,8388870173),(1201,1080950781651451934),(1202,986391685037965471),(1203,4206118887822882758685),(1204,5111761502069724888022543034572896),(1205,62128917282904),(1206,130306826453197),(1209,1013430325702017057),(1210,120409543655457),(1211,1139540460647653546),(1212,1085494517749375145),(1213,131956428636249),(1214,131953878499360),(1215,15053047625036465766440),(1216,120402764980251),(1217,62129655521327),(1218,62128917282848),(1219,131953677353057),(1221,62129655578721),(1222,6510157856),(1223,7584145505),(1224,309519165960696303667630112802),(1226,8486484145494296870934),(1228,563003285842886688),(1229,48383209693215),(1231,62129319985222),(1232,58830449516621),(1233,8633923006042299809964),(1235,8633918497494601515146),(1236,563013182924087388),(1237,76473192009122789901680778),(1238,15101263953),(1239,143617366974359995321851920390),(1240,986403780672577675),(1241,15101239504),(1242,10671570967),(1243,87421509623858),(1244,3691397151),(1246,3691397145),(1247,68727195009084),(1248,1139540462795399282),(1249,15089945614031377539106),(1250,123709823844433),(1251,9335133493865563725938),(1252,1139540463198052466),(1254,309516747924517576079019769890),(1257,15089999657227509891106),(1258,56631425949737),(1259,131948911796241),(1260,842258351462817825),(1261,563008783400558621),(1264,1450016),(1265,132506990542880),(1267,7584186385),(1268,119859250946183),(1269,10671538191),(1271,63229099999323),(1272,30238717501454),(1273,563013731203112989),(1274,68727195058267),(1275,50033282244619),(1277,50030933434397),(1278,9298239945236414136352),(1281,1135030262003892257),(1282,557138307531894093128490156166),(1283,7584022601),(1284,7158129430352400441490),(1285,247615514018863101183751503878),(1286,8633913987295756763182),(1287,100615985438855),(1288,3154460689),(1292,6509821969),(1293,63227824627737),(1294,1134994527674785853),(1295,508965587872243729),(1296,107212987293711),(1299,1139540462862540915),(1300,307042983687456028022492430370),(1302,6899902034917157068915),(1303,16174030880),(1304,1053921485226065969),(1305,58639839069350577686233202),(1306,1085463728604979335),(1307,5906186247),(1309,132506990739537),(1310,517946396431958042),(1313,6899902032168378056819),(1314,12470512453669106647110),(1315,1134986278787244048),(1317,981871584145195038),(1318,6510215200),(1319,76473413581726354863652979),(1320,63228026224662),(1322,100615985512595),(1323,8486322022507198136366),(1324,1139540460714762354),(1325,139103322202320),(1327,9335151511563211866289),(1328,100615985504398),(1329,7584145425),(1331,62125561430054),(1333,58639839069354977142194310),(1334,648596970684858415),(1335,1058448728716075162),(1336,8892204438073652748433),(1337,138550679412790),(1338,58830046847002),(1340,12282019937),(1341,8389042208),(1342,14315123789751940145186),(1344,14905419600110645796898),(1345,986403780672577695),(1346,7248633891),(1347,102816485294234),(1348,819754099772031030),(1349,1135039055345377392),(1351,1049465718582927530),(1352,1040428282691068039),(1353,1085463728873414798),(1354,1058449279075868826),(1355,58830449418317),(1358,120960977551507),(1359,8633913992795529773222),(1362,1099006966033170546),(1364,1058470171877130378),(1366,1040428282691272873),(1370,409845160357371918),(1372,522480785270726711),(1373,1103481976277581939),(1374,873801694353547418),(1377,873796744135131270),(1380,7158124910807975280774),(1381,32438814482449),(1384,1450044),(1385,63225878470694),(1386,29922832695026112912244742),(1388,5132029044302060292531397067882630),(1389,100065759912075),(1390,986399379404505203),(1391,8486511180284925698087),(1394,76171182126842483678380079),(1395,129207784546474),(1396,86871082655759),(1397,6912868366),(1398,7584153617),(1399,25840670990358),(1400,463901001410535438),(1401,131956428898385),(1402,48384014999583),(1403,123153691705405),(1404,1058469622188712090),(1407,1085496717980688557),(1408,62128917135374),(1409,68723436568618),(1410,1062978719843836079),(1413,96217938968711),(1414,96217938993287),(1415,120407194804371),(1416,1085494515534741673),(1417,711653962940539014),(1418,63228093358106),(1421,7158183480145401471146),(1422,126454440976414),(1424,9334894774494520754291),(1428,9298244509318241452204),(1430,7158151948349799022735),(1431,846779546565034131),(1432,100615985512601),(1433,986399381686542483),(1435,102816753819818),(1436,101716571013289),(1437,1053962723422060682),(1438,8634062613231090950282),(1440,1139543212312354989),(1442,788217356300263559),(1444,8264857502583775559738),(1446,8671010148973494280327),(1447,9298140881440928964640),(1448,2028471242300489109506482273075206),(1450,4612212995665527406632),(1452,58829979648014),(1453,1053944578930204827),(1454,788217355763310608),(1455,1135039062928679000),(1457,1135039055211135064),(1461,9335151511563211866284),(1465,8670987648018593210506),(1466,138553566380233),(1467,8855491084563197567006),(1468,1080990365010116638),(1470,131951999451169),(1472,62129655382063),(1473,96768768532615),(1475,626470505739608931382236455027),(1476,62129655570480),(1477,62129655570479),(1478,8892141388778314014750),(1482,1139544862318485692),(1483,1053962170175938590),(1484,123155503128600),(1485,15033630753),(1487,9298140884736309698590),(1488,15053101674829869383732),(1489,517972787932479526),(1490,102264782659642),(1493,684627416971264089),(1494,76171219020333935337275560),(1495,15033630809),(1497,131955691233424),(1498,76171182126845782951591986),(1499,8080547694432385876102),(1500,1135035763588563019),(1501,96768768655499),(1504,127004197142558),(1505,128104850071694),(1508,579414578187675272741955616882),(1509,1080963972637270070),(1511,1139543211641364653),(1512,1139543211977056371),(1514,87421443252359),(1515,1053963273782313164),(1518,1080994218401956011),(1519,8080367511959618453526),(1520,517972787999858726),(1522,8634112156672665083962),(1523,824250551701291150),(1525,120408805466259),(1528,96768768565387),(1529,15100256337),(1530,1135033558256984169),(1533,7584145446),(1534,58639654547857848767987850),(1535,96217938968721),(1537,3948067134974747607087),(1538,581890458266250536891381235826),(1539,76473192180282118280675443),(1541,14630674533),(1545,1139540463198101692),(1546,124806650757288),(1549,950359589014364275),(1550,563008783400542234),(1551,8670951602178875580575),(1552,7785554023),(1553,500184299868763656465291255862),(1554,8670843516337842946223),(1555,1058466323049701515),(1557,8389550184),(1561,8671005642625087955083),(1562,7158160953350030573706),(1563,66195846802871445708161179),(1565,3691298841),(1566,63225878470678),(1567,1139513522210095258),(1570,68725987041360),(1572,8486484121854327742506),(1573,1008926170479853643),(1576,8264979098121628237856),(1577,8265123210014256840797),(1582,100065758928919),(1586,40686628233247),(1587,56629815271455),(1588,3691298847),(1589,6912819214),(1590,1008893184392421391),(1591,138553900974141),(1593,114910240563337),(1594,1053968762749452302),(1595,1135035756071837744),(1598,792729753027199111),(1601,10603995169),(1604,96217939001489),(1605,508966138500849741),(1612,1008889885925015584),(1614,9335137998015349260457),(1615,517973337956999210),(1616,123159932780633),(1619,8633895941007986835498),(1620,68727060521007),(1622,30239925592105),(1624,284756435760210560451598303238),(1625,481918149437308975),(1627,8194378238124608294704079677227042),(1628,1139543212648169648),(1629,132506252443793),(1631,1040451366730063895),(1632,70730646787462470421659686),(1634,12683968544),(1635,1085497268072161425),(1637,62129319837744),(1638,5866740214211574890543),(1640,123708548259985),(1644,1085468127255675049),(1646,96768164479022),(1647,3288653839),(1649,6510313504),(1650,138548129570848),(1651,1134986279256858656),(1652,79173226307600),(1653,53331280142350),(1654,842269349196734606),(1655,819741997224288271),(1656,86871619592215),(1657,25840670990361),(1658,62126433886240),(1659,62126366629905),(1660,138554572144701),(1661,123155906756641),(1663,827480),(1664,981884780364947479),(1665,579425458483194323611368767535),(1667,119857371897991),(1668,9298140877040935911440),(1671,9298140884737517305886),(1672,1058442681200550027),(1673,70730646598311287481319440),(1675,852065),(1677,716157013214765191),(1680,139094731194400),(1681,76473450416684750496833712),(1683,517967839324758071),(1684,594245071879327059109264850984),(1685,9298212975316300472413),(1686,129205704016046),(1689,123155503652897),(1691,62129319632943),(1693,8855491099955487432747),(1695,8670956114573656211590),(1697,563012083009585199),(1698,131956831289415),(1700,70730646931601301017346078),(1701,9298212957725321977899),(1702,1058470170803527819),(1704,9298244509318174343337),(1705,1080950778497736734),(1706,1008885487811026976),(1707,4243233054552609906714),(1708,4612203994514123923485),(1709,63228831555606),(1710,120407194738827),(1711,8855473063568490938456),(1712,1053957773471924312),(1713,7158160953350030549130),(1716,9335133493862006169661),(1718,9298240005718076661856),(1719,123709554401361),(1720,123709018407064),(1721,1080987619050061968),(1723,981886981737521210),(1725,9298167939320630739004),(1726,657601420891267103),(1728,1035947768780881942),(1729,14026596366),(1730,62129319321614),(1731,85219332554843),(1732,1035947767908229147),(1734,7158178974346951868550),(1735,123157785288762),(1736,126454038577241),(1737,138553498501209),(1740,563013181447299101),(1741,76171182131329593450250374),(1742,62129319976974),(1743,8855094756801476157472),(1745,16979337248),(1747,7584096288),(1748,8633787845820836724762),(1751,9298167939323516395550),(1752,842260551895662620),(1753,76473192009125538680750227),(1754,72544293947000115701579948),(1755,842273747041992855),(1756,62129655578671),(1757,7583563793),(1758,10201727009),(1761,102264782405665),(1762,1058470171876868139),(1763,563012083009683485),(1764,1053921485226066024),(1766,129207784169611),(1767,7969948287086235893896),(1769,9663946783),(1772,1053965468711075873),(1774,1008926173902356513),(1775,119856968712225),(1776,119852807495711),(1777,119857371365409),(1779,463901001343385614),(1781,409868250168680467),(1784,5387097863744825712655),(1788,15033679905),(1790,981863889644036125),(1791,7583793199),(1794,10604445729),(1797,8486322008206566809616),(1801,1085463728806281351),(1803,7158178969948368552070),(1804,1058452577610752032),(1806,8855473083357954695207),(1807,10604380193),(1808,131956428636193),(1810,819734300642762767),(1811,96768432914478),(1812,96768431890447),(1813,100066162573335),(1814,1085492319867273425),(1816,8486322025807343861928),(1817,1053968771272278030),(1818,43985163116575),(1819,53332421484576),(1829,25840603840534),(1834,1053962721878532243),(1836,63228026109978),(1839,93469629595694),(1840,14315231909132372639788),(1845,1058448727910498350),(1847,107212048482320),(1848,1013430876933537806),(1850,123157785346080),(1852,819705163584626715),(1855,121510666264731),(1863,2312442300355490579888528234397719),(1868,59380809293866),(1870,563003285842821152),(1871,138551150084265),(1873,8634058111278113013786),(1874,66195846811884692344004763),(1877,1053969871657287846),(1879,563003285104230429),(1880,8486322025257252274310),(1881,8080516178032161185927),(1882,1085497268005109960),(1883,30238717501457),(1884,1139535512979595432),(1885,277330306866150144393750110242),(1887,8855504637149830373548),(1890,1080990365009625118),(1892,1080943082922696719),(1894,1080990369439449184),(1895,1035914783499362334),(1898,1080950779504091151),(1900,1035927980457377815),(1901,1035927980054610002),(1902,14160691222),(1903,15033565217),(1905,1035927980457263186),(1906,1080959577744703520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5e69381570d49 0x3c0b283ed15b9 0x1a666a98a4c87db 0x1a966a98daf0a25) (w 0x168e24e85a313f9 0x171e16c8d270b8d 0x1c22354cb0f0ec9 0x97431546b59aa6)) (q (w 0x97616c860115a6 0x1ec43df877f0cd9 0x1aee2518a1a8cdb 0x3400980170815) (w 0x2e9433f440b872a 0x1b3e3ec87048cff 0x1b463df8d370f75 0x1ec4978b0d1b35))) (q (q (w 0x43401446e7961e 0x2bac57881070162 0x3b2437288db0cde 0x34dc0fa890d1a8a) (w 0x2c608681068053 0xecc082810d0d19 0x1c263d98647105e 0x1eec44f846b102d)) (q (w 0x1c4e2ae80e888d7 0x1d1445888e11571 0x10f475a475d8e6e 0x17222a0c8d90a82) (w 0x10c6e745c9974a 0x67c4ae4043822a 0x27d42cd85270d5a 0x1efc3e187b30c02)))) (q (q (q (w 0x7fe0ff807a8a4f 0x1ea124c24900f5 0x81c03d425184a2 0x82e105807a840f) (w 0x1ea100c20100f5 0xb0403d429b8536 0x96614082588583 0x1ea164c2810591)) (q (w 0x27403d424f849e 0x26e04d807a813b 0x1ea14ac29500f5 0xaec03d42bf857e) (w 0xa4e149807a8577 0x1ea356c91500f5 0x2a3c03d47699282 0x1e26564807a8f0b))) (q (q (w 0x26aa3c8ca2d00f5 0x2ab403d47d58502 0x1ffe586807a8fe3 0x1ea407cb4100f5) (w 0x282403d48379636 0x212659c807a907b 0x1ea427cb7300f5 0x2d7403d46438c86)) (q (w 0x21ae5dd807a90bf 0x1ea43acbfd00f5 0x308c03d48799526 0x227e5c1807a9113) (w 0x1ea450cb2d00f5 0x2ffc03d48a99786 0x237663e807a917b 0x95a472cc3700f5))))) (q (q (q (q (w 0x244403d42578502 0x23b6476807a91eb 0x34b2487cced00f5 0x336403d49118502) (w 0x19d633a807a922b 0x2b6248bca6b00f5 0xa0413749258502 0x92e125807a84df)) (q (w 0x1ea2d4c5a900f5 0x1cac03d492b9a22 0x24b614089a68e57 0x1ea49cc2811791) (w 0x111c03d49419522 0x1e4e1408792888f 0x1ea4a9cc8900f5 0x4403d4957983e))) (q (q (w 0x25be54a807a8023 0x1ea4b8cbf100f5 0xa046d9498994de 0x265e14089a29327) (w 0x1ea2d5c5ab00f5 0x2c1403d401d803a 0xe8e1d1807a933b 0x1ea4d1cc2500f5)) (q (w 0x85c03d49a59c62 0x1bce14086f2842f 0x1ea165c2810595 0x384c03d49a79c32) (w 0x26ee588807a9357 0x1ea4e5ceb300f5 0x1e9403d49cf9d4a 0x27465a2807a8f4b)))) (q (q (q (w 0x1ea45cc8b900f5 0xa047724047808e 0x1f263e4807a93bb 0x1ea262c4c500f5) (w 0xa0441346858d0a 0x50e1408142904f 0x1ea4efca7100f5 0x3ac403d41918322)) (q (w 0x27b6602807a93cb 0x1ea2cec59d00f5 0xdc03d493d927a 0x247648e807a806f) (w 0x1ea4fccb4d00f5 0x198c03d45ad8b5a 0x826104807a8cc7 0x1ea4fece1700f5))) (q (q (w 0x28cc03d42bd857a 0x2806619807a93ff 0x1ea038c07100f5 0x6dc03d4015802a) (w 0x282654f807a836f 0x1ea436c86d00f5 0x84403d43898712 0x7760ee807a8423)) (q (w 0x1ea140c28109e1 0x28d403d416f82de 0x284e585807a89e3 0x1ea01dc03b00f5) (w 0x9ac03d497992f2 0x1d663ac807a84d7 0x94a03dc92f00f5 0xa3a129c00d0026)))))) (q (q (q (q (q (w 0x1302055c0b30156 0x4545d740b398a6 0x3c406d87890f06 0x2bac03b81970332) (w 0x19bc46d80b0851f 0x65449481968163 0x35745ea8d9a9253 0x2054205492f961e)) (q (w 0x1cfc4c787488817 0x285e0278a158e8a 0x285c4348c830e7d 0x1adc2ec4a17809e) (w 0x11c415084230a16 0x1274243855b0c5a 0xe041bf82a31a2e 0x1d341b0898f0e92))) (q (q (w 0x1cdc39f8745142e 0x227c0cc45d9809e 0x1efa35bc3850546 0x285e3da87bb131e) (w 0xe140f582a319b9 0x2c3c1eb4a1b95a6 0x18921ebca13117a 0xd6c0a24a23862a)) (q (w 0xe141c082b50562 0x28963ec86fc828b 0x1d8c3f788330289 0x288c6d387b51457) (w 0x102435b4a2d8c62 0x28c519c6ab0d6f 0x176418a8a01145a 0x2c3c45e8474945b)))) (q (q (q (w 0x11d63ff8d5f0222 0x28d60df849d1732 0x44451cc8bd1dbd 0xecc51287ff0eca) (w 0x28045168a350fe6 0x16823b2c5d9062a 0xd744c1896b08ee 0x158e24e85631bfe)) (q (w 0x3874140890d0161 0x18bc31685631026 0x2c624e8315142e 0x15cc51187650c62) (w 0x1fcc69b87f68ac7 0x19ba2b1c7650ac6 0x158a083c90d020e 0xf5c19c45a190d2))) (q (q (w 0xa3c07881ef0846 0x19a21ebc52b0f06 0x19a60df8b9913be 0x2ebc19c87ff0d51) (w 0x14ac14783d70846 0x168433487f30766 0x17642b18a010a56 0x19bc3f9428f862a)) (q (w 0x2184268812a8673 0x18bc2ff855b11fe 0xce4095c49d0c5a 0x158c147826f0a46) (w 0x1fec1618816851f 0x285c1c083611042 0x11d219cc28f0ae6 0x4341b243d79402))))) (q (q (q (q (w 0xa040ea890d11b6 0xa9c3b988131c3a 0x215c3058dff054a 0x33fc1eb80b106c2) (w 0x12745cc8b5f0c5a 0xce42b98315037e 0x2c62ec8a17051e 0x182419cc60b0169)) (q (w 0x3b3429688ab06c2 0x1fbc3fb88330ff6 0xa3c50b80b10ec6 0xf5e147889c8163) (w 0xcf40c980771bcd 0x10ec44a4193827e 0xe7a19ec66904a6 0x4340c9868f066e))) (q (q (w 0x158418c831d01e2 0x203440b81f50c5e 0xa941bf43378f86 0xc74065865b06da) (w 0x18b42b0860b0632 0x1eec0fa862f12ba 0xe7a23ac7570f6e 0x3c4086839f8326)) (q (w 0xa9c0fa8319063a 0x3114522456386fe 0x2a041e283c90d26 0xa942b1876b0d62) (w 0xdfc29b86090c16 0x1274317895d0c5a 0xcdc23a83c986c2 0xcf424e85bd051e)))) (q (q (q (w 0xcf62ec80b107ae 0x16863e389df1dbd 0x16840f78baf0f05 0x1fec1b085630fe6) (w 0xcf43da87ef0fe6 0x2c414785d907ae 0x434153839e8163 0xc741bf831901e2)) (q (w 0xe041af870c851f 0xe7e0278737067b 0xf5e28d80d500dd 0x23e43a485a50a81) (w 0x1d1439d83d7092e 0x195c64580b48a83 0xad443b8ecf09ca 0x23e41bf84990942))) (q (q (w 0x1d143a0872f0aba 0x97403742b586c2 0x1d142a0874d0b43 0x13c39b80b1073e) (w 0x125c3b386d48a83 0x21a43df88f9056e 0x14ac05887bb070a 0x1d9c1d588a68bb3)) (q (w 0x23f439482b70d92 0x14ac05883850702 0x286a2ecc8690bb2 0x176444e46578136) (w 0x1efc6dd86d48bb3 0x1a4e1d987d88cd3 0x172c2458cdf15d5 0x157424b851f0846))))))) (q (q (q (q (q (q (w 0x1ffc355448b91f2 0x280424580a301d2 0x6c40d1448b862a 0x122c0d1c725036a) (w 0x1504058852b0a0e 0x15bc2a1448b8bb2 0x169404a88d91392 0xc5429586250916)) (q (w 0xb64368448b8162 0x1dfc1d587068a87 0x38c36880290ece 0x7d418c85430816) (w 0xa6058848b0ae6 0x141c01487d10345 0x1552014c0b10bb2 0x244447783ad1392))) (q (q (w 0xa42d2826f11b2 0x1d9a014c0b10916 0x97438541a3892e 0xb645af89bd1b22) (w 0x150401486e70cfe 0x102e3ab87088757 0x414086868d0fd9 0x2b4c12e81cb0a92)) (q (w 0x72e20585c7187a 0xeac5af8c0b08d6 0x22ac19c43ab8052 0x126429d870b06c2) (w 0x1c4c47c8c210d26 0xa19cc90701d2 0xd8407f8c3b09ca 0xce43fe88170e06)))) (q (q (q (w 0x19fc074852d120e 0x150401484b90dce 0x31cc28f40038756 0x35c09a81370452) (w 0x23e40ca8199092e 0x1ffc6cd80a30222 0x3a42968338826b 0xa405881350cfe)) (q (w 0x3a618a85411402 0x75426d84df08a1 0x139429682b106e2 0x1f941b0861710ae) (w 0x1dac3fe8813102e 0xa400180e90f76 0x26c05f40038a56 0x36f403a84490992))) (q (q (w 0x16a450081a5128e 0x171c2a3862e817f 0x302c20581cb15a6 0x1f946cc872481d3) (w 0x4d607487bb102e 0x44456181d30bf9 0x146c097847b0906 0x12b421e853d0a7e)) (q (w 0x1ffc451837f0546 0x124a097c9df074a 0x1b1a09bc6f7174a 0x108c2248aeb0152) (w 0x1c2c42b82a3095a 0x4bc09b83b30fb2 0x1c940da86e08153 0x6c4392412f93be))))) (q (q (q (q (w 0x4d4054812f0e06 0xc18a8a01017e 0x2c42a085d90052 0x194c40b40038a56) (w 0xb6461e81f50912 0x2a65af842915a6 0x64c3478239020d 0x3c408686d1017f)) (q (w 0x15040fa8319063a 0xa400185730152 0x32a440b40a98bb2 0x2a43dd8813020f) (w 0x3a2054c0030052 0x2b4c3d886f7034a 0x7d405480290162 0x158a074c00301c6))) (q (q (w 0x69433286ff1146 0x35dc25e412f81c6 0x126425084891226 0x1edc3e184750f66) (w 0x4bc05f8135821a 0x3c408680e90a56 0xc6418e81c90196 0x1504058857303ea)) (q (w 0x2a400180290bb2 0x12b422486e0817f 0x3a63e882a30556 0x4be40b836106fe) (w 0xc01480bf0f76 0x1cda001c0b10152 0x3c445e4029809e 0x337436a81eb063a)))) (q (q (q (w 0x2a61c282a3056e 0x2c629d85350bd1 0x98c12280cb0565 0xc7402a801f038e) (w 0x2bc44208ad30632 0x2fe1568dff03ea 0x2a415b809b0da9 0x1dfc67840a9870a)) (q (w 0x72e2cf8c3d12c6 0x1cfa114c66f0f75 0x36ec36d42b38d32 0x195c5798a4d0fee) (w 0xc05c87310566 0x1cdc0e5883e8673 0x2a419c80030172 0x7143e741cb8f7e))) (q (q (w 0x2b4c1ae835b042a 0xb640588381070a 0xc2a281cb042b 0x72c10a87b08397) (w 0x27a0e5c0030a8a 0x19e432a866b06ba 0x1594302837703f6 0x18bc316810d020a)) (q (w 0x12740fdc2d90636 0x1d242a2873f0673 0x2e43a0872f0e6e 0xf5c3a643718006) (w 0x7ec24b84890ca6 0xb643a0872f0636 0x1d241b881fb8e6e 0x72c00180b90a8a)))))) (q (q (q (q (q (w 0xc6c0788a3886e3 0xeae098837785b2 0x149a205c1cb06e2 0x1b544a9877f031e) (w 0x370c38b87ff036a 0xdc42a285730f6e 0x63e20580030396 0x228c024830f0a35)) (q (w 0x22f409f8dbd0682 0xb6418d80f1136a 0x102c1b881cb08d7 0x12428d418f831e) (w 0x5c20e5c30f0efe 0x22f44a98adb01b6 0x14ac0c740db9b7a 0x2174434874c831f))) (q (q (w 0x4ac4ae874c86e3 0x37e41b8440b893a 0x11242238d7086e3 0xdc419e8719033a) (w 0x63c00180b90e6e 0x228c2768716867b 0x1ed443487c30c02 0x151410a4371831e)) (q (w 0xdc61b88003042b 0x111e76f89df1735 0xdc619e818f06e2 0x22741b88711031d) (w 0x277c0da86d488eb 0x63c6e1847b8e2e 0x1ba20c7c475067a 0x1c72241c72d036a)))) (q (q (q (w 0x2b44331448b9bfa 0x11d4235818e89b7 0x63e295833d06e2 0xa241b280531479) (w 0x2b4c656888503aa 0x434082835d06b6 0xab416c831b06fe 0x1d2439b872f0e82)) (q (w 0x63c421897c867b 0xdcc136898286e3 0x18b431782fd0aca 0xab44ae81b906fe) (w 0x1edc3df8d8f0f6a 0x9b61b8818f0eae 0x28f41be82891109 0x7140ca813f0682))) (q (q (w 0x3c40828ad30162 0x9b4144c2d90636 0xc05c818f067a 0x72c451426d86e2) (w 0x9b41b885c906fe 0x9b60c787bf055a 0xd061b0850f10ad 0x63c19e828904d9)) (q (w 0x9b61b880030172 0x4ac426433d8bc2 0xc7a1b8c7b51b1e 0x32da18fc10d03e6) (w 0x8cc18f8365195a 0xd6419f809f038e 0x17a422e85ff172a 0x15142b980b10bda))))) (q (q (q (q (w 0x27e137852305b2 0xdc4144840b0e7d 0x2e419e818f04da 0xb543e142338006) (w 0x6940e587b30e2e 0x8cc19e826d0b92 0x63c04f80028467 0x1d3204fc23304da)) (q (w 0x27c136c2890682 0xcf40c780030172 0xc30f852b0466 0x27e02782b28007) (w 0x2e616c85250c89 0x2e450180d50af5 0x149416c8d271bba 0x27c6ec83fb0262))) (q (q (w 0xb0c40840b98006 0x49a0c7c7f51032 0x7e406682b106b6 0x30f41c28381038a) (w 0x5f416c80b115a6 0xb642f681f9847e 0x8ce18a81ab0a4a 0x18144c6814b1a51)) (q (w 0x2684119838513aa 0x17a42f6847119c6 0xb6418a81ab0a4a 0x52c0fc87f68297) (w 0x63c0d585250bda 0xc31882d9062a 0x4fc200414b942e 0x11a412e81aa83f3)))) (q (q (q (w 0x52e50b814b062a 0x6dc0d5c38f0331 0x2bcc71942339202 0x8cc0d580770136) (w 0xc05c814b0262 0x52e17788128173 0x8ce38288bf0e4d 0x8fe40b88630dc1)) (q (w 0xecc0bc83171981 0x1eec3de87b30c8e 0x10cc689425d8006 0x6ac03b809b18ea) (w 0xc02782791a92 0x120434e825d05b2 0x2e605c8003062a 0x7e44da425d8852))) (q (q (w 0x13c3ae81f9987a 0x2e600180b904ba 0x9764088d850dc5 0x1eec681855d0f7d) (w 0xb0e05c8003062a 0x204216ac1f515a5 0x2e40018819017e 0x4fc4da8ed8817f)) (q (w 0x2fc6ab82d5187a 0x2e605c83150586 0x2e407a80a90e6d 0x2bb436340a98f7e) (w 0x2e410a80a8817f 0x14c082815a8153 0x2d642488af5146e 0x147428d8423092e)))))))) (q (q (q (q (q (q (q (w 0x396425e84d102ea 0x12043d983e108b2 0xc3ab87bd0262 0x1cbc19c874882b7) (w 0x2e42a280f50e7e 0x2a40ad82d90162 0x2df407a81fa82eb 0x2e42a2817501eb)) (q (w 0x26c76f41758152 0x85616c89b683f7 0x17408285790d21 0x349c51e8c3d1cb2) (w 0x85202ec459015e 0x2be245805d027e 0x6ac04d81fb0902 0x1514001815b02ea))) (q (q (w 0x2df20bac0a90172 0xd8400185010782 0x5d40548a030052 0x2e42a280f4842b) (w 0x24d207ac2150152 0xdf424b84d1138a 0xeac351884d1352 0xc3de80a901ea)) (q (w 0x2a60ba87c30f7e 0x5d405481f901e9 0x3d60e3847c8153 0x25520bac41b0151) (w 0x1ca20a8c4f902a2 0x2a41c0835f1086 0x165c4c1417582ea 0x18b42b2860506e6)))) (q (q (q (w 0x1edc6c78d171bfe 0x6e43da80030f7a 0x17220e3c6310f6a 0x1ecc50f86d50efe) (w 0x1ef43df81c70902 0xc07a81750f62 0x7b409341c78152 0x299c1ad835d020a)) (q (w 0x32cc093c053187a 0x14041e3823b1aae 0xc16c831f0162 0x1a5c02e41f9855a) (w 0x49c428405d8fce 0x17411d8d571966 0x2c415681f90902 0x17600182d9063e))) (q (q (w 0xdf419d89b50e91 0x355c6598c3d027e 0x71c16c805d1032 0x2a405c854501ea) (w 0x264202ec1750006 0x16544d482a907fe 0x1efc3e182ad1a86 0x3d402e87b70f7a)) (q (w 0x31da05cc0a90006 0x49e05c805d0006 0x4fc19d89b50e99 0x355c6598857187a) (w 0xb6402e8175024e 0x2e420680a90172 0x23e202ec0a902ea 0xadc3dd86d50346))))) (q (q (q (q (w 0x1743d883850c3e 0x2a644e87310f7e 0x48c2ae8aed09e5 0x18c430f87bb026e) (w 0x2a409887bf00ba 0x22ac30582f28173 0x1574610852d1712 0x125423687b70eae)) (q (w 0x1b5445e80f10f06 0xa43dd83b313ce 0x1ef43df87c30b2a 0x1ab205cc0030172) (w 0x5d607881278386 0x68e45e89530136 0x2e602e861f0171 0x18c41b9825f16d5))) (q (q (w 0x10d44c841c386b2 0x70c3e18595126a 0x18b42b285ff05fa 0x1d5c6c78d1706fe) (w 0x1efc05c82ad0f6e 0xc3de87b50372 0x19b433f40a98152 0x2e2a054c0a90172)) (q (w 0x1eec05487c30b2a 0x1efc05c80030f7a 0x10cc2bb841c8153 0x2e650889e70106) (w 0x2a602e861f0151 0x28aa0dcc55d0289 0x17431880a91b4e 0xffc23b865e8387)))) (q (q (q (w 0x338c5268d170c5a 0xe04133835b12f6 0x1dcc40987f7070a 0x1d120e1c0a90386) (w 0x49a0e3c73f131e 0x65c0cc80f10006 0x13c0e3812783f6 0x71e0e18e210386)) (q (w 0x260c4b5859303cd 0x18b46ff85ff06b2 0xc5415683bb093a 0x140405481c70476) (w 0x300a0fcc0030386 0x204c10ac56306fa 0x71c50a81f9100a 0x13c05481c30a02))) (q (q (w 0x70e02e861f0006 0x123a0e3c1051191 0x3584358844f0762 0xa9465982cf05a2) (w 0xc6a0fcc62f06fa 0x71e35c8659038e 0x21744068bf50289 0xc462857d00ba)) (q (w 0x17430f81c30152 0x6640ba8196828b 0x13c0a28a1503f6 0x51602e861f0006) (w 0x2082083c98f020d 0x41e05481070792 0x41c3fb883315c9 0xc0e18145142a)))))) (q (q (q (q (q (w 0x41e02e861f009e 0x1af20a2c1f30639 0x1ec00c86ab19ee 0x5d63ff83d5161e) (w 0x1dfc088801302e1 0x6e20e1c8bd12a6 0x25f445387210e1e 0x2a430f838111fa)) (q (w 0x6e644e805d0c62 0x6e2154c8430fad 0x36a161c05d00de 0xb563bf843f14b6) (w 0xbbe37181b50e4d 0x1c92179c6c50dc1 0xbce17981b50d8a 0x108c43383ad0a39))) (q (q (w 0x5d424582ef05e6 0x2a416a8dbd0c3e 0xc02e8107138e 0x5d618a82c30372) (w 0x1b14219885f13c9 0x1f5c3e987d10ec2 0x4c00b8253102a 0xb0c30f8175001a)) (q (w 0x41c02e8003062a 0x67c50384dc82eb 0x75423b8b551342 0x151415883d11386) (w 0x185c1b084e51262 0x1d043a682b504d2 0x13c3a487470e5e 0x5d40cfc0030152)))) (q (q (q (w 0xd0c0288242856b 0x19ec088813f0d82 0x139432c88bd12a6 0xd8430b82b11462) (w 0x15f4400881d18ee 0xc0d182b480a3 0x14b427780b48223 0xfbc23b82b70d92)) (q (w 0x24c41e884e506fe 0x14408888a30906 0x2a42be82b50ffe 0x14600181750372) (w 0x2d637481bb0e15 0x18441df84d110ed 0xd841f789471ae6 0x41c0288111016a))) (q (q (w 0x5d40dc80a90afa 0x275c37240518006 0x6e4028811102eb 0x17fc52f80c080a3) (w 0x2144316835900ee 0x8cc24b8dff07b2 0x1dfc21f8767096e 0x300c35040c1855a)) (q (w 0x4c00b87d30c3e 0x144054805d001a 0x271c06041118006 0xd7c05c86c88183) (w 0x2a406082ef1bfe 0xc0dc810700ba 0x30602882ad0222 0x4463eb877f1069))))) (q (q (q (q (w 0x4444998ec905fd 0x41c05480030182 0xd12060c0510372 0x1ae4328831b0192) (w 0x1abc294858100ae 0x840f686610cb2 0x352c601885114ce 0x31dc1ad835d101a)) (q (w 0x1741568dff10ae 0xc06080f50152 0x4340a2410780a2 0x14a42b586b9028b) (w 0xa941538a7d0ce6 0xd8c58185631186 0x206469d836110ae 0x67c08388051042))) (q (q (w 0x30407a80a900ba 0x1562028c0510006 0x1441c282a31b1e 0x14fa02ec1310f6a) (w 0x2a63b884ad087a 0x56c1c282a30b92 0x30602e87b100a2 0x142083c49d0ab1)) (q (w 0x13c39f8df9145e 0x7ac1518a0882b7 0x4b40018319070a 0x67e02880c105b2) (w 0x56e0ad80c106ee 0x14402787eb1495 0x68e0ad80c105b2 0x349c057852505dd)))) (q (q (q (w 0x1fac0d5809b0916 0x3040ad81a3033e 0x39d2057c0510006 0x1441c282a3020e) (w 0x65c5ad8a568183 0x37e430f81fb0332 0x4b400183150182 0x1bda060c0af00a2)) (q (w 0xecc15187d90152 0x187c3d887bb070a 0x41e02880c1015e 0x2a41d987d90dd5) (w 0x23f415188a70e36 0x2bc30f83850702 0x2a608380510182 0x14741d6829d0e85))) (q (q (w 0xe9417782f30846 0x36c0e1848b0322 0x1443f58003062a 0x2a4057806f0c3e) (w 0x37e41cf40a98182 0x1cf422f870c815f 0x1d1c11d80af0fd6 0x14402780030e6e)) (q (w 0x368c73a40af8152 0xa245f282288183 0xa9414540db8006 0x32c086865b01f6) (w 0x158418c831d05f2 0x363c68b81f50c5a 0x1d5c3db87b50f76 0x33fc2b181f8820f))))))) (q (q (q (q (q (q (w 0x43665981c906fe 0x12743f785630fe5 0x71a086c501021a 0x1ff4010808903da) (w 0x300c428828b0ed6 0x4341be835d06b6 0x229a010c5010476 0x41a086c37d1806)) (q (w 0x1442de80db0042 0xc0608501015e 0x4c406040218152 0x41e144861e81b7) (w 0x304057802101b6 0x38c27940218152 0x8405486310f76 0x23c04486b881b7))) (q (q (w 0x8ec0fa8de70632 0x23f439388a70e42 0xa941c088c701b6 0x2a40018385054e) (w 0x1b543be8cba82b7 0x55c38e41918f62 0xa0c0ea8151147a 0x2b4c05881c503e6)) (q (w 0x23f41ad861f05b2 0xa9c1ac815b0322 0x231c1c082a3054a 0x14401080a9070a) (w 0x29c05582f282a3 0x1eec06d87b303ea 0x5443f580a90f7a 0x2ae02880030042)))) (q (q (q (w 0x1f4c177877f0465 0x7d41a7819281b7 0x43465988c31b12 0x2bc05480ab01b6) (w 0xc01081510fd6 0x6d427940ab80a2 0x36e31887170362 0x36c05481070155)) (q (w 0x86057802102a2 0xa9c74740a9913a 0xe1418c831d06d2 0x142c06340ab8702) (w 0x182415c82a10b32 0x215c10c862d0c16 0x1d040538d17093a 0x280c1fd873f0e5e))) (q (q (w 0x49c28085bd10a6 0x2a4001802100a2 0x1942053c05d009e 0x29f418e801f00a6) (w 0x7d46f388c305ae 0xd8442b8b0306c6 0x280c1fd872f0e82 0x364c19b40538476)) (q (w 0xf243f940af8042 0x2bc1b083ef0ac6 0x13c02e80a700a6 0x140401080510b7a) (w 0x205a029c0a90006 0x1d12053c80d042a 0x84027874d0b42 0x1c5a014c0a90052))))) (q (q (q (q (w 0x4da057c6d5036a 0xa43d887bb08f6 0xbba063c0510152 0x20441d986cf13be) (w 0x132425640db8fa6 0x1f7424181078892 0x4de179848a821b 0x108c221853d1006)) (q (w 0x36e08380db095a 0x54606d82a310ad 0x1dc20f83b30fa1 0x94c3b689e50846) (w 0x544006839b073a 0xc5118315018e 0x2a40298029021a 0x4d2063c0510042))) (q (q (w 0x7d40d2831d020a 0x1443ab87bb0cca 0x41606380530042 0x200440e83610ac5) (w 0xd841f7828e826b 0x4bc0fa8135014e 0x29c3d88104814f 0x2a4001802100a2)) (q (w 0xa601480c700a6 0x182c15c825f1651 0x12742ad82190c5a 0xa8c2de81c11a2e) (w 0x29e0838e1e80a7 0x1cec13480530e7e 0x13c39787410e9a 0x2a4001802100a2)))) (q (q (q (w 0x1ec408380ae80a7 0xa426d861e815f 0x49c08680af06c2 0x14401080a900a6) (w 0x18bc10c828a80a7 0x274c4bf40af83da 0x19841cb8ba0818f 0xdfc16882a51d76)) (q (w 0xe5c30741059966 0x198435986bf0ace 0x2bc082835d06b6 0x1fec6c98d170c5a) (w 0x2be11d877b101a 0x14a42b58145103d 0xfbc0e486610d5e 0xd8c15282a71186))) (q (q (w 0x2bc42b83611606 0x16f402e823b04da 0x14402780290a8a 0xc28080530042) (w 0x6944ad40038152 0xc3d880510b92 0xa430f80210f86 0xc136861e8007)) (q (w 0xa402980a9009e 0x6ec38240038042 0x28c43c040218dc6 0x22fc38e4029903a) (w 0x14e482838a80a3 0x1761c182a30959 0x2832054c0030439 0x22c00382070812)))))) (q (q (q (q (q (w 0x1da451940af8c46 0x2bc6d380a30412 0x16aa054c09f0152 0x45c45e40af8006) (w 0x4145d7862e820b 0x43642388330db6 0x1fdc00187a10c46 0x210c054c0a9013e)) (q (w 0x261a093c0030f56 0x49c5268af3141e 0x210c3fb409f813e 0x1e8204fc0a9013e) (w 0x1e62054c003021a 0x2a72093c0030cfa 0x9241ed858b1b6a 0xa8c66f829b18d6))) (q (q (w 0x3b14478838503d6 0x27c01d824b0d36 0x49c027874511de 0x4bc0d78746825f) (w 0x4be02787490e8a 0x1a343bf82db1a1d 0x18fc01283b307a6 0x4bc39e89951d8a)) (q (w 0x1cec3a0872f013e 0x1d142ae8aed0d96 0x4be02787490e6e 0x1ee42ae87c1017d) (w 0x22fc21c40bf89f2 0x1b9c45181250706 0x1f0438141358a56 0x4d427c87b9017e)))) (q (q (q (w 0x4bc334809f11e2 0x8fc0d78028817f 0x27c33480bf0902 0x1a845d587828053) (w 0x3c408e811b02ca 0xa445e8953020a 0x1b52014c12f024e 0x6205fc7bb14c6)) (q (w 0x7ac3468769018a 0x356c41788af004a 0xe1415b86d90766 0x3162ae882d0076) (w 0x157406281af1b91 0x36ec37040c5917a 0x3602062c8bd018a 0x4d63d683b31b22))) (q (q (w 0x302c06280f1022e 0x4bc093809f0052 0xfb401d86aa8053 0x102435540c58146) (w 0x2784051886b19ba 0x20645d181eb028b 0x49c04f8d45018a 0x27e0148813025e)) (q (w 0x734062c09d0331 0x356c0788145040e 0x28c409809f0fd2 0x49c09780290fae) (w 0x27e6ad87608053 0x1c02097c3d311f1 0x3b639d8cd101da 0xa4310412f825e))))) (q (q (q (q (w 0x4745094029824e 0x1c541af8cf4828b 0xa400187ab0f32 0xa4027845282a3) (w 0x35745078d9e82af 0xa40a8815717d6 0x56c413802882b7 0x596421802882b7)) (q (w 0x1fa4355809302d9 0x56c0b280a31026 0x18840a88157141e 0xa6014882702a2) (w 0x13c00186230e69 0xa4311812682a3 0x298445f87068053 0x1ef20abc0930e52))) (q (q (w 0xa205cc6d50172 0x4bc3a2415b9bf2 0x157444d815b009e 0x8f2097c04f0e8a) (w 0x4be09780290006 0x9c40f1861910b5 0x164c23f858d04ae 0x1fcc41988ef1716)) (q (w 0x283c04580a90c42 0xc0148045025e 0x7ec1568cca82b7 0x6f41e78af314c2) (w 0x5960018029008a 0x3c408b80eb1731 0x2a41d982ad199a 0x22c09885010fe6)))) (q (q (q (w 0x1140b28a0f02b6 0x2a6014812f0006 0x22f443a832b0ed1 0x120402041318136) (w 0xcac35640418ece 0x22f44a9809b0262 0xc0148045025e 0x164c2118b808263)) (q (w 0x1dfc02f8a270a3a 0x24bc554415b8ece 0x1dc031828d0462 0xfc20b2cb3114c2) (w 0x37344118d9b17d6 0xc0148045128e 0x283c477815b02ca 0xab40018029008a))) (q (q (w 0x1884098812f0152 0x56e0018029008a 0x108c03e8ccd1b85 0x17c020851d01e2) (w 0x21ba020c0290efe 0x4fc4618361143a 0x214408d8077032e 0x1042a78c77199a)) (q (w 0xa40228a0f01ea 0x4bc05482ad0006 0x114310815b0262 0x36f2020c0290006) (w 0x37141a1407d8396 0x2984373813f013a 0x1f424183611662 0x2a447780bf1b7a))))))))) (q (q (q (q (q (q (q (q (w 0xa4022812f0082 0xc02286210006 0x12448c411b8052 0x4c624082ef026e) (w 0x298403b83c104b9 0x56c1e0802082b7 0x2fc098848306c2 0x18840018029008a)) (q (w 0x4bc00180450236 0x8602080a90052 0x208c57384c70c21 0x18c14682311552) (w 0x1145988a6100ee 0x46e49980030052 0x2fc08d88570169 0x24cc01488ef00fa))) (q (q (w 0x4bc05480210082 0x1f4001855080fb 0x1dc12e407d8052 0x36f408b8a61199a) (w 0xa400180450172 0x104010807d1266 0xa40228623025e 0x55c35540218006)) (q (w 0x1d2405187bf141e 0xc0148045009e 0x86010802902ea 0x106010804f0e75) (w 0x414156835f06fd 0x1043eb813d0e36 0xc02280210f62 0x188c3e8407d8052)))) (q (q (q (w 0x1be453080771b0a 0x1f40068e6f0376 0xc02287d70082 0x13c2010c0210052) (w 0x1a5454040298412 0x1e0453d8361137e 0x1f646386ca8083 0x1cfa014c0290149)) (q (w 0x387c01480a382f6 0xc02787350042 0x41c0ce40a9873e 0x2a205ac02119f6) (w 0x13c39a80b50c46 0xd0a054c39f0006 0xa34635837d00b6 0x199c00282390112))) (q (q (w 0x1e0c24380cd021e 0x29424e801b0006 0x1cdc00187350e7e 0x1d14054839f0e5e) (w 0x8438c8123009e 0xe7c702839f009e 0x5341f4405b82a2 0x1bd425785588153)) (q (w 0x2d601080030f42 0x2304451834318a1 0x66c09f81610b4e 0x23bc4958d630176) (w 0x2d4103843b0462 0x16c04d8cdd13be 0x2f9a05cc0210992 0x3374407825b12e2))))) (q (q (q (q (w 0x81c5db40bf8042 0x8404d84c919ba 0x2946bd410580b6 0x2e405f88a3020a) (w 0x132466e80b5040e 0x16c21d809b13be 0x233c0cd40b58042 0xa546b182c10022)) (q (w 0x219447d816f09f6 0x16c40785a50b4e 0x339473a40b98042 0x2bc47780b9017f) (w 0x1b8a05cc05b016a 0x197c2a541059432 0x26fc1f189a10276 0x1fd41b08a7b0766))) (q (q (w 0x1d8c3f987fb116a 0x2e40608ce50f6a 0x283c05240b5816a 0x9bc48180bf0173) (w 0x2d409388ef0042 0x8cc3de40bf80b6 0x43e46386d48183 0x46e371887f0e4d)) (q (w 0x8ec50888fd0d91 0x2e4087811b8236 0x2d405f81271cea 0x188c05740b580b6) (w 0x2a02057c0b500b6 0x368c3d740b988a2 0x1e84057898d0082 0xc3cc87530f46)))) (q (q (q (w 0x172020c0b50c46 0x8422487eb1146 0x1dfc4f780c080bb 0x8465d84d10e22) (w 0x13443d984e9015f 0x14205ac0211976 0x16f43bf848d015e 0x8405a84490a3e)) (q (w 0xe0c15185da80a3 0x14428288a30826 0x112465d805d1366 0x1baa028c0410042) (w 0x13e43e086f711fa 0x22740208021034a 0x366444c851e80bb 0x6cc3cf87150a36))) (q (q (w 0x842de80030f32 0x14f42588a04815f 0x2d608b83a5095a 0x17447785a71139) (w 0x278405a40bf8042 0x306010805b0ffe 0xe1415182af04d5 0x8436a87bb17ca)) (q (w 0x1c74251882e821f 0xe0447e88a70dd6 0x30405f880f021e 0x104057802100a2) (w 0x2bc311889d00ba 0x1ba205fc04100ba 0x1b6452386c913e6 0x228c1c182ab0daa)))))) (q (q (q (q (q (w 0x1ef404181e88183 0x46c36a87b30f76 0x8447780c104de 0x188c02e80bf00a2) (w 0x106020805d015e 0x1af43c481b510bd 0x1460a2807b17d6 0x17602d84470041)) (q (w 0x12c06b832f0265 0x15d41608171090a 0xe9453080b5013a 0x41c6de81171662) (w 0x840a2805100ba 0xc020804500b6 0xc11e80408097 0xf6c411850080a3))) (q (q (w 0x29463588e3034e 0x3b7c50788ef01de 0x29840318077027e 0xc0228b9b1662) (w 0x12c020805b00a2 0x2c544df87ec80a3 0x32ec3bf84d11146 0x298409f806314da)) (q (w 0x16c01081a51662 0x12c0018041008a 0x3574437404b80a2 0x228c5ba89bf17d6) (w 0x1124268805f1ae2 0x8400180451976 0x10402d804b1b7a 0x6946de404b80a2)))) (q (q (q (w 0x474507819513d2 0x16c00180450042 0x10602080510096 0xc2a881270c42) (w 0x3453c40418082 0x1043e380030f3a 0x17747148d828097 0x94c38d8acb0546)) (q (w 0x1043e880210f62 0x13c39d843b1cde 0x1e7448a856f001a 0x841cd82530006) (w 0x208c3e940218082 0x1be4598813f1186 0x205438d88a3117e 0x12c3d88391072a))) (q (q (w 0x1e74027873b0026 0x8601080410006 0x35c2028c52b0081 0x31ac211807714c2) (w 0x1443e983e10d8a 0x12c1cd80210f8a 0x1e74027873b0fa2 0xa62010c0030082)) (q (w 0xe02080210006 0x50434d4021866a 0xa020c0031486 0x13e6fc804b934e) (w 0x28a2028cabb16d5 0xdac2c083fd06ce 0x52c4ea8c9f0702 0x1dcc40987291032))))) (q (q (q (q (w 0x2354273405b8f56 0x261202ec9850832 0x35a41c0405f81fa 0x16c6d380639d9a) (w 0xe1202dc6310462 0x13c02d405f80be 0x16e6fc8003048e 0xc2c989771049)) (q (w 0xe02041c55d1316 0x1dac3fe872500be 0x6a202fc4370106 0x2634690836b094a) (w 0x1ca40a5838113aa 0x1eac3b988051026 0x37e4590806300be 0x16e027805b0006))) (q (q (w 0x17e40e84611855 0x1ebc3a6877b00b9 0x7942c0899f0a72 0x17621b8525193e) (w 0x18e02e8795102d 0x3abc2c0841711a9 0x1d24410814b0446 0x18c3d58773100a)) (q (w 0x20e02f812500c7 0x2be3f98d6d193d 0x20c1fd81af16f9 0x20e118805f015e) (w 0x1740be84ab0f1d 0xdbc637874d0ff6 0xbd409280b106d6 0xd641a8878d059e)))) (q (q (q (w 0x8402f80830702 0x6bc1fd405d8006 0x17602f805d0107 0x2df405accf90701) (w 0x16e027805b00ba 0xd5c3c88c1b1675 0x1d3202ec003150e 0x2bc3fa40bf83ca)) (q (w 0x3061708002815f 0xa077c2e30005 0xdd400140fd85ca 0x45e1268002821f) (w 0xa08dc2550005 0x2154001412384a2 0x4be0b58002824f 0xa098c1690005))) (q (q (w 0x58c001413b82ce 0x5061a68002827b 0xa0a6c3490005 0xd44001415182be) (w 0x56e1aa800282af 0xa0afc3530005 0x84122416186ae 0x59601082de82c7)) (q (w 0xa0b3c02105b9 0x91c001416985d2 0x5b6127800282d7 0xa0b7c2eb0005) (w 0xd1c001417185ce 0x6461a5800282eb 0xa0c9c88b0005 0x234c001419f9122))))))) (q (q (q (q (q (q (w 0x69e44680028347 0xa0d4c94f0005 0x1e4400141ab9362 0x6ee3ea80028373) (w 0xa0e0c0210481 0x2af400141c3965e 0x71e0108b48838b 0xa0eac8370005)) (q (w 0x1e2c00141f3909e 0x856735800283f3 0xa10cc5bb0005 0x193c0014229966e) (w 0x8e661380028467 0xa11dc8890005 0x30fc001423d9666 0x9064728002847f))) (q (q (w 0xa121c02106e5 0x243c001424591da 0x92648b8002848f 0xa126c9250005) (w 0x1cac001424f9b62 0x94e496800284a3 0xa12ac9390005 0x3534001425792ae)) (q (w 0x9764a5800284b7 0xa12fc78d0005 0x2624001426992de 0x9b6475800284d7) (w 0xa137ce550005 0x264c00142719b6e 0xa2e4bb80028513 0xa147c9970005)))) (q (q (q (w 0x2674001401d803a 0xa864d18002853b 0xa10bc2170005 0x1bcc00142af8b9e) (w 0xade4748002856b 0xa15cc8930005 0x2a0c00142c38b6a 0xb5675c800285a3)) (q (w 0xa16bc9cb0005 0x844b342d9939e 0xb763d2800285b7 0xa16fca430005) (w 0x259400142e195fe 0xb962f8800285c7 0xa173cb210005 0x11c00142e99172))) (q (q (w 0x1fe03f8002808f 0xa175c7870005 0x27b400142f38612 0xbe601089ae85eb) (w 0xa17fc59d0005 0x2f3c0014309927a 0xde01b8002862f 0xa18fc91d0005)) (q (w 0x2a1c001432b93f2 0xcd62d68002865f 0xa19bc9210005 0x2764001406d80da) (w 0xcee4fe80028673 0xa15ec2bd0005 0x54001433d93fe 0xe601c8002802b))))) (q (q (q (q (w 0xa19fc81b0005 0x363400143418712 0x84610880028687 0xa1a2c60d0005) (w 0x841324003926e 0xc1e010830684cb 0x5721a3c02107f1 0x84079415d8042)) (q (w 0x8601080aa81e7 0x70413082630705 0x20743ca87268157 0x15602a81c084c3) (w 0xb6e3d082db0e3d 0xcec093846505c9 0x160c085834685cb 0x1dcc40288131042))) (q (q (w 0xcc416d43478f56 0x87610e82b30216 0x872159c2bf0989 0x239c0ad421d80b6) (w 0x87402d806e85b7 0x8760b6874e80b7 0xd2604583318012 0x1ad21a5c8d70659)) (q (w 0x3c408c8187175e 0x4fc0a081910696 0x22c103816b0692 0x9846ac8d928233) (w 0x7408c81250b86 0x6bc3f941198c42 0x46431082618fea 0x46602d801d009e)))) (q (q (q (w 0x397c04c8af31499 0x74130808b040e 0x13c02d81190c42 0x1274771404f9bf2) (w 0xb0469184cc80b7 0x43c27e872307e6 0x57a08cc16d0246 0xacc672426191ce)) (q (w 0xd244f088d08693 0x242c32085ae8693 0xd2430987230582 0x64402d844f0bfa) (w 0x5b41308131030a 0x13c15e86c30c4a 0x160c39f43498246 0x98409f83490f42))) (q (q (w 0x5b459e833a8693 0xd2e09183490282 0xd2c09181410661 0x3adc36d43318692) (w 0x113c02d87a10e7e 0x49c12882b31676 0xd240a081750662 0xb62198c12302da)) (q (w 0x55c0b083590bc6 0xd2616a88fa85b3 0x34fc11c85f704b5 0xa6c41e820105ea) (w 0x3f40b787c90b62 0x13c15e862505b2 0x1a4120425b8662 0xd2e4f0824080d3)))))) (q (q (q (q (q (w 0x17612d833100ba 0x75c03385fb0355 0x16c414d8e270402 0xb6407e816f0f92) (w 0x13c15e833100ba 0x339c3fd405d9bf2 0xb7447783408357 0x96e091826b04ba)) (q (w 0x76c01b82070659 0x55c1a4837b0452 0x4c412085750466 0x48c48a825b025e) (w 0xfcc11e874e84b7 0x46627e816d0232 0x203c08c82b70535 0x7fc196423d84b6))) (q (q (w 0x9bc15bc8d10666 0x5ac0b6874f02e2 0x1fea16cc23d04b6 0x82416788b50c8a) (w 0x8f416c81610536 0x33140af420984b6 0xa8c2ba82c10466 0x37e4104c6210412)) (q (w 0x1cfa11ec05d009e 0x1dc0c483331b46 0x81c44f8cdd065a 0x20f40b581410676) (w 0x8f40988df9027e 0x13e027805d04b6 0x13c1518df90709 0x1761ac8156809f)))) (q (q (q (w 0xcec11ec0ef149d 0x7cc473815f02d6 0x96e02781b911de 0x5ac12d800900a1) (w 0x23bc0f988e702be 0x377212dc04f0372 0x96c28083fb041e 0x6e447781f30462)) (q (w 0x37e447341b9809e 0x6e60dc825b82b6 0x18ac2528a971399 0x52c4108e9d05a6) (w 0x1eac5458bb516c6 0xe043b988130fd2 0x83c40b42d980be 0x12942018595085a))) (q (q (w 0x170c4c284371892 0x90a16ecbb50162 0x7242ca859702fa 0xe0416c82dd05ee) (w 0x17c624853900c6 0xb660d68a1480c7 0xbfc11880af00c6 0x18e02788ef0372)) (q (w 0x17c4b482d905b5 0x23bc0dc82ff00c6 0x140c436405f809e 0x1b3436986d90dba) (w 0x36ec10082b312c6 0x10dc473833d04a2 0x26344af805a80c7 0x1eac1c68e3704e6))))) (q (q (q (q (w 0x1dcc40287490fd2 0x16e02f804f00c6 0xfec6ee879b0271 0x48c027805b0a02) (w 0x5f417e8ad480b7 0xe04011838d1bd6 0x37e402fc7f30f42 0x3a642c085971d9a)) (q (w 0x1cfc3fa87df1896 0x8c4091805b0fee 0x1d2202dc25b009e 0x17fc0f3406382aa) (w 0x16fc2e0862b0a26 0x7ca057c3850b26 0xf7c25f413991e6 0x170c02b84a50d4e))) (q (q (w 0x10dc0578a850afe 0x15c158805480af 0x15600f83850202 0x62402a898f0f4d) (w 0x171202ac203030e 0x1d146a980af0aba 0x18c40c788e700aa 0x16c09f804b00c6)) (q (w 0x11a025c04f0b46 0x214c24e83b31336 0x9e43f4405587f6 0x23bc22c813900af) (w 0x12c02a804480c7 0xdc11481328097 0x17c13240558246 0xe141c68ecd0562)))) (q (q (q (w 0x1fd462580231bd6 0x1f7c3f987f70f42 0x1dc0f582148047 0x4e429181890a9a) (w 0x20cc3f9813f0046 0x12c39f8df90fee 0x992011c04f00b6 0x39fc135404b9bd6)) (q (w 0x85c47785f91062 0x16e09188fb0b4a 0x90a02fcdf905d5 0x180417e8ab50ef6) (w 0x84c31580770a76 0x2ca4468855b1152 0x88c4ea89d2815f 0x1f9c3f683810a4a))) (q (q (w 0x1e7c3af87e10fca 0xa8c13380ae82ab 0x55415e83850702 0x88c4ea8808815f) (w 0x1d043a2874d1162 0x8c05787350e5e 0x8e02f804f1b46 0x4040f881650631)) (q (w 0x25840ae89d30d0e 0x1fb41c0822314f6 0x2be3af87e10fca 0x26346f5830b01e5) (w 0x205c40e83e11c6e 0x2662080c77b101a 0x99c0808155893a 0x2be05783850702)))))))) (q (q (q (q (q (q (w 0x2bc3cf81550f5d 0x2bc5cf8ce2815f 0x17c0278da30046 0x83c08580f28047) (w 0x9cc1c682670382 0xe046258deb070a 0x1fbc3b187df0fea 0x8c3d0873f0fe6)) (q (w 0x12a011c05f009e 0x205c40e8bb90a4a 0x1fbc26b404b871a 0x31ac2868181120e) (w 0x11c1d983e11336 0xfec6ee88530d8a 0x17c01180450a02 0x23dc1a24023809e))) (q (q (w 0x13c47781f30272 0x7202fc0230c42 0x37ac05540af84f2 0x741f0820f0956) (w 0xe9a055c08b0036 0x2ae05780ab093a 0x63c05581af0e89 0x2612057c01d0c62)) (q (w 0x2bc35280ab1a56 0x20c28040ab803a 0x1b62041c01d0156 0x11543e640ab9432) (w 0xf7432884dd09a6 0x38dc1c6898d1bd6 0x41405583e11212 0x127431f40af9816)))) (q (q (q (w 0x294014801b015e 0x13c041802910a6 0x1f7a014c05f0046 0x1fcc3f7876300f2) (w 0x188402780290e7e 0x10241a240238046 0xcda014ca0105ea 0x3142fd8409030a)) (q (w 0x134407884cb034e 0x1d4424e851117be 0x8c09d80290276 0x274437e404f8c4a) (w 0xe041ac87d9067a 0x17e3d080230c4a 0x4ec02787f30766 0x24040db404f8046))) (q (q (w 0x4ec014804f032e 0x982027c6250046 0x10240cd8061059e 0x20e473833c80c3) (w 0x338a030c62500c2 0x54409e80af98a6 0x1f645ea86fc81e7 0x17c05681c70db6)) (q (w 0x1fcc3ef87f50766 0x13c0118da30f42 0x184011405f85d6 0x23045ea8c9880c3) (w 0x16ac03080f319ca 0x13e011804f00be 0x13c1c08af70ff5 0xce40e3404f80be))))) (q (q (q (q (w 0x7ec5cd81970ffe 0x93c60e819e80bf 0x17c0274061827e 0x22c086404f8046) (w 0xb5c09d8209003a 0x66a02fc04f0046 0x294045c11d0812 0x5440a2822a81e7)) (q (w 0x179a079c0f3027a 0x1164417854b0c4e 0x1f7c3fa86210a4a 0x95c080c7f30766) (w 0x13c011805f01e6 0x7ec5308b9a80bf 0x8e011804f00be 0x2c52027c09f0d41))) (q (q (w 0x4f409f819f18a6 0x2f5436c405f82a2 0x132a04fc4310df6 0x92a079c4f508c6) (w 0xc22086c2390bee 0xbd4019829b04ea 0x9ac1348739021a 0xce0118123068a)) (q (w 0x42086c16d05c9 0x8647138e5f0436 0x17ec0b04155865e 0x189401986c3021a) (w 0x19e033815482bb 0x5840e8815d099e 0xcc361810d0352 0x17ec130410d8c4a)))) (q (q (q (w 0xcc08680071676 0x5d4527410d8c4a 0x1d1405f874682bb 0x1fb40f287e6817f) (w 0x88466e41658fca 0x1fa20becb2911a2 0x83c39e416582ca 0x329a0c0c7450e8e)) (q (w 0x3f411f41858476 0x27c42978d00831f 0x237415980770316 0x1c8c08681230106) (w 0x20e0b58625031e 0x1d144b1877f00e5 0x69c4f08082834f 0x22943d740838046))) (q (q (w 0x7ac66e41a78e2a 0x6de4f88c6900ee 0x6dc3cf81850f5d 0x20c1188625068e) (w 0x5b4091810d07ea 0x1cf45bb8e98830b 0x6120dcc7470e9a 0x43404181b913c2)) (q (w 0x3892041c1230462 0x186c55a8e2b0efe 0xb040db879f0e2a 0x2b43bf86ca830b) (w 0x1d1c39e8b1d00e6 0x63c39181850e8a 0x20c0b58123021a 0x3402056c6250046)))))) (q (q (q (q (q (w 0x62c0c489f11cf2 0x63e5cb8c6a830b 0x5f403b81850e8a 0xb046628250830b) (w 0x20c05681850546 0x1894086812302d6 0x1c544ed87ae8107 0xb6a056c79f0f52)) (q (w 0x2fc3a440838106 0x4364738156817f 0x616112821f0535 0x21640c383d51c55) (w 0x7067158186836f 0x33140ab85f312a9 0x48c12082a30046 0x1540e041c78106))) (q (q (w 0x24ec1868245005e 0x16c2017c27506f6 0x3f442c8759057e 0x2de4091802f02ae) (w 0x71c17f8d9b0a46 0x4fc09781310482 0xbe09186250106 0x48c31285f90219)) (q (w 0xbe041802f0272 0x7741508e9f1349 0x131c2e840558246 0x48c1208591053a) (w 0x17e466281568383 0x20c12082a30382 0x1894011802f0246 0x341c58982108383)))) (q (q (q (w 0x70402d80550992 0x1d22017c083005e 0x25540db85ff1d9e 0x38ac01e841080ab) (w 0xf642c81870132 0x16e3a689610e19 0x160c01e82a3034d 0x64419d805500b6)) (q (w 0x4bc09f802302d6 0x2f5a01ec0830262 0x255432685f512da 0x43427c812f12b2) (w 0x61c27b8e2a80ab 0x20c09f81a790b2 0xf402a805b0046 0x8c0418625005e))) (q (q (w 0x1d140d28072807b 0xf4041813f034e 0x1dfc056403d8046 0x21640c385831c56) (w 0x1ce5f986c480ab 0x1d143a3873d1b52 0x4fc017803d00aa 0x1ba017c0230106)) (q (w 0x31a2017c02f0c4a 0xf9c40b403d83d6 0x6de0238e1e8107 0x5ac19d82b30e45) (w 0x71e31987448383 0x5946ad80831021 0x776118815a8107 0x217c3508d850d55))))) (q (q (q (q (w 0x65c48080770812 0x4ec019813b00f6 0x47a03dc02f0c4a 0x47e0ca81970812) (w 0x8c03d81a50ea2 0xbc09d86250066 0x102401b81988067 0x7cc0a8803783a6)) (q (w 0x18940178a010052 0x187455240298066 0x35cc0b780df129a 0x254c0e28195023e) (w 0x1ee13d87aa8067 0x47e01788e70389 0x1b04350807314e9 0x4fc01187ff033e))) (q (q (w 0x1ce0178151027a 0x1bc45d584930d41 0x1cc03d86b702df 0x47c0a8813d0052) (w 0x119c325407b805e 0xe14151817d0c26 0x10244d5800b01fa 0x1b0c1c0835902de)) (q (w 0x16ac15e8151027a 0xa408f807b00e6 0x1212014c02f0c4a 0x64c45081d903ae) (w 0x19d40cb840912a6 0xa5406d407b805e 0x9bc09a81a90066 0x2b0c135807b1252)))) (w 0x6540cb80f10812 0x11401780230cea 0x338052 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9334876754598251790471),(2,1805962143481282566),(5,98967590600839),(8,810742502202130478),(10,8523215511754665517102),(12,657604719695413264),(14,131953677172782),(16,2535583481010590713603295122047008),(17,126458871169070),(20,1035934579137298464),(23,1035934579138215982),(25,1035934579138183214),(27,8670992119179875794990),(28,1040426082593824814),(29,1058469619772219438),(30,11207630879),(32,3691819495235917992069664600227854),(33,65289816583988174828748935),(34,12214255649),(35,711648458804830238),(36,1139532211424223265),(37,343043510440676668138320232998773989826566),(38,68009751991583457846370444),(39,69521278065858735802048534),(40,5132043911671826842771677682745459),(41,76473598062698233685508211),(42,4746640986165784625767246482104346),(43,8855491124151857340506),(45,138549068562462),(46,11946770493),(47,8265123217162223272051),(48,716157561896673387),(49,72544035661021595512234030),(51,914324193180475438),(52,66195846811875345084825632),(53,1135035755199684683),(54,8080520681630714650758),(55,10604134433),(56,1040424983082360878),(57,70730646823528106785185838),(60,4243215062696504606751),(62,711647909116117022),(63,139103321907373),(65,5111761502069724860944315521949718),(66,309515234700982517364443725839),(69,824246153319079982),(74,76473450479738443814740082),(76,79724190687278),(77,87420906364974),(78,87420772114478),(79,65892323841652011708325912),(80,86871284777103),(81,8892042296391499513886),(82,126456119214177),(83,8892344060107393712161),(84,15053106169082506641433),(85,981863890114265120),(86,9298212975321400393759),(87,67707889336436792039841824),(88,7718346802),(89,554663029444090200389981913114),(90,138554572144672),(91,96768432128015),(92,247613398103517349160107237410),(93,94018043199622),(95,623994323983120677579142807582),(96,12282405043),(98,87421241876526),(99,2535578530763325079249585648762914),(106,1139532212363747361),(112,1080987615492989040),(113,56628540203033),(115,8043600158138682769478),(116,8892366595144202723375),(117,4697825302),(118,1013396787845799966),(119,12148170899),(121,1013430326977052786),(122,16106512419),(123,626470506329990310133056618610),(124,20605366676720917908702815054700265506),(125,264949393471234821048244518918),(126,12148170866),(128,8634112177570298912864),(130,1053921484756230176),(131,1085491218274721838),(134,11946770464),(135,16980091061),(136,9335133488912391864353),(137,8634085152665811779610),(139,15772000427),(140,42041724006834578765448352922824761390),(141,15771984011),(144,107206074949658),(145,15771983918),(146,138554572169244),(147,873796743262683250),(148,5963280979563838061115823297224710),(149,139104396075105),(150,139104395567159),(151,14698111115),(152,14698111123),(154,1035947771264131094),(155,8486484137797179015201),(156,1058470171877007406),(157,14698143899),(158,10671579275),(160,12013887643),(161,76473450479729094610018351),(162,100615985356846),(164,1139543211641512051),(165,8855491124144945102947),(166,12685041819),(168,10671579283),(170,93468824289326),(171,12617924778),(172,284757342565278252214606102559),(173,12617859226),(174,626470204061466269696270884979),(175,12617924762),(176,11946770586),(177,1342130966025822218),(178,623994323983120710564492034090),(179,1378131176279400466),(180,12282388594),(181,11611234350),(182,11476754478),(183,8486186901323365007415),(184,12282388627),(186,12685041835),(188,517972787932651570),(189,8892344040315849678878),(190,623994626214575591135867158574),(192,70730646931601301017280542),(194,93469830881326),(199,8634058098083167977486),(200,12684976283),(201,10671562899),(206,86871620321313),(207,87421577379930),(209,12416622746),(210,1085491219952844953),(211,557139213525201467246974853146),(213,1135030261064368160),(215,63229502775399),(217,119309226369078),(219,86864505872414),(220,76171182126839188766933022),(221,9335106441476708581423),(222,123155504037921),(224,7158147442550275973166),(225,103366375194771),(226,106665245663386),(227,76170960747895905743429662),(229,76473229073756517844279329),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(234,873801693615439918),(236,873793445264703622),(237,873797843311214726),(238,12617728043),(240,107212785836046),(244,58830785044494),(247,1008889883105959959),(249,1058470171876868142),(252,139103992914035),(254,10847144912192706764806),(255,100616656707630),(259,100616522227758),(261,127004801294382),(262,107212785967135),(266,129203757498414),(270,70730240891560299978448942),(273,1837537374155579424),(277,8486511180838037700742),(278,72540936247717696440295471),(281,100617327837352),(282,2150190460838583491911745569669126),(283,17614360255189675965759039053645365262),(286,626470204061502298493289652339),(287,139100369076378),(288,8080547699380926505006),(289,307039355139001662269479469084),(291,95117487751214),(292,7158183477944901484590),(294,626468389196880210121209200687),(295,87421577379868),(297,1053940179675463727),(298,70729318477786623937232943),(300,1053936882281431087),(302,100616723710066),(303,846776797584769139),(304,11946639392),(309,129204562903086),(310,120960977617055),(312,100616723710103),(315,7674764348711280656520),(318,8892366592952294285512),(320,8855473083357954695190),(324,9335106444225487724591),(325,139104060088490),(327,1053945678844493871),(329,97318256042030),(330,97318255845422),(331,563013181447053338),(332,15503745078),(333,96768433111086),(335,121503753134106),(340,131954481946656),(343,129203958825006),(345,92918464438318),(346,128657558495279),(347,41875570507364788421537971996661563438),(348,8670789457197181001843),(349,97318390079534),(351,97318121644078),(352,132503030800430),(353,8855504637148823732339),(354,76170591758951444411998296),(356,797231703320035375),(357,131953543487535),(360,120410617757855),(362,139103456174248),(365,11409768480),(367,819748601005752435),(368,132506923581613),(369,120409141166239),(371,1139510772894089331),(372,96766755168302),(374,62129319567377),(375,128652524994593),(376,819754100241612915),(377,981888084269580431),(380,16322417255883433553510406),(381,126450682568735),(383,1135039063265132590),(384,53331481591822),(385,1085494517749325969),(386,70727547518295753483837466),(387,1378131176212135954),(391,76473229073769164979773555),(392,8855446061754821632026),(395,139104395952301),(399,1139534412393635886),(404,131957033541800),(405,1058472915756965934),(407,12148097178),(410,15772180526),(413,873792345753042990),(415,84666489430047),(417,873798945037435014),(418,129202952192046),(421,8080547696081384095776),(434,1823976541990764550),(444,116561924391106),(451,2535585956892182111054665594929180),(454,50029926801419),(460,309520374886547457787579154472),(464,563013182923956284),(465,1085494518957285422),(466,132506252288153),(468,309520072802662002024380063776),(470,1139534415615557826),(471,69521499588894111855665174),(476,8560329705973458714759),(478,25840670990362),(486,85218325913674),(489,86871619870750),(491,1139534415279669281),(499,563013182521303071),(502,1058466319626756211),(507,3691274262),(509,1035951070201561121),(514,8634112174264918368306),(515,8264798946442770391071),(516,87420772081710),(522,9335061407675028258841),(530,626470506329990310133056618611),(541,1085460979356147758),(543,1013426478418247825),(544,8892393609601316421777),(553,1080950775141892126),(555,1139543212648243352),(557,138549069316129),(567,279804675381667572573282582534),(575,138553498427496),(576,1139539363686473843),(577,138548129792033),(581,119856431841313),(589,255045874817356898918243418118),(595,76473450479735145682714805),(596,123703447674973),(598,1085491219214647472),(601,1135039055210487839),(602,63227824627743),(605,6107160595),(612,132503030603822),(618,15502893139),(620,123709756260385),(629,117571430568304349263708175),(632,1085458779393286190),(635,1013430325701976209),(638,1139543211574403187),(651,76472860107349846261448720),(652,8301971640721771012122),(656,68009751716821543875256351),(661,1925315),(662,925769),(664,1859767),(665,15705333875),(670,1085491219483205826),(671,1013429226861772953),(682,1085491220020101314),(687,63778587426889),(693,58830448975883),(694,72846082621489861283414185),(696,1135030266030145624),(698,132503030833198),(706,130307229155533),(711,981863890114248736),(717,563013732679770189),(723,1139543212648317146),(728,98968060395688),(729,1139531664017686696),(731,1080994218401956012),(732,130307833176253),(747,9298244509318241558704),(751,8855486580964844765214),(754,63227824627734),(759,16443531378),(771,170160293181962034983775755310433935966214),(776,1080987620392665232),(783,1892466),(784,1499250),(786,15436529779),(796,2353036843423249045777239150813218),(801,810744701494034478),(808,1751918947952836614),(809,68727194927154),(814,255045873156951779398740230154),(815,31738103172507353634668578),(816,15089887040847405711394),(824,8634085152667086880794),(826,87421510311982),(827,3186983),(829,3186987),(832,3186995),(834,1085496718316118062),(836,3691708067332390294966705320280096),(837,1085462629361762350),(845,711649014735487006),(847,14315123789751805820960),(853,1080944184179867760),(861,7717969945),(864,1053922586415644778),(866,58830785044560),(875,3154403342),(879,1139534415480954995),(888,684627416971264024),(896,1013430875457790097),(904,9335137998014946754675),(913,98967590625448),(921,1013431426891710658),(933,8486511180288684195887),(935,8634062599486658658419),(938,70730204047590300332580890),(947,1139534415279964305),(952,1139543211977146562),(954,15101198429),(955,1080963976328511511),(956,8634058098083973283866),(959,1139534413803233425),(961,6912933910),(962,1049465718582886446),(969,797231153564221487),(971,98967590600871),(992,139102985125913),(996,1085466478256726062),(998,58830046847058),(1005,67707889363445742870134839),(1009,9335137998013872963760),(1016,1040428282355720238),(1020,134702188298408),(1027,72846082657523057020125360),(1029,1139534415481421978),(1034,139103322202307),(1043,131951059394592),(1044,62129319977034),(1045,284760062722118820233354772514),(1047,63228831555672),(1050,131951596797985),(1052,30226503176133495952130062),(1053,63779258556504),(1054,7158129427602614665262),(1057,7583686688),(1058,1080983764853334109),(1060,101716235460654),(1061,13086498847),(1065,123155906691105),(1068,819734299166367770),(1074,1139543212648317130),(1076,139104396075040),(1078,747622829058678806),(1079,1134987379708313724),(1080,2109618216107070640640704792248352),(1081,15089887040847741313058),(1084,1085460978416599086),(1085,14765744323),(1086,7158048349614041513999),(1088,9335043393282626437235),(1089,123157516853302),(1091,2028466290540331967985382945153030),(1095,9335115471219240435867),(1099,132505110052889),(1103,96767157788718),(1110,138554169442365),(1112,8633787858466026315806),(1113,70730646661362233630933022),(1114,8634112177563386011744),(1115,1008926169741123611),(1117,1085497268004847784),(1118,87421241925678),(1120,138553499271261),(1123,3154378769),(1125,1080990366620311584),(1126,94018915745931),(1128,76171219020333934464827560),(1135,30239724142623),(1136,1134993975368638494),(1139,1548320),(1143,15436898419),(1146,93469830922286),(1147,129207784038539),(1149,1139543212648317098),(1155,1884195),(1156,15704219683),(1157,9335137998562622144688),(1162,1085468126920122414),(1165,134704335569011),(1167,1085497268072218825),(1169,138553095626845),(1171,30226244885682719197118474),(1172,819742553691848850),(1177,131951059410991),(1178,563012083009585200),(1181,131953543487632),(1183,119856968925274),(1184,1040428280677720110),(1185,87421510361227),(1186,15101264077),(1187,15101173912),(1188,517967289568698394),(1192,8486186851289478258712),(1193,87421510361134),(1194,1139544861244612796),(1198,8389550168),(1199,247615513981974117185715519494),(1200,8388870173),(1201,1080950781651451934),(1209,1013430325702017057),(1210,120409543655457),(1212,1085494517749325870),(1213,131956428636249),(1216,120402764980251),(1219,131953677353057),(1222,6510157856),(1228,563003285842886688),(1237,1085460428459401262),(1238,15101263953),(1244,3691397151),(1245,1085494515199189038),(1246,3691397145),(1247,68727195009084),(1248,1139540462795399282),(1251,9335133493865563725938),(1252,1139540463198052466),(1262,1080943079433035808),(1264,1450016),(1265,132506990542880),(1269,10671538191),(1272,30238717501454),(1274,68727195058267),(1275,50033282244619),(1277,50030933434397),(1281,1135030262003892257),(1285,247615514018863101183751503878),(1287,100615985438855),(1288,3154460689),(1289,87421241843758),(1290,1080990369439793182),(1296,107212987293711),(1299,1139540462862540915),(1309,132506990739537),(1318,6510215200),(1319,76473413581726354863652979),(1320,63228026224662),(1322,100615985512595),(1323,8486322022507198136366),(1324,1139540460714762354),(1327,9335151511563211866289),(1334,648596970684858415),(1337,138550679412790),(1338,58830046847002),(1340,12282019937),(1341,8389042208),(1342,14315123789751940145186),(1344,14905419600110645796898),(1348,819754099772031030),(1349,1135039055345377392),(1364,1058470171877130378),(1370,409845160357371918),(1377,873796744135131270),(1389,100065759912075),(1390,986399379404505203),(1391,8486511180284925698087),(1396,86871082655759),(1397,6912868366),(1399,25840670990358),(1400,463901001410535438),(1403,123153691705405),(1404,1058469622188712090),(1408,62128917135374),(1417,711653962940539014),(1418,63228093358106),(1432,100615985512601),(1437,1053962723422060682),(1447,9298140881440928964640),(1448,2028471242300489109506482273075206),(1452,58829979648014),(1461,9335151511563211866284),(1466,138553566380233),(1470,131951999451169),(1475,626470505739608931382236455027),(1478,8892141388778314014750),(1482,1139544862318485692),(1484,123155503128600),(1485,15033630753),(1489,517972787932479526),(1494,76171219020333935337275560),(1495,15033630809),(1497,131955691233424),(1500,1135035763588563019),(1504,127004197142558),(1509,1080963972637270070),(1512,1139543211977056371),(1514,87421443252359),(1515,1053963273782313164),(1518,1080994218401956011),(1519,8080367511959618453526),(1520,517972787999858726),(1533,7584145446),(1539,76473192180282118280675443),(1541,14630674533),(1545,1139540463198101692),(1546,124806650757288),(1562,7158160953350030573706),(1572,8486484121854327742506),(1577,8265123210014256840797),(1582,100065758928919),(1586,40686628233247),(1587,56629815271455),(1588,3691298847),(1589,6912819214),(1590,1008893184392421391),(1591,138553900974141),(1614,9335137998015349260457),(1615,517973337956999210),(1616,123159932780633),(1619,8633895941007986835498),(1624,284756435760210560451598303238),(1628,1139543212648169648),(1629,132506252443793),(1631,1040451366730063895),(1634,12683968544),(1635,1085497268072161425),(1637,62129319837744),(1646,96768164479022),(1649,6510313504),(1650,138548129570848),(1652,79173226307600),(1653,53331280142350),(1655,819741997224288271),(1657,25840670990361),(1661,123155906756641),(1663,827480),(1667,119857371897991),(1668,9298140877040935911440),(1677,716157013214765191),(1680,139094731194400),(1689,123155503652897),(1691,62129319632943),(1698,131956831289415),(1704,9298244509318174343337),(1706,1008885487811026976),(1710,120407194738827),(1712,1053957773471924312),(1719,123709554401361),(1720,123709018407064),(1725,9298167939320630739004),(1726,657601420891267103),(1729,14026596366),(1731,85219332554843),(1742,62129319976974),(1745,16979337248),(1756,62129655578671),(1758,10201727009),(1763,563012083009683485),(1769,9663946783),(1774,1008926173902356513),(1775,119856968712225),(1776,119852807495711),(1777,119857371365409),(1784,5387097863744825712655),(1788,15033679905),(1791,7583793199),(1794,10604445729),(1797,8486322008206566809616),(1807,10604380193),(1812,96768431890447),(1813,100066162573335),(1814,1085492319867273425),(1817,1053968771272278030),(1818,43985163116575),(1829,25840603840534),(1836,63228026109978),(1839,93469629595694),(1840,14315231909132372639788),(1847,107212048482320),(1848,1013430876933537806),(1870,563003285842821152),(1873,8634058111278113013786),(1877,1053969871657287846),(1887,8855504637149830373548),(1898,1080950779504091151),(1901,1035927980054610002),(1902,14160691222),(1903,15033565217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc01bc03703e5 0xcc09d813d02a2 0x1b146374073805e 0x2964211837f115a) (w 0x7045ee82770546 0x295c4a3889f0322 0x10240118ddf1b7a 0x284c0788135005a)) (q (w 0x54401b804502de 0xcc09d8029027a 0x36f2016c02f00e6 0xa4011802d020e) (w 0x4ec09c402980e6 0x2c540358e58805b 0x1fb44b0871c805f 0x23da01bc02f0067))) (q (q (w 0x9ac12e834311de 0xa4011803b068a 0x35f40c4406b8246 0x4c4097869b10fa) (w 0x4fc01480230076 0x23bc310403b80d6 0x1ac014803b0272 0xa447382488077)) (q (w 0x1882035c02312e6 0x5b403580090e9e 0x1d3a035c03b0052 0x5840b88add00ce) (w 0xa401d806b04ba 0x3040ae816880cf 0x38143bf8dd280d7 0x18840c0838100e7)))) (q (q (q (w 0x8c035815f06b2 0x8c4033803b0052 0x1e4303406b82d6 0x38cc261842b1772) (w 0x11640c1817f0212 0x302c0b289090106 0x8c400e88e700f7 0x5940af84bb0c42)) (q (w 0x20e01486210462 0x36e04084331c65 0x1ee0b284bb00f5 0x1ac3108083038d) (w 0x20e01d802900ce 0x8cc1a182b31a11 0x71c06d8083059e 0x5ac0b6806b0c42))) (q (q (w 0x19c014801d0076 0x8c03981b680d7 0xe0c151829a80e7 0xd6411981ff00e6) (w 0x8c03f815b02c2 0x8ca041c02900d6 0xd0a083c2bf0576 0x41c174829b040e)) (q (w 0x58416780db1a12 0x1ac12e8083038e 0xa400e803b00ce 0x1fc119816080cf) (w 0x192c2e6805280d7 0x26ac01584ff045e 0xc84193890b0ada 0x1f240ba82330686))))) (q (q (q (q (w 0x29c5e882610182 0xa401180670c42 0xcb2015c16d02d6 0xa4c16080110346) (w 0x37c0b882b7052a 0xa43108b3b0e9e 0x2342008c16d02d6 0x14e0b581ff0526)) (q (w 0x1dbc40880790fcd 0x108c2ed85931892 0x2c40be80771c66 0x98416780c10f92) (w 0x5ac01580110302 0x19c31080a70462 0x4601d80290046 0xd641c182a31759))) (q (q (w 0x4448a806b02b6 0x8c03380a70076 0x3afc60940118052 0x6440b5803b0052) (w 0x20ea015c0230022 0x31242c28811092e 0x61a033c5930b6e 0x193200fc189003e)) (q (w 0x4fc02b8067053e 0x17fc014801d0462 0x6440b5803b16d6 0x188401580230022) (w 0x278466e402b8052 0x1ae0c4807700cf 0x4c419d820709b2 0x2fc008813f0046)))) (q (q (q (w 0xec01482310056 0x4941b783a08107 0x59403d801f0096 0x8c409f80bf0106) (w 0xec014801d0022 0x7601486210056 0x13e44aa891b17ad 0x64401d80230262)) (q (w 0x1904403401f8022 0x242c06b83130c2a 0xa4c19187970676 0x1dc03381ff040e) (w 0x2f4400f81810312 0x5ac118813f0076 0x188405381910282 0xa40088023003a))) (q (q (w 0x4fc035805a803f 0x7c0298011014e 0xa401d801d0046 0x740348156803b) (w 0x534527401f8022 0x1cc1c0402b8182 0x44015815706b2 0xa403f803b003a)) (q (w 0xae01486210046 0x7e01184d9003d 0xa8c0e380b70311 0x4409f805d0706) (w 0xec015801f003a 0x7c25981b6803f 0x1dc72f401f8056 0x2384459404b8312)))))) (q (q (q (q (q (w 0x4fc193804a80a7 0xb3c0298011003a 0xa401d802b003e 0x39643298bb880bb) (w 0x17426c805700c6 0x4fc011801f059e 0x1884015803b0022 0x29c086401f8052)) (q (w 0x8e011801d003e 0x3040b887c91079 0xa400e801f0046 0x239c0e140118022) (w 0x254c598833b1b7a 0x7600880290116 0xc9472f401f82c2 0x7c1a180c5013a))) (q (q (w 0x44014808b003a 0x7e182819e803b 0x4f40a8802d028a 0x1884477801d027e) (w 0x13a008c0110052 0x125200ec0f1023a 0x328444184590216 0x12cc0dc402381ce)) (q (w 0xae1f283648053 0x35470287011c3d 0x8c44b98028805b 0x9846fc802d04d6) (w 0xb615189408053 0x58400880290c3d 0xee4dc87a08053 0x142027c7330995)))) (q (q (q (w 0x8f4091817502d6 0x146091817502d6 0x15e0dc89b90159 0x48c0b680510e9e) (w 0x17601482cf0462 0x1740728b3b00ad 0x5b411882cf00a2 0x672028c1230052)) (q (w 0x187c00840578266 0x155c14d405180a2 0xb9c19785b080bb 0x19e02882da80c7) (w 0xb7c05084b3008d 0x144014806302aa 0x37402b406980ce 0x61417882bf01b2))) (q (q (w 0x1a40ef87f11092 0x144014801100ce 0x15c2014c0110c3e 0xb046a840519942) (w 0x19e091821c80af 0xee2034c0ad0e69 0x42c436406b8ad2 0x1ee671873e80e7)) (q (w 0x1ea03fcca70f3d 0x1ac1d6807f00e6 0x134419d85930416 0x1fe42d980ef0c92) (w 0x441d181190e46 0x14cc0b582310052 0x1ce13081750246 0x1a418d810b00b5))))) (q (q (q (q (w 0x15c39180ef00ce 0x4413082cf00e6 0x15e091816b0052 0x15c033c0a71bf1) (w 0x18c0b040578052 0xcbc34285b080c7 0x4401489bb04d6 0x138c31e406980ae)) (q (w 0x1cf43a688e10e1a 0x1fe02b816080e7 0xcbc3e487850bad 0x15c4dd806302b6) (w 0xa4034807f0022 0xc42014c0110c3e 0xb41c24057834e 0x4c419d805712c6))) (q (q (w 0xb6014813f0022 0x4fc01687550ef1 0x37e2016c1230052 0xf5c33840698902) (w 0x42c0d685e5092e 0x1a609f80690ef2 0x1a44ba84b30ef1 0xa409f802d008a)) (q (w 0x216402d402d8246 0xe8c3918b8700b7 0xcec105806b09e2 0x5ac09f80110262) (w 0x48c29980290322 0x25243d0406b805a 0x61c0858cbf0e2a 0x48c008813f00aa)))) (q (q (q (w 0x4fc3bc806b0052 0x19c03581230052 0xb6008861f005a 0x4c401681d10219) (w 0x97a02ac029025e 0x904151893b198a 0x44016832b0052 0x2c4c157405580aa)) (q (w 0x852035c7f1057e 0x20e179807f8aae 0x1ac02a813905aa 0x1ae0088029005a) (w 0xd6403985570095 0xb402a8139027e 0x20c03580110052 0x15409c802d0022))) (q (q (w 0xa402a8d070052 0x10643e80408097 0x26402b85df1d55 0x1041058e5f006a) (w 0x4c409782410546 0xb4014813f0022 0x4fc3aa40418096 0x1de402580410052)) (q (w 0xa409f804b0082 0x12e5ba8d708083 0x23ec2d2828b1829 0x13242ba805b00ab) (w 0x26ec014813f0482 0x15e008802d0082 0xb402b805d0271 0x2c5202dc0110052))))))) (q (q (q (q (q (q (w 0x1fa028c0511182 0x4e402d84c91626 0x104008802900ae 0x15e01480571a0e) (w 0x16e0ea810f0c85 0x176016834b0051 0x26ec17389e100b5 0x106008802d0082)) (q (w 0x15c014813f006d 0x732020c04100ba 0x378c10a8131025e 0x148c0c689f500ee) (w 0x11c17f845b0216 0x381470f877f0656 0xa409f80111bf2 0x21f202bc041008a))) (q (q (w 0x378c0c68131025e 0x116c02382970216 0x1a409f8e1f024a 0x214c1138328808f) (w 0x397c01a80991d56 0x11c004820b107a 0xb4014801100ae 0x1040338041008a)) (q (w 0x4431180110c3e 0x5600a861e8053 0xb6014801102d6 0xd63fd8af71af5) (w 0x36f2020c02d05b5 0x254c33a81d90326 0xb403880390082 0x4430f80290022)))) (q (q (q (w 0x5ac03881d8805b 0xa40a8813d0022 0xa4008802d002a 0xa604d8246802b) (w 0x4600886230029 0xc1c2f440159196 0x3ec00286050d06 0xff43288e60800b)) (q (w 0xa4464f858103ee 0x18b41e580c6805b 0x42020c3810c56 0x100c5a8404791be) (w 0xbe417b89bf0c76 0x9c5d1405781a6 0x6242b5805703ee 0x15e2af85e90316))) (q (q (w 0x223a02dc6010081 0x23ec2d288650322 0x3e45d1405d8b4e 0x1a6421801080cf) (w 0x1c6023806b8e92 0x1b2c7158da30145 0x1c40238011118e 0xc6c167828e80e7)) (q (w 0x4b41c0835900e6 0x1e82038c0710022 0x62c62e877f1b46 0x1cd400888c70da6) (w 0x1a43d5407380e2 0x1c4677807280ff 0x1ac43480718022 0x2bbc0084073808e))))) (q (q (q (q (w 0x1f8c0878a888107 0x7e44f08c9d1972 0x1cc312807100fe 0xe14153805a80e3) (w 0x1ac2de87410e5e 0x151400880470e9a 0xa4202dc0710c4a 0x2ad438a407381f6)) (q (w 0x29ec4c686388117 0x15141c286011106 0x16f400887af0ea6 0x231c36940998f42) (w 0x31740d280988137 0x1e7a04cc01115de 0x1fe03f80990116 0x1fa045ca7b10e5))) (q (q (w 0x1cd4312801119de 0x188c02dc07100b6 0x1fe1b3838080e3 0x1fdc4bd81591025) (w 0x4407a8843100a 0x351411b409980e2 0x210c402881300f2 0x24457783bd0192)) (q (w 0x1c42b9801101ea 0x33cc383406b80d6 0x179a04ec0110efe 0x2a2c410805780ae) (w 0x52c4098827013a 0x1dcc76a88190c46 0xc5404c8069100a 0x114c035801100b6)))) (q (q (q (w 0x22c054406b8022 0x19dc0fe80728117 0x4a2039c2a714fa 0x2a0453e83650cee) (w 0x17a204cc6d7054e 0x59c63282910af2 0x1cc3408027004a 0x58c148402794fa)) (q (w 0x19ec000802500e7 0xa940648a7d0132 0x24436b80268003 0x3440678652804b) (w 0x9e0c3818b010a 0x21606580cd0bd5 0x109411882a30519 0x169c00888fb00ba))) (q (q (w 0x181430180b88133 0x4240818234813b 0xecc57783bd00f2 0x26440b880d0ef6) (w 0x15cc00888ef0122 0x28e119823e8143 0x28603880a100d5 0x294053c0070e9d)) (q (w 0x2a61de813f0512 0x197407d83b71745 0x1fc15282a7005a 0x22d438f83850ad6) (w 0x2a43f787f50fe6 0xef406480910dae 0x27420240a995de 0x6ec16780b1070a)))))) (q (q (q (q (q (w 0x294180898d000e 0xef409f80910dae 0x2a61de80a9116e 0x2b7423c83db1ce1) (w 0x2f4440584f9180e 0x1f944fd8724815b 0x1e428b893e816f 0x2e600880910dae)) (q (w 0x319c084802b0fcd 0x2e43028a8100f2 0x24436b88c7070a 0x4457783bd0192) (w 0x2a405680b71816 0xef409f80910512 0x12015c0110b7a 0xb41418ba3076e))) (q (q (w 0x149415282a70ad6 0x205c406881d070a 0xef436b80c90056 0x16f418a809115de) (w 0xa1c03340058022 0x284002402b850a 0x16038806b00b6 0x1ff41c28a7b0001)) (q (w 0xecc11b40018dae 0xef404886d70192 0x19ec039402d95de 0xe141528a7d0cba) (w 0xedc17c40678dae 0x14dc29a80b10a96 0x29ec016838d00ce 0xef436b80c90002)))) (q (q (q (w 0x4418a809115de 0x151c31440018ae6 0x59c32985e90912 0x29f402c86810522) (w 0x29ec0c4838500ce 0xe12013c027010a 0x3243fe8811004a 0x15a012caef077a)) (q (w 0x180436b80270a4a 0x15ac0fb82f8804f 0x14d440080b117c2 0x29ec01280270a6e) (w 0xef436b80c90c02 0x14000809115de 0x16c18a801100e2 0xb1c0518b8c8003))) (q (q (w 0x169c04c842515d2 0x44000805b00ba 0x1ac03888ef05c2 0x112444b86ec800b) (w 0x1984111873f02f6 0xa9415582a70d96 0x29ec1c287410e5e 0x4403580050e9a)) (q (w 0x13e403d40058002 0x179c2278bd709a2 0x272012c7451162 0x1bb2013c98d0602) (w 0x1cfc3bf84f90f82 0x1cbc15586cb004e 0x1ac27e80250e82 0x440008071000a))))) (q (q (q (q (w 0x1d14002818f070a 0xe12012c00100e2 0x1cbc3a680250056 0x4400287470e82) (w 0x9600080710e8a 0x34c0b386810d3d 0x180453d80530bce 0x1445880250c62)) (q (w 0x1cbc3a080710e8a 0x16c18a80110002 0x14e46dc88048003 0x38435540058a6e) (w 0x436f8e04804b 0x12642cd8926804f 0x180472584bb02a6 0x249c21388388057))) (q (q (w 0x24424a89f70932 0x1dec22c8a510976 0x37e2016c7ed1042 0xdfa013c001004e) (w 0x492029c2ad067e 0x15e00081a1004e 0x7b414682630485 0x31a41568dff05a6)) (q (w 0xf5c3fb8c6d0076 0x6840d680450c62 0x377201dc00501ea 0x3d40118b7d0056) (w 0x179424b803b005a 0x8e022810b000a 0xae00880530fd1 0x181c25e8d6f0839)))) (q (q (q (w 0x12ec24a83c3076a 0x392c09f802b08b2 0x4400280f50122 0x8c08585e5092e) (w 0x1424b803b005a 0x11408580570bca 0x1600885450002 0x12840f680c7070d)) (q (w 0x12d423f8c690932 0x16f42a28a030fde 0x42c1fb81a1035a 0x12e40138973008a) (w 0x1600880050002 0x282c41c83ff0979 0x302c24c83b5124e 0x29440a78153092a))) (q (q (w 0x146f0818d08b2 0x42c008809107ee 0x188c3128001008a 0x38143bf8124800b) (w 0x8e00081a11ba6 0x3772013c9750001 0xae60583fb00f2 0x4401380f50046)) (q (w 0x3812011c001000a 0x40118df9034a 0x1b5c290802a8047 0x8c6f08e350846) (w 0x1417d83b30122 0x2002c0010022 0x3b470f40239bf2 0x1400080231c0a)))))))) (q (q (q (q (q (q (q (w 0x160e782de8003 0x65c0ca803114d9 0x65c049824c8047 0x2b0c0cd40278022) (w 0x962015c01114da 0x94c16f82f103c6 0x440158252805b 0x250c0c980048057)) (q (w 0x65c0188edf1736 0x17a01dc001032a 0x4ec76f8b9b17aa 0xa944bd882a80a7) (w 0x1fdc2a2898d070a 0x4442188cb0ee6 0x1a44c387f680af 0xd640ee405980ae))) (q (q (w 0x24cc03b89dd051a 0x16408e819b1a36 0x16602b80010022 0x32c202dc6230455) (w 0x1dcc3fb87e9108a 0x4ec09f8069100a 0x4f40a8805b0036 0x6e000805700b2)) (q (w 0x400d80530075 0x15c5988b9a80af 0x6e00d800100a6 0x15e00082b90009) (w 0x416f88cd0009 0xd6407282e2800b 0x1444268838104da 0x40028193175e)))) (q (q (q (w 0x16409582c480b3 0x140c9801b175e 0xc0c2d940598002 0xac21184d1062e) (w 0x145428882c504a6 0x2ebc0078059056a 0x400281930036 0x113c136402b8022)) (q (w 0x189202cc4d11db6 0x1aec37e402b8056 0x140c9802b0f42 0x129c00540058002) (w 0xee2005c2c7198e 0xb242e9844b040a 0x1094312800b0286 0xfac08b801b0022))) (q (q (w 0xb7c56e85870b12 0x2ebc5ef400b8012 0x8c68d8bd501e2 0x140008011000e) (w 0x154c51d8a4c8057 0x19e00d85a70b4a 0x8a035cbaf0589 0x8e003806b17aa)) (q (w 0x8c2d3806711dd 0x6c00080110056 0x1c008802d000a 0x1b6a011c0050012) (w 0x25744638baf17aa 0x8c008800b0ff6 0x1f6a005c001000a 0x284436d8bd5175e))))) (q (q (q (q (w 0x4416f82310016 0x1e8400280090002 0x1c004802d0046 0x16a002c011000a) (w 0x31ac370400b94aa 0xf6c03b862319d6 0x47468d8add0336 0x41f6800b0012)) (q (w 0x2cc45a74009800a 0xae53c80048047 0x8c033c5310b4d 0x24015811d1a36) (w 0x26002801b0002 0x2e00083ed0015 0x2c08e8d1b1aa9 0x1400080090022))) (q (q (w 0x2c03380348017 0x26002801b0012 0xad43a788e700d9 0x400882b5014e) (w 0x402005c009000a 0x1b62011c623014a 0x41421886e102f2 0xb3c03b8e330202)) (q (w 0x47468d82530336 0x443118023000e 0x14004800b0002 0x17453a86c0800b) (w 0x74c629896110de 0x4f409f819f049e 0x6a003c13b02a2 0x4ec09f805110d2)))) (q (q (q (w 0x1f6a004c001000a 0x44a005cbaf1b46 0x22042688b150156 0x2f541c08359051e) (w 0xdc751812d0016 0x4ec0a8813f0022 0x400d8005000e 0x4ec02f40078012)) (q (w 0x2c5424f809e8017 0x8e08985130a22 0x25c01f82c70179 0x293421185090b1e) (w 0x964001814900ea 0x13443388923062e 0x1c004800b0046 0x4f409f801b0022))) (q (q (w 0xe00080050276 0x24c0de40058076 0x2603282de800f 0x2954598800700b5) (w 0x6540cb8031000a 0x402980010006 0x2401640038006 0x247c165804c800b)) (q (w 0x582003c62503be 0x6ca004c343186a 0x3c43b384970bca 0x2e0008003032a) (w 0x2600089430011 0x9c200dc1cf02c1 0x33a437440238236 0x12015c8c70702)))))) (q (q (q (q (q (w 0x64c0ca811500ae 0x440008b31032e 0x1e7c35d86fa805b 0xc4004800a806b) (w 0x2e0008195032e 0xdec2c38445000d 0x2be4267804f00ea 0x58408b81c50022)) (q (w 0x37c00189431586 0x65c01880091252 0x2c0168001032a 0x94156828c800f) (w 0x96224804a8013 0x8c400580070012 0xb403b801102c2 0xc400189431586))) (q (q (w 0x94c0008195032e 0xc400889431586 0x1e0008195032e 0x4453680230571) (w 0x1c0ca81970062 0x9c456d40098002 0x6540188a6d00ca 0x440008197000e)) (q (w 0x2c59880048017 0xc40088a6d001e 0x1c0008195032e 0xdec0ab40058012) (w 0x7440ec81cf03b6 0x40028151027a 0x74c0e78aa8800f 0x4ec0a88009827a)))) (q (q (q (w 0xd2005c001000a 0x4ec3b3849714a2 0x6640788a0f000a 0x3e0008003012e) (w 0x8e42180250169 0x4ec008800b001e 0x2e0008003000a 0x4f412781b10de1)) (q (w 0x5dc1bf402d82a2 0x20d40928b15055a 0xb40078ddf004a 0x4fc00180110016) (w 0x2e00080050276 0x640ab82ab1989 0x4f400881d1039e 0x3e000800502a2))) (q (q (w 0xc0088711104d 0xaa00cc00b1b7a 0x2c00c80319b7a 0xbc6ef400b8022) (w 0x1b04030886e8033 0x289a01bc151027a 0x2c542688cbb0586 0x7a01ac947006a)) (q (w 0x4fc3b38035141e 0x1409d8151027a 0x7e00080030016 0x4ec09f80190045) (w 0x140018011003e 0x1f02005c00b0002 0x4fc36386d9053e 0x231c00080050276))))) (q (q (q (q (w 0xc40058dbd0022 0x1132005c0110016 0x147c0078bb30086 0xc3c0e58771128a) (w 0x2c00281510efe 0x2c52007c0030002 0xac241848b0952 0x44007800717aa)) (q (w 0x2c002813b027e 0x14fa003c0030002 0x3e001877117a2 0x1474513840f0c21) (w 0x4441380490a36 0x2c00780030efe 0xac017848a8007 0x4ec09f803717aa))) (q (q (w 0x4400580070006 0x22000c001000a 0x431040038276 0x1e000861e800b) (w 0x1d2476a89f10f55 0x2bbc690873e8013 0x4467d8e2b175e 0x3e57784528017)) (q (w 0x1dc200cc00100dd 0x38ac00c800f08ae 0x431080110016 0x1bd404587ae8017) (w 0x1c52007c7a30f42 0x1e7a00fc7af12c2 0x2bba011c71513f6 0x82017c01118ba)))) (q (q (q (w 0x7d4018c385054a 0x1cd43a280358e9a 0x4017872f0e82 0x2e00380110016) (w 0x2a017ce2b0105 0x4310800100de 0x4037802e8017 0xb3c76e8d60805f)) (q (w 0x1cd471583d3137a 0x2c000802f0dda 0x52005c0010c42 0x430f874b1a66) (w 0xc43fd40158022 0x1d8c3f787a115be 0x82017c0010022 0x86381836d03ea))) (q (q (w 0x407b8b9b13c1 0xee005813b002a 0x4437e80e30fe5 0x2e545cd88e6807f) (w 0x10e00085a70bde 0xfc69980590a21 0xfe0058007175e 0x1143a9800f0709)) (q (w 0x3e008803b007e 0xbf4483865f102d 0xa941ff84770c6e 0x2934316862f19c6) (w 0x441c08385005e 0x7bc0df83ae805f 0x2ebc021802f1732 0x3c0088015000e))))))) (q (q (q (q (q (q (w 0x1bd420a802e801f 0x2ebc003800f008a 0xc646d18ade801f 0xe041ac828f059e) (w 0x44000861f025a 0xec30f802e8077 0x368c017403b8002 0x2e6c01d87a10c3e)) (q (w 0x400a8baf001e 0x210c3bb8280801f 0x1d9c3c940158022 0x115c09680551176) (w 0x400885a5012a 0xc740fa8c6e805f 0xee00880ff0702 0x1bbc38580210701))) (q (q (w 0x54017803b0dfe 0x3c00080110c3e 0x6c469b87248043 0xee00880ff0502) (w 0xec3838d370e05 0x31c1bf403b8022 0x205c074862f078a 0x7d425180eb19fe)) (q (w 0xc6c0e4831d03da 0x16f4008800f01fe 0x25c016403f8076 0x3c40ca81991b7a) (w 0xfc38181f5063a 0x8430f803b005e 0x3c00580010022 0x1eac29e88968043)))) (q (q (q (w 0x4409d80f31086 0xb600086f5008a 0x278a017c04500d1 0x16942d389c91c5a) (w 0xb401787ab003e 0x2c0008021008a 0x4ec494401f801e 0x44005801f056a)) (q (w 0x22b46c381c48043 0x187c00a402d86b2 0x9fc06140158002 0xd645b5864914be) (w 0xab4316837f0bfe 0x4441bc849707b2 0x36f44a3843f0ece 0x7c0078001138e))) (q (q (w 0x1cb2017c0150022 0x35c40bb8423126a 0x377c5ba88ad005a 0x20d400882ad1bfe) (w 0x3c0058015005e 0x254200ac021003e 0xb3c18d831901fe 0xbe008812d051e)) (q (w 0x1b1426884eb14f9 0xf843e0807f18d6 0x1bd438a879f0f4e 0xbc3a987a30f52) (w 0x7c1c2838106b2 0x430f80210022 0x1344016403b802a 0xe04019802b1976))))) (q (q (q (q (w 0x84008801f0076 0x2e005800f002a 0xbc2ad85b90ba9 0x36f43178cbb0892) (w 0x430f8771092e 0x11400f800f002a 0x946de401f8016 0x8400a800b003e)) (q (w 0xc2005c005001e 0x400887410e5e 0x11c50a400f8e6a 0x2f2c6654015800e) (w 0x1e843d587a7055a 0x560038011002a 0x1d043a288690069 0x4400080470e5e))) (q (q (w 0x1b4a00fc007002a 0x4415182ab0882 0x42d289c1070a 0x8434487ae8043) (w 0x1e8444187a70766 0x1c25c8001003e 0x560008621002a 0x1403480090021)) (q (w 0x21c200fc8690013 0xe141808627054e 0x1ebc74e83a91332 0x1e8c3d0879f19de) (w 0x15cc00880470ea6 0x7c00485bd002a 0x1d340fa800e8013 0x2439a8bc10e8a)))) (q (q (q (w 0x140008011003e 0x13dc57489f08013 0x26a00ac0110016 0x2c008801509ee) (w 0x11c01140158012 0x1f200ac0150022 0x54004800b0efe 0xc43a640098022)) (q (w 0x2f043a281f50012 0x5439787410e6a 0x431080010022 0x7a2004c00100de) (w 0x26041de401599de 0x44677851118d6 0x220c00387a70f42 0x543d3401f808e))) (q (q (w 0x4402387a90f3e 0x5600f80070012 0xa9402086350731 0x210c0f681f50506) (w 0x1d3400783850702 0x1cd400887410e5e 0x368c004c0090e8e 0x6400280150e7e)) (q (w 0x44023809a800b 0x1f4002800b0efe 0x1400580110efe 0xe040238a72800b) (w 0x1bc0028009000a 0x1600086210002 0x2601b894304a9 0x2c000801117aa)))))) (q (q (q (q (q (w 0x250c093801a801f 0x2f5400080158006 0x95200cc00b0326 0x4008813b1aba) (w 0x29d200dc00b17aa 0x67c360801f98a6 0x2f54013813f027a 0x1400d800b0326)) (q (w 0x400880190012 0x26002800b17aa 0x440048da31aa9 0xdbc672871e8037) (w 0x2400d81ab0702 0xa004c0091dbe 0x64c0cc8197022a 0x12c42aa40038016))) (q (q (w 0x6e1d28771075a 0x2400880071196 0x6401540218016 0x6601080050022) (w 0x4400c800f0055 0x1b8200cc021000a 0x863728e0b17f6 0x6d439482ed0e49)) (q (w 0x2c3bf80218042 0x640048011000e 0x6e00580090036 0x45ea8015001d) (w 0x82007c00b0326 0x6c0078011000e 0x12b2003c0050032 0x4415180e91b06)))) (q (q (q (w 0xdfc5788c6e802b 0x1140018077002a 0x1c30f80190036 0x400880050012) (w 0x147413e853e8007 0xbbc09b84230a3e 0x69430f83a50006 0x400d800f000e)) (q (w 0x6400580050012 0x34000c0010c42 0x161c980008007 0x2003c0130001) (w 0xe440004009802e 0x363ad80008017 0x2ea007c7cb0001 0x4600380030012))) (q (q (w 0x4fc31181210f39 0x2c000873b099e 0x1c6c0004013800a 0x1cec085818d028e) (w 0x288414c80010f8a 0x124200ac0010026 0x249c44387cd08e6 0x54c2158427076a)) (q (w 0xf840c68b590842 0x3c00684bb0216 0x1dc01e8e5e802f 0x188c3e9879d002e) (w 0x4c3e28015066a 0xc00086ab0e76 0x4e00480070022 0x2c0200ac52b0001))))) (q (q (q (q (w 0x400a87d307c2 0x6e15480008033 0x134453a81731bfd 0xb443e2851d0e36) (w 0x6c00580050002 0x643e38b590846 0x1f1400a87d30d56 0xc004801305a2)) (q (w 0x1c00580050002 0x6e62985128033 0x860cb813f0165 0x1304270852d12bd) (w 0x1c6c0cb813f0986 0x543e983e10d56 0x1dc00982d10f8a 0x3c00c808f0112))) (q (q (w 0x140008003001a 0x6600580070012 0x1f1c58080770041 0x543e983e10d56) (w 0x1c00982d10f8a 0x1400080090006 0xe430f40218016 0xc7c16640238052)) (q (w 0xa8c49a87dd0c3e 0x2d6403b8e2911ea 0x840118e6f0866 0x1f1400a87d30032) (w 0x4355801305a2 0x1400580030022 0x210a009c009000e 0x439d86ab1096)))) (q (q (q (w 0x660048003000e 0x21ec26884070a25 0x1c00480030f8e 0x1b143e240218002) (w 0x1aac3e3842f0042 0x1f4c39d80130fa2 0x1c0008019066a 0x371a010c0090006)) (q (w 0x21ec38d87dd09a2 0x419a87d3102a 0x1b1423784948047 0x21c046810b0766) (w 0x1f1419a87d3002e 0x34007873b0046 0x6bc31040178002 0x1f4c01080170f3a))) (q (q (w 0x1f443558019066a 0x1c00480010026 0xb4400d40178006 0x1aac00b87c7085e) (w 0x40048003000e 0x126a00cc00b000a 0x1dc047819901e2 0x1aac3e380191b3a)) (q (w 0xb443e280130fa2 0x4007800d002e 0xc003800b000a 0x8b43e8400d8012) (w 0xc00380090026 0x26b4575400f8002 0x74417849713d6 0x34007879d0c42))))))))) (q (q (q (q (w 0xb443e280130fa2 0x140048007002e 0x1e0a006c00b0002 0x254c078813f0a32) (w 0x10cc3e38e6f117a 0xf8436288290846 0x1f1400683350fa6 0x4c3e8801705a2)) (q (w 0x2400080030d56 0x36002800b000e 0x1dc04088791cdd 0x440018001001a) (w 0x1cec10684ce801f 0x4e00580050002 0x187c725813f05bd 0x1f44311879d0216))) (q (q (w 0x4c3e283e118d6 0x1cec00a87d31442 0x4e00080110012 0x1400081e1099d) (w 0x4fc03140178016 0x187c1f38e590fba 0x108c3e889790c46 0x1f141f08b5918d6)) (q (w 0x1cec009800f002e 0x4400680150fa6 0xb44057400f8002 0x1c00087c7001e) (w 0x2c00280090006 0x142c26a87cc8027 0x2d6463587d10026 0x3c16887c507c2)))) (q (q (q (w 0x143e380150fa6 0x7a009c00b0002 0x4c03b8197027e 0x1f4c00782d10f8a) (w 0x240018007002a 0x4e00580050002 0x187c22c87750f99 0x2d642118c6b0fa2)) (q (w 0x3c16887c507c2 0x400980150fa6 0xf3200bc00b000a 0x37c465d819709a2) (w 0xf84009801700ee 0x1f4c00782d10f8a 0xc003800d002a 0x2c00280010012))) (q (q (w 0x4fc72c80fc800f 0xe0c1ac815502ae 0xa8c3cb871b036a 0x38a434588f51cbe) (w 0x10ec737801700ee 0xb443e283e1000e 0x3400a87d3001e 0x2c00180010022)) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h39 h43 h55 h59 h60 h61 h78 h80 h95 h96 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u107 := (R u43 Z2170 43)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3343 u209 209)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577052 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4143,(R u1 Z8 1),(R u1 Z8 1)⟩,Z949,(R u34 Z1917 34),(R u60 Z2966 60)⟩,⟨(R u39 Z309 39),Z1129,(R u98 Z2157 98),Z3553⟩,⟨Z524,(R u82 Z1319 82),Z2369,Z3933⟩,⟨Z726,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4018⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4164,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R u127 (R u123 Z3057 123) 127)⟩,⟨(R Z348 u103 103),(R (R Z1181 u95 95) u119 119),(R u60 (R u43 Z2231 43) 60),Z3704⟩,⟨(R Z564 u107 107),(R u123 Z1371 123),(R (R Z2487 u80 80) u128 128),(R Z3953 u78 78)⟩,⟨(R u32 Z780 32),(R u98 Z1735 98),Z2778,Z4041⟩⟩,⟨⟨Z174,Z1044,Z2053,Z3220⟩,⟨(R Z404 u80 80),Z1215,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3854⟩,⟨Z619,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u98 (R u82 Z2586 82) 98),Z3973⟩,⟨(R u32 Z797 32),(R u34 Z1800 34),Z2875,Z4062⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1077 18),Z2089,Z3328⟩,⟨(R u65 Z449 65),Z1262,Z2338,Z3912⟩,⟨Z657,(R u32 Z1504 32),(R u60 Z2656 60),Z3998⟩,⟨(R u82 Z909 82),(R u39 Z1866 39),Z2912,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u98 Z1937 98),(R u60 Z2977 60)⟩,⟨(R u39 Z316 39),Z1141,(R u43 Z2174 43),Z3602⟩,⟨(R u43 Z530 43),(R u82 Z1328 82),Z2446,Z3937⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),Z2745,Z4025⟩⟩,⟨⟨(R Z113 u131 131),(R u82 Z1010 82),(R u39 Z2016 39),(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188)⟩,⟨Z361,Z1189,(R u60 Z2239 60),Z3756⟩,⟨Z599,(R u123 Z1383 123),Z2512,(R Z3957 u78 78)⟩,⟨(R u32 Z785 32),(R u98 Z1740 98),Z2783,Z4045⟩⟩,⟨⟨Z187,Z1053,Z2057,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z417 1),(R Z1229 u96 96),(R (R Z2323 u111 111) u125 125),(R Z3896 u78 78)⟩,⟨Z625,Z1479,Z2610,Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4088⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1088 18),(R Z2114 u107 107),Z3445⟩,⟨Z478,Z1274,Z2343,Z3917⟩,⟨Z663,(R u32 Z1513 32),Z2679,Z4003⟩,⟨(R u82 (R Z916 u66 66) 82),Z1877,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4153,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R u98 Z1944 98),Z2997⟩,⟨(R u39 Z320 39),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3635⟩,⟨Z539,(R u82 Z1334 82),(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z3942 u78 78)⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 (R u65 Z1692 65) 98),(R (R Z2752 u119 119) u125 125),Z4029⟩⟩,⟨⟨(R u65 Z125 65),Z1023,(R u39 Z2020 39),Z3177⟩,⟨Z372,(R u32 Z1197 32),Z2262,Z3794⟩,⟨Z611,Z1428,Z2538,Z3962⟩,⟨(R u32 Z789 32),(R u43 (R u39 Z1751 39) 43),Z2794,Z4052⟩⟩,⟨⟨Z194,Z1064,(R u43 Z2065 43),Z3317⟩,⟨(R u1 Z424 1),Z1236,Z2329,Z3900⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),Z2901,Z4092⟩⟩,⟨⟨Z276,(R u82 Z1107 82),(R u34 Z2125 34),Z3493⟩,⟨Z512,Z1285,Z2351,Z3921⟩,⟨(R Z669 u78 78),Z1519,(R Z2699 u124 124),Z4008⟩,⟨Z926,(R Z1900 u103 103),(R u123 Z2941 123),Z4134⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4158,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z983 18),(R u39 Z1971 39),(R Z3013 u124 124)⟩,⟨Z332,Z1167,(R u60 (R u43 Z2226 43) 60),Z3665⟩,⟨Z546,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R Z2483 u80 80) u111 111),(R Z3947 u78 78)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2762,Z4034⟩⟩,⟨⟨(R u65 Z129 65),Z1037,Z2031,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z400 u80 80),Z1205,Z2276,Z3816⟩,⟨Z615,Z1453,(R u34 (R u18 Z2560 18) 34),Z3967⟩,⟨(R u32 Z793 32),Z1782,Z2804,Z4058⟩⟩,⟨⟨(R u1 Z211 1),Z1072,(R u43 Z2076 43),Z3323⟩,⟨(R u65 Z440 65),Z1248,Z2333,Z3908⟩,⟨Z638,Z1500,(R Z2643 u119 119),Z3986⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),(R Z2908 u119 119),Z4097⟩⟩,⟨⟨Z302,(R u82 Z1115 82),(R u98 Z2145 98),Z3500⟩,⟨Z518,(R u18 Z1297 18),Z2358,Z3927⟩,⟨(R Z695 u142 142),(R (R Z1547 u78 78) u96 96),Z2719,Z4012⟩,⟨Z937,(R u34 Z1906 34),(R u123 Z2953 123),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4144,(R u1 Z9 1),(R u1 Z9 1)⟩,Z950,(R u34 Z1922 34),(R u60 Z2968 60)⟩,⟨(R u39 Z310 39),Z1130,(R u98 Z2160 98),Z3559⟩,⟨(R u43 Z525 43),(R u82 Z1322 82),(R Z2377 u78 78),Z3934⟩,⟨Z729,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2732,Z4020⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4166,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1007 82),Z2011,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R Z349 u103 103),Z1182,(R u60 (R u43 Z2233 43) 60),Z3706⟩,⟨Z565,(R u123 Z1376 123),Z2488,(R Z3954 u78 78)⟩,⟨Z781,(R u98 Z1736 98),Z2779,Z4042⟩⟩,⟨⟨Z176,Z1046,Z2054,Z3222⟩,⟨(R Z405 u80 80),Z1218,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3866⟩,⟨Z620,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u98 (R u82 Z2587 82) 98),Z3974⟩,⟨Z830,(R u34 Z1801 34),Z2878,Z4064⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1081 18),Z2096,Z3372⟩,⟨(R u65 Z450 65),Z1267,Z2339,Z3913⟩,⟨Z658,Z1507,(R u60 Z2664 60),Z3999⟩,⟨(R u82 Z910 82),(R u39 Z1867 39),Z2920,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R u98 Z1938 98),(R u60 Z2978 60)⟩,⟨Z317,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u43 Z2179 43),Z3613⟩,⟨(R u43 Z531 43),(R u82 Z1329 82),Z2450,Z3939⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z4026⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1011 82),(R u39 Z2017 39),(R (R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64) u188 188)⟩,⟨Z362,(R u32 Z1190 32),(R u60 Z2240 60),Z3765⟩,⟨Z600,(R u123 Z1387 123),Z2513,(R Z3958 u78 78)⟩,⟨Z786,(R u98 Z1742 98),Z2787,Z4046⟩⟩,⟨⟨(R Z190 u66 66),Z1057,(R Z2059 u103 103),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u1 Z420 1),(R Z1230 u96 96),(R (R Z2325 u111 111) u125 125),Z3897⟩,⟨Z628,Z1481,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3978⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4089⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1089 18),Z2117,Z3488⟩,⟨(R Z483 u2 2),Z1280,Z2344,(R Z3918 u78 78)⟩,⟨Z664,(R u32 Z1514 32),Z2680,Z4005⟩,⟨Z917,Z1886,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4154,(R u65 Z30 65),(R u65 Z30 65)⟩,Z970,(R u98 Z1948 98),Z2998⟩,⟨Z328,Z1156,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3637⟩,⟨Z541,Z1337,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3943 u78 78)⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 (R u65 Z1694 65) 98),Z2753,Z4030⟩⟩,⟨⟨(R u65 Z126 65),Z1025,(R u39 Z2021 39),Z3194⟩,⟨Z373,(R u32 Z1199 32),Z2267,Z3800⟩,⟨(R Z612 u80 80),(R (R Z1442 u96 96) u124 124),Z2539,Z3963⟩,⟨Z790,(R u43 (R u39 Z1763 39) 43),Z2799,Z4055⟩⟩,⟨⟨(R u1 Z205 1),Z1065,(R u43 Z2067 43),Z3318⟩,⟨(R u1 Z426 1),Z1239,Z2330,Z3901⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),(R u123 Z2622 123),Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z2904,Z4094⟩⟩,⟨⟨Z289,(R u82 Z1109 82),(R u34 Z2128 34),Z3495⟩,⟨Z513,Z1286,Z2354,Z3922⟩,⟨Z674,Z1525,Z2700,Z4009⟩,⟨Z934,(R Z1901 u103 103),(R u123 Z2942 123),Z4135⟩⟩⟩,⟨⟨⟨⟨Z88,Z4159,Z88,Z88⟩,(R u82 Z997 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R Z3015 u124 124)⟩,⟨Z334,(R (R Z1177 u95 95) u119 119),(R u43 Z2228 43),Z3668⟩,⟨Z550,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3948 u78 78)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1730 98),Z2767,Z4036⟩⟩,⟨⟨Z139,Z1038,Z2037,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R Z401 u80 80),Z1211,Z2281,Z3817⟩,⟨(R Z616 u80 80),Z1455,(R u34 (R u18 Z2561 18) 34),Z3968⟩,⟨(R u32 Z794 32),(R (R Z1793 u103 103) u107 107),Z2805,Z4059⟩⟩,⟨⟨(R u1 Z212 1),Z1074,(R u43 Z2077 43),Z3324⟩,⟨(R u65 Z443 65),Z1254,Z2335,Z3909⟩,⟨Z639,(R u32 Z1501 32),Z2647,Z3990⟩,⟨(R u82 Z903 82),Z1852,(R (R Z2909 u119 119) u128 128),Z4098⟩⟩,⟨⟨(R u39 Z304 39),(R u82 Z1119 82),(R u98 Z2148 98),Z3517⟩,⟨(R u43 Z519 43),(R u18 Z1305 18),Z2361,Z3930⟩,⟨(R Z697 u142 142),(R (R Z1552 u78 78) u96 96),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4015⟩,⟨Z940,(R u34 Z1910 34),(R u123 Z2954 123),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4145,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z953,(R u98 Z1932 98),(R u60 Z2969 60)⟩,⟨Z314,Z1132,(R u98 Z2161 98),Z3560⟩,⟨(R u43 Z528 43),(R u82 Z1323 82),(R Z2380 u78 78),Z3935⟩,⟨Z735,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2733,Z4021⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1008 82),(R u39 Z2013 39),(R (R u123 (R Z3068 u107 107) 123) u124 124)⟩,⟨(R Z352 u103 103),(R u32 Z1184 32),(R u60 Z2235 60),Z3745⟩,⟨(R (R Z588 u28 28) u140 140),Z1381,Z2499,(R Z3955 u78 78)⟩,⟨Z782,(R u98 Z1737 98),Z2781,Z4043⟩⟩,⟨⟨Z184,Z1048,Z2055,Z3223⟩,⟨Z406,Z1224,Z2309,Z3868⟩,⟨Z621,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2594,Z3975⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1083 18),Z2109,Z3417⟩,⟨(R u65 Z452 65),Z1268,Z2341,Z3914⟩,⟨Z659,Z1510,(R u60 Z2665 60),Z4000⟩,⟨(R u82 Z912 82),(R u39 Z1868 39),Z2922,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4151,(R u65 Z27 65),(R u65 Z27 65)⟩,Z964,(R u98 Z1942 98),(R u60 Z2981 60)⟩,⟨(R u39 Z318 39),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u43 Z2185 43),Z3632⟩,⟨(R u43 Z532 43),(R u82 Z1331 82),Z2453,(R Z3940 u78 78)⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z4027⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1012 82),(R u39 Z2018 39),(R (R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64) u188 188)⟩,⟨Z363,(R u32 Z1191 32),Z2241,Z3773⟩,⟨Z601,(R Z1388 u95 95),Z2525,(R Z3960 u78 78)⟩,⟨(R u32 Z787 32),(R u98 (R Z1745 u66 66) 98),Z2788,Z4047⟩⟩,⟨⟨(R Z191 u66 66),Z1058,(R Z2060 u103 103),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z421 1),(R Z1234 u96 96),(R (R Z2326 u111 111) u125 125),Z3898⟩,⟨Z630,Z1490,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3980⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2897,Z4090⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1094 18),(R u34 Z2119 34),Z3489⟩,⟨Z489,Z1282,Z2345,Z3919⟩,⟨(R Z665 u78 78),(R u32 Z1515 32),Z2692,Z4006⟩,⟨Z922,Z1898,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4155,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z971 18),(R u98 Z1949 98),Z3010⟩,⟨Z329,Z1158,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3639⟩,⟨Z543,Z1341,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z3944 u78 78)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2755,Z4031⟩⟩,⟨⟨(R u65 Z127 65),Z1027,Z2025,Z3195⟩,⟨Z386,(R u32 Z1200 32),(R (R Z2270 u107 107) u124 124),Z3810⟩,⟨(R Z613 u80 80),Z1447,(R u34 (R u18 Z2551 18) 34),Z3964⟩,⟨(R u32 Z791 32),(R u43 (R u39 Z1764 39) 43),Z2800,Z4056⟩⟩,⟨⟨(R u1 Z206 1),Z1069,Z2070,Z3319⟩,⟨(R u65 Z434 65),Z1245,Z2331,Z3902⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),(R u123 Z2629 123),Z3984⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),Z4095⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R u82 Z1113 82),(R u34 Z2131 34),Z3496⟩,⟨(R u43 Z516 43),Z1288,Z2356,Z3923⟩,⟨Z675,Z1533,Z2706,Z4010⟩,⟨Z935,(R Z1904 u103 103),Z2948,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4161,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z998 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R Z3017 u124 124)⟩,⟨Z340,(R (R Z1179 u95 95) u119 119),(R u60 (R u43 Z2229 43) 60),Z3690⟩,⟨Z555,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3951 u78 78)⟩,⟨Z778,(R u98 Z1731 98),Z2768,Z4037⟩⟩,⟨⟨Z172,Z1039,Z2051,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z402,Z1212,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3823⟩,⟨(R Z617 u80 80),Z1464,(R u98 (R u82 Z2577 82) 98),Z3971⟩,⟨Z795,(R (R Z1794 u103 103) u107 107),Z2859,Z4060⟩⟩,⟨⟨(R u1 Z213 1),Z1075,(R u43 Z2080 43),Z3325⟩,⟨(R u65 Z446 65),Z1256,Z2336,Z3910⟩,⟨Z643,(R u32 Z1502 32),(R u60 Z2652 60),Z3992⟩,⟨(R u82 Z906 82),(R u39 Z1854 39),(R (R Z2910 u119 119) u128 128),Z4102⟩⟩,⟨⟨Z305,(R u82 Z1120 82),(R u98 Z2151 98),Z3524⟩,⟨(R u43 Z521 43),(R u18 Z1306 18),Z2363,Z3931⟩,⟨Z724,(R u32 Z1620 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4016⟩,⟨Z941,(R u34 Z1911 34),(R Z2963 u125 125),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u98 Z1936 98),Z2971⟩,⟨(R u39 Z315 39),Z1135,Z2166,Z3561⟩,⟨Z529,(R u82 Z1325 82),Z2435,Z3936⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u34 (R u1 Z1663 1) 34),Z2736,Z4024⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1009 82),(R u39 Z2014 39),(R u60 Z3085 60)⟩,⟨Z353,(R u32 Z1187 32),Z2236,Z3749⟩,⟨(R (R Z590 u28 28) u140 140),(R u123 Z1382 123),Z2511,(R Z3956 u78 78)⟩,⟨(R u32 Z783 32),(R u98 Z1739 98),Z2782,Z4044⟩⟩,⟨⟨Z185,Z1051,Z2056,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z411 1),Z1227,Z2311,Z3895⟩,⟨Z622,Z1478,Z2598,Z3976⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4086⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1087 18),(R Z2112 u107 107),Z3427⟩,⟨Z455,Z1273,Z2342,Z3915⟩,⟨Z660,(R u32 Z1512 32),Z2670,Z4002⟩,⟨(R u82 Z914 82),Z1872,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4152,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,(R u98 Z1943 98),Z2990⟩,⟨(R u39 Z319 39),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3633⟩,⟨Z533,(R u82 Z1332 82),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3941 u78 78)⟩,⟨Z761,(R u98 (R u65 Z1689 65) 98),(R (R Z2750 u119 119) u125 125),Z4028⟩⟩,⟨⟨(R u65 Z117 65),Z1021,(R u39 Z2019 39),(R (R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64) u188 188)⟩,⟨Z369,(R u32 Z1196 32),(R u60 Z2242 60),Z3774⟩,⟨Z607,Z1423,Z2537,Z3961⟩,⟨Z788,Z1746,Z2793,Z4049⟩⟩,⟨⟨(R Z193 u66 66),Z1063,Z2064,(R Z3229 u128 128)⟩,⟨(R u1 Z423 1),Z1235,(R (R Z2328 u111 111) u125 125),Z3899⟩,⟨Z631,(R Z1494 u95 95),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3981⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2898,Z4091⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1103 82),(R u34 Z2122 34),Z3491⟩,⟨(R (R Z510 u66 66) u78 78),Z1283,Z2349,Z3920⟩,⟨(R Z666 u78 78),(R u32 Z1516 32),(R Z2697 u124 124),Z4007⟩,⟨Z924,(R Z1899 u103 103),(R u123 Z2940 123),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4157,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z982 18),(R u39 Z1962 39),(R Z3012 u124 124)⟩,⟨Z331,Z1161,Z2223,Z3641⟩,⟨Z544,Z1355,(R (R Z2482 u111 111) u128 128),(R Z3945 u78 78)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 Z1720 34),Z2757,Z4033⟩⟩,⟨⟨(R u65 Z128 65),Z1032,Z2028,Z3196⟩,⟨Z398,(R u32 Z1202 32),(R (R Z2273 u107 107) u124 124),Z3813⟩,⟨(R Z614 u80 80),Z1452,(R u34 (R u18 Z2557 18) 34),Z3965⟩,⟨Z792,(R u39 Z1765 39),Z2802,Z4057⟩⟩,⟨⟨(R u1 Z207 1),Z1070,Z2074,Z3321⟩,⟨(R u65 Z437 65),Z1247,Z2332,Z3905⟩,⟨Z637,(R (R Z1499 u95 95) u125 125),(R u123 Z2635 123),Z3985⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z4096⟩⟩,⟨⟨Z300,(R u82 Z1114 82),(R u34 Z2134 34),Z3498⟩,⟨Z517,(R u18 Z1293 18),Z2357,Z3924⟩,⟨Z687,Z1535,Z2710,Z4011⟩,⟨Z936,Z1905,(R u123 Z2952 123),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4162,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z343,(R (R Z1180 u95 95) u119 119),(R u43 Z2230 43),Z3697⟩,⟨(R Z562 u107 107),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3952 u78 78)⟩,⟨Z779,(R u98 Z1732 98),Z2776,Z4040⟩⟩,⟨⟨Z173,Z1043,Z2052,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R Z403 u80 80),Z1214,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3849⟩,⟨Z618,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u98 (R u82 Z2583 82) 98),Z3972⟩,⟨(R u32 Z796 32),Z1799,Z2872,Z4061⟩⟩,⟨⟨(R u65 Z225 65),Z1076,Z2083,Z3327⟩,⟨(R u65 Z447 65),Z1260,Z2337,Z3911⟩,⟨Z656,(R u32 Z1503 32),(R u60 Z2655 60),Z3997⟩,⟨(R u82 Z907 82),(R u39 Z1855 39),(R Z2911 u128 128),Z4124⟩⟩,⟨⟨Z308,(R u82 Z1121 82),(R u98 Z2154 98),Z3546⟩,⟨(R u43 Z522 43),(R u82 Z1316 82),Z2367,Z3932⟩,⟨Z725,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4017⟩,⟨Z948,(R u34 Z1916 34),Z2965,Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
