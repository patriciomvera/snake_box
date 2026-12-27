import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2577748 : Store4 := (node (node (node (node (node (lf 155655) (lf 50033081294923) (lf 3522875) (lf 155655)) (node (lf 1288081172219478030) (lf 12839492372788570325020) (lf 3359103) (lf 1288081172219478030)) (node (lf 1360112928808026126) (lf 13429788193594314162220) (lf 126456320278586) (lf 1360112928808026126)) (node (lf 35737953558553) (lf 136905641107641) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 5301723143) (lf 7583948817) (lf 3424599) (lf 5301723143)) (node (lf 127005338443943) (lf 14967070927) (lf 131951059927056) (lf 127005338443943)) (node (lf 62126769446957) (lf 16040911055) (lf 1753174) (lf 62126769446957)) (node (lf 864792845495894168) (lf 139104597409980) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 118209782161559) (lf 12617996333166656897094) (lf 3309923) (lf 118209782161559)) (node (lf 15637881001) (lf 1612345848116068390) (lf 136349643374616) (lf 15637881001)) (node (lf 132503030800529) (lf 64329148555315) (lf 131955757547606) (lf 132503030800529)) (node (lf 68723839311931) (lf 3326211) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 6107127819) (lf 136903762043033) (lf 3482023) (lf 6107127819)) (node (lf 7315267629) (lf 136355549880488) (lf 138550143057966) (lf 7315267629)) (node (lf 7852171315) (lf 68727597867061) (lf 136355146301546) (lf 7852171315)) (node (lf 4362575929) (lf 3211559) (lf 4362575929) (lf 4362575929)))) (node (node (node (lf 92919001391241) (lf 6241755211) (lf 3547567) (lf 92919001391241)) (node (lf 204817) (lf 138553297944732) (lf 3473791) (lf 204817)) (node (lf 792729753094504590) (lf 139104396091565) (lf 138550948364346) (lf 792729753094504590)) (node (lf 66524816023593) (lf 136905573990584) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 13825851535) (lf 63227757764691) (lf 3359067) (lf 13825851535)) (node (lf 126455515512999) (lf 14899970264) (lf 85772107743256) (lf 126455515512999)) (node (lf 132503030849709) (lf 1974385) (lf 1966192) (lf 132503030849709)) (node (lf 1414163272303001626) (lf 25636634718) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 3825410071) (lf 122610110881943) (lf 3506535) (lf 3825410071)) (node (lf 58827831877675) (lf 15571148966) (lf 105563585773596) (lf 58827831877675)) (node (lf 32439284441139) (lf 1666395641519816754) (lf 126458467762266) (lf 32439284441139)) (node (lf 68723839311901) (lf 3514795) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 14631010459) (lf 12765570287955625001034) (lf 3309941) (lf 14631010459)) (node (lf 11611234445) (lf 1630362445917274154) (lf 117659958689846) (lf 11611234445)) (node (lf 1396146674501828646) (lf 16645005554) (lf 138554572243056) (lf 1396146674501828646)) (node (lf 12953551032) (lf 3522863) (lf 12953551032) (lf 12953551032)))) (node (node (node (lf 5033517067) (lf 43435743043599) (lf 3342661) (lf 5033517067)) (node (lf 1417385) (lf 778331) (lf 85771570872336) (lf 1417385)) (node (lf 1071953480082833550) (lf 138554573168812) (lf 119859653066816) (lf 1071953480082833550)) (node (lf 136902151184567) (lf 14020102025498824900700) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1278101) (lf 6241820755) (lf 3490139) (lf 1278101)) (node (lf 7046832169) (lf 63229100089443) (lf 1245208) (lf 7046832169)) (node (lf 106114751783057) (lf 13577380161132188991536) (lf 119860592590926) (lf 106114751783057)) (node (lf 103916399583387) (lf 8658067569) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 972878684850651272) (lf 1777753) (lf 3441003) (lf 972878684850651272)) (node (lf 129205167038635) (lf 66528037642343) (lf 119857237147676) (lf 129205167038635)) (node (lf 11289668611578937106450) (lf 16376553650) (lf 138553095848026) (lf 11289668611578937106450)) (node (lf 103916399599773) (lf 3440927) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 6241624093) (lf 14899970267) (lf 3424633) (lf 6241624093)) (node (lf 12684992653) (lf 130857723322538) (lf 131953610063926) (lf 12684992653)) (node (lf 101717107957911) (lf 66528306077753) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834058006599) (lf 3424567) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 43433863553039) (lf 15973605518) (lf 3490127) (lf 43433863553039)) (node (lf 30239724199943) (lf 1827035) (lf 117657408552976) (lf 30239724199943)) (node (lf 62125695688745) (lf 16175194287) (lf 133053792796736) (lf 62125695688745)) (node (lf 106115288604825) (lf 139104664527037) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 47832447000599) (lf 1761367) (lf 3318163) (lf 47832447000599)) (node (lf 12416589993) (lf 1892455) (lf 126454038577176) (lf 12416589993)) (node (lf 132504104607917) (lf 132507124990128) (lf 138552290541646) (lf 132504104607917)) (node (lf 103366643761306) (lf 8657969217) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 50031738724379) (lf 48934106505241) (lf 3342701) (lf 50031738724379)) (node (lf 128655344107691) (lf 136904835915945) (lf 133051376877596) (lf 128655344107691)) (node (lf 133053390700723) (lf 68727597867123) (lf 136354877866086) (lf 133053390700723)) (node (lf 139101174472877) (lf 3178789) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 221207) (lf 68725718605909) (lf 3375485) (lf 221207)) (node (lf 25841409253391) (lf 1941613) (lf 1523770) (lf 25841409253391)) (node (lf 101167352037526) (lf 13872528070710125068344) (lf 101167352037526) (lf 101167352037526)) (node (lf 12027736546106405347334) (lf 3391803) (lf 12027736546106405347334) (lf 12027736546106405347334))))) (node (node (node (node (lf 141838208024582) (lf 58829979639883) (lf 3350935) (lf 141838208024582)) (node (lf 237593) (lf 16980353243) (lf 3383707) (lf 237593)) (node (lf 97318524510351) (lf 139104396091627) (lf 131953878499386) (lf 97318524510351)) (node (lf 66524816023607) (lf 136904835801273) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 5301985295) (lf 1513252360850833424) (lf 3473751) (lf 5301985295)) (node (lf 127005875314855) (lf 14967038159) (lf 133050571571216) (lf 127005875314855)) (node (lf 62126769446953) (lf 16040911023) (lf 1785946) (lf 62126769446953)) (node (lf 1116994424628641944) (lf 139104597278908) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 12215058583) (lf 12617996333166656897046) (lf 3342691) (lf 12215058583)) (node (lf 15637749897) (lf 1612345298024710182) (lf 138548666662936) (lf 15637749897)) (node (lf 132504104607889) (lf 64329148424243) (lf 133055269191766) (lf 132504104607889)) (node (lf 68723570860085) (lf 3350935) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 6107389979) (lf 16711884953) (lf 3391859) (lf 6107389979)) (node (lf 7315365933) (lf 1925227) (lf 105565330604086) (lf 7315365933)) (node (lf 7852204085) (lf 13724918087124272185396) (lf 138554169589866) (lf 7852204085)) (node (lf 4362543153) (lf 3408175) (lf 4362543153) (lf 4362543153)))) (node (node (node (lf 11275534473) (lf 7315497035) (lf 3178821) (lf 11275534473)) (node (lf 532505) (lf 1826911) (lf 3506559) (lf 532505)) (node (lf 1071953480082866342) (lf 138554573168874) (lf 1572928) (lf 1071953480082866342)) (node (lf 66524816023577) (lf 136904768684216) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 96766755192972) (lf 63227623530515) (lf 3391835) (lf 96766755192972)) (node (lf 126456052383911) (lf 1818844) (lf 100065759117336) (lf 126456052383911)) (node (lf 106114751783081) (lf 70926084186217) (lf 1982578) (lf 106114751783081)) (node (lf 1414163272302936090) (lf 1958111) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 5972893719) (lf 14899937495) (lf 3539303) (lf 5972893719)) (node (lf 58827831894059) (lf 130857454854310) (lf 1277980) (lf 58827831894059)) (node (lf 63225475784723) (lf 1666395641519685682) (lf 128657491050586) (lf 63225475784723)) (node (lf 106115557187757) (lf 3547567) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 14631256219) (lf 12765570287955625000986) (lf 3342709) (lf 14631256219)) (node (lf 15906218155) (lf 1630361895557480490) (lf 119858981978166) (lf 15906218155)) (node (lf 1396146674501828630) (lf 16913441010) (lf 136355683172466) (lf 1396146674501828630)) (node (lf 12953551024) (lf 3162419) (lf 12953551024) (lf 12953551024)))) (node (node (node (lf 1171471) (lf 12322848423038629232654) (lf 3162439) (lf 1171471)) (node (lf 1409192) (lf 6376054863) (lf 102264245534736) (lf 1409192)) (node (lf 1071952929991475342) (lf 16175194347) (lf 126456722931776) (lf 1071952929991475342)) (node (lf 101717107875993) (lf 14020102025498824900668) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1237015) (lf 6241853525) (lf 3539291) (lf 1237015)) (node (lf 11879653543) (lf 194620672491619) (lf 113259898847256) (lf 11879653543)) (node (lf 132504104607919) (lf 132507192107185) (lf 126457662455886) (lf 132504104607919)) (node (lf 102816351084699) (lf 8658067521) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1269787) (lf 66526426882133) (lf 3457387) (lf 1269787)) (node (lf 129205167055019) (lf 13282196226605859799080) (lf 126454307012636) (lf 129205167055019)) (node (lf 11289920813158069854226) (lf 16376553650) (lf 128658296356966) (lf 11289920813158069854226)) (node (lf 139100906021037) (lf 3473695) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 121506572181645) (lf 122060556427418) (lf 3449251) (lf 121506572181645)) (node (lf 15906349229) (lf 130857723322538) (lf 136351656640566) (lf 15906349229)) (node (lf 100617327796375) (lf 66528305946681) (lf 100617327796375) (lf 100617327796375)) (node (lf 56630687899719) (lf 3473719) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 3154239499) (lf 130856783569038) (lf 3178833) (lf 3154239499)) (node (lf 56628540203047) (lf 1827031) (lf 119856431841296) (lf 56628540203047)) (node (lf 35737416622097) (lf 16040943847) (lf 136352327729216) (lf 35737416622097)) (node (lf 136902151184553) (lf 139104664395965) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 5838659603) (lf 48934106587207) (lf 3514795) (lf 5838659603)) (node (lf 11879653513) (lf 56631493189671) (lf 128653061865496) (lf 11879653513)) (node (lf 132503030833297) (lf 132507124957360) (lf 119861129461846) (lf 132503030833297)) (node (lf 102816283967642) (lf 3162371) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 3959644179) (lf 66526426882073) (lf 3285391) (lf 3959644179)) (node (lf 128655344124075) (lf 136905372803241) (lf 136349911810076) (lf 128655344124075)) (node (lf 16241836211) (lf 66528306159701) (lf 138553901154406) (lf 16241836211)) (node (lf 139101174472861) (lf 3195173) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 221199) (lf 68725718605901) (lf 3391869) (lf 221199)) (node (lf 1360113478899417126) (lf 68727060930667) (lf 113262180548666) (lf 1360113478899417126)) (node (lf 1515577) (lf 13872528070709319761976) (lf 1515577) (lf 1515577)) (node (lf 5973286983) (lf 3440955) (lf 5973286983) (lf 5973286983))))) (node (node (node (node (lf 2617368583) (lf 50033081278475) (lf 3375425) (lf 2617368583)) (node (lf 237585) (lf 14832853149) (lf 3408255) (lf 237585)) (node (lf 131403519221931) (lf 132507057873069) (lf 133053390143546) (lf 131403519221931)) (node (lf 66524279136281) (lf 136905574121688) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 113811198713999) (lf 1513271052548505616) (lf 3490135) (lf 113811198713999)) (node (lf 127005875364007) (lf 14967087321) (lf 136349106503696) (lf 127005875364007)) (node (lf 106114751783085) (lf 16040714415) (lf 1884262) (lf 106114751783085)) (node (lf 1531963) (lf 139104060407996) (lf 1531963) (lf 1531963))) (node (node (lf 14362542231) (lf 12617996333166656798742) (lf 3424615) (lf 14362542231)) (node (lf 8560118009301034123400) (lf 15973810407) (lf 100066027552796) (lf 8560118009301034123400)) (node (lf 8855234388183685070992) (lf 63228563054643) (lf 136353804124246) (lf 8855234388183685070992)) (node (lf 68723570860077) (lf 3449251) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 120409073885339) (lf 136354006220952) (lf 3424627) (lf 120409073885339)) (node (lf 11879686315) (lf 1630362445917470794) (lf 1490998) (lf 11879686315)) (node (lf 1499191) (lf 13724936101522781667380) (lf 133057014022256) (lf 1499191)) (node (lf 11806492703664571351088) (lf 3440943) (lf 11806492703664571351088) (lf 11806492703664571351088)))) (node (node (node (lf 1812062219) (lf 761933) (lf 3227973) (lf 1812062219)) (node (lf 532497) (lf 6376087639) (lf 3539327) (lf 532497)) (node (lf 8781442908838841073806) (lf 131957302050988) (lf 113262583201856) (lf 8781442908838841073806)) (node (lf 106115288719529) (lf 2072701) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 96766755192968) (lf 63228026216531) (lf 3440987) (lf 96766755192968)) (node (lf 1384489) (lf 1818840) (lf 102264782405656) (lf 1384489)) (node (lf 97318524493969) (lf 62129722695729) (lf 2031736) (lf 97318524493969)) (node (lf 1414162721943142426) (lf 1949918) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 5973155865) (lf 122060287959190) (lf 3178857) (lf 5973155865)) (node (lf 102816082665643) (lf 15973802150) (lf 113260167282716) (lf 102816082665643)) (node (lf 32439284424723) (lf 1666395090623021106) (lf 131956025983066) (lf 32439284424723)) (node (lf 106115557187741) (lf 3383707) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1286173) (lf 12765570287955624935450) (lf 3252619) (lf 1286173)) (node (lf 12685025453) (lf 131407546245291) (lf 126456051843126) (lf 12685025453)) (node (lf 1396146674501730326) (lf 16913465589) (lf 138555109113976) (lf 1396146674501730326)) (node (lf 12953518256) (lf 3309875) (lf 12953518256) (lf 12953518256)))) (node (node (node (lf 3154255887) (lf 15973728463) (lf 3440975) (lf 3154255887)) (node (lf 1368103) (lf 778327) (lf 1179664) (lf 1368103)) (node (lf 1450033) (lf 16175194343) (lf 128655746220096) (lf 1450033)) (node (lf 136901614297257) (lf 14020102025498824769596) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 3691192343) (lf 7852466261) (lf 3178845) (lf 3691192343)) (node (lf 12416524455) (lf 194621209362531) (lf 117657945423896) (lf 12416524455)) (node (lf 132503030849681) (lf 132507124990184) (lf 131955220676686) (lf 132503030849681)) (node (lf 103366643826858) (lf 8658034801) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 3959660571) (lf 48934106603545) (lf 3178861) (lf 3959660571)) (node (lf 102266259734699) (lf 136905372803303) (lf 128653330300956) (lf 102266259734699)) (node (lf 133603213631667) (lf 1990834) (lf 131956831289446) (lf 133603213631667)) (node (lf 139100906021021) (lf 3490079) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 121508719730837) (lf 14899962010) (lf 3187075) (lf 121508719730837)) (node (lf 15906218125) (lf 15839617194) (lf 138550679928886) (lf 15906218125)) (node (lf 101167352135846) (lf 13872528070710125199448) (lf 101167352135846) (lf 101167352135846)) (node (lf 56630687948871) (lf 3506487) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 5301723147) (lf 7583948877) (lf 3244369) (lf 5301723147)) (node (lf 10847144912192706764806) (lf 1827023) (lf 126453501706256) (lf 10847144912192706764806)) (node (lf 62126769446959) (lf 16040943823) (lf 138551351017536) (lf 62126769446959)) (node (lf 136902151184537) (lf 139104127525053) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 5838659591) (lf 48934106587159) (lf 3162467) (lf 5838659591)) (node (lf 15637815465) (lf 1612345848116297798) (lf 131951596797976) (lf 15637815465)) (node (lf 106114751733905) (lf 132506990739632) (lf 126458199326806) (lf 106114751733905)) (node (lf 1548349) (lf 3187075) (lf 1548349) (lf 1548349))) (node (node (lf 6107127827) (lf 16711885015) (lf 3375473) (lf 6107127827)) (node (lf 7315234859) (lf 131957033582760) (lf 138548935098396) (lf 7315234859)) (node (lf 16241868979) (lf 68727329415253) (lf 131957099724906) (lf 16241868979)) (node (lf 139100905906333) (lf 3309861) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 188431) (lf 68725718605853) (lf 3416479) (lf 188431)) (node (lf 1360113478899417102) (lf 68727060930637) (lf 117660227125306) (lf 1360113478899417102)) (node (lf 35737953558581) (lf 136905641238745) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047028807) (lf 3473723) (lf 7047028807) (lf 7047028807))))) (node (node (node (node (lf 4764852231) (lf 58829979607051) (lf 3522881) (lf 4764852231)) (node (lf 532509) (lf 16980353181) (lf 3441023) (lf 532509)) (node (lf 131403519221903) (lf 139104127639725) (lf 136351925076026) (lf 131403519221903)) (node (lf 66524816023605) (lf 136905574121656) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 11678122127) (lf 50033618231379) (lf 3539287) (lf 11678122127)) (node (lf 100067236446375) (lf 14899970264) (lf 138548129792016) (lf 100067236446375)) (node (lf 97318524526737) (lf 8855513644349823500462) (lf 1917034) (lf 97318524526737)) (node (lf 1414163272303001642) (lf 1056863) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 14362787991) (lf 12617996332616565440534) (lf 3457383) (lf 14362787991)) (node (lf 1400875) (lf 130857454854310) (lf 102265050841116) (lf 1400875)) (node (lf 1466419) (lf 1666395641519816786) (lf 138552827412566) (lf 1466419)) (node (lf 68723570860061) (lf 3482023) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 12483526811) (lf 51133398278219) (lf 3277173) (lf 12483526811)) (node (lf 12684992683) (lf 1630362445917470762) (lf 113261912113206) (lf 12684992683)) (node (lf 31339772796967) (lf 139104933028083) (lf 136355548954736) (lf 31339772796967)) (node (lf 106115490054320) (lf 3457327) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 5033287691) (lf 1695823) (lf 3293509) (lf 5033287691)) (node (lf 160532187676712) (lf 6376087631) (lf 83572547584016) (lf 160532187676712)) (node (lf 1071953480082866318) (lf 138554371817644) (lf 117660629778496) (lf 1071953480082866318)) (node (lf 106115288719513) (lf 68727329366109) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 96766755176584) (lf 50033618214931) (lf 3473755) (lf 96766755176584)) (node (lf 3288670247) (lf 1802456) (lf 105563317338136) (lf 3288670247)) (node (lf 132503030849705) (lf 8657969201) (lf 2064508) (lf 132503030849705)) (node (lf 103916399648939) (lf 8658067577) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 972878684850667656) (lf 14899929238) (lf 3391851) (lf 972878684850667656)) (node (lf 129204361732267) (lf 1908841) (lf 117658213859356) (lf 129204361732267)) (node (lf 63225878470707) (lf 1999091) (lf 136354072559706) (lf 63225878470707)) (node (lf 139101174472891) (lf 3408159) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 6241361947) (lf 12765570287405265141786) (lf 3375481) (lf 6241361947)) (node (lf 15906250925) (lf 15973843179) (lf 128655075131446) (lf 15906250925)) (node (lf 1396146124410372118) (lf 2039929) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 178126521466952) (lf 3408183) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 5301739535) (lf 14899863694) (lf 3457359) (lf 5301739535)) (node (lf 30239724216359) (lf 778319) (lf 113259361976336) (lf 30239724216359)) (node (lf 62125695688749) (lf 16175194319) (lf 131954281152576) (lf 62125695688749)) (node (lf 136901614297241) (lf 14020102025498287898684) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 5838675991) (lf 7852499029) (lf 3342685) (lf 5838675991)) (node (lf 15637749927) (lf 194621209395299) (lf 119856968712216) (lf 15637749927)) (node (lf 106114751766673) (lf 1085498367919587504) (lf 136353267253326) (lf 106114751766673)) (node (lf 103366643826842) (lf 8658034753) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 6107144219) (lf 66526426882121) (lf 3244397) (lf 6107144219)) (node (lf 128654538801323) (lf 132506789404841) (lf 131951865233436) (lf 128654538801323)) (node (lf 12483739827) (lf 2007157) (lf 133056342933606) (lf 12483739827)) (node (lf 106115557073053) (lf 3522847) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 990895282651873420) (lf 1810525) (lf 3219847) (lf 990895282651873420)) (node (lf 1433647) (lf 15973834922) (lf 105565599039546) (lf 1433647)) (node (lf 101167352135830) (lf 13872528070710125199416) (lf 101167352135830) (lf 101167352135830)) (node (lf 47834057990151) (lf 3522871) (lf 47834057990151) (lf 47834057990151)))) (node (node (node (lf 3154239495) (lf 7583948873) (lf 3408215) (lf 3154239495)) (node (lf 100617059377319) (lf 14967070935) (lf 128652524994576) (lf 100617059377319)) (node (lf 62125695688721) (lf 16040943791) (lf 1687630) (lf 62125695688721)) (node (lf 136901614182553) (lf 139104597410012) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 5838921751) (lf 47834326425623) (lf 3260771) (lf 5838921751)) (node (lf 12416524425) (lf 1612345848116297766) (lf 133051108442136) (lf 12416524425)) (node (lf 132504104607913) (lf 1990771) (lf 128657222615126) (lf 132504104607913)) (node (lf 35738222026781) (lf 3293443) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 3959644171) (lf 14564384921) (lf 3457393) (lf 3959644171)) (node (lf 4094042157) (lf 136355080093864) (lf 1425454) (lf 4094042157)) (node (lf 4094074931) (lf 68727597867093) (lf 133056611369066) (lf 4094074931)) (node (lf 1135011022429847708) (lf 3326245) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 1812127759) (lf 12839352759550854397980) (lf 3441021) (lf 1812127759)) (node (lf 1360113478899384334) (lf 68727060930605) (lf 119859250413626) (lf 1360113478899384334)) (node (lf 35737953558569) (lf 136905641238713) (lf 35737953558569) (lf 35737953558569)) (node (lf 860233) (lf 3506491) (lf 860233) (lf 860233))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x101a2b7c47307c9 0x11cc23844078796 0x15c6168837488e3 0xf361e684810751) (w 0xf72240c4830901 0x7bc047840f0872 0x111e1e384468ae7 0x120423745758586)) (q (w 0x15c42bbc3a90903 0x15ee05b82e08af3 0x44a1ebc3cb07ad 0x26c07d457d81a6) (w 0x16060aa81b48aff 0x3f22c1c48b0751 0x11d41f545858196 0x54e047815307b2))) (q (q (w 0xcd21f5c1c103c9 0xa6415545878606 0x162e236840c8b13 0x163628e81cd0a11) (w 0x16340ed81d509ed 0x163e13182ac8b1b 0x7b220bc461082d 0x10ec20c4591827e)) (q (w 0xf161e283f08833 0xffa214c4830851 0x11f41fc43ff8792 0x10c22c9c3cf0907) (w 0x19429143ff87fe 0x10a423c459589f2 0x7b407681de8853 0x121c1d4459783d2)))) (q (q (q (w 0xe9407781ea890f 0x664049459983b2 0x167614185888b37 0xfd22cfc3c707cd) (w 0xa0c15545a18792 0x108623984208b47 0xea41f384610911 0xfa22d2c0ff07cf)) (q (w 0x109c07f83e98796 0x105621084148b4f 0x7642d4c12503d5 0x16b623e847a8b57) (w 0x24a1e4c3c907a9 0x16be27083d5824a 0x13862d7812b09c1 0xf7a2d7c40b03dd))) (q (q (w 0xeb21e1c08f0786 0x120c1f743df864a 0x16c61b3835087df 0x10aa2d9c29d0759) (w 0x15bc1f8442b88fa 0xe2c05e809287e3 0x4e40f5456f81da 0x15ba2dbc1d90b6b)) (q (w 0x63c0f481ed04c6 0x1d603a80308adf 0x15222dcc2950a41 0x14622ddc557045a) (w 0xb022dec511045a 0x2dc19d45bf85a2 0x122e21d848a8b83 0xbca1e3c3c708bd))))) (q (q (q (q (w 0xcea22fc0e701e6 0x32c0d545c3859e 0x11cc23245c5838e 0x1726060833a8b8f) (w 0x4022e5c46f06f5 0x11d41dd43f187e2 0x173e1ad83788b9b 0xa231c47d08c5)) (q (w 0xd2a1ddc3bd0776 0x11f41f143bd86b2 0x13021fcc3f907c7 0x10022e8c1810306) (w 0xd641ca43cb8796 0x174e04d82c28803 0x14b22e5c2d10b95 0x114a2eac50b0306))) (q (q (w 0x3b4087445388c2 0x53c0d4446181ce 0x176606582e88baf 0x11422edc47d089d) (w 0xd1c172846508e6 0x11961e581a688a3 0xaf21f1c3e3089d 0xbec1cb444f859e)) (q (w 0x177e0c2851a8bbb 0x852222c4730889 0xc5c1d644738642 0x178e12d83788bc3) (w 0xa2c15645e586b2 0x17a60a381ba8bcf 0xba22f5c0bd0715 0x173420545ed88a6)))) (q (q (q (w 0xdb2205c1ef0006 0x2e40d145cd8736 0x15322f7c1eb03d2 0x6e22f8c49b0442) (w 0x3b40f445f38396 0x16426745f583da 0x3041c445f78a76 0x5541aa4385870a)) (q (w 0xea424083788bf3 0x1212240c35906f3 0xea413485fb8856 0x804102840a8bfb) (w 0x180612e824c8bff 0x1782301c2fb05c9 0xb5419d4605853a 0x7bc2c5841c8c0f))) (q (q (w 0xeac15542238446 0x8bc113840a883b 0xcd4077830e8b17 0x21425446098676) (w 0x2c017460b891e 0xa8e151824e8017 0x7b22d0c5a10849 0x2cc054460d827a)) (q (w 0x18460ed81e88c1f 0x7b210cc3ab0431 0x185609f8613831a 0x11f4242c4850751) (w 0x122c212447b88f6 0x122e122847d8752 0x7a230bc47b0721 0x10440f74619839a)))))) (q (q (q (q (q (w 0x122e01f848a8823 0x109230dc31d0759 0xf2c246461d8876 0x18861d481ad0c3f) (w 0x12341fbc40907ed 0x614204c3a902d6 0x71c0d446238072 0x189e0bd81ec8c4b)) (q (w 0xa9a314c0c103d9 0xfdc0b7462b84a2 0x18be128824a8c5b 0xea2318c0a902e9) (w 0x15dc1bd44898912 0x18ce16882bc8aef 0xeb231ac18d02e9 0x2d41c546378636))) (q (q (w 0xb1a31cc2d9058e 0x10340f7463b8146 0xb142bd82cc881b 0x6b603181ac8af7) (w 0xaaa31ec2510559 0x18c136463f84ee 0x7be20781ee8c83 0xeb2207c36d069d)) (q (w 0x39419c46438626 0x10c621d84308c8b 0xbca30fc61f0751 0x112422742f38c8a) (w 0x1096212843b066a 0x79a21dc61f0351 0x17ec1354449837a 0xb5419a45fb8752)))) (q (q (q (w 0x191614f82748c3f 0xab22b8c3b50ae1 0xefc0014647853a 0xe1e08002877f) (w 0x23a1e0c3d9011d 0xf7404743d987b6 0xea624683a8811f 0x104a1edc4750879)) (q (w 0x11dc1ec43dd88ea 0x1036236840c87b3 0xefa209c45b087d 0x10e40f743bf8872) (w 0xe201800283df 0x122a1f5c3b307d5 0xa641d64403852a 0x95c12981ee8873))) (q (q (w 0x91c03f8212887b 0x10ac210841704de 0x10fe24284870912 0x121222dc0590c49) (w 0x80c2fe446d8856 0x11de02a81a888eb 0xeb220ac4150425 0x3cc186448b862a)) (q (w 0x7c4205448d8746 0x75c0f545fd83ee 0x32606485728c4b 0x1122324c2d50c11) (w 0x98c157444982f6 0x19360de81ea8c97 0x9aa313c1150c4d 0x116e1ca845b0686))))) (q (q (q (q (w 0xc42327c3050671 0x194617782f701d6 0x108a329c1f10bfd 0xac412082e508a6) (w 0xb96116820303ea 0xbf617f82fd0ae5 0x7b40f480ed0289 0x15ce0de81e885ff)) (q (w 0x195609c81cb03d5 0xe7a32bc29d0c35 0x16422d448d891a 0x9f4135445b84fa) (w 0x51c0db465980ae 0x63c0f4465b80a6 0x197e1b4839e8cbb 0xe4222cc3c308b1))) (q (q (w 0x50c0f5466185f6 0xdec0b183648cc7 0x50c0f6416386ea 0x161e189858686cb) (w 0x312332c3590cc1 0x24405340c58012 0x48c0c483ea8ccf 0x19ae01e85fe8cd3)) (q (w 0x35a336c1f50481 0x48c0f2466f81ca 0xd841af82fd0312 0xc421afc397072a) (w 0x19c617b82ef01a2 0x1d60f4807500a1 0x5d2339c29b0559 0xc4028467582aa)))) (q (q (q (w 0x192618a86488063 0x7b233bc2510711 0x6740f44679833a 0xc1c0e983a48cf7) (w 0x56e0ad81b48cfb 0x19fe24385c7068d 0x19b2340c3ab0559 0x11f623e866d845a)) (q (w 0x6da341c0f30745 0x72c0f3468582aa 0x116e0e3845a8d0f 0x352344c0bd05b9) (w 0xc1c1d0468b81d6 0xc1409d83388d1b 0x48409183c28277 0x48e0e781b48243))) (q (q (w 0xd8a1e1c19103d1 0x7aa0f7c1ef08d2 0x11a609c833901e6 0x902347c22d0485) (w 0xf342e54691845a 0xffe1ff81aa8b97 0x7b2349c29d0555 0xf2c0d54695817a)) (q (w 0x1a660cd838a8d2f 0xcea34dc0ef0741 0xdac1c3469d8272 0x7d420a866c8d3f) (w 0x1a860cc81ec882b 0x4dc31246a3827a 0xbc061800a8c4b 0x1a9e05b80aa8d4b))))))) (q (q (q (q (q (q (w 0xeb2354c28b0bc1 0x4a419c46ab8516 0x1ab60ab83548253 0xb1416680b7014d) (w 0xfe61fc81aa814f 0x1a2e17b868b05dd 0xd2a174c3e305d1 0x31c2f446af829e)) (q (w 0xd2a2f4c0fb02de 0xfa407d46b188c6 0x5a60a7816881f7 0xdaa359c3130d15) (w 0x96c2b8439b8736 0x5240e181a68d6b 0x1ade1b3834e8387 0x1ae627d82210925))) (q (q (w 0x125e0118015092d 0x169235dc3e70201 0xfc12145a58136 0x1afe05c83868d7b) (w 0x14d42aa81f50425 0x119623283a88d83 0x8c28646c38382 0x42c07380d88d8b)) (q (w 0x42419180aa8d8f 0x88428146c9821e 0x1b361b483a08d97 0xd42367c3190251) (w 0xc6408546d186da 0x1b5618c833a8da7 0x1b5e28981f50a1d 0x1b6605c80b50215)))) (q (q (q (w 0xe7a36dc1d302b5 0x2d4084439f8d06 0x88429446838172 0x1b7e35c85028dbb) (w 0xcda370c3170675 0x2d405546e38606 0x1a0e34186c88dcb 0x128a364c31f05ed)) (q (w 0x162a373c4a706b2 0x12ca374c2050402 0x4ac04946eb8442 0x1b2606986c88ddb) (w 0xd4a2bec31f0af9 0x88426b46ef86ae 0x7b2379c4910de3 0xc341d046f58336))) (q (q (w 0x18ae13b862a8def 0x1b6237cc1cf03d5 0xcc236cc09101b2 0x73c0f346fb85a2) (w 0xcf418a82de8dfb 0x66c37e46ff8672 0x1c0e101826c8e03 0xb82139c06504e5)) (q (w 0xb9a382c3830182 0x86410b47078196 0x8660c88174842f 0x15d615885750911) (w 0x1c26283825b0959 0x1c2e279825b0955 0x158a386c12b0c25 0x5740ba470f8406))))) (q (q (q (q (w 0x1c4e18f83ac8e23 0x162238ac3230759 0xc5430f4717850a 0x190614886408c3f) (w 0x1772200c3af0801 0xa5435e45dd8762 0x1a3e146868e852b 0x196235ec3130dc5)) (q (w 0xa3c33646598522 0x11f6147847c8cdb 0x12022bcc3b50af1 0xc641d64481875e) (w 0x10fe14b843e8dc7 0x1992146c28d0d21 0xc4c3274665876a 0x11d614784748c9f))) (q (q (w 0x1b0a20ac2930829 0xa4c17246918766 0x1b0e075830c85cb 0xb0215fc2b1057d) (w 0x110c15b471983ea 0x14e40fa855a8e37 0x1c7e18c83388e3b 0x1292163c2e1058d)) (q (w 0xb442b647218442 0xa741ef47238ab6 0x1c9e05987108e4b 0xbc2394c1c70801) (w 0xb442b5472b8622 0x80c13745578aae 0x150c1ac85468e5b 0x1cbe10182ea8a87)))) (q (q (q (w 0xce2398c1cb0125 0x55436847338626 0x1cde18483a48e6b 0xe5239cc0eb0369) (w 0xd64295473b8c7e 0x1a1a39ec52d0a5e 0x4ac0f3473f824a 0xdc34747418336)) (q (w 0x1c2e38584e88e87 0xdda3a2c2b10c65 0x4d4087474785a2 0x4f404941358632) (w 0x8742084749826e 0x1d3612d868e8e97 0xc323a7c3690ded 0x98c022475185ee))) (q (q (w 0x1d560aa836a8ea7 0x1d3e3a780ef0d99 0x1cae39580ef05e1 0x10023abc0a30125) (w 0xe523acc3af08f6 0x1bbe1e684790dde 0x1d6e09f82d70675 0x1d760cd82d90d3d)) (q (w 0x5aa03ac0bb00e9 0x106410940bb829e 0x154268475f8b06 0x32c17485848ec3) (w 0x1d8e1f4858485d3 0x7a43b2c1d90125 0xe1c1cc833c8ecf 0x1d9c09f81e905b6)))))) (q (q (q (q (q (w 0x1da61b383868ecf 0x1d923b0c0630ec1 0xe823b5c7670336 0x1a0419a437f86fe) (w 0x1dac1bf83a10702 0xc24049437f8ece 0x1d9c0cd837f0613 0xb5418a82c486ff)) (q (w 0xfc01a84b48ecf 0x12ac01b84e8896b 0x3ec1d444b5896a 0x13a63b183a881f7) (w 0x12223b1c20d0815 0x8c109476b8762 0xfc0b6476d83ea 0x6e00d83be8edf))) (q (q (w 0x19da357c22d0d5d 0x26c2a9467786ae 0x1dc607f858509de 0x7aa383c2fb0e0d) (w 0x4dc0f547738262 0xffe1ff826c8eeb 0x24a3bbc27700ed 0xe4a3bcc127025a)) (q (w 0xb9a1b8c33106e2 0x17c1dd477b88a6 0x1df6131838880bf 0xcea34bc6970751) (w 0x5ba353c6d30d4e 0x88424c46d3812a 0x75c049477f8a82 0x7b40eb859a8f03)))) (q (q (q (w 0x4ac1ea478383d6 0x17723c1c78307ab 0xa1415547858c7e 0x6ac2c980808f0f) (w 0x436063810c8b27 0xe8a3c4c2870555 0x53c21d436786ce 0xc6435e86d88f17)) (q (w 0x20c26746bd8182 0x1a96352833c8db3 0x1fe080807f02dd 0x25c1e0805b00bd) (w 0x70c03f81c50132 0xfdc1f48621034e 0x119202dc3a90796 0x189c0b6405f8196))) (q (q (w 0x18fc200407f81fe 0xc0c399409788f2 0x6e00f801a8133 0x15ca00fc2b50882) (w 0x4fc049440182f6 0xbda2b9c13908cb 0x4bc35e47338636 0x1e36158834c8d7b)) (q (w 0x18ea344c6890ed1 0x2f42c3463b8182 0x116622c83008b0f 0x15e63ac862b0af1) (w 0x1c422ecc2030bb1 0xfe42c2478f813e 0x1dd404943f98196 0x1dd23c0c7810f23))))) (q (q (q (q (w 0x174a3c9c0930eca 0x19dc1a545d383ea 0x196611686588cef 0x49e0668127021d) (w 0x17462e885df095d 0x44211cc2390969 0x1292096c12d013e 0x64c04945df802a)) (q (w 0x1ce60e987388f2b 0x11d20bbc79502ed 0xb6c19a4795845a 0x1cde0e98736866b) (w 0x1e5e26b80570a99 0x4023ccc0690371 0x17040bc479b812a 0x17061d581930282))) (q (q (w 0x13323cec1470875 0x1c423cfc53100b2 0x17420547a18146 0x7be0ff81ee8817) (w 0x5ba09dc3ab0275 0xeac17b43f187e2 0x7d42e182c08f47 0x26c38c42c18136)) (q (w 0xb0608a82c08b87 0xaa227c44f0715 0x163426447198026 0x1e9600982168b1b) (w 0x9ba0d6c0cb0359 0xe42103c061040e 0x39404943918852 0x1e9e0e781e88853)))) (q (q (q (w 0x15823d4c4970b09 0x1eae2a9855d0e8e 0x3f22e2c0550b89 0x8c27d47ad8046) (w 0xbfc05981788f5f 0x88425347b183da 0x1ed62cd81e88f67 0x2623dbc1cb0ee9)) (q (w 0x6642c847b9827e 0x1eee09e86f48b23 0x2cc05e86750d3d 0x20c26e47bd831a) (w 0xe523e0c4c30f7f 0x150e2a385450a86 0x1f0e189830305dd 0x1f1628480630aa1))) (q (q (w 0x124a3e3c5f50125 0x15923e4c49b00c6 0x158a3e5c5690902 0x159a3e6c5090196) (w 0x1a6c37b47cb8f96 0x1a360ec868c8d37 0x15c27f46f786d2 0x75c0f447cf898e)) (q (w 0x936020824c8fa3 0x18c23e9c72703d9 0x4e4327415d82ba 0x16d60eb85b48c63) (w 0x81a11cc1650471 0xa4c3b642078522 0x193e1da86fa8527 0x1d7a37dc1910d3d)))))))) (q (q (q (q (q (q (q (w 0xee41af475f851e 0xa3e147870286bf 0x184a381c2b10a49 0x1bac25e4613827a) (w 0x1e8417f46eb891e 0x99613282ac8edb 0x18ae3ac862b0901 0x1f5608a81eb037a)) (q (w 0xde23ebc70909f9 0x18fc3ac47d984b6 0x1c8a3edc1bd0c7f 0x13023eec5770902) (w 0x130a3efc4a50112 0x1f8e24087e18112 0x1b9c3f18089097d 0x5ec156825106f2))) (q (q (w 0x22424f46e783d2 0x1b9c3ef47e38976 0x1f9609b80928dcf 0x7a40c681eb0dce) (w 0x126c04484b68dcf 0x12fc04184d88fcf 0x1fae04484908fd3 0x1fb625880830995)) (q (w 0x1b9e37387ef839a 0x1fc6253808509b9 0x21426c47f38c7e 0x19642a747f58946) (w 0x1fd43f9854509b6 0x734242842b0fe2 0x1966373865d037a 0x19643f9c6130125)))) (q (q (q (w 0x1966373865d0396 0x129a373c63d0901 0x1b9e37387f78fc2 0x1fe625f80890945) (w 0x1fee0f6872705fd 0x63404947fd81ee 0x9940c787fc8fff 0x7b407687f30cb2)) (q (w 0x1966132818f03d2 0x1efc240825b0db1 0x3942f980650c16 0x7ac0bd818d028a) (w 0x1f7c32c80f703d2 0x1fce04184d68db3 0x734305863f0f7d 0x18fe3ef86d9037a))) (q (q (w 0x1fbc36cc6130f21 0x14b231fc52b0c7e 0xaac13b852f0eb2 0x14ac0c781e9037a) (w 0x5ec373463f8c7e 0x77a373c7df03d2 0x19640f680ed0e2e 0x1f0231fc63f0dce)) (q (w 0x5ec3ff862b03ae 0x1f7c37381bd0c7e 0x1b9e07680928c7f 0x1ffc31586250f81) (w 0x6f437381ed02f6 0x14b431f86130db2 0x20c3c384d88c57 0x18ae32c862b097e))))) (q (q (q (q (w 0xf3429781bd012d 0x14b4315818f03d2 0x20c3f540978a56 0x1b9c0f6460b8c16) (w 0x9940c787c68c57 0x24a04bc0970c2a 0x1bea132c0ed0f7a 0x6440f687c7017a)) (q (w 0x7d42a44097812e 0x12f231fc2450d1e 0x73c3e946598112 0x7a43b2809703d2) (w 0xa1c26546d9812e 0x24c37b869a8dcf 0x1b640c681eb06d2 0x1b640c68765012e))) (q (q (w 0x16dc04946d9812e 0x167429145b78c2a 0x1e1e30a80928df7 0x1b6604b85b70db1) (w 0x76438880b30125 0x6441e181ed039e 0x193a04bc0970db2 0x103c04b46d985f6)) (q (w 0x1ef631e82448f23 0x2a3e9c0830959 0x96c25d400b81e2 0x17341a7453f8a7e) (w 0x6340f487df8556 0x10a40f547eb812e 0x12b23fec1cf0b02 0x5ec27e85070fb2)))) (q (q (q (w 0x1ff40f5869b06ae 0x7a40c780970fd6 0xde42ef47d98f22 0x1eac2c2864704a2) (w 0xf34244846f0b3e 0x3dc1938093026e 0x1a6c1ab811502f6 0x7a41d687eb03d6)) (q (w 0x1ea2193c7d90f22 0xde22efc4890b3e 0x4dc2ef85610a7e 0x1f6419384730126) (w 0x7a40c7817b0fd6 0x7ac34d8357022a 0x162429143278f22 0x1a5c1a880590b9a))) (q (q (w 0x132c02f80cb028e 0x6f40ed84f90a4e 0x1e443f587fd064e 0x1642a44327812e) (w 0x7d43de453f89a6 0x10842fb879f0a7e 0xaac14184870876 0x51c01986df037a)) (q (w 0x76c059863502f2 0x63430981e903da 0xc9c31b861b0bf2 0x12ca04bc791012e) (w 0x14d429b85330d6a 0x14fe39085668a67 0x14cc29f85e30dd5 0x15043a3853c8a67)))))) (q (q (q (q (q (w 0xf3423785330a8a 0x3dc0a2868d06ae 0x7ac0bd818f0fca 0xc9c31b861b03d2) (w 0x25c3b280970f22 0x25e3c885b70f22 0xb1a0a2c32309bd 0x19c2163c0a50646)) (q (w 0x1b642924327863e 0x15dc3ee85568a67 0x12fc39484c28a7b 0x71c2a1453f8952) (w 0x14fc12d8547099e 0xf3423c82a704ee 0xc8c16642a784a2 0x1b8c26f453f814a))) (q (q (w 0x4ac1634557812e 0xbc618f82f08bbf 0x17de1ea809709bd 0x7ac0f6818d0e61) (w 0x20c269468d8bee 0xa9c38485428d37 0x11ec12882a904ee 0xaa61ea84de854f)) (q (w 0x149439e85790a55 0x150e29e87ca88f7 0x1582153c1bd054e 0xf3423c82f10f0a) (w 0x39c153856d0ace 0x137c3ff80f303ae 0x7ac0de80970d1a 0x17dc0f6818f02f6)))) (q (q (q (w 0xa9e04b84df0e2a 0x7ac26f80f30e3d 0x25c15387870272 0x4542998526854f) (w 0x18f42e542f183da 0x1174178817b0a4a 0x13840f64533879a 0x1c8c12d857702f6)) (q (w 0x14ce29985470986 0x15de04981d70b51 0x14b22bcc7f30979 0x25c26f87130a66) (w 0x1b1c0f545338a52 0x16a62ef80a50646 0x14b43b583c705e1 0x63c0f684e10a52))) (q (q (w 0x137c38985a90a66 0x155c15380970e6a 0x5ec31e8542854f 0x7a2270c52d05e3) (w 0x138639a84e10fde 0x932299c2210939 0xa9c270824d84be 0x1c44059815c89c3)) (q (w 0x150e270859682bb 0x150a2abc0830985 0x33c08742f185e2 0xbc620782f0821f) (w 0x11ee0f481bd08f5 0x11ec0bd863d0a79 0x1bb40ae447b8a52 0x5760f481ed03ae))))) (q (q (q (q (w 0x5740bd863d06f5 0x15a439183cd08de 0x57617884e108f6 0xbc6020860f02f1) (w 0x576296840f02b9 0x1e821bdc3210af5 0x71c23b447b831a 0x28c05e82c888ef)) (q (w 0x24c09e81ed05fe 0x7a40f680ed02ba 0x14f63e984c689c3 0x182a2a1c63d0f95) (w 0x24a2d4c4e1031e 0x13840c685a90f6e 0x15401183f88b53 0x149c28f84f9038e))) (q (q (w 0x77a1fcc1150996 0x63c1fc81eb0016 0xfe61bd84df031a 0x15409b864d0d2d) (w 0x142426e87cd0126 0x63c0ae860b07f2 0x16a426f84e1031a 0x57438a815d0c6e)) (q (w 0x125436e851e80ab 0xdec0f4818d0f02 0xfe602a815d039a 0x125c35c84e90fc5) (w 0x1f5408f84a289c3 0x13a2270c4df09c2 0x158c28484a7023e 0xdec24b854309c2)))) (q (q (q (w 0x1db40c7817b09be 0x57431b815d07f2 0x57423d809286f7 0x1541bd862507f2) (w 0xdee309878080ab 0x57438a840f00a9 0x195404940558a5a 0x1541fcc61502bb)) (q (w 0x14142e2855e89c3 0x1f6c33144e989b2 0x93426f84e90c16 0x15432183a90796) (w 0x9343e084e1054e 0x16d404944e1854e 0x15430a84e109d3 0x3cc0ef44e18a5a))) (q (q (w 0x182c33181430dfe 0x15439a8615049a 0x185427482a709c2 0x404e42a780aa) (w 0x2bc1ec815307c2 0x6ac08080df02be 0x60658585035a 0x15602a86e3054d)) (q (w 0x1fb204ec74f03d5 0x7a40f681db05e2 0x2be26f809700aa 0x2bc0c787890fd9) (w 0x36408540af80aa 0x57e09581ec81bf 0x16ac0d6c70d0125 0x1ff2057c0af00aa))))))) (q (q (q (q (q (q (w 0x7ac0f4874f031a 0x7643ba42a7839e 0x93612687ec85e3 0x15426f80970f12) (w 0x148202ac0af0e2a 0x25e25880418082 0x1432057c3250435 0xf6628a85110e5a)) (q (w 0x178a1f0c22d0f19 0x1b5c286418b8316 0x13a6158872e89c3 0x141614882970a61) (w 0x14a429786610a4d 0xa14033450d874e 0xa2c322806784e2 0xa5c28f45438bf2))) (q (q (w 0x150e2a185b8852f 0x150c148c2910a45 0x141632b85048a87 0x157e148828b0b45) (w 0xdd22d4c28b04e1 0xa2c23f84710c5e 0x16a21bac2d1074e 0xd641ba850d04ee)) (q (w 0x179a1bac5290a5e 0x14941ba852d04ba 0x157c2dc85430a56 0xa0c18842918522) (w 0xbdc17780eb04e2 0xa441458297063a 0xa5c35482910a0a 0xa4419086aa8523)))) (q (q (q (w 0x18ec3d04291852e 0xc46021824e852f 0xc421bac25d0a59 0xab412f82910516) (w 0x974125428b8516 0xa2e14585b88523 0x175a0e4c1c90bb9 0xf32188c0bb07de)) (q (w 0xebc2b443a78516 0xa3c2a843cd876a 0x123a1f7c5630a72 0x159a23fc4bd0442) (w 0x9aa247c3af0762 0x160a282c28b00c6 0xa2c236450d8516 0x132404184ae88db))) (q (q (w 0x132604584a8895f 0x150e145879d0ddd 0x1aea2afc13f0de9 0x150a2b3c28b0136) (w 0xa3a2a1c1c700b2 0x1bd21c8c2fb0722 0x15b22c1c19b0bd6 0x21c26443cd879a)) (q (w 0x16a609586f48993 0x180a0afc19902bd 0xed42a645b98406 0x21424a45c58a9e) (w 0x178e14d82908bbf 0x1472257c4c9095d 0x19ca264c4dd010e 0x18a419e45e784be))))) (q (q (q (q (w 0x123c1e645eb8dfe 0x133404184b2879b 0x133606680928967 0x6e21f3c28b07cd) (w 0x22c25b44cd899a 0x121e14584868bef 0x180e26880870a21 0x1a222fdc28b0bf5)) (q (w 0xa2c12046158172 0x20614580808483 0x9aa136c28b04d9 0xa2c134426b8516) (w 0x916145824484d3 0x90a123c28b048d 0xa2c13742438516 0x84e145821284df))) (q (q (w 0x1022240c28b0901 0xa2c31144098516 0xde614583788c47 0x12121d4c28b0751) (w 0xa2c24444858516 0x188614586208913 0x1b0222dc28b08b5 0xa2c34846298516)) (q (w 0x15d614585748c5f 0x185a31dc28b0cfd 0xa2c3ac46178516 0x10ee145843a8c7b) (w 0x1daa1ffc28b07fd 0xa2c02f46458516 0x16e145805a80bf 0x3ea2c9c28b0b25)))) (q (q (q (w 0xa2c2d240fb8516 0x193614586968b4b 0x172a330c28b0f15 0xa2c31f45cb8516) (w 0x15614580548c7f 0x1a62145c28b07b1 0x66c34f43d985b6 0x912331c37f05b6)) (q (w 0xa642f046738c3a 0x14bc1d9850a8cff 0xfc604d83f08d13 0xe404d85a70489) (w 0x1adc20e86088b4f 0xcea346c34f06fa 0x1a3418986890ae6 0xabc35b834f06fa))) (q (q (w 0xbce18282f286fb 0xcf21bec37d0a55 0x1a3604880b9061e 0xf6404985b50511) (w 0x14ac1be86b70d12 0x1f1a144c6810872 0x1a242af834f0702 0xa26144852b0d6e)) (q (w 0x7ac1c180f30679 0x198c04981390bea 0xa641568289067e 0x7d400c85a687b3) (w 0x169e0cd80928873 0x3122dac3150c0d 0x31605182d70326 0xb5e04083d70751)))))) (q (q (q (q (q (w 0x11e2303c6e904d9 0x1a461cb8663874e 0xd7a34bc3c90101 0xea41d3840708f2) (w 0x19321afc3b30382 0x1a3c2884699818e 0x1aae215826e8d53 0xcea35ac22d0bf5)) (q (w 0x1ae61d582db0d7e 0x163235dc5a10489 0x9ba2c6c06300ae 0x181c13546bf845a) (w 0x142c1dc85288c0f 0xa1c1d283090d83 0x114416287028613 0x147c293822d0406))) (q (q (w 0xb6c1be85210a46 0xa7414c829b0756 0xbe41db83030a5a 0x14a41d18357074a) (w 0xa1c28583b90612 0x14b435c809285b7 0xc2628583b70d82 0xcd21bec2990a45)) (q (w 0xe640ee80930756 0x77436083090a5a 0xb6e28583b705b6 0x132a184c29d0a3d) (w 0xe662858335810e 0x21c26b42db85b6 0xb6e16d86888773 0x24a228c317075a)))) (q (q (q (w 0x9aa1c2c38501ce 0x140a135c42b00a6 0xedc28546b9829e 0x114436043b78a5a) (w 0x19b417c842488a3 0xb9615881f505ca 0x6aa212c4510a3d 0x1cba06ec0e301ba)) (q (w 0x114c26f82c301f2 0xac42118319088e 0x19b420a82e503ea 0x1d9c29185250406) (w 0x94421285270a42 0x168c1db825d0a56 0xbba071c68905b6 0x1f0c07141ab8626))) (q (q (w 0xa241db40e38d12 0xab436080e3067e 0x53c0b740e385b6 0xb6e13b828e8587) (w 0x149a172c24b0a41 0x8c26f41ab8356 0x10561168246876f 0xd261a485c7090d)) (q (w 0x150a212c1f30579 0x34c399445184fa 0x150e1d582cc81a7 0x91a2d1c3b10a71) (w 0x7b4071466d8c3a 0x1b0633183928d13 0x84a363c0e30a19 0x1b6620c8081047e))))) (q (q (q (q (w 0xa9a36ec2870b31 0x1212153c1d30786 0x14ac11686b18d62 0x38c1ab86df8a42) (w 0x74c153837d0746 0x81c20542a78536 0x10ac13d827904de 0x121423a81f703e2)) (q (w 0x81e1168203087e 0x91a205c0230101 0x10fe13780810422 0x7a404981cd0e4d) (w 0x1262375c7d103da 0x1bac2678749010a 0x1a8439844cf83da 0x17b62f684888dd7))) (q (q (w 0xe2a30cc1990c31 0x114c24441a18342 0xbec1d886c08ddf 0x42e055810a8d83) (w 0x17a61f483f70bd1 0x17b21bcc18506f1 0x16f414545ed8406 0x16f6101826e8517)) (q (w 0x13ac27384ef045a 0x2ec1b986ae89df 0x10cc1fb803f052a 0x8b421685c70842) (w 0xdce10f874a852b 0x10a2216c68f09d5 0x10a60f581e90172 0x10ce02c81bf0c99)))) (q (q (q (w 0x171e0fa86730a19 0x38a339c1c10d21 0xee428b46918bea 0x1114128844e8773) (w 0x7d415884870b8e 0x145e0718484889f 0x140a377c6ef05d5 0xc3a37fc54d00c6)) (q (w 0xea21cec0f3073a 0x118c28b462d8c5a 0x1c7e0a786208e13 0x6441e1826503d9) (w 0x9142d080ba84cb 0xd8a390c25b0072 0x7043398393046e 0x2621b1c3a708f2))) (q (q (w 0x1c8e04985878b0e 0x112393c0230425 0x5e41b5825d0efa 0x9a1b5c69f016e) (w 0x1a1c39f80278e92 0x5c42c186878126 0x1a1e0b886868d3f 0x1a1c13280270e01)) (q (w 0x4ac37e836a804f 0x55434f8687004e 0xc0c0d5402782e2 0x113c04580968357) (w 0x25e28580e30066 0xc94083851f0dfa 0x41e29586c90a4e 0x142c045877d0961))))))))) (q (q (q (q (q (q (q (q (w 0x1a3a1b5c171004e 0x9d4291822d0cee 0x186c36480288cef 0xc8c08385248d0f) (w 0x14941588348820f 0x149c08380290642 0xd5c3aa83ad0d0e 0x14ac0b8814706d6)) (q (w 0x41e01380e302aa 0x147c36480970a4d 0x1494295829d0052 0x9c08383ab059a) (w 0x9e0b9817102aa 0xd2a04bc2490ea5 0x1484116856f0e12 0xa6414d8523008a))) (q (q (w 0x25c1c483570a56 0x25e0aa8171028e 0x1c4c19187030a4d 0x12c433b8040820f) (w 0x8c040808b00a6 0x85c28f42498066 0x143421083c90492 0x51c071850b090e)) (q (w 0x9c0aa852b02e2 0x112124c09709be 0x922022c56f0522 0x25c022851708c6) (w 0x38c10186ee808b 0x41413a81e70a46 0x41606381af0366 0x113c290837505c9)))) (q (q (q (w 0x79e019836f01c6 0x4240f3873f0dd9 0x41c1918525020a 0x2bc293851f075a) (w 0x5cc0b880450afa 0x25c01381550a56 0x19f439b82a6804f 0x25e0fa8414808b)) (q (w 0x143a057c08b0a39 0x12ba082c5190d52 0x171c24c410783aa 0x16ec1214109893a) (w 0x5ce29081718b8e 0x14720f3c63f0a61 0x1d42124c569023a 0x185438842918756))) (q (q (w 0x51c21d42a78166 0x85610a851e8693 0xd2e0cb82630715 0x9921b5c13103d9) (w 0x37a132c3c3039e 0x147a06fc093013e 0x183c0f6436f8e4a 0xeb402a81910642)) (q (w 0x105631583c286eb 0x154227c1910c26 0x1276331873a8933 0x1274284805f0ac5) (w 0x186c1c3876906ae 0xbfc0de8711017a 0x51c24c83c303da 0x1540c883750432))))) (q (q (q (q (w 0x76c1e1421989be 0xe1e309879286eb 0x12660f680b305fd 0x8661b782190a3d) (w 0xdbe29483b50a59 0x126224ec219089e 0x14760c6849d013e 0x147438886950ed1)) (q (w 0x168c29a451d831a 0x15f61d8852e8a63 0x86428e85a38a52 0x171228ec21906de) (w 0xdbc10c45bb8b3a 0x147424e82fe8433 0x147a10cc2190322 0x147c2f0821907be))) (q (q (w 0xf7e1d785368433 0x1a210cc3090431 0xdbc02a40698506 0x5e228ec309093b) (w 0x99428e45c5804e 0xfe410c451d8432 0xc5c28f42198a3a 0x12c228ec3ad07f3)) (q (w 0xc322f0c50b0116 0x5d2307c6c30db6 0xc543ad45c58b8a 0x3160a080c48c2b) (w 0x38a0a0c5a701c5 0xc4c17943d987b2 0x17961d785e485e7 0x1c82331c0c10d19)))) (q (q (q (w 0x183c1854677830a 0xb6405182c88617 0x5060a083cc8147 0x19ca2e5c3b50b95) (w 0xec41c843b38766 0x603180008723 0x15414183af0a5d 0xa64155852d0532)) (q (w 0x12941da84a08c1f 0xaee15d872e8ce7 0x1a1e2a783af0aa1 0x4c011810f09bd) (w 0x129c1d784a4821f 0x1a342db86728d1b 0xc6423087868b6f 0x137c2db877306de))) (q (q (w 0x4c10c8023002e 0x86400b84948b6f 0x49423081ea8d2b 0x1541d580130126) (w 0xedc34a86130b6e 0x3cc35243b78432 0x3cc2f540f181e2 0x4e63c3813903d6)) (q (w 0xef410182f50ac1 0x12da230c22d04de 0x1fdc230854f0bca 0x118c23885210ff2) (w 0x51c24284870856 0xa6c0dc81b500a6 0x63c36683cd00aa 0x7a42c080ef02f6)))))) (q (q (q (q (q (w 0x1edc0e5842903d6 0x3be09c860f0432 0x8b402b83bd09b5 0x126c04284d0877b) (w 0x1fd404084cf077a 0x143423183c90fe2 0x5e40a38033090a 0xf3402a829b02ea)) (q (w 0x12640e781cd0cea 0x634309870d03d2 0xedc30780ef0126 0x4e43fd40558272) (w 0x14c3bb40ef80aa 0x1a5a0bac26f04d2 0x224249850d00c6 0x11fc24780370fce))) (q (q (w 0x10ec11086fe877b 0x202230c6cb091e 0x14341e484610f92 0x18d40bc81470066) (w 0x63c0de82ff0932 0xedc3bf83bd0cba 0x15409c848f0536 0xef610c80f70c1e)) (q (w 0x124a230c70d0aed 0x17c42288471810a 0x4e424782190de6 0x137c230860f00aa) (w 0x116c2514451877a 0x17c437980850926 0x1214241842b0b5a 0xef426f846108a2)))) (q (q (q (w 0x123c02a860f0432 0x117c0f543bd8272 0x1542cb4451826e 0x4dc00581ea88b7) (w 0xe3422d818f0126 0xef222dc3bd0c26 0x77a1dec45b06f6 0x158c3e0865d08be)) (q (w 0x77e1de83ab00aa 0x3be0c6861301dd 0x77c29386f70125 0x2720c6c0f701de) (w 0x63c3e0409d83b2 0x7661de80550b2e 0x4e40ec809d0125 0x3dc077818d05c6))) (q (q (w 0x105c1498000813b 0x122410184830b3e 0x15442a38563090a 0x402077c3cd0a12) (w 0x606580010576 0x15c040823f04dd 0x80c00084fd098e 0x1972000c2030426)) (q (w 0x32c25b864d037a 0x13fc26880830ec2 0xedc30781650002 0x27419f829b00aa) (w 0x12142ed842b0906 0xf2424484170b3e 0x127a000c2190a1a 0x426a8085070e))))) (q (q (q (q (w 0x1541de833f01de 0x86430783b70272 0x604e829b02ca 0x27626d83b509ad) (w 0x609c836f0001 0x86409c80850de1 0x182c0c787b081df 0x14341e480810066)) (q (w 0x126c339849100ae 0x4e41db860f01de 0x114404940ef81ee 0x407786130756) (w 0xdac0c787ec8003 0x132a000c00109be 0x600080ef8bbe 0x7ac0f480b90125))) (q (q (w 0x1ec20c6c1db0dba 0x63c01981d7035a 0xf2426180810cba 0x129c3e2850d0112) (w 0xedc307818d079a 0x41de80550272 0x4e424e800106f6 0x40c882a68003)) (q (w 0x42b7855680ab 0x27c26f41398762 0xb643b4847a813f 0x24c02a80010322) (w 0x64409c826503da 0x40c886910002 0x1542b7857880ab 0x135a02ac00100da)))) (q (q (q (w 0x1bca09cc4dd0762 0x15410c8375070e 0xec43d940558002 0x113c10c818d8a52) (w 0x105202ac00100aa 0x15520c7c0010322 0x14ca0d6c5410b8e 0x1dfc10c82510b8e)) (q (w 0xcc05181ad0c26 0x6440f680b302f2 0x63c2c1825104ba 0x15610c80550002) (w 0x18aa051c13303d9 0x40c883c30abe 0x60c204400180aa 0x63e3e283ee80ab))) (q (q (w 0xe92093c12709bd 0x16f20c8c1d30e72 0x33c08541ad80c6 0x17cc0e584288217) (w 0x137c066811283b3 0x1542089c013092e 0x8c09341df8e1e 0x17ba089c0130226)) (q (w 0x10a40da412783b6 0x7d412042198396 0x5bc2d08246847f 0x41e0e781068483) (w 0xbda132c1970ef9 0xa1c3f64293818e 0x122420b8212854f 0xdd60fa87448577))))))) (q (q (q (q (q (q (w 0x1f3a1bdc2870731 0x1a8c04943878ec2 0xdec14380ef05e2 0x8b40d642a7854e) (w 0x38c236828a86f7 0xede1e486d88517 0x24409780df0d59 0x149c06585ec81bf)) (q (w 0x4be291851f09f2 0x1ab21dec0b903d1 0x12ca1e1c3990002 0x11242eb43ef853a) (w 0xf141e784830176 0x1d3427943cf87a2 0x108400083cf09d6 0x84404043cf87a2))) (q (q (w 0xf3c14a867704de 0x136426d84c5045a 0xf3e000808309a2 0xa540d680990975) (w 0x12ac26084bf045a 0xe1c29083cf096e 0x425a82990786 0xdfc35083ef0536)) (q (w 0xe64350853d0732 0xe64350853c8133 0x13140a78622879f 0x1bd4041809d09b6) (w 0xf4614d80010a42 0x19821f7c6a10fd1 0xa541da850500e2 0x12f425584c1045a)))) (q (q (q (w 0x1bd41e884b70952 0x1a8404c83cf07de 0xa641c383990002 0x1c614d85210786) (w 0xb1204cc471098d 0xbdc3b842958756 0xf4c063859f052a 0x6f41d580810b26)) (q (w 0x2e405e809903d2 0x4ac26f8023022a 0xe1c038813d0612 0x1c614c83990002) (w 0x1484038803f09c9 0x1c61cc80010536 0xe6415385990125 0x1a6c25c407180e2))) (q (q (w 0x142c00084e48133 0x18ea05cc4b10116 0x4093412b8566 0xa9c0ed8367052b) (w 0x146c04584c085ef 0x2e40b286ac8787 0x12fc0458518879f 0x38c204814f07a3)) (q (w 0x2e411c85d107a7 0x49c1e7829b0a42 0x49e05c816500e2 0x7a41d18381055d) (w 0xf4a1f7c2a703b6 0x1056290823902f6 0x1442224c181097d 0xf420c0c4b70302))))) (q (q (q (q (w 0xf4c23181810d5e 0xa641ab82390a2e 0xf3c05c829b0a42 0xf46038812707de) (w 0x604082868f0891 0x94428683d30c3a 0x38c1e884150712 0x8e41e7812707de)) (q (w 0xa6c29082990172 0x22c27b40b980e2 0xa5205cc0b9095a 0x2e603880b907de) (w 0x2e430886dd0b35 0x1ac03b410580e2 0x1c414c80f500d7 0xb2a03bc2a7074a))) (q (q (w 0x4bc26f40f5817a 0x31c0a38620824f 0x13e4148835500c6 0x38c14c83030a46) (w 0x37c093412f820a 0x24c09782f9061a 0xe941d1836900ee 0xa9c14c829d0756)) (q (w 0xd2203bc10501c6 0x148c27c835500c6 0x6f408280e30532 0x23424d40df80ee) (w 0xdec27c41278a22 0x149c291851f0a56 0x145c215829d0b0e 0x148406f81050532)))) (q (q (q (w 0x1dc0ee80930536 0x18c34c407180e2 0x38c29184f90f46 0xa6403b81bd020a) (w 0x416186865e80ef 0x1c415383690919 0xa9c32580df00ee 0xa9c15740718172)) (q (w 0x2e60cd87a680ef 0xa9c1c081070745 0x5c206fc26300e2 0x143429084b50c3a) (w 0x41e16c80b70b8a 0x12dc25f847d0971 0x18740b98521006e 0x94413186b70a1a))) (q (q (w 0xa6403880b901c6 0x41c1d582c50536 0x94413180df0d6e 0xa6403880b901c6) (w 0x24c03b83090536 0x2e608e87ac806f 0xdc15383690745 0x12bc0bb84e281bf)) (q (w 0x16340408033007e 0x148405c85110d8a 0x37c0ea81af0772 0xea426f83c907d2) (w 0x1b241c680e30a1a 0xa64038829b0612 0x2e63d180c7053a 0x1e8c05c81cf0851)))))) (q (q (q (q (q (w 0xa9c08240b980e2 0x12da05cc0370172 0x14ec288854f0316 0x1634145410581c6) (w 0x148414e8299066a 0x73c0ea86030536 0xa64038838d01be 0x15205cc0b90e46)) (q (w 0xd542728147007e 0x1484285852d0bf2 0x7541cc405581c6 0x182a06fc071039e) (w 0x4f437c410785ee 0x1a84083412f80e2 0x37c049812f077a 0xedc35540df8172))) (q (q (w 0x8c10185170d8e 0x2e406f8054820f 0xde038829b006e 0x6440a381550089) (w 0x1161538071006e 0x114185836700a9 0xa6414d87990dba 0xe94075867d0e6e)) (q (w 0xdc153807103a6 0x51c36f8522806f 0xd5c300800101c6 0x3ac0da8027073e) (w 0x9c401b81d3074a 0xf842aa4027806e 0x15042b2854d0aba 0xe7c0138368808b)))) (q (q (q (w 0x3ac0e98798804f 0x15601382870506 0x2441c080a90b89 0x1b341d0872500ee) (w 0xdc23981d300aa 0xc1c06882f480ab 0x14ec1ba854880e3 0x1ac203bc54f0a96)) (q (w 0x2a611686b50cb6 0x149c29587950a41 0x147c14182770a46 0x38c013805500e2) (w 0xa1c01b824d0002 0xa1c0344027804e 0x1a1407583a500ab 0x9e0e980270b02))) (q (q (w 0x15342ae82070a81 0x92408e85350aca 0x10a40dc406981c6 0x10140b383ea80e3) (w 0x32c1d3805f01f6 0x1064109405f8382 0x38c36b82ba8173 0x4be18d82cc81bf)) (q (w 0x144428a820301bd 0x556046849481bf 0x13020b3c0010a15 0x15142b5854f0e86) (w 0x5ce30e824282e3 0x59a0bbc3810559 0xcb41c94181866a 0x15fc00f418b83ca))))) (q (q (q (q (w 0xad200fc0cb0b0a 0x23c1ed801b0ace 0x7c08b81190782 0xaaa00dc0cb0e0e) (w 0x23e373801f806e 0x17fc220835d0255 0x45e1028203077e 0x24a08cc6eb03d5)) (q (w 0x1b540f686550182 0x64623583628257 0xb9c31781210682 0x191422982fb0386) (w 0x70436083a90796 0x646090819083a7 0x52421d807902d5 0x7041d483f702fa))) (q (q (w 0x11dc031827e82fb 0x64421b814f0bae 0x7041d483cb0242 0x6460be83b3041a) (w 0x74c1a081ef0661 0xf1c0e182e70c5e 0xea41e5864508a6 0x8340e086c1046e)) (q (w 0x3220e1c2fb0766 0x5fc10681c303fe 0x19141e383eb0662 0x1b0411b83a9080e) (w 0x64417d83b30382 0x1b0411b8329091e 0x158417d83b30382 0xca4247817d0a0e)))) (q (q (q (w 0xa1c00f40c98a0e 0x9e4113847482fb 0x646214815a82ff 0xeb2095c1330255) (w 0x33c3d141c3806e 0x8bc01d843e83a7 0x77614c827483ab 0x10340a5822b0699)) (q (w 0x116422a84570776 0x384058832d0602 0x3ec0fe800f000e 0xea41f482bf0202) (w 0x12142318489088e 0x3e15886ef0416 0x16e2058c1c70c79 0xbe42ec40e18562))) (q (q (w 0x10bc0de84530742 0x32c101828f07fe 0x16e065805a8297 0x53c0a4814d0035) (w 0x122402d83e908a6 0x1542cc401b8752 0x64202ac1cf00e2 0x16e0e786b70002)) (q (w 0x16c0e780010bdd 0x12dc12d854e80b7 0x1c61228247045a 0x73c02a87b500b5) (w 0x16e35d816c80ab 0x149c065c0cb09f1 0x14b20a4c0e300aa 0x9740c8c52f075e)))))))) (q (q (q (q (q (q (q (w 0x198c0f641c78292 0x1954049813f03df 0x17a20fec0e3079a 0x1a3c213841f04d6) (w 0x26c1ec8523045a 0x187c25885250072 0x38c000828909ca 0x168c105c11504ee)) (q (w 0x9440f68691061e 0x7f413180e30a42 0x82a115c149038e 0x94429486090666) (w 0x8ac1c182630a42 0x15f40a481c703fa 0xcf40a0420b8292 0x82c0f581cb073a))) (q (q (w 0x7f4071822b0706 0x107419d41fd8292 0x1954049813f0182 0x148a105c0e3079a) (w 0x174c347851f0cfe 0xfcc1fa84470c3a 0x149404d82b102da 0x12c427287670072)) (q (w 0x94407180010512 0xc24155422b84c6 0x1edc126c18d0473 0x82c0cd822b0126) (w 0x14840fe852702f6 0x82e0a480e3038e 0x38c049813d0499 0x149421c82388457)))) (q (q (q (w 0x139425884950ece 0x944131822b06ca 0x40e3852103fa 0x7b408a86910292) (w 0xf320e3c0e30416 0x7b434881c708ca 0x71e0a480e30416 0xcea0fec3df0a71)) (q (w 0x4fc0f680c10d02 0x574071413f81c6 0x128209fc1c7027e 0x13c2105c4a70762) (w 0x38c00084f50762 0x72c33d87e08457 0x160c04987b70416 0x196211cc0e3079a))) (q (q (w 0x19ec10582390762 0x160c04981cb0f6e 0x38c0e3813f079a 0x32e29380cb0292) (w 0x13ca01ac0350961 0x38c00084f1076a 0x5262b980e2827f 0x71e27a83af09e5)) (q (w 0x20c2bc83b10985 0xd40b541398272 0x5407e83e5078a 0x5ec0a081370416) (w 0x8ac08a814703d2 0xf3407180cb0cf6 0x40ab41498292 0x154071416b81c6))))) (q (q (q (q (w 0x38c02a816a8473 0x7ac07141498292 0x15520a4c149049b 0x82a135c55b0762) (w 0x73c0ab4271802a 0x38c00085a304ff 0x413f428b8292 0x24c0e5815684ff)) (q (w 0x73433c87ec8523 0x4144833f02b2 0x566145814901c6 0x52407180010521) (w 0x38c00081c68523 0xd41f88098838f 0x30437081fd0046 0x38c35081c703da))) (q (q (w 0x51c065816b039a 0x38c14886150292 0x119204cc1590516 0x524071809901da) (w 0x524071827f0516 0x15fc31381688133 0xff41fd859f078a 0x26c071814f034e)) (q (w 0x3b4368852a81db 0x52604c80cb038e 0x52414480ed09c9 0x38c0de80cb0002) (w 0x67430540ed89f2 0x38c07681ed039a 0xf1401a816c8293 0x7f400c810107ca)))) (q (q (q (w 0x26c35080c10dc2 0x5240e380930d1a 0x3b40e581ed02f6 0x1562060c0cb01c6) (w 0x1492076c55b075e 0x3060c880c10ece 0xcf418a867905bd 0x24c07980f10672)) (q (w 0x38a060c0c101c6 0x30612680c103de 0x302078c3550a55 0x147a060c0e30ae6) (w 0x185407141498c0a 0x4041f182e682b3 0x3ba0b5c09b0562 0xe94143824d0286))) (q (q (w 0x80c37d41cd81c6 0x13e400c82e903df 0x50c11c8527092a 0x73417c80e3022a) (w 0x50e12680c10292 0x48c27c80590295 0x149c29184cb01ae 0x30404c80f701c6)) (q (w 0x1d940a141238292 0x48a0a4c0e30182 0xdfc13b82830b9a 0x3040ed81490122) (w 0x50c060801f01c6 0x1fb40ce836e803f 0x1e2400f80e303d2 0x5040f440c18756)))))) (q (q (q (q (q (w 0x1572091c01f01c6 0x5da0a1c5630762 0x3040f483cd0756 0x6320a4c0e3003e) (w 0xcac281414b803e 0x14ac15f816902d6 0xc8413583510136 0x5ec0a4814b0a62)) (q (w 0x39409b81b503d2 0xf941e284450246 0x264065811501fa 0x3040a180e30456) (w 0x30607181eb003e 0x3c2091c01f0a51 0x7c2d14143868a 0x167c19780fc8293))) (q (q (w 0x14ac0a781a707fa 0x13e429484e50b62 0x7c04c80cb0002 0x3040a481cf037a) (w 0x1642dd409981c6 0x7c04c836e80b3 0x30600f836e8133 0x4f4065c0150929)) (q (w 0x66c0f680e30132 0x52604980c101c6 0x4dc0f586790015 0x2e04880e304e2) (w 0x2c07182f10195 0x30404c801f0292 0x974172400b8386 0x75c09c40998a42)))) (q (q (q (w 0x1bd433c81eb0126 0x2c060c3cd01c6 0x160c17f40cb803e 0x1f9209bc263033a) (w 0x4e61e680e30f76 0x82c04481370985 0x32c09183b10272 0x2c1e680f701c6)) (q (w 0x8b4120400b803e 0x148c04c803903ea 0x147c2ce814f0136 0xc742d1852b0a4a) (w 0x1acc1aa83ab0636 0x3dc27c81570d16 0x38c00084e50016 0x38c2af815c803f))) (q (q (w 0x26402a85a28133 0x7e25880e3003e 0x2c17783050125 0x96c02d40998756) (w 0x16e1d784c3030a 0xfa422382c101fd 0x32e04d84270846 0x24c22680ad05a5)) (q (w 0x2b619f82b707b6 0x48e1fb804d02d9 0x174c2e182f30159 0x91412c81230896) (w 0x7d402d84c10196 0x71c00582e30136 0x16e01183cd0652 0xf3407186150131))))) (q (q (q (q (w 0xfdc03f4099806e 0x3b203fc0e307d2 0x12d4290805b0132 0x7f407180010536) (w 0x7c01b83ab053a 0x3b40ac83cc80b7 0xdc00f81c70136 0x24c0d186908133)) (q (w 0x264056c0e30002 0x18540564099803e 0x109c12381f501da 0x14ac116809900fe) (w 0x1a1c0fe802300b6 0x148425a83cd038e 0xa6c01b8299053a 0x16e00f80e30002))) (q (q (w 0x12f203fc0830139 0x6ac2944099876a 0xb8c2968191076a 0x32e00f836e815b) (w 0x32e06587c30015 0x32c1e686310125 0x32e00f800b01c6 0x2c1e6805b0c85)) (q (w 0x264260405b803e 0x1640bd83108133 0x16609f80e303da 0x7c03f829501c5) (w 0x16c3dc809900b6 0x2c071801f0196 0x2e056800a803f 0x24a02dc40f0a55)))) (q (q (q (w 0x67434882630b06 0x2e071801f0016 0x137c126813306dd 0x24a00fc0e30016) (w 0x137c071801f0e82 0x2c26f85ab0016 0x2c154401f81c6 0x1d9400f407f81c6)) (q (w 0x1fc37a409981c6 0x7a056c0e30132 0x32e05680370fbe 0x1af404e803500b1) (w 0x73c0ed81bd03da 0x2b404c86a1003e 0x1fc071800b09be 0x427280cb0a56))) (q (q (w 0x7c0e784f901c6 0x28c1e6401f81c6 0x7c071800b09be 0xc6407181330b92) (w 0x2c26f801f079a 0x24c079824c806b 0x137c00f83cd0266 0x1b3c01a80e30016)) (q (w 0x137c00f83cd0126 0x1a9a01ac0350016 0x137c09983190002 0xd42da80e30016) (w 0x38c00584df0266 0x38c1ea801f0182 0x169a02cc00b09be 0xd40f681eb01ce))))))) (q (q (q (q (q (q (w 0x137c071813300b2 0x39c214400b8016 0x16400f86890282 0x2e03f800b01c6) (w 0x61c0c482fd06e1 0x1044090800b03ca 0x7440e58398803f 0x16606887a2806b)) (q (w 0x18ea03fc6710a4d 0x266005822d06b2 0x27603181c10351 0x28e030820504dd) (w 0x18b2056c05d03a9 0x2c38f814f01f2 0x32e011851e8183 0x14aa071c34f0a55))) (q (q (w 0x2c1bb40ed86a6 0x3e6005839681e7 0xe52090c00b0661 0x2c2e741238016) (w 0x4de2fc852a8267 0x100a09cc00b0811 0x2c1d3413f8016 0x52600583a88283)) (q (w 0x12120a5c00b090d 0x2c28641578016 0x576005848882b3 0x58a0b4c00b08e9) (w 0x2c23e41638016 0x5de19f839a82d7 0x18ea0c4c00b0ae9 0xcfc3ae418d8016)))) (q (q (q (w 0x68e00586168323 0x1d7a0d4c6ad0a55 0x2c07d41ab8016 0x6d600585a481f7) (w 0x56a0e1c00b0c99 0x2c330415b867e 0x73619f878e838f 0x159a0e7c33f052d)) (q (w 0x2c2fd41d18016 0x76e00586b483ab 0xf9a0f2c6b70a55 0x2c38f41e98016) (w 0x82e00585c683fb 0x1bba103c00b040d 0x2c2f6422b8016 0x90600582d68473))) (q (q (w 0x112084c00b0211 0x2c2194045867e 0x1a619f8068849b 0x2a212ec00b06f1) (w 0xcfc0b840a98016 0x62e005818a82e3 0x17a08bc00b022d 0x2c0bf405f8016)) (q (w 0x3e005800e82ff 0x4e2005c00b0035 0xac43bd401b829e 0x84040426b82ba) (w 0x9fe210814a84e3 0x51c07642898d1e 0xa2e223815c81db 0x90200ac0150369))))) (q (q (q (q (w 0x8dc0c640c18182 0x7fc212418d8452 0x8a6329826883ff 0x56211bc2510511) (w 0x16b40ab42918cda 0xbec13542958bba 0xa641428272852f 0x5608f801484e7)) (q (w 0x62208fc27f0485 0x139429285270136 0x140403180c08313 0x6a213fc4ed0a92) (w 0x34e18d80a701a6 0xc6c153c1370d15 0x34e09780d3014a 0x36c06b81370ccd))) (q (q (w 0x4dc05280da825f 0x4be069812e814b 0x6bc09780a10999 0x29407881a90366) (w 0x18c1c840a181a6 0x14bc291852709f2 0x28416640a58a52 0x24c01a83ab0372)) (q (w 0x14a41c8852e806b 0xd402985230a4e 0x38c1ab82770352 0xc2415283ab0c72) (w 0xa64069805b0c92 0xd409b80a4806b 0xd5c02d86490612 0x9dc14c80e301a6)))) (q (q (q (w 0x286048810a806b 0x422052c5f70a21 0x17fc16586290442 0x8bc11381f703e2) (w 0x108420b8243048a 0x12d424b814b02ba 0x2f426f829d0612 0x4f42d482510166)) (q (w 0x66c2af858303da 0x148429183ab0002 0x552085c5e10536 0xabc039850b005e) (w 0x30c05e80510062 0x42c0cf85830716 0x1d8a017c10b04c6 0x6ac134826f001a))) (q (q (w 0x8b412b82530bfe 0xc613b81da801b 0x10c40f881f70c0d 0x13c40ac813f04fa) (w 0xc2401b80010ad2 0x1e5c26b854d0732 0x1ce18f80a080a3 0x6608d801901f9)) (q (w 0x5ca050c28b057d 0x97409c81590686 0x41a05ec1850072 0x37407c40c380c6) (w 0xbec11c40dd838a 0x42e031852281f3 0xfc290824f053e 0x52c1e2816f0066)))))) (q (q (q (q (q (w 0x13e40a780c703fa 0x46e19182cd012a 0x4be06d831b0d15 0x14fc097411b8236) (w 0x46e08d84e5025f 0x46e08d812f0351 0x86c16680130f35 0x4be29f84df0642)) (q (w 0x4ba09ec20302e9 0x167c09e851f053a 0x8b40ac815d0862 0xa8c02085e0825f) (w 0x7a408040418002 0xb8438285c48203 0xb241d5831505ca 0x254080413d859a))) (q (q (w 0x148402080cb027a 0x14fc29384df025e 0x148c2ca81dc8083 0x39c1cc81a50082) (w 0x31c04880d101d2 0x10608d81370002 0x35c18d87570599 0x24a020c53f0082)) (q (w 0xb1416680cd016e 0x106020811b014e 0x93c125825f0085 0x29e29080918536) (w 0x884014802b0929 0x19bc29480e90a3e 0xc6c191831501ae 0x1482015c0410642)))) (q (q (q (w 0x5bc019824f007e 0x52c1e283ab0136 0x147c07c85288083 0x1b2419283190a4e) (w 0x9d4291804109be 0x1542ea40b78756 0x504168846f01e6 0x38c1ab86e30a52)) (q (w 0x14bc0f2852d0756 0x3c40a381b3016e 0xac292813709ca 0x10426f4055818e) (w 0x3c4272814700aa 0x1560158525026e 0xeac05bc61b0195 0x624007826a81f3))) (q (q (w 0x5941c680f90a4e 0x149426f809b03a2 0x14a410883f8801f 0x624158829705d6) (w 0x14940ae84530a4e 0x744007852f016e 0x14941d580c702ca 0x3e02a84df0056)) (q (w 0x14a408e80cb01f9 0xeac05bc61b0626 0xe6207cc0010a16 0x80c291827500ca) (w 0xbac29483170a3e 0x3e429382b1052e 0x114c2cf83ab0a5e 0x9c000852502ba))))) (q (q (q (q (w 0x15426f800f09ca 0x35a07cc0c70056 0x428580f9016e 0x5742cf800f09ca) (w 0x3e1d580c709be 0xa5c11581ef0a5d 0x149c28f85290562 0x3c36483250632)) (q (w 0xac29280c700aa 0xe941418522801f 0xa5c115852f0406 0xac29280c70562) (w 0x14a429383250a3e 0x36407383190d86 0x1b9a02ac00f063e 0x14bc0d383a5037e))) (q (q (w 0x51c0a4862f0796 0x2de0d4816701e2 0x36436180e700aa 0x13e4063831f0632) (w 0x2dc27c4055801e 0x3f438c8494816f 0x4285811d0032 0x53c02040d98a3e)) (q (w 0x5742cf80d909ca 0x39c0728529016e 0x1acc18e82ed01d2 0x15426f80db01aa) (w 0x1494063800f09f2 0x1a2c06d400f8056 0xcb419b85288083 0x28407580fb059e)))) (q (q (q (w 0x149c06b866f04d6 0x139404d800f018e 0x15626f802b0a4a 0x74426f86570195) (w 0x149406384e500aa 0x14a202ac4df0056 0x4c07e811d0c0a 0x137c0ae859f042e)) (q (w 0x24a050c0010a16 0xcc25884950b82 0x91c068808b0032 0x149c03f861d0b3e) (w 0x8b40ac815d03ea 0x14bc2918521040e 0x142c01b82990536 0x154050851f0002))) (q (q (w 0xac29284df0082 0x3c1d680c7001e 0x139406381d08033 0x640078041026e) (w 0x32c26f802b0a4a 0x85200cc20f09be 0x147c14e8019001e 0x10a428540198032)) (q (w 0x31c0e1808d037a 0x142a020c063092a 0x22404684b10232 0x148c02084f9092a) (w 0x6428f80250206 0x941508214804b 0x147c10b851f001e 0x59401f80a6804b)))))))))) (q (q (q (w 0xdac37281108083 0x11c02740558262 0x2d42ea85e304c6 0x254055816d0012) (w 0x243bc81108013 0xf1427280550bc2 0xb6c03540098296 0x33407480e70a4e)) (q (w 0x148c0128019019e 0x409683990126 0x3c0ac84310012 0x1ec24a80190056) (w 0x4c012801700fa 0x11e00080548013 0x11c0e181c10a15 0x13e27c859d0a5e))) (w 0x13c13980470731 0x5c24a801300f6 0x3c00c80250012 0x4c0c70056)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(1,224851335921670),(4,1400847),(5,4612194984013112729647),(6,57491565274013368737156950738342133766),(10,508963386433069073),(12,1425579),(13,517946396499173398),(15,4237642536536581450522740695042061408007585844),(18,1400910),(19,139100771770541),(21,1892523),(23,136904164720809),(24,995358745675096090),(26,1135034114657460338),(27,2072799),(32,450583),(34,7505085835300621971024521898885170),(40,72543777406605113133039703),(44,129207583072429),(45,16913465458),(47,37782879758955350617096239),(51,122060489048219),(52,343044507442803172444020296201927504830511),(56,846825948315481241548315213846),(57,8671005642625155195053),(58,66801121396443999460728985),(59,59487983428382150590640564383324520527),(64,157231907782670),(71,2072604),(72,1761462),(75,103367400792108542871592982),(76,4612231017210795745367),(78,11585118278275161350194),(79,100616656707630),(81,1558295504352829451),(82,119859653574746),(83,1491030),(84,56826413126651923451830359),(86,104584702257691367991533587),(87,138551351017497),(88,4612231017210392829981),(92,1932087675817869326),(93,11437499272096421175318),(94,4464630028179209642009),(96,4243016879570935824406),(97,58032387354609374378549295),(98,8892371075658583056529),(100,614088988508747883508341940279),(101,13824811023),(105,15772475506),(110,114859537981668596111482906),(111,579425459663930101846375923726),(112,896306371617738378730550288463),(113,1998962),(118,16375496755),(119,1278096),(120,1458290),(121,1693419988130267192),(122,1071983716786839718),(130,931005870987166365753912754266),(131,58032387354609374378450970),(132,69521130482871455388450832),(133,14630215707),(134,8781442908838572441643),(135,8781708621766812360719),(137,71938687167897053445087247),(139,20771520163811004558456401839370944518),(143,48384350765078),(144,1657386792527921200),(145,1711436585662906428),(147,119859653509210),(148,1085498367919120557),(149,132504104689839),(153,13872496542212319518776),(154,1085463728873414798),(155,12550856818),(156,30790016974870),(157,1085496717779247249),(159,48384350666807),(160,413),(161,97863179329587),(162,16040910894),(164,432),(165,420),(169,34456378341592113233592338),(171,416),(172,428),(173,846779546498056307),(174,424),(175,106114617516185),(177,931043344219167655751412547668),(180,481935743771099215),(181,4243215057748501389391),(184,846825948315760485068392259672),(187,134705007009907),(190,2072733),(191,4612167953621134778447),(192,1499292),(197,7708107968795989421022639869624376),(198,517967839459205205),(199,856730678146176996345218302044),(200,9298280536463375671411),(208,75264192533143952200892568),(209,68727262249052),(212,12483739762),(214,12765628834200420999227),(218,463901001410535438),(225,32989308600346),(227,517946946456313882),(228,114852565058373786924490781),(230,6863017558368448749683),(231,8781690612866532843635),(233,129207582974125),(234,50583642456090),(236,106115422855322),(237,517964540790104090),(238,1794202),(239,9298212975317508284491),(243,6937153602761000305435512970862614),(255,1612345298024849481),(259,4612203991214515216463),(261,463919145969901590),(265,1504245711217672206),(268,106115422896301),(273,378345254753468432),(276,57490977024712531842706829708556910598),(283,977344347165614102),(287,12618036865563303231567),(288,1745010702),(289,1540279456911474710),(292,9298239982621621100591),(294,409863304178384925),(306,136905573720217),(308,1558296054712647754),(310,1558296054712582170),(311,1558295504352788506),(312,1288072925882269703),(313,14698373277),(319,569518311391452437524517347350),(324,517963990832963606),(326,12618090910408166268998),(327,12765628834750780792858),(328,47834259308566),(329,15973834795),(330,563012083009683516),(339,1071985916212789362),(353,11437499272096353927190),(355,9150666051476381884584),(388,1826894),(403,1135039063264813231),(421,136904768413849),(431,37783396483980339681173563),(437,106115221545105),(441,224307956056143),(442,886401642377635721902182555727),(446,1826906),(450,1121530462130905259),(451,119859250954267),(460,1573020),(477,213856219643910),(479,222652312666118),(481,136352327991416),(483,3481969),(484,3514655),(485,3547451),(491,3547423),(494,3187015),(500,3547439),(501,11806479192865622130736),(507,3547447),(512,12952510521),(515,3547457),(517,1288072927291588630),(521,3285347),(524,3514703),(528,3449175),(532,12953551019),(534,846816880043501910492797386774),(536,3514715),(542,1824024375511933004),(546,3449191),(553,3481963),(561,3416435),(564,132507124637869),(569,15503966415),(576,563016481593032760),(581,16175128798),(602,117659959230487),(612,138551351279740),(624,8486466157489234174016),(628,109412029908202684592807978),(631,7018293144695921571928420030791706),(642,1558296054712647739),(651,3408064),(654,16175054926),(671,15503646895),(673,15503974566),(696,13872496542763753201752),(701,136355549921511),(705,136903694753961),(706,11142315338119512449038),(708,1802459),(709,27506272503542194532073478),(711,16711925913),(712,132504104542361),(718,2072795),(726,3416445),(727,213310893555784),(729,1949903),(732,109412398870107956041179215),(735,13208413754460270542886),(738,1121499123901980838),(741,544997684231733304),(749,3416427),(752,1573016),(755,1761433),(762,12953518253),(766,26297235985448724523532298),(767,27506161805062804009533446),(770,1974479),(774,106115221495953),(780,869297543762387097),(782,3514711),(786,106114483200145),(793,13208413754460270772294),(795,15772475614),(798,563016481593065532),(799,846820508149126327687409426454),(800,1558296054712582203),(801,16175161566),(803,1769679),(807,13577348635934797389872),(808,138554573177067),(809,225331384385924658206408327174),(818,114852565094406983399596124),(820,96718677800186443045756969),(821,225331384385924658206475477010),(833,6826115059173484216462),(841,1802447),(846,1085498367650832557),(848,106114684625049),(860,8855274888140710928435),(863,12765664862997775466522),(868,15772115119),(873,1396207697397170198),(884,27506272503543844001349638),(895,1080983769819512859),(901,9150548930945954291766),(906,15503966383),(907,1794205),(909,224308023345251),(910,9298194954321929101383),(915,1504245711217672239),(917,9298240007917838672042),(951,1396163716999208998),(953,106115489980561),(960,106114147655825),(961,106114617417881),(978,1695759),(983,927843781712404495),(987,106115422855313),(991,138548935098393),(994,1135026965348057115),(995,12953518248),(1003,9150548933144977547322),(1011,119856969154650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577748,get4 s2577748 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577748 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3e14c806704e9 0x6c41cc877301dd 0x3c139829904ea 0x2e40ac40478032) (w 0x18c0e1404f83ea 0x4dc05340558382 0x149c10184e9009e 0x148c00480c70d92)) (q (w 0x64023815d08a6 0x660158525004a 0x154012c17d0a5d 0x13e4285824d0996) (w 0x18c02080808057 0x13e4015800109ca 0x148c0ac83c90032 0x260638009008e))) (q (q (w 0x13da00cc6b909e1 0x56a015c51100c6 0x100409c40418852 0x242023c14f038e) (w 0x6f402040558002 0x129c058863d0926 0x1060008085094a 0x19e06087af0481)) (q (w 0x6a035c0c90ad9 0x178203dc1c703c2 0x3ca02ac5e700aa 0x2cc07a407f8316) (w 0x16bc1ee81f88143 0x2c610c80928157 0x8b405681f70451 0x12c2a7853700e2)))) (q (q (q (w 0x1f5a038c25b04aa 0x14141ac81bd0152 0x12dc261863d045a 0xa7401b80710982) (w 0xf2412882af04ee 0xa640ac84310c3a 0x1442038c29b0a42 0x13e2015c02b03b6)) (q (w 0xac00084e50176 0x14840a483f704ee 0x42f0402b8536 0x6dc0bb83848153) (w 0x160c05840b38376 0x2cc02981db014a 0x2a42728139028e 0x148414c808b0056))) (q (q (w 0x94415782770536 0x12c4026804b00e2 0x1c60a381428057 0x1c2c09c836d01d9) (w 0xac01b83c30002 0x148412d804d0096 0x1e0424940b38536 0x17fa05ac4f7098e)) (q (w 0x9dc031864104e2 0x10c41e48251055e 0x134205bc14d02b2 0x2943f380b98f02) (w 0xc22052c299005e 0x4e405a80a5016e 0x20c04480a909ca 0x964026804b0116))))) (q (q (q (q (w 0xbc14d852104aa 0xa42052c0b30532 0x144c27082bd00e2 0x2c40d08543059e) (w 0xfdc222816d012a 0x4e40a4814b028e 0x134025829d0116 0x4dc2728299005e)) (q (w 0x94401580b3014a 0xae258829b0a42 0x5c425a80bd0859 0x13b2025c1590c3a) (w 0x13627384eb02d6 0x154423783590209 0x12c14481410002 0xf0c000804a8117))) (q (q (w 0xa6c29082990056 0x22c0248480814b 0xdc0158001015e 0x29414c829b0a42) (w 0x148414c802b0096 0x12601b805b0536 0x7fa025c03700b5 0x16e37480030e36)) (q (w 0x79a024c0490961 0x52c01c84210512 0x1b4c166404d809a 0x1ca038c3ab00e2) (w 0x20c05c4073824a 0x22e14c85e10fce 0x12401581910512 0x429084e50072)))) (q (q (q (w 0x13401b829b0bc2 0x14840158299053a 0x13614d85e10002 0xeac16a869d0125) (w 0xeac23440a5805e 0x403940a98126 0x1442dc84d480e7 0xc2404182990f7e)) (q (w 0x16e42504051806e 0x144312849f094e 0x90c03880930112 0x52c2ed83f70842) (w 0x29418481570292 0xe401580d30116 0x1784000852109ca 0x13401780370536))) (q (q (w 0x134a026c0490532 0xc2408486250416 0x13404180890126 0x139401c8299005e) (w 0xa6c2f080010a42 0xae25880490056 0xb0a01cc1cf058d 0x64c0e64049807e)) (q (w 0x64022404d8056 0x24a00cc15708c6 0xdc19381d3009a 0x14441038514808b) (w 0x3fc03482490a1e 0xfc04b404d8046 0xaba028c55109ea 0xa4412880790062)))))) (q (q (q (q (q (w 0x8b40ac861d051a 0x1afc10482808063 0x15b4031850506b6 0xd5c0b0826502a2) (w 0xfb4159834d068e 0xeec1df84350882 0x28c01881f503ee 0x132411680ad00da)) (q (w 0x18741e485510a72 0x55c23181590862 0x9ec112406982ca 0xeec08b841b04d2) (w 0x17f2036c1590862 0x45c134827b04f2 0xc405181f703e2 0x18741e4822d015a))) (q (q (w 0xa6c29081590862 0x24a041c2b900e3 0x20c093813b018a 0xa6c29082e300d2) (w 0xac14c8037053a 0x22601885228107 0x1484041852503ea 0xa7428f82990536)) (q (w 0x7d403883088107 0xc2414d85210062 0x47414980fc80e3 0x8c03885110a9a) (w 0x20c184804509be 0xac1d582e300d2 0x5241f4829d006e 0x11614c829b0a42)))) (q (q (q (w 0x9dc03c8237055d 0x77c11682690d7e 0x56421885510a72 0x1454046806c80d3) (w 0x28c0fa81f703e2 0x18741e48207015a 0xc2411681590862 0xa7402280690652)) (q (w 0xa6c2908031006e 0x13426f406d8532 0x154c166853f012a 0x1b4184820703ea) (w 0x5241f483ab0062 0xa6c290804500d2 0xdf414c8037053a 0xd1c11a8652808b))) (q (q (w 0x110413b82b304d2 0x7dc12883bf055e 0xc414480ad0146 0x154429c8051045a) (w 0x564218861d0792 0x139401f815708c6 0x25c0fb8116809b 0xa240fd81590c3a)) (q (w 0x1741848051845a 0xabc13b81db04d2 0x8b4018828904a2 0x139401f81590862) (w 0x148402282e3009a 0xa6401b829d0536 0x147a026c2990a46 0x76c134805d00a2))))) (q (q (q (q (w 0xa2412882af04ee 0x564218822d0062 0xa7414d852100d2 0x148c028c299006e) (w 0x114272803f009a 0x11614c829b0a42 0x2a2026c7830055 0x902034c02b02be)) (q (w 0xfc0498125021e 0xc24364838709ca 0xeac14c804d02be 0x11400085210056) (w 0x3340ad406d8536 0x24c02280010396 0x1c6015804502be 0xfc023805109fd))) (q (q (w 0x10c4038838709de 0xa6414e804d02b2 0x114000852100da 0x1644054404d8536) (w 0x7aa036c0450056 0xeac0eb84290e56 0x1a82038c045006e 0xeac03880930142)) (q (w 0x139401f8067070e 0xa6414e84df00da 0x4290802b009a 0x13fa038c29b008a) (w 0x1c4028854b0016 0x1b403386ff0f8a 0xdc14c829d09be 0x1484272803f009a)))) (q (q (q (w 0x2e14d80450002 0x1864265806f0081 0x24c0c881990c1a 0x8c120805303b2) (w 0x139401f800b0612 0xac02684df006e 0xa6c02280010a42 0x6402880768017)) (q (w 0x24c2fa8073033a 0x57c184814b088a 0xa64015800b00d2 0x429084e5007e) (w 0x13fa00cc29b008a 0x9fc04b809b0092 0x52430e83f70612 0xfc00c84df02b2))) (q (q (w 0x114000852109ca 0x6614c800b0536 0x24c0cc80750d41 0x14c12881d9055e) (w 0x139401f82410c7e 0x187402684df0046 0xa6400c830902b2 0x4290802b0016)) (q (w 0x4dc005c29b008a 0x106005804a8033 0x1041318035055d 0xd601b800b0056) (w 0xa9a022c2f90345 0xbc04983ab03a6 0x14ba024c2990016 0xdc1d58129008a))))))) (q (q (q (q (q (q (w 0x9dc14c802f0126 0x9941ab8263055e 0xd2c01782dd0056 0x1040158299006a) (w 0x148c0618526808b 0xa6c290829909f2 0x104024804509be 0x2c0d4829d0a3e)) (q (w 0x126030858a808b 0x11401780590125 0x84a025c2990082 0x784091871d03be) (w 0x5bc04a811301be 0x16b420c83f70272 0x5640a48357028e 0x12c07180f10a2e))) (q (q (w 0xa7401b83ab006a 0x148400c84e5007e 0xac13182af04ee 0x10414d802f0126) (w 0x147c00580450532 0x6743e3400b853a 0xa640058041005e 0x66245800b8056)) (q (w 0x1a4a015c00b0c6d 0x64294402f850e 0x2640c68280806b 0xc21a84430566) (w 0xc8c01c40378776 0x1c12980aa8073 0xa44144808103f6 0x8240a483d70816)))) (q (q (q (w 0x8b40ac843104de 0x4401b400783b6 0xf401d80fd0b0a 0x137c08e800700fa) (w 0x9bc104852d0072 0x5640ed83e90862 0x8b404380190292 0x148401a84f900c6)) (q (w 0x1e29182b900aa 0xfc27c806300f5 0x6a008c0550a42 0x4427f854f0306) (w 0x148400384e5007e 0x9dc349400780aa 0x1e003850a8023 0x147a00dc00b0e29))) (q (q (w 0x14fc26f8527020e 0x148427c80630056 0x34a015c52300aa 0x8c41b94007800e) (w 0x63c00e81ad0006 0xe0ac84310a72 0xfac0e181150219 0x101c19180030382)) (q (w 0xe00980630292 0x474011805f0a71 0x254002800309be 0x60c09c876f029a) (w 0x14a4293817d00d6 0xe6427c80630482 0xfdc29084e5007e 0xac00380550292))))) (q (q (q (q (w 0x2c23985230032 0x2c1d640038a16 0x8e29f84de800f 0xe6200dc01b09bd) (w 0xc015c589050a 0xd600582aa8007 0x3201bc00b0c85 0x7d40568097007a)) (q (w 0x10c430e83c902d6 0x7d4018400d82b2 0x14842ac854f0a6e 0xc292403180aa) (w 0xe400685228073 0xc01880550a42 0x42c27c400d8a3e 0x148400881da8063))) (q (q (w 0x34018852300aa 0x82c12b858a801b 0x13c03e8021003a 0x4602a852104de) (w 0x8fc14882570cd5 0x9ec13c801104ce 0x10c41e4861d015a 0x15429081f502b2)) (q (w 0x80421e81628063 0x11bc0ea826d044e 0x11040ac84310282 0x8fa01dc41308ce) (w 0x834008843d04ce 0x10c430e84410076 0xee02a852102b2 0xa3c101820d0021)))) (q (q (q (w 0x162c00285be8023 0x8f412b823b0102 0xe3c0f1864e800b 0x88a020c5710b96) (w 0x9ec13c804104ae 0x61c1b0807e808b 0x13603184f88097 0x82c102803d00b5)) (q (w 0x11140ac84310022 0x154290822f0296 0x754136851d00a3 0xd4156827704a2) (w 0xd600581590862 0x10c4008803b056d 0x14e438e863302b2 0x148429482d102fa))) (q (q (w 0x52c222839900aa 0x13401a85288023 0xee00680390a5a 0x874102800500a1) (w 0x11141e480550a42 0x10c413681d50296 0x14b4026851f02b2 0x1601d800d0072)) (q (w 0x95c0e0804b003d 0x9e4018804109f6 0x1014290800504f6 0x50423c846f08ba) (w 0x3402680350022 0x15401c852d0076 0x941cc40038006 0x95c09f8152800b)))))) (q (q (q (q (q (w 0xd7c06e804b03e6 0x13e40e08669013a 0x11bc20281d5045e 0x5241e5814108f2) (w 0x11740468521008a 0x83c02a814108de 0xd400180050a52 0xe4006852d009a)) (q (w 0xe285802b0a46 0x1610f821d0b15 0x93c12582610085 0x2c2c7400d8016) (w 0x18c02381a88017 0x148401f800f0a46 0x13e400084e500aa 0xdac0988682801f))) (q (q (w 0x102c00b84df092a 0x4600980090002 0x137a00fc0f70051 0x4d426f4025864a) (w 0xae3b984de8053 0x137a018c6c909bd 0x15429040358256 0xee08e81208073)) (q (w 0xa020c00905e9 0xe00785e10016 0xbe416282cf0075 0xa005c0410636) (w 0x6ec001400f80ca 0x10609b80028077 0xa021c7b70005 0x9c00140458b8a)))) (q (q (q (w 0xc60188002804f 0x112001c0350005 0x17f201ac195013e 0x28c1298047843a) (w 0x8b414480ad0522 0x15442b4856d0a72 0x564218861d0792 0xee0a3803a8097)) (q (w 0x4ca022c1970089 0x9bc2ff817b04a6 0x1e401e809502f2 0x2b410f80ff0066) (w 0x15b4124804b045a 0x18741e485510ad2 0x50423781590862 0xe4000814907d2))) (q (q (w 0xf618d86508067 0x14c01c803f0481 0x604272404b83ba 0x77400780cb0096) (w 0x514006857a8097 0x441cc400d8046 0xfc0ac82410792 0x8c272800d0a42)) (q (w 0x774029800f0096 0x11c393400d8a3e 0xf4293820302fe 0x174030808f0a5e) (w 0x564120841900ae 0x5940488521007e 0xca007c5230a52 0x149c0228207011e))))) (q (q (q (q (w 0x178407f800b012a 0x57404383e9078e 0x142c08e80390292 0x3c27280010082) (w 0x148c294851f0196 0x8cc08f400b801a 0x7dc2fe804902d2 0x84c030821f043a)) (q (w 0x106401f82030482 0x10c430e83c9015a 0x2c00d400d82b2 0xb405f80928017) (w 0x474285804303da 0x540da8495022a 0xe6438b8088801f 0x4020803903ea))) (q (q (w 0x32c00f800f09ca 0x2c29285290a3e 0x6f4015850a801f 0x21414a81c9092a) (w 0x1624265852f04ee 0xc429387170b3a 0x3600680388023 0xfc0fa80050521)) (q (w 0x3400e8021014e 0x148c018852702ca 0x160ab85ad0022 0xd429683750071) (w 0x38429780270126 0x148c00284e50082 0x11142ed85ad0022 0xc4293814b02ae)))) (q (q (q (w 0x1494294851f001e 0xa424a40058016 0x1428f8013002e 0x64002400b8012) (w 0x148c101804f0a4a 0x149c06580390096 0x3628f8005006e 0xe38b80030731)) (q (w 0x80c027801b0a49 0x2c01c80030a46 0x1401b8527001a 0x1630280038a3e) (w 0x26c029803b02dd 0xc84292803f0482 0xe42d9814907ee 0x14b2004c0030012))) (q (q (w 0x98c29782770cca 0x178401786930c8e 0x139400080410302 0x149c0ab85ad0012) (w 0x1429485b3063a 0x600187a50006 0x1c00080250005 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h55 h59 h61 h79 h90 h95 h97 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577748 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1854,Z3596,(R u1 Z9 1)⟩,⟨(R (R u15 Z750 15) u31 31),(R Z2355 u48 48),Z3880,(R (R u15 Z750 15) u31 31)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2779 u50 50),Z4059,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1400,Z3113,Z1400,Z1400⟩⟩,⟨⟨(R u15 Z318 15),(R u40 Z2021 40),Z3719,(R u15 Z318 15)⟩,⟨Z950,(R u127 Z2422 127),Z3914,Z950⟩,⟨Z1197,(R u127 Z2849 127),(R u97 Z4082 97),Z1197⟩,⟨(R Z1441 u90 90),(R (R Z3225 u125 125) u128 128),(R Z1441 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨Z548,(R Z2191 u59 59),Z3773,Z548⟩,⟨(R u82 Z1011 82),(R (R Z2619 u55 55) u59 59),Z3938,(R u82 Z1011 82)⟩,⟨Z1227,Z2921,Z4120,Z1227⟩,⟨Z1504,Z3327,Z1504,Z1504⟩⟩,⟨⟨(R u15 Z633 15),Z2259,Z3830,(R u15 Z633 15)⟩,⟨(R u18 Z1089 18),(R (R Z2699 u100 100) u114 114),Z4033,(R u18 Z1089 18)⟩,⟨(R u18 Z1297 18),Z2978,Z4160,(R u18 Z1297 18)⟩,⟨(R u16 Z1618 16),Z3500,(R u16 Z1618 16),(R u16 Z1618 16)⟩⟩⟩,⟨⟨⟨Z184,(R u34 Z1910 34),Z3620,Z184⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R Z2380 u102 102) u106 106),Z3884,(R u16 (R u15 Z782 15) 16)⟩,⟨(R Z1176 u95 95),Z2794,Z4064,(R Z1176 u95 95)⟩,⟨Z1412,(R (R Z3120 u123 123) u128 128),Z1412,Z1412⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z2067,Z3733,(R (R (R Z352 u67 67) u69 69) u79 79)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3918,(R (R Z966 u67 67) u81 81)⟩,⟨Z1212,Z2859,(R u97 Z4096 97),Z1212⟩,⟨(R (R Z1470 u31 31) u61 61),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u16 Z571 16),Z2203,Z3791,(R u16 Z571 16)⟩,⟨Z1032,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3946,Z1032⟩,⟨Z1236,(R (R Z2934 u59 59) u61 61),Z4127,Z1236⟩,⟨Z1516,Z3337,Z1516,Z1516⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R Z2297 u61 61),Z3848,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1108 82),(R (R Z2724 u55 55) u61 61),Z4039,(R u82 Z1108 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R Z3015 u90 90) u106 106) u114 114),Z4164,(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3543,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1971,Z3641,(R u1 Z213 1)⟩,⟨(R u82 Z906 82),(R u63 (R u15 Z2398 15) 63),Z3896,(R u82 Z906 82)⟩,⟨(R Z1180 u95 95),(R (R Z2805 u102 102) u114 114),Z4069,(R Z1180 u95 95)⟩,⟨Z1427,(R Z3198 u61 61),Z1427,Z1427⟩⟩,⟨⟨(R (R (R (R Z510 u66 66) u73 73) u90 90) u106 106),(R u34 Z2122 34),Z3739,(R (R (R (R Z510 u66 66) u73 73) u90 90) u106 106)⟩,⟨(R u18 Z983 18),Z2499,(R u97 Z3927 97),(R u18 Z983 18)⟩,⟨Z1216,(R Z2881 u55 55),Z4104,Z1216⟩,⟨Z1481,(R u63 Z3266 63),Z1481,Z1481⟩⟩,⟨⟨(R Z617 u80 80),Z2223,Z3805,(R Z617 u80 80)⟩,⟨Z1058,Z2652,Z3951,Z1058⟩,⟨(R Z1256 u17 17),(R (R (R Z2960 u113 113) u123 123) u125 125),Z4132,(R Z1256 u17 17)⟩,⟨Z1534,Z3463,Z1534,Z1534⟩⟩,⟨⟨(R u16 Z687 16),(R (R (R Z2323 u101 101) u105 105) u125 125),Z3860,(R u16 Z687 16)⟩,⟨(R u82 Z1119 82),(R (R Z2748 u113 113) u125 125),Z4046,(R u82 Z1119 82)⟩,⟨Z1370,Z3086,Z1370,Z1370⟩,⟨Z1751,Z3575,Z1751,Z1751⟩⟩⟩,⟨⟨⟨Z310,(R (R (R Z2007 u99 99) u101 101) u104 104),Z3686,Z310⟩,⟨Z934,(R u127 (R u112 Z2411 112) 127),Z3907,Z934⟩,⟨Z1189,(R u127 Z2841 127),Z4076,Z1189⟩,⟨Z1437,Z3221,Z1437,Z1437⟩⟩,⟨⟨Z522,Z2170,Z3756,Z522⟩,⟨(R u82 Z1007 82),Z2594,Z3934,(R u82 Z1007 82)⟩,⟨Z1223,(R (R Z2909 u104 104) u128 128),Z4113,Z1223⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3273 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z628,Z2232,Z3817,Z628⟩,⟨(R (R Z1074 u69 69) u81 81),Z2682,Z3958,(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2966,Z4156,(R (R Z1283 u81 81) u90 90)⟩,⟨Z1541,Z3488,Z1541,Z1541⟩⟩,⟨⟨(R u16 (R u15 Z725 15) 16),Z2335,Z3873,(R u16 (R u15 Z725 15) 16)⟩,⟨Z1141,Z2753,(R u97 Z4052 97),Z1141⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3094 u59 59),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R Z1769 u33 33),Z3591,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1866,Z3613,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u16 (R u15 Z778 15) 16),(R u112 Z2358 112),Z3881,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1158,Z2781,Z4061,Z1158⟩,⟨Z1401,Z3117,Z1401,Z1401⟩⟩,⟨⟨(R u15 Z320 15),(R (R u40 Z2033 40) u48 48),Z3721,(R u15 Z320 15)⟩,⟨Z952,(R u127 Z2425 127),Z3915,Z952⟩,⟨Z1200,(R u127 Z2850 127),(R u97 Z4084 97),Z1200⟩,⟨(R Z1444 u90 90),(R (R Z3226 u125 125) u128 128),(R Z1444 u90 90),(R Z1444 u90 90)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R Z2193 u59 59),Z3774,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z1012 82),(R (R Z2620 u55 55) u59 59),Z3939,(R u82 Z1012 82)⟩,⟨Z1228,Z2922,Z4121,Z1228⟩,⟨Z1507,Z3328,Z1507,Z1507⟩⟩,⟨⟨(R u15 Z634 15),(R u112 Z2268 112),Z3835,(R u15 Z634 15)⟩,⟨(R u18 Z1094 18),Z2700,Z4035,(R u18 Z1094 18)⟩,⟨(R u18 Z1303 18),(R Z2989 u50 50),Z4161,(R u18 Z1303 18)⟩,⟨(R u16 Z1623 16),Z3538,(R u16 Z1623 16),(R u16 Z1623 16)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u34 Z1911 34),Z3632,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u16 (R u15 Z783 15) 16),Z2382,Z3885,(R u16 (R u15 Z783 15) 16)⟩,⟨(R Z1177 u95 95),(R (R Z2800 u102 102) u114 114),(R u97 Z4066 97),(R Z1177 u95 95)⟩,⟨Z1413,(R (R Z3122 u123 123) u128 128),Z1413,Z1413⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z2074,Z3735,(R (R Z403 u80 80) u104 104)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128),Z3923,(R (R Z967 u67 67) u81 81)⟩,⟨Z1213,Z2870,(R u97 Z4098 97),Z1213⟩,⟨(R (R Z1471 u31 31) u61 61),(R u127 Z3260 127),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u16 Z572 16),(R (R (R Z2217 u99 99) u105 105) u123 123),Z3792,(R u16 Z572 16)⟩,⟨Z1038,(R (R Z2645 u99 99) u123 123),(R u97 Z3948 97),Z1038⟩,⟨Z1245,(R (R Z2935 u59 59) u61 61),Z4128,Z1245⟩,⟨Z1528,Z3339,Z1528,Z1528⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R Z2299 u61 61),Z3849,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1109 82),(R (R Z2726 u55 55) u61 61),Z4040,(R u82 Z1109 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R Z3016 u90 90) u106 106) u114 114),Z4165,(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3553,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z300,(R Z1984 u55 55),Z3642,Z300⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114),(R u63 Z2399 63),Z3902,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1181 u95 95),(R u127 Z2834 127),Z4073,(R Z1181 u95 95)⟩,⟨Z1428,(R Z3199 u61 61),Z1428,Z1428⟩⟩,⟨⟨Z512,(R u34 Z2128 34),Z3741,Z512⟩,⟨(R u82 Z997 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3928,(R u82 Z997 82)⟩,⟨Z1217,Z2889,Z4108,Z1217⟩,⟨Z1490,(R u63 Z3268 63),Z1490,Z1490⟩⟩,⟨⟨Z618,Z2226,Z3806,Z618⟩,⟨Z1064,(R Z2673 u50 50),Z3955,Z1064⟩,⟨(R Z1259 u17 17),(R (R (R Z2961 u105 105) u123 123) u125 125),Z4153,(R Z1259 u17 17)⟩,⟨Z1535,Z3464,Z1535,Z1535⟩⟩,⟨⟨Z715,(R (R Z2325 u105 105) u125 125),Z3861,Z715⟩,⟨(R u82 Z1120 82),(R (R Z2750 u101 101) u125 125),Z4048,(R u82 Z1120 82)⟩,⟨Z1381,Z3087,Z1381,Z1381⟩,⟨Z1754,Z3577,Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z2010 u99 99) u101 101),Z3689,(R u15 Z314 15)⟩,⟨Z935,(R u127 (R u112 Z2414 112) 127),Z3908,Z935⟩,⟨Z1190,(R u127 Z2843 127),Z4077,Z1190⟩,⟨Z1438,Z3222,Z1438,Z1438⟩⟩,⟨⟨(R u15 Z525 15),Z2172,Z3763,(R u15 Z525 15)⟩,⟨(R u82 Z1008 82),Z2610,Z3935,(R u82 Z1008 82)⟩,⟨Z1224,(R (R Z2910 u104 104) u128 128),Z4114,Z1224⟩,⟨(R (R Z1499 u95 95) u125 125),Z3317,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z630 15),Z2233,Z3823,(R u15 Z630 15)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2691,Z3959,(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),Z2968,Z4157,(R (R (R Z1285 u73 73) u81 81) u90 90)⟩,⟨Z1542,Z3489,Z1542,Z1542⟩⟩,⟨⟨(R u16 (R u15 Z726 15) 16),Z2337,Z3874,(R u16 (R u15 Z726 15) 16)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2755,Z4053,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1394,(R Z3096 u59 59),Z1394,Z1394⟩,⟨(R u34 Z1801 34),Z3593,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1867,Z3614,(R u1 Z100 1)⟩,⟨(R u16 (R u15 Z779 15) 16),(R u112 Z2359 112),Z3882,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1159,Z2783,Z4062,Z1159⟩,⟨Z1404,(R (R Z3118 u123 123) u128 128),Z1404,Z1404⟩⟩,⟨⟨Z336,(R (R u40 Z2037 40) u48 48),Z3722,Z336⟩,⟨Z961,(R u112 Z2462 112),Z3916,Z961⟩,⟨Z1210,(R u127 Z2852 127),(R u97 Z4092 97),Z1210⟩,⟨Z1447,(R (R Z3227 u125 125) u128 128),Z1447,Z1447⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R Z2195 u59 59),Z3787,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨Z1021,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3944,Z1021⟩,⟨Z1231,Z2932,Z4122,Z1231⟩,⟨Z1509,Z3333,Z1509,Z1509⟩⟩,⟨⟨Z654,(R (R Z2273 u100 100) u106 106),Z3837,Z654⟩,⟨(R u82 Z1103 82),(R (R Z2721 u55 55) u61 61),(R u97 Z4037 97),(R u82 Z1103 82)⟩,⟨Z1341,(R Z2990 u50 50),Z4162,Z1341⟩,⟨(R Z1628 u31 31),Z3539,(R Z1628 u31 31),(R Z1628 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u40 (R u34 Z1916 34) 40),Z3635,(R u1 Z205 1)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u63 Z2394 63),Z3886,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1178,(R (R Z2802 u102 102) u114 114),Z4067,Z1178⟩,⟨Z1425,Z3177,Z1425,Z1425⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z2076,Z3737,(R (R Z404 u80 80) u104 104)⟩,⟨Z970,(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128),Z3924,Z970⟩,⟨Z1214,Z2872,(R u97 Z4100 97),Z1214⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z2219 u105 105) u123 123),Z3793,(R u16 Z584 16)⟩,⟨Z1051,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3949,Z1051⟩,⟨Z1247,(R (R Z2938 u59 59) u61 61),Z4129,Z1247⟩,⟨Z1529,Z3341,Z1529,Z1529⟩⟩,⟨⟨Z671,(R Z2300 u61 61),Z3854,Z671⟩,⟨(R u82 Z1113 82),Z2730,Z4044,(R u82 Z1113 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z3017 u90 90) u106 106) u114 114),Z4167,(R (R Z1366 u31 31) u59 59)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3560,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R (R Z2005 u99 99) u101 101) u104 104),Z3683,(R u15 Z308 15)⟩,⟨Z917,(R u63 (R u15 Z2401 15) 63),(R u97 Z3905 97),Z917⟩,⟨Z1182,(R u127 Z2837 127),Z4074,Z1182⟩,⟨Z1429,(R Z3200 u61 61),Z1429,Z1429⟩⟩,⟨⟨(R u15 Z518 15),(R u34 Z2131 34),Z3742,(R u15 Z518 15)⟩,⟨(R u82 Z998 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3929,(R u82 Z998 82)⟩,⟨Z1218,(R (R Z2906 u104 104) u128 128),Z4110,Z1218⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3269 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z621 15),Z2227,Z3810,(R u15 Z621 15)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2678,Z3956,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1274,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z4154,Z1274⟩,⟨Z1536,Z3465,Z1536,Z1536⟩⟩,⟨⟨Z716,(R (R (R Z2328 u101 101) u105 105) u125 125),Z3866,Z716⟩,⟨(R u82 Z1121 82),(R (R (R Z2751 u101 101) u113 113) u125 125),Z4049,(R u82 Z1121 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z3092 u59 59),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1763,Z3578,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),(R u40 Z2014 40),Z3691,(R u15 Z315 15)⟩,⟨(R Z941 u17 17),(R u127 (R u112 Z2416 112) 127),Z3912,(R Z941 u17 17)⟩,⟨Z1191,(R u127 Z2846 127),Z4078,Z1191⟩,⟨Z1439,Z3223,Z1439,Z1439⟩⟩,⟨⟨(R u15 Z530 15),Z2174,Z3765,(R u15 Z530 15)⟩,⟨(R u82 Z1009 82),(R (R Z2615 u55 55) u59 59),Z3936,(R u82 Z1009 82)⟩,⟨Z1225,(R (R Z2911 u104 104) u128 128),Z4118,Z1225⟩,⟨Z1500,Z3318,Z1500,Z1500⟩⟩,⟨⟨(R u15 Z631 15),(R u112 Z2255 112),Z3826,(R u15 Z631 15)⟩,⟨(R u18 Z1083 18),(R (R Z2696 u100 100) u114 114),Z3960,(R u18 Z1083 18)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),Z2971,Z4158,(R (R (R Z1286 u73 73) u81 81) u90 90)⟩,⟨Z1546,Z3495,Z1546,Z1546⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z2339,Z3875,(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2767,Z4054,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1395,Z3111,Z1395,Z1395⟩,⟨(R u34 Z1802 34),Z3594,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1872,Z3619,(R u1 Z101 1)⟩,⟨(R u16 (R u15 Z780 15) 16),(R u112 Z2371 112),Z3883,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1165,Z2788,Z4063,Z1165⟩,⟨Z1407,(R (R Z3119 u123 123) u128 128),Z1407,Z1407⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z2065,Z3724,(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3917,(R (R Z964 u67 67) u81 81)⟩,⟨Z1211,Z2855,(R u97 Z4094 97),Z1211⟩,⟨(R (R Z1469 u31 31) u61 61),(R u63 Z3235 63),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R Z2196 u59 59),Z3789,(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨Z1023,(R (R Z2642 u113 113) u123 123),Z3945,Z1023⟩,⟨Z1235,(R (R Z2933 u59 59) u61 61),Z4123,Z1235⟩,⟨Z1510,Z3335,Z1510,Z1510⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z2281,Z3847,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1107 82),(R (R Z2722 u55 55) u61 61),Z4038,(R u82 Z1107 82)⟩,⟨Z1343,Z2992,Z4163,Z1343⟩,⟨(R (R Z1654 u95 95) u128 128),Z3540,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1958,Z3639,(R u1 Z207 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 Z2396 63),Z3895,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1179 u95 95),(R (R Z2804 u102 102) u114 114),Z4068,(R Z1179 u95 95)⟩,⟨Z1426,Z3194,Z1426,Z1426⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z2077,Z3738,(R (R Z405 u80 80) u104 104)⟩,⟨(R u18 Z971 18),(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z3925,(R u18 Z971 18)⟩,⟨Z1215,(R u40 Z2879 40),(R u97 Z4102 97),Z1215⟩,⟨Z1478,(R u63 Z3265 63),Z1478,Z1478⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z2222 u99 99) u105 105) u123 123),Z3803,(R Z616 u80 80)⟩,⟨Z1053,Z2647,Z3950,Z1053⟩,⟨Z1248,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z4131,Z1248⟩,⟨Z1530,Z3462,Z1530,Z1530⟩⟩,⟨⟨(R u16 Z675 16),(R Z2302 u61 61),Z3858,(R u16 Z675 16)⟩,⟨(R u82 Z1115 82),(R (R (R Z2747 u101 101) u113 113) u125 125),Z4045,(R u82 Z1115 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3071,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3574,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z2006 u99 99) u101 101) u104 104),Z3684,(R u15 Z309 15)⟩,⟨Z922,(R u63 (R u15 Z2402 15) 63),Z3906,Z922⟩,⟨Z1186,(R u127 Z2840 127),Z4075,Z1186⟩,⟨Z1430,(R Z3201 u61 61),Z1430,Z1430⟩⟩,⟨⟨(R u15 Z519 15),(R u34 Z2134 34),Z3749,(R u15 Z519 15)⟩,⟨(R u82 Z1000 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3930,(R u82 Z1000 82)⟩,⟨Z1222,(R Z2907 u128 128),Z4112,Z1222⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3271 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z622 15),Z2231,Z3813,(R u15 Z622 15)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2680,Z3957,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),Z2965,Z4155,(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨Z1540,Z3467,Z1540,Z1540⟩⟩,⟨⟨(R Z721 u80 80),Z2329,Z3868,(R Z721 u80 80)⟩,⟨Z1129,(R (R (R Z2752 u101 101) u113 113) u125 125),Z4050,Z1129⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3093 u59 59),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1764,Z3579,Z1764,Z1764⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),(R u40 Z2017 40),Z3718,(R u15 Z317 15)⟩,⟨Z948,(R u127 Z2420 127),Z3913,Z948⟩,⟨Z1192,(R u127 Z2847 127),(R u97 Z4080 97),Z1192⟩,⟨Z1440,(R (R Z3224 u125 125) u128 128),Z1440,Z1440⟩⟩,⟨⟨(R u15 Z531 15),Z2185,Z3771,(R u15 Z531 15)⟩,⟨(R u82 Z1010 82),(R (R Z2616 u55 55) u59 59),Z3937,(R u82 Z1010 82)⟩,⟨Z1226,Z2912,Z4119,Z1226⟩,⟨Z1503,Z3325,Z1503,Z1503⟩⟩,⟨⟨(R u15 Z632 15),(R u112 Z2256 112),Z3829,(R u15 Z632 15)⟩,⟨(R u18 Z1087 18),(R (R Z2697 u100 100) u114 114),(R u97 Z4021 97),(R u18 Z1087 18)⟩,⟨(R u18 Z1293 18),Z2977,Z4159,(R u18 Z1293 18)⟩,⟨(R Z1551 u90 90),Z3496,(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩,⟨⟨(R u15 Z735 15),(R Z2351 u48 48),Z3876,(R u15 Z735 15)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2768,Z4055,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1399,Z3112,Z1399,Z1399⟩,⟨(R u40 (R u34 Z1811 34) 40),Z3595,(R u40 (R u34 Z1811 34) 40),(R u40 (R u34 Z1811 34) 40)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
