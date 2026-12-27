import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14630469699) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 129207314784459) (lf 62129722695729)) (node (lf 3154255887) (lf 62125695688721) (lf 133605361344659) (lf 139104664395965)) (node (lf 3691175955) (lf 30239925518358) (lf 120960977551514) (lf 3178845)) (node (lf 10805780625) (lf 4026925088) (lf 57181517430822) (lf 12482723875))) (node (node (node (lf 4764852231) (lf 16913031292) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 7315628109) (lf 63779392602162)) (node (lf 927820697673220230) (lf 1080961229026328720) (lf 16443449557) (lf 3350935)) (node (lf 7969822186296669536392) (lf 3825639449) (lf 139103322218715) (lf 3309933)) (node (lf 1482915) (lf 1679561) (lf 132506789404873) (lf 15704342563))) (node (node (node (lf 110510650499207) (lf 133055537627226) (lf 110510650499207) (lf 110510650499207)) (lf 15906218155) (lf 113813011087502) (lf 8389566549)) (node (lf 1204243) (lf 100617462112403) (lf 729173) (lf 3326251)) (node (lf 120409073868947) (lf 32438948806682) (lf 6510321753) (lf 13087408144)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 130307900137643) (lf 15369355310))) (node (node (node (lf 13624254603) (lf 16242221170) (lf 13624254603) (lf 13624254603)) (lf 25841342136334) (lf 12396644405983100600336) (lf 7852466233)) (node (lf 14161240211) (lf 7852236853) (lf 123159866572952) (lf 3162439)) (node (lf 2214813719) (lf 68723570860077) (lf 8929278099347788546210) (lf 10201096216)) (node (lf 3825606697) (lf 14564270217) (lf 110016824868412175078228012) (lf 131953610063926)))) (node (node (node (node (lf 1335431) (lf 1876035) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 129206509461643) (lf 132507057856689)) (node (lf 3154239495) (lf 7583703081) (lf 1089990970752647314) (lf 139104597278908)) (node (lf 3691175943) (lf 12282388647) (lf 53332555817045) (lf 3318163)) (node (lf 1335331) (lf 614467) (lf 128108608413863) (lf 1597603))) (node (node (node (lf 9597689991) (lf 15369617486) (lf 9597689991) (lf 9597689991)) (lf 8633913990596238000266) (lf 15906611405) (lf 134706483716307)) (node (lf 1771031555610981269512) (lf 32439284441139) (lf 16443416725) (lf 3244315)) (node (lf 3959644179) (lf 466969) (lf 139103053766861) (lf 3277173)) (node (lf 1482925) (lf 1876173) (lf 1080992019110461608) (lf 16241279011))) (node (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 6510207053) (lf 139104664576181)) (node (lf 5570224147) (lf 102816619585683) (lf 6510288921) (lf 3277107)) (node (lf 10403094669) (lf 102816351084699) (lf 15101296856) (lf 9664503824)) (node (lf 96218610196615) (lf 1035941177416278210) (lf 129758144315562) (lf 133052584837166))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 792729753094504590) (lf 6107603027) (lf 7785349176)) (node (lf 99516071190675) (lf 16443154611) (lf 51133398212635) (lf 3244363)) (node (lf 2147696662) (lf 12685107381) (lf 893029) (lf 123155503644696)) (node (lf 11879653543) (lf 50033081294923) (lf 132507057873069) (lf 13087752250)))) (node (node (node (node (lf 1597579) (lf 15436636262) (lf 1597579) (lf 1597579)) (lf 90068884532266470469812234) (lf 8634058123378647646346) (lf 16175169712)) (node (lf 96216999387275) (lf 132503030849709) (lf 6241853525) (lf 3162371)) (node (lf 100065692762246) (lf 1515577) (lf 68725718605901) (lf 3309923)) (node (lf 811043) (lf 1663171) (lf 1044962122311188646) (lf 14631067738))) (node (node (node (lf 11208351879) (lf 133054732320846) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 5302214727) (lf 16309182643)) (node (lf 97317584773263) (lf 32439284424723) (lf 5973270551) (lf 3260709)) (node (lf 6107389979) (lf 1531963) (lf 15101305045) (lf 3187075)) (node (lf 1368103) (lf 5302198343) (lf 59930565173323) (lf 100067235512366))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 7584096335) (lf 1103514964915290292)) (node (lf 10134659219) (lf 8929043885775664726162) (lf 6510288981) (lf 3309885)) (node (lf 14832607381) (lf 103366643761306) (lf 15101264032) (lf 131951059927056)) (node (lf 127005875364007) (lf 5973286983) (lf 68727060930667) (lf 13087719478))) (node (node (node (lf 112711552835723) (lf 133056611369066) (lf 112711552835723) (lf 112711552835723)) (lf 96768768655502) (lf 7718264915) (lf 68727329366077)) (node (lf 1237015) (lf 16443220149) (lf 50583642390554) (lf 3211601)) (node (lf 1318945) (lf 16980091067) (lf 1941733) (lf 128653061865496)) (node (lf 12416589993) (lf 50033081278475) (lf 139104396091565) (lf 12483076154)))) (node (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 6241755211) (lf 64329148555315)) (node (lf 113811198713999) (lf 132503030833297) (lf 14832804051) (lf 3260675)) (node (lf 119307280490633) (lf 3825655833) (lf 12839492372788973043788) (lf 3309929)) (node (lf 1859747) (lf 11953940565911115726914) (lf 7047274537) (lf 1335397))) (node (node (node (lf 13356032135) (lf 15369715802) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 43435675926542) (lf 8389566579)) (node (lf 792713258540826760) (lf 92484965266054652776169490) (lf 5906153494) (lf 3211559)) (node (lf 14698111123) (lf 32439015923739) (lf 16980353237) (lf 10939924496)) (node (lf 30239724199943) (lf 5302181895) (lf 59380809351210) (lf 113261375242286))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 25841409253391) (lf 6510190609) (lf 1892535)) (node (lf 10403111059) (lf 4094074931) (lf 123709622395033) (lf 3227973)) (node (lf 990895282853200020) (lf 4094124085) (lf 106993846205060452603936802) (lf 10939990040)) (node (lf 8486322021408760414342) (lf 14564270279) (lf 68726792478765) (lf 12214640694))) (node (node (node (lf 918828891648401546) (lf 138554706460786) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288719401) (lf 102158438020455122562727954) (lf 68727262249020)) (node (lf 204823) (lf 31339772698647) (lf 120410684874907) (lf 3162451)) (node (lf 270353) (lf 4094107681) (lf 57731273252903) (lf 11677319203)) (node (lf 15637749897) (lf 99740291179273090748661770) (lf 9298226494919463764140) (lf 131953878499386))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14631329882) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 120410282221707) (lf 7584194609)) (node (lf 5301739535) (lf 3288702993) (lf 1089990970819895490) (lf 139104127525053)) (node (lf 3691175943) (lf 12416639155) (lf 990912328639266970) (lf 3244381)) (node (lf 15100813465) (lf 3758489632) (lf 56631426072614) (lf 12483584058))) (node (node (node (lf 2617434119) (lf 119860592590926) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 14832738507) (lf 63228495937586)) (node (lf 927837190347636870) (lf 1080961229026295952) (lf 14564368533) (lf 3326217)) (node (lf 7969822190145161576584) (lf 466997) (lf 15101305051) (lf 3342701)) (node (lf 1417385) (lf 1745097) (lf 132506789404841) (lf 15704809578))) (node (node (node (lf 92919001325703) (lf 138553095848026) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 13893189774) (lf 8389566517)) (node (lf 1812111379) (lf 102816485367955) (lf 5973385241) (lf 3211569)) (node (lf 120409073868939) (lf 103916399648939) (lf 6510321697) (lf 113259361976336)) (node (lf 88859811084653856798556166) (lf 113812943986823) (lf 129207851638955) (lf 126455514972206))) (node (node (node (lf 10403045515) (lf 16912449637) (lf 10403045515) (lf 10403045515)) (lf 97318524510375) (lf 12396716463577138528272) (lf 7047159865)) (node (lf 14161436819) (lf 12416622771) (lf 1794139) (lf 3211591)) (node (lf 2214813711) (lf 8389107765) (lf 1876069) (lf 13087473688)) (node (lf 3288670217) (lf 15638012041) (lf 110016824881924623227781164) (lf 133053121708086)))) (node (node (node (node (lf 1597575) (lf 1597541) (lf 1597575) (lf 1597575)) (lf 58827831861259) (lf 129207314768011) (lf 16175169768)) (node (lf 5301723143) (lf 7583703057) (lf 1744981) (lf 139104060407996)) (node (lf 100615582834835) (lf 12282388631) (lf 53332555817037) (lf 3162467)) (node (lf 319523) (lf 680003) (lf 15504007335) (lf 13825064995))) (node (node (node (lf 11208302727) (lf 126457662455886) (lf 11208302727) (lf 11208302727)) (lf 8633913991695749628042) (lf 15906480269) (lf 134706483585203)) (node (lf 79724190736521) (lf 63225610018867) (lf 9003002018649834406036) (lf 3178789)) (node (lf 6107127827) (lf 101717107974297) (lf 14832853197) (lf 3309941)) (node (lf 1876141) (lf 1876181) (lf 1049465172316979368) (lf 16241680498))) (node (node (node (lf 110512261177481) (lf 128657893703776) (lf 110512261177481) (lf 110512261177481)) (lf 15906349229) (lf 7583948877) (lf 139104664330421)) (node (lf 3422773267) (lf 133603213631667) (lf 729161) (lf 3309875)) (node (lf 12684845205) (lf 846779546229620890) (lf 123709823844512) (lf 15369109520)) (node (lf 127005338443943) (lf 1035937878814244998) (lf 1062978719843958954) (lf 138550143057966))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 7718215763) (lf 6980042808)) (node (lf 12147957909) (lf 12685090997) (lf 50033349713947) (lf 3293515)) (node (lf 2147696654) (lf 139100906021045) (lf 958565) (lf 10201374744)) (node (lf 12416524455) (lf 58829174317131) (lf 139104127639757) (lf 113262180548666)))) (node (node (node (node (lf 1335443) (lf 15704342595) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 8634058124478159274122) (lf 16175136944)) (node (lf 113809185431691) (lf 97318524493969) (lf 7852466261) (lf 3187075)) (node (lf 1253401) (lf 3825655861) (lf 68725987057749) (lf 3342691)) (node (lf 1368227) (lf 1728707) (lf 1908841) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 138552290541646) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 5302214671) (lf 133605898215603)) (node (lf 97317584773257) (lf 63225878470707) (lf 5570617367) (lf 3309861)) (node (lf 50031738707979) (lf 33539064487979) (lf 139103322218701) (lf 3219847)) (node (lf 30239724216359) (lf 56630151028807) (lf 59930564976683) (lf 102266258800686))) (node (node (node (lf 2885804043) (lf 15435874405) (lf 2885804043) (lf 2885804043)) (lf 26941189349415) (lf 6510206993) (lf 1135041811574325428)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 6510288969) (lf 3350935)) (node (lf 14832607373) (lf 846779546229620890) (lf 123709823844512) (lf 133050571571216)) (node (lf 127005338427527) (lf 7047028807) (lf 62129722712141) (lf 113261912113206))) (node (node (node (lf 11611021453) (lf 138554169589866) (lf 11611021453) (lf 11611021453)) (lf 96218677297294) (lf 6107586579) (lf 68727329235005)) (node (lf 1677910035) (lf 9002857885867424759956) (lf 50033282596890) (lf 3244369)) (node (lf 2214797329) (lf 16980091061) (lf 2007269) (lf 131951596797976)) (node (lf 11879653513) (lf 58829174300683) (lf 132507057627309) (lf 15369453626)))) (node (node (node (node (lf 1006706695) (lf 16241279043) (lf 1006706695) (lf 1006706695)) (lf 102816082649227) (lf 7315497035) (lf 64329148424243)) (node (lf 113811198697611) (lf 132503030800529) (lf 16443416787) (lf 3285391)) (node (lf 6789122479188201341064) (lf 466999) (lf 12839492374438441812044) (lf 3342697)) (node (lf 10773348927599370633250) (lf 1646787) (lf 7584161865) (lf 1876131))) (node (node (node (lf 7305658333200028598407) (lf 126458467762266) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 113813078204559) (lf 7852679253)) (node (lf 792721505079378060) (lf 92487031301390908245950482) (lf 5503500310) (lf 3162411)) (node (lf 12550627467) (lf 32989308665898) (lf 16980353229) (lf 95667175669776)) (node (lf 56628540203047) (lf 56630151012359) (lf 59380809154602) (lf 119858445107246))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 26391433527334) (lf 7584096329) (lf 16242229430)) (node (lf 12013723795) (lf 4094107701) (lf 123159866671304) (lf 3260741)) (node (lf 990895282853200012) (lf 4094124077) (lf 106994141370980030466244642) (lf 95667712540696)) (node (lf 1384489) (lf 15638012103) (lf 68727060930637) (lf 15369420854))) (node (node (lf 1171471) (lf 62125695688745) (lf 133605361361107) (lf 68727262117948)) (node (lf 3691192343) (lf 30790016974886) (lf 120960977617098) (lf 3277139)) (node (lf 794657) (lf 3825606689) (lf 56631493189671) (lf 11678277678)) (node (lf 8560118009301034123400) (lf 99740291233316286277107722) (lf 9298240007367613317292) (lf 133053390143546))))) (node (node (node (node (node (lf 1138823) (lf 15033172035) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 129207314800843) (lf 7584161841)) (node (lf 3154239499) (lf 7583703085) (lf 981901281160872082) (lf 139104597410012)) (node (lf 188423) (lf 12416639143) (lf 120410617757850) (lf 3277149)) (node (lf 15100813457) (lf 1597507) (lf 15638257863) (lf 1597475))) (node (node (node (lf 4764917767) (lf 123159127523406) (lf 4764917767) (lf 4764917767)) (lf 8633913991695816810658) (lf 15906480331) (lf 16443662547)) (node (lf 1187857) (lf 1080961228892078224) (lf 16443482325) (lf 3162383)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 139103053766869) (lf 3285391)) (node (lf 1482921) (lf 1876169) (lf 132506789159081) (lf 16107044899))) (node (node (node (lf 110511187370119) (lf 15033213024) (lf 110511187370119) (lf 110511187370119)) (lf 11879686285) (lf 13893157006) (lf 112434676543674628493180980)) (node (lf 1812127763) (lf 133603213615283) (lf 6510288969) (lf 3309873)) (node (lf 981886983751221386) (lf 103916399648923) (lf 6510288929) (lf 119856431841296)) (node (lf 88859811120682653817520134) (lf 127007083520135) (lf 129758144512202) (lf 128654538260526))) (node (node (node (lf 11476787339) (lf 16913309820) (lf 11476787339) (lf 11476787339)) (lf 97318524510351) (lf 12396716473472743178256) (lf 7785480280)) (node (lf 7748434236364146507923) (lf 12685058227) (lf 51133398278219) (lf 3342663)) (node (lf 2214780943) (lf 8389107757) (lf 827491) (lf 113259898847256)) (node (lf 7046832169) (lf 1044953874296258696) (lf 139104396091627) (lf 138550679928886)))) (node (node (node (node (lf 1204363) (lf 1876163) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 8043708269824413548682) (lf 132506990739632)) (node (lf 5301985295) (lf 91882494582086001678942224) (lf 5973385299) (lf 1139544861982818492)) (node (lf 100615582834823) (lf 12282290327) (lf 68725987057755) (lf 3228003)) (node (lf 352291) (lf 811075) (lf 127008828350631) (lf 13825761358))) (node (node (node (lf 13355786375) (lf 128656685744206) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 1062970472097464460) (lf 16309313747)) (node (lf 97316511015053) (lf 63225878454323) (lf 5973368903) (lf 3195173)) (node (lf 3959644171) (lf 101717107875993) (lf 16980353243) (lf 3342709)) (node (lf 1876149) (lf 1026937276964864194) (lf 1080992018976014504) (lf 16912449571))) (node (node (node (lf 1138699) (lf 131956428636256) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 6510207049) (lf 1135041812513980628)) (node (lf 5570256915) (lf 133603213598867) (lf 5973286937) (lf 3326259)) (node (lf 14832607393) (lf 103366643826858) (lf 123709823844512) (lf 126453501706256)) (node (lf 100616656707719) (lf 1646665) (lf 129207784521898) (lf 102266795671606))) (node (node (node (lf 13624500363) (lf 138553901154406) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 63228026200147) (lf 2072701)) (node (lf 14295441557) (lf 12416622741) (lf 50583642456138) (lf 3342667)) (node (lf 2147663886) (lf 12685107373) (lf 1876195) (lf 15369175064)) (node (lf 11342766217) (lf 58829979623499) (lf 139104127639725) (lf 119859250413626)))) (node (node (node (node (lf 1597587) (lf 15705071722) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 1679437) (lf 1990771)) (node (lf 96216999387271) (lf 132503030849705) (lf 7852499029) (lf 3195139)) (node (lf 3246879176145877778452) (lf 3825655861) (lf 68725987057741) (lf 3178857)) (node (lf 1400995) (lf 1859779) (lf 7584161895) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 123159932829786) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 5302181903) (lf 1099011914909499570)) (node (lf 6493974569610265067656) (lf 63225610002451) (lf 5906251846) (lf 3326245)) (node (lf 10404369013426299748362) (lf 33539064487963) (lf 15101305037) (lf 83572547584016)) (node (lf 56628003282983) (lf 6912811079) (lf 58830516477995) (lf 11677491246))) (node (node (node (lf 5033287691) (lf 15436914790) (lf 5033287691) (lf 5033287691)) (lf 26941189349391) (lf 7583948817) (lf 1990887)) (node (lf 12013707411) (lf 1482805) (lf 6510288921) (lf 3178821)) (node (lf 846764701211852940) (lf 102816283967642) (lf 1859683) (lf 138548129792016)) (node (lf 6715398561535624495238) (lf 729161) (lf 62129722712109) (lf 119858981978166))) (node (node (node (lf 13758505101) (lf 133057014022256) (lf 13758505101) (lf 13758505101)) (lf 1450033) (lf 7718199315) (lf 68726792364093)) (node (lf 1677910023) (lf 1499191) (lf 121510733439179) (lf 3260753)) (node (lf 270361) (lf 16980091053) (lf 1892455) (lf 133051108442136)) (node (lf 15637815465) (lf 58829979607051) (lf 9298240007368016167116) (lf 126456320278586)))) (node (node (node (node (lf 1543626759) (lf 16241942642) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 761933) (lf 63779392733266)) (node (lf 113811198697607) (lf 797232803100295312) (lf 14295916693) (lf 3293443)) (node (lf 7969714099905612644488) (lf 3825655849) (lf 123709890978005) (lf 3178861)) (node (lf 1384611) (lf 1679555) (lf 7584161833) (lf 15435874339))) (node (node (node (lf 9740205152083657170950) (lf 128657491050586) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992683) (lf 13893189830) (lf 7852679221)) (node (lf 792721505079378056) (lf 92487031319405306755432466) (lf 1777753) (lf 3244331)) (node (lf 14698111115) (lf 32989308665882) (lf 9298167940976811344076) (lf 100065222246416)) (node (lf 56628003266567) (lf 6912794631) (lf 58830449360938) (lf 123156980039726))) (node (node (node (lf 10403029131) (lf 16108003440) (lf 10403029131) (lf 10403029131)) (lf 26391433527310) (lf 6510157841) (lf 7852597337)) (node (lf 14161207443) (lf 7852204085) (lf 123159866671256) (lf 3293509)) (node (lf 990895282450497676) (lf 8389107771) (lf 8634112179769926238370) (lf 100065759117336)) (node (lf 3288670247) (lf 13490512009) (lf 68727060930605) (lf 126456051843126))) (node (node (lf 1140973579) (lf 3288719377) (lf 120410819158163) (lf 68726725247036)) (node (lf 3691175955) (lf 30790016974870) (lf 990912328639266970) (lf 3293523)) (node (lf 2214797329) (lf 4026990640) (lf 57181517660230) (lf 12214255651)) (node (lf 1400875) (lf 120410416455883) (lf 1974385) (lf 138550948364346))))) (node (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 120410416439435) (lf 62129655578672)) (node (lf 5301723147) (lf 3288670225) (lf 1089987672217763986) (lf 139104597409980)) (node (lf 450583) (lf 100617327796375) (lf 1810525) (lf 3342685)) (node (lf 123705863905425) (lf 581699) (lf 15638257831) (lf 1335363))) (node (node (node (lf 4765048839) (lf 13825253454) (lf 4765048839) (lf 4765048839)) (lf 8633859947400709554314) (lf 13758980237) (lf 16443662515)) (node (lf 3288473615) (lf 1466419) (lf 14832803989) (lf 3244303)) (node (lf 1269787) (lf 466985) (lf 14832853205) (lf 3228021)) (node (lf 1876137) (lf 1745101) (lf 1080992019110461640) (lf 16107462768))) (node (node (node (lf 92919001391241) (lf 15369764960) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 113813011087502) (lf 139104664576213)) (node (lf 3422740499) (lf 133602810945683) (lf 794713) (lf 3162419)) (node (lf 14832378011) (lf 103916399583387) (lf 53332488683552) (lf 123154966773776)) (node (lf 100617059377319) (lf 127007486173319) (lf 129758144512170) (lf 131953073193006))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 96218744414351) (lf 1728595) (lf 7785480248)) (node (lf 10268876947) (lf 12148170901) (lf 51133398278171) (lf 3162443)) (node (lf 1812127759) (lf 11658900734477227950124) (lf 860261) (lf 119856968712216)) (node (lf 7046897705) (lf 1663051) (lf 132507057873101) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 15435874371) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 8634004080183119200394) (lf 132506990739632)) (node (lf 81605370723237347941498886) (lf 97318524526737) (lf 6241820755) (lf 1139544861982818492)) (node (lf 83573018345606) (lf 828762948696850582) (lf 68725718605909) (lf 3260771)) (node (lf 417827) (lf 1630403) (lf 15503777959) (lf 14630469667))) (node (node (node (lf 10134610055) (lf 131955220676686) (lf 10134610055) (lf 10134610055)) (lf 3288703019) (lf 1695823) (lf 16309313715)) (node (lf 88520417992841) (lf 63225475784723) (lf 5973368855) (lf 3227941)) (node (lf 6107127819) (lf 101716906541208) (lf 139103322218709) (lf 3252619)) (node (lf 1026919682631073954) (lf 1630279) (lf 1925227) (lf 16912769148))) (node (node (node (lf 2885787659) (lf 133055940280416) (lf 2885787659) (lf 2885787659)) (lf 8707709976289488486540) (lf 7583948873) (lf 1135041812513980596)) (node (lf 5570453523) (lf 6863008549520194945170) (lf 729113) (lf 3277117)) (node (lf 14832279693) (lf 103366643826842) (lf 15101296800) (lf 128652524994576)) (node (lf 100617059360903) (lf 598087) (lf 1941613) (lf 12214362166))) (node (node (node (lf 9731940491) (lf 131957099724906) (lf 9731940491) (lf 9731940491)) (lf 96768768688270) (lf 63227623530515) (lf 68727329366109)) (node (lf 954862087250813074) (lf 16443187381) (lf 50583642456090) (lf 3178833)) (node (lf 1745010702) (lf 139100906021037) (lf 1908965) (lf 126454038577176)) (node (lf 15637749927) (lf 58829979639883) (lf 139104396091597) (lf 123157785346106)))) (node (node (node (node (lf 873787397950750854) (lf 16107044931) (lf 873787397950750854) (lf 873787397950750854)) (lf 102815948431499) (lf 630859) (lf 64329148555347)) (node (lf 113809185431687) (lf 132503030849681) (lf 14564368595) (lf 3227907)) (node (lf 3246879176145877778440) (lf 3825655849) (lf 12839366271999406669900) (lf 3211625)) (node (lf 1466531) (lf 696393) (lf 7047274569) (lf 1876003))) (node (node (node (lf 13355901063) (lf 14630559834) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 43435743043599) (lf 2007157)) (node (lf 720655664502898824) (lf 63225878437907) (lf 5906251798) (lf 3162407)) (node (lf 12550627475) (lf 33539064422427) (lf 16980386013) (lf 9663963152)) (node (lf 56628540153895) (lf 6912860231) (lf 59380809351242) (lf 13087653934))) (node (node (node (lf 2885902347) (lf 15704342629) (lf 2885902347) (lf 2885902347)) (lf 26941189316623) (lf 7584096333) (lf 1990839)) (node (lf 14161191059) (lf 3825639475) (lf 123709622493337) (lf 3195205)) (node (lf 990879889287708812) (lf 1548349) (lf 63229100089443) (lf 10200834072)) (node (lf 8486285992611741450374) (lf 860233) (lf 68726792478797) (lf 123157516910646))) (node (node (node (lf 13758734477) (lf 138554572243056) (lf 13758734477) (lf 13758734477)) (lf 3288719405) (lf 63228026183699) (lf 68727262249052)) (node (lf 3691192343) (lf 31339772796951) (lf 121510733373595) (lf 3342673)) (node (lf 6509830169) (lf 4094107697) (lf 57731273482279) (lf 138548666662936)) (node (lf 15637881001) (lf 99739700883462732043010058) (lf 8855504637150434525356) (lf 128655343566906)))) (node (node (node (node (lf 2617368583) (lf 16912449603) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 893005) (lf 63779392733234)) (node (lf 783705509597364358) (lf 1080961229026328744) (lf 14832836821) (lf 3326211)) (node (lf 7969822190145161576596) (lf 3825655833) (lf 123709890977997) (lf 3244397)) (node (lf 1417379) (lf 1745091) (lf 108807456308923179341512744) (lf 15436374118))) (node (node (node (lf 84122371432583) (lf 131956025983066) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 113813011087502) (lf 68727329415253)) (node (lf 792721505079361672) (lf 102816619602099) (lf 6510288981) (lf 3309867)) (node (lf 14698373275) (lf 32989308600346) (lf 1843297) (lf 102264245534736)) (node (lf 56628540137479) (lf 98531217785703672605851654) (lf 130307900334283) (lf 11677769774))) (node (node (node (lf 11476770955) (lf 16241279077) (lf 11476770955) (lf 11476770955)) (lf 26391433494542) (lf 7584096273) (lf 7852597305)) (node (lf 12013756563) (lf 4094074901) (lf 119311240331416) (lf 3342661)) (node (lf 990895282853150860) (lf 68723570860085) (lf 8929260084949279064226) (lf 102264782405656)) (node (lf 3825541159) (lf 15638143177) (lf 110016382146554406048989228) (lf 128655075131446))) (node (node (lf 1140973575) (lf 7583703087) (lf 133604958691475) (lf 139104664527069)) (node (lf 188435) (lf 30790016876566) (lf 120960977617050) (lf 3342675)) (node (lf 6509830169) (lf 4026990624) (lf 57181517660198) (lf 12215148598)) (node (lf 32438747504683) (lf 129206509478091) (lf 7584194665) (lf 13826023502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cea43dc5690bc1 0x15f243ec28b04fe 0x15fa43fc387071a 0x972440c18b0322) (w 0x19422148838102 0x221e2ca8848910b 0x1dca444c4d50edd 0x5a2445c84d09aa)) (q (w 0x264221488d8262 0x22264448848911f 0x1fba448c127069d 0x165433248938262) (w 0x21a422f874c912b 0x1b7438486b2912f 0x13ea44cc3990336 0xebc21e489b880a))) (q (q (w 0x227e0318442913b 0x1c7a450c4070a02 0x17862f086af0e5e 0x96a451c21d04e5) (w 0xc422248a58376 0x22a613f8382914f 0x1112455c1071119 0x22be03d88ad875e)) (q (w 0x5ec458c13102d5 0x22d6103825c9167 0x22de0bd81790e8d 0x22e60cb82cd002d) (w 0x1aac363c7310d8d 0xbea15dc19b0576 0x16242d548bb8636 0xd741be48bd87b6)))) (q (q (q (w 0x190c1af8678917f 0x22461ab88909183 0x5dc461c0f702d9 0x8f41208686918b) (w 0x23261ae837e918f 0x179430548cb82f6 0x233e39786d8919b 0x234628b83990e06)) (q (w 0xd3a469c5e50b89 0xcb408d48d586e2 0x4e409e801691af 0x23663f487830fda) (w 0x1e464018791002d 0x236409f81370276 0x1ebc410801691b3 0x1e54403801691b7))) (q (q (w 0x1fa43c180168f2b 0xeb4299854e8f07 0x23762a884d909ae 0x237e299852f0759) (w 0x238629483fd0a01 0x5a471c5210a9d 0x13ea3cdc3ad0f36 0x1a12472c3910726)) (q (w 0x5a473c5710ae6 0xeb23bfc7d10efe 0x131c3eb48e98a52 0x23b618d87d691d7) (w 0x1f443ed88dd0fc9 0xaf434d86c891bb 0x1b541cc469b8d62 0x15c42b9868691df))))) (q (q (q (q (w 0x21943d781ae91e3 0x66c35086b48f5f 0x1ad610e826a8d43 0x66a479c21d0b91) (w 0x19c04f45e18bc2 0xf2a47ac445087a 0x74413948f7871e 0x111422183cb00da)) (q (w 0x11c441d48f98136 0x160247ec86b11f7 0x1edc00b48ff8b2a 0x1e3400b49018ef6) (w 0x155c425478d8ffe 0x241610d826e9207 0x64c0eb49078136 0x24261ef861283af))) (q (q (w 0x1112485c5a107c9 0x164c309490d878e 0x24462e78610921f 0x184a489c5cf0c19) (w 0x7c414e491583ee 0xe3c1c8843c922f 0x246e2b885f89233 0xd3a48ec0370889)) (q (w 0x1a4248fc2e305d6 0xc35589218e62 0x80410489238336 0x82631d86688403) (w 0x182a492c20704c1 0x52c08d49278b9e 0x24ae153830e9253 0x1a4634986910005)))) (q (q (q (w 0x1112349c4070885 0x18e4310492d8072 0x9c411d8228925f 0x654139493184e6) (w 0x1ec2498c9310326 0x18e433d49338636 0x24de0dd8582926b 0x24e60cc856d0abd)) (q (w 0x24ee034806b0b99 0x173249ec405088d 0xe0a49fc06500ce 0x117c41749418636) (w 0x25162ca866a9287 0x1a124a3c5e50b8d 0xd5c34449498c6e 0x1794342494b8c6e))) (q (q (w 0x253e34185c4929b 0x157e32b86590abd 0x231a474c52511d1 0x19424a8c1a90ca2) (w 0x173c4a449538942 0x254411349498c3a 0x25560a084fe92a3 0x255e34582f10d09)) (q (w 0x256611e824304dd 0xcf24adc1e904dd 0x18dc343495d8566 0x18d417282ce92bf) (w 0x11124b0c6570d12 0xa4c13849638782 0x259e2d0860a92cb 0x184a4b4c5cf0b6d)))))) (q (q (q (q (q (w 0x1294345496b84ea 0xe441c9850492db 0x1be639886f892df 0x1b9a4b8c5930af9) (w 0xfdc36a86e78e62 0x18e441949738732 0x25de290854892eb 0x16424bcc4050a09)) (q (w 0x9f43a8497b8b26 0x94413f897d8f8e 0x25f643e897c92ff 0xd524c0c5d10cf9) (w 0x125c2a4498383fa 0x125c24c8548930b 0x262628f83ac930f 0xeb24c5c51f09f5))) (q (q (w 0x6a4152498d893e 0x18440fa85aa931f 0x12641d649918c16 0x262628e89889327) (w 0xa824cac4cf0cd1 0x16da150c2a30346 0x1d6400b42a39292 0x248436a47598ec6)) (q (w 0x248a490c3990006 0x194a4cbc2a90562 0x5a329c68105e2 0x137c2a8419d833a) (w 0xd52340c3a1074e 0x128434249998596 0x267624b84fa9337 0x267e3d883190eb5)))) (q (q (q (w 0xeb22aec56d0ab9 0x10f2025c1a70096 0x148434449a1880a 0x2696040873c9347) (w 0x66a4d3c6890f95 0x108c27f469b8d36 0x3e40b449a98a0a 0x16362c689389357)) (q (w 0x13b24d6c6390cd1 0xfc449049af8a1a 0x1ac20749b187d2 0x19424d9c4ff09f6) (w 0x17e24dac2e90c56 0xce431145f98852 0x18dc33249b78b7a 0x170c1aa49b98b26))) (q (q (w 0x26ee2e885b68b87 0x13c24dec13109e1 0x233c37949bf8866 0x2482467c4610732) (w 0xeb24e0c47308d2 0x243a4e1c4d909ae 0xe0c33589c584ea 0xbc41a649c78652)) (q (w 0x143427849c985d2 0x256e4ad82729397 0x23d6222803111e9 0x1bb244fc06b113d) (w 0xc1fc869f0da6 0x273e1fe8442939b 0x1eca4e8c4510f79 0xd5c1a849d3869e))))) (q (q (q (q (w 0x275e041816c93ab 0x1f1a4ecc07b0881 0x41c0b449db88a2 0x277e283854693bb) (w 0x154a4f0c1e903ad 0xdc43e549e3897a 0x14344d389e58a1a 0x1d6c078811e934f)) (q (w 0x27a6286854693cf 0xe624d3c507134d 0x41c25c46df8dbe 0x27b62a487bc93d7) (w 0x1f1c4f7c5950af9 0x1edc1e5843c93e3 0x27d64f587b093e7 0x27de1db84c70cae))) (q (q (w 0x27e625084a50a91 0x12aa4fdc1870aa1 0x27aa4fec50701da 0xedc4fa49ff876e) (w 0x195c3e189f30f72 0x280e29885489403 0x1ef45008a05897a 0x1f0c4f987b913ee)) (q (w 0x27de29384fa93e7 0x18dc2e7850d0ced 0x1eec4f686470f96 0x272a500c4a50942) (w 0x1edc45c87b30262 0x281e4ff87b89397 0x1f0c4e58a098812 0x272e32b87b107ce)))) (q (q (q (w 0x1ee2505c9330cd5 0x16545054a0d88a2 0x1f2c2f287c7141f 0x1ef432b87c31396) (w 0x16fc50086350f76 0xc7c17e49cb93e6 0x14c42554a1181f6 0x354508875b09ae)) (q (w 0x1edc3bd8a09002e 0x195c31a82a70f62 0x16fc50089cb0f86 0x280c3de44ab93e6) (w 0x12ae25584bd098e 0x272e25e84c713d9 0x1ee41db852713d6 0x195c3d884ab080a))) (q (q (w 0x1522255c7c313e6 0xcc21e49f38942 0x131c4f54a038886 0x27b43e183b71413) (w 0x280427d84050f72 0x195c3d884a1094a 0x1f0c5018a069403 0x131c503c6570f62)) (q (w 0x27aa509c7bd0956 0x25c2228a15875e 0x1f1c3d8845f0e76 0x269c4b087ca942f) (w 0x25863bd85070a1a 0x131c4d3c17b0a8d 0x284c2df89611433 0x12ac50080070f7a))))))) (q (q (q (q (q (q (w 0x281c25549618f76 0xbf2255c961140a 0xa9c3d881071266 0x12ac2df86350cae) (w 0x16fe4fb84ab9402 0x1522499c1710a9d 0x28243d84961897a 0x14744b089f493ef)) (q (w 0x1ee41db89f70f7a 0x195c25585bf080a 0xf2a255c6550f86 0x27aa1e5c43d1406) (w 0xedc22887bd12c2 0x195c3d883cb0f72 0x1f1c21484250f86 0x1edc25583ad0bce))) (q (q (w 0x12d2255c6550f82 0x285c3dc45bf876e 0x15224fac7c708a2 0x1cc436a49f78852) (w 0x19042ad83990e16 0x1c2439546d5889e 0xb741cc86450dba 0x116c332866b08ae)) (q (w 0x1b641cc470b8b2a 0x1ee44e585be8db3 0x1edc21284290796 0x27d400b49cb8f86) (w 0x1dec12085cd0812 0x19b4385477b8f6e 0x11443dc877b0bf6 0x1f043df87b5098e)))) (q (q (q (w 0x12644f687c30f8e 0xeb4245847f092e 0x18543db87c11396 0x1954255862d08ce) (w 0xf9c1e5447f8cae 0x41c25b470b89da 0x131c4e5c7b10ef7 0xeb424b849913da)) (q (w 0x119c32b847f0bce 0x11fe3db87c10956 0xf2a255c1310681 0x28343db89ed87fe) (w 0x27b64f683ac93eb 0x160a4c5c4011315 0x27d43e34a01803e 0x1ee44e887c693eb))) (q (q (w 0x1b7636e839893a3 0x1eca502c3290eb5 0x182a503c13106e2 0x50c2824a098b26) (w 0x284e08382fc941b 0x1f0a50bc8950f8d 0x285c3e149f193e2 0x286e4c887c6942f)) (q (w 0x103250ec50d134d 0x287e2e385c500da 0x28863dc84050795 0x191c511c52f0d09) (w 0x289e34287ca944b 0x1ec2514c5070a1a 0x14e43424a2b820e 0x154250eca1d0f96))))) (q (q (q (q (w 0x15544f84a2d897a 0x1edc2718a1f145f 0x1f0c3dc83b7074e 0x14744b089fe9463) (w 0x195c3d88a310f76 0x26443e187b908fe 0xa518c47f0f82 0x1c24278869d025e)) (q (w 0x171438889fd07ce 0x156c23981bf0eb6 0x160425e84cf0aaa 0x1ed44f589f10976) (w 0x16542d787bf0ef2 0x28ce08387c30f8e 0x12b43ad89fd0e15 0x282c3db84bd099e))) (q (q (w 0x1f1c2ca87b11466 0x127c2a8470b8f86 0x185438549fd8a9e 0x1c2e518847f0cae) (w 0x1c2a519c51d1135 0x28c451987bb1322 0x2872385c47f0f82 0x11fc38587bd098e)) (q (w 0x28c62c9860c943b 0x1ef43db89db1441 0x264450e87bb0e16 0x1712385c47f0f82) (w 0xedc4b08423145e 0x27c250ec7c30f72 0x1de43da8a170daa 0x1f1c3e183b70f7e)))) (q (q (q (w 0x27c646f86848dab 0x10542d78a1d0da9 0x27c43e589910f72 0xeb423f861513da) (w 0x28863e087b70e16 0x28843de899113e9 0x1edc3e0870b075a 0x287444a470b88fe)) (q (w 0x1f1c4fc83ad13da 0x18dc3e187b70f82 0x1f044c8847f0e16 0x18dc44a49f588fe) (w 0x1ef42638a1b13f3 0x11fc3e0870b13ea 0x8f4111470b8f86 0x195438549f58686))) (q (q (w 0x286e041816a8e17 0x24e250ec33f0f65 0xe3c2c64939872a 0x15760cc855c8b1b) (w 0x752169c19705a5 0x15cc32641d58326 0x12161c984848c9b 0x1582328c5730ca1)) (q (w 0xe3c1e445618332 0xb460cb82d08793 0x892111c1950445 0x6541144225832a) (w 0x89e0ca82268453 0x120a206c3910819 0xe4c24344838726 0x12261c98488890f)))))) (q (q (q (q (q (w 0x22f20ecc19303b1 0x15cc32748bd8ade 0xb3e0cb82ce8c9f 0x1042115c1950455) (w 0x15c42fb44118722 0x103e1c8840e8bef 0x16a2209c3910825 0x15bc2d345a98ade)) (q (w 0x16b62b785ac8b4f 0x17d22fdc5710bf5 0x15bc2d545f58ae2 0x254e2b989528b57) (w 0x26d22afc1990abd 0x129432949b58ae6 0x27d60cb89f48ca7 0x167a107c18d041d))) (q (q (w 0x15ac322459f8ace 0xfee1c483fa8c8b 0xfda1fcc38907f1 0x63410843f78712) (w 0xaf60c782bc8423 0x70215cc18f0571 0x15a42f141c18316 0x177e2b485de8bc7)) (q (w 0x83223cc38b08f1 0x62c0e2420d831a 0x70e0c581c2838b 0x15621dfc387077d) (w 0x6442ad45598322 0x242e1e0890a8ab7 0x273215dc18f0575 0x4447c49cd8712)))) (q (q (q (w 0x8060c6820091f3 0x27024d8c3891361 0x6544a849c18716 0x1a7634e800292a3) (w 0xa34fc69f0005 0x1a5c00146958d2a 0xe34c80028d2f 0x66a34cc6ab0335)) (q (w 0x1abc0cd46ab8d5a 0x1abe358819a8d5b 0xe620cdc6b30335 0x1b6c1cc46b18dae) (w 0x1ace39886e08733 0x1ada352c7310d49 0x1cc435d46b78e62 0x1a5639986948d77))) (q (q (w 0x1ac2355c7330d55 0x1cbc38646b18e66 0x1b6e39787268daf 0x1ab234bc72f0d2d) (w 0x1cbc36c46ad8e5e 0x1b86392870e8db3 0xa37ac7250de9 0x1c9435740038e4a)) (q (w 0xe6639283988d5f 0x1bf2375c7090dd5 0x1c2434e46fd8e12 0x1b7638486dc8d3b) (w 0x1b02351c6d30d45 0x1b4c36646c18da6 0x1a7e369869e8d9b 0x5a0c9c193002d))))) (q (q (q (q (w 0x66400b41a18342 0x6260c480168333 0x5a0cac195002d 0x67c00b4197832e) (w 0x1b4e3c38016833f 0x5a384c799002d 0x1eac00b470d8f3e 0x1c963d380168e1f)) (q (w 0x5a393c7a3002d 0x240d740178e72 0x3e00781ae8013 0x6ba009c013035d) (w 0xe342ac41af8f12 0x156e1c6855a8ab3 0x156a2acc5650ab1 0xe542ae455b8aca))) (q (q (w 0x15862b685608e5f 0x157a398c1ef1179 0x126c4da455f872a 0x194e2b986528e67) (w 0x6220ccc3950331 0xe1436941898f0a 0x1b4e4058708870b 0x1c320d7c80d035d)) (q (w 0x207438747099022 0x1c3e40c87248e1b 0x5a392c8150e4d 0x1447c40178e82) (w 0x1edc4c383ac8e4f 0x1b7239cc70b0f82 0x10e23c3c4cb0982 0x1e2627984bb02ce)))) (q (q (q (w 0x108c4c889610da9 0x27b42e287cb0f72 0x1054312862d13e2 0x1f043db8739074e) (w 0x1c2c23f85af0c2a 0x16ac30946d58caa 0x246c12381a30e73 0x1e7e1bb86668f33)) (q (w 0x65a3d1c6070cf2 0x26aa3d3c00f0012 0x5c40c1875b0262 0x22f6283854e8f57) (w 0x226247cc3ef09d9 0xca41c1498787aa 0x165c2cc8898936b 0x2886034822693e3))) (q (q (w 0xd541a7823d044d 0x28ce00680e1145f 0x224633d889109dd 0x12da51ac69d0d95) (w 0xff41e54a3781f2 0x14c629883ac9473 0x284251dc7b70f82 0x135c31a875b054e)) (q (w 0x28ec4f98549092e 0xeb432b87b10aba 0x27ce36a87b70f82 0x6fc22780511381) (w 0x160421c84f109da 0x1ee42ca83ef076e 0x108c4c883cb0f8e 0x1f043db85070852)))))))) (q (q (q (q (q (q (q (w 0x1ec43e187790f7e 0x1eec4f984150cae 0x137a36ac6d50f8a 0x153c2a48a118306) (w 0x27cc1d386d5147b 0x28fe2f789908dab 0x1cec520c10713ad 0x1ee40b884df030e)) (q (w 0x147c51c854f0a92 0x1ec44f983a70daa 0x104236ac7b70cae 0x27ce222843d00ce) (w 0x182c30982471235 0x1f144dd87c69487 0x1a2412585f6948b 0x1a7a511ca23148f))) (q (q (w 0x5b4524c10501fe 0x29361b286a09497 0x2482527c3e70885 0x1b52528c3b90762) (w 0x6142a746d58caa 0x89a52ac53514a7 0x7943504a5780ca 0x267e4cf838294b3)) (q (w 0x1bfa52dc2750705 0x244804a5d8d3e 0x5aa52fc00f0026 0x119c27f4a6180f6) (w 0x2482532c12714c7 0x11c42774a678996 0x18742d8867694d3 0x23dc22245b189da)))) (q (q (q (w 0x1044535c067000a 0x29be51d854894db 0x29c644882a70c41 0x1a22539c49b0d11) (w 0x9042fd4a7586e2 0x29e62e285cd14ef 0x19a253dc0310325 0x27f41d64a7d863e)) (q (w 0xdfa53fc7b70f82 0x2a0e3448a8186ae 0x28da542c3b11361 0x2a0c3e54a37899e) (w 0x2a1e19489ac9507 0x2a262ef86dd0e41 0x2a2e35587170b3d 0x2a0e1948a871505))) (q (q (w 0x135c2508a8d8eb6 0x29fc0b88a6f097a 0x28ec3db87c1075a 0x225251dc6d50f92) (w 0x22bc25c4a6f8c72 0x227c501890094ff 0x28dc3ad44f989f2 0x2a4632c87b0951f)) (q (w 0x26aa549c1731355 0x13fc093854f02e2 0x1a843838516952b 0x78411b83230bae) (w 0xe041bf867b0cf2 0x14fc3bc87bf06ba 0x226228bc63902e2 0x5b2383c5dd0bb6))))) (q (q (q (q (w 0x1b941df4a9781f2 0x291c3424a998d3e 0x2a6e09384fe948f 0x29e254ec1270a01) (w 0x49c4ee4a79880a 0x2a8629a8a3a953f 0x289e31b8639144d 0x60c43e89b50eb5)) (q (w 0xbc4345487d82e2 0x2a3e0c18a8e936b 0x21f2178c2f10ca1 0x14d42a4487d830a) (w 0xa9c1a74aa39476 0x2a842a74aa5824e 0x182c2c986649543 0x2aa631c85e7154f))) (q (q (w 0xbc634282f10d15 0x178a555c4230b89 0x16f4556c5b70466 0x297e3e08a5e955f) (w 0x279628389e50d15 0x19543d889ff0f85 0x1ee43e489ff8cae 0x15c062869e9563)) (q (w 0x2ace1f785bb09e6 0xec41dc850b0dbe 0xfbc25a84b709da 0x17941d687c50916) (w 0x1f043db85cf0bde 0x2ad63bc87b50f7e 0xc4419489e7096d 0xbc451384a90cd2)))) (q (q (q (w 0x2ad430a85071452 0x279e3de87b908e2 0x289e33281e70b3d 0x155c30b8a298cd2) (w 0x1b6438b871f155e 0xfbc47c846d0d62 0x11444f387c6955f 0x282a4f3c7b90f7a)) (q (w 0x264430586590b26 0x112455787c50bca 0x1ed43df87c1089a 0x279c22887c70f96) (w 0x1eec3dc87bd1562 0x14ec1d649e78f96 0x90c3454a0b8a72 0x131c4f34ab18c22))) (q (q (w 0x1a8439149e78f7a 0x18dc1b98686956f 0xa642c98a5f0cca 0x1cec308860b0536) (w 0x266a55cc7cb08a6 0x12f44d3499b893e 0x2ad255dc9e70f7a 0x266c1784ab588e2)) (q (w 0x12f430a8ab5157b 0x12f44ff87b8956b 0x2aec2838ab50f92 0x1ee43de89e713a2) (w 0x13ca4e8c7cb0f76 0x4c427949e7936e 0x11342248aae93ff 0x2ad62e88676955f)))))) (q (q (q (q (q (w 0x19dc33d82390bbd 0x2afe38f85de9577 0x2ae63e585e51571 0x199433b8593124d) (w 0x66a493cab90c72 0x19ec16d81e70bb2 0x26b436e86650cee 0x23e4557846d0c72)) (q (w 0x113422489270f8a 0x1de43da87bf098e 0x1504493c4510f8e 0x2ae61d182f0955f) (w 0x173c2f28ab30f89 0x1d6a559c7790f6a 0x114c39d8181138e 0x2acc55c89d102e2))) (q (q (w 0x12d41dc83b10dbe 0x1ed43df8471096e 0x1854271853f085e 0x1f2c284850b0a0e) (w 0x11443e389270a1a 0xf6c3054927955e 0x2abe1b2819a93a3 0xee425c801d0871)) (q (w 0x2b062a08a189567 0x199433582dd0c89 0x1f0c32a87c89587 0x1f12493c927158b) (w 0x2b1e2e785e50b76 0x1a2c4f283571439 0x11344e08053158e 0x13942738ab30872)))) (q (q (q (w 0x1f1c49383b7096a 0x141c3bc87bf08a2 0x286428687cb0a16 0x21c21c49279582) (w 0x112436f869f07e6 0x17943e28105089a 0x28763bc87b50f7e 0x1ed43df844d0731)) (q (w 0xb6c36e8aae9583 0x199433c81e70b2e 0x1bec23c8639135a 0x28743e585151582) (w 0x1de43da87bf0b9e 0x12d425c80c9091e 0x18dc5534a1d876e 0x18e45534aaf8d0a))) (q (q (w 0x1bec23c8aaf0f96 0x32450e841d1582 0xedc25a84b9091e 0x28762638507124e) (w 0x1462553c3270335 0x1efc557c6d90e06 0x2a42560c66d0f6a 0x2a4631084b705ee)) (q (w 0x2b0431d848f0412 0x11e2560c7c3158a 0x2b2625a84b90192 0x2b1431c8a271359) (w 0x1f2c28986b10e2e 0x1efc22684491582 0x17f426389270f6a 0x10942074927943a))))) (q (q (q (q (w 0x289e17b82b8943b 0x1712493c92713b5 0x2da4edc5e70802 0x10642db4ac1884e) (w 0x249c4d34ac58842 0x1b743908aba924f 0x249e2638926934f 0x194255ac6391569)) (q (w 0xdbc1134abb85d2 0x18ac1a74acb86aa 0x4fc1a74acd8d12 0x2b4613a80bc959f) (w 0xd541a882e505a1 0x2b561ef88cc95a7 0xd4256bc3df0c15 0x2b6e1108ad98276))) (q (q (w 0x121a56ec0e701c9 0x262c56fc50101c2 0x10061d3851f0802 0x262e49385230f79) (w 0x12f426c8a870eb5 0x2a1e49387bd0a92 0x1ef42008a3b1316 0x10063e587c9124e)) (q (w 0x28ec55184bd1551 0x153a4c5c9270f7a 0x1ef43dd8471151e 0xcd433d4aa9924e) (w 0x2aa4283862109de 0x18e420087bb08e2 0x1f0a200c7cb0f92 0x82425a83b71522)))) (q (q (q (w 0x152428b84bd08d6 0x1ef427186390a9e 0x148c3e287c9124e 0x27fa28bc9270f7a) (w 0x1eec2388aa987de 0x1f2420087c50a2e 0xdfa200c7b30f96 0x152426c835d140a)) (q (w 0x249c3de854f02e2 0x148c49387bd0daa 0x1ef420087b30f96 0xd741c04517924e) (w 0x1ec2570c275140b 0x1d6c07d8ae38cae 0x154425e84d90972 0x19543e183b70f56))) (q (q (w 0x1b5428b87bb0f66 0x100620089270f7a 0x28f228bc98b0f91 0x23e23d5ca3b074e) (w 0x141c28f87bb08e2 0x28ec28b87c50f56 0x145e3e489270f7a 0x1ef42918a870f91)) (q (w 0x1eae3e58517124e 0x5c425e84d91519 0x249c3de854f0a92 0x262c2838a709317) (w 0x18e43d587bb08e2 0x145c1d1864d0f92 0x1ef228bc7cb0802 0x1eae2388927151e))))))) (q (q (q (q (q (q (w 0x12e24c5c1051361 0x2a1e1db8a7181f6 0x195432b87c30f62 0x152425e84d90eb6) (w 0x198433d4a8d8daa 0x1d6c54387c2951f 0x154425e84d90caa 0x2a1e32b87b10daa)) (q (w 0x2b9649387bd0a2e 0x1cec3ad80831185 0x2b940b881850306 0x1ef428b86570f62) (w 0x147c51e4517924e 0x2a82461ca3b074e 0x1ef446187bb0f56 0x2a52461c7c9124e))) (q (q (w 0x26b43ad8a9108ce 0x152425e84d9142e 0x285e3e585230c72 0x1f22519c0e31465) (w 0x141c4484a17942e 0x188415387ab0a9e 0x230c50b87bb08e2 0x145c20089270f7a)) (q (w 0x2a1c3e587c90c72 0x1f1c43e89270f7a 0x100649387bd0a2e 0x1c1c193828906f9) (w 0x19f433d86430c82 0x171410c85fa8a2f 0x164c48947ab8b9a 0xe842d08a429123)))) (q (q (q (w 0x244e29b854e9187 0x285e49387bd0802 0x109451ecadf09f5 0x28ec1d38a10950f) (w 0xbc2508c9270f7a 0x28445514a918bde 0x284650b89270f7a 0x38454ac40f0a01)) (q (w 0x2a864d98487001a 0x2a0c19486370cd1 0x152425e84d90eb6 0x1f2449387bd02e2) (w 0x24e2508ca11142e 0x17944668a1f0b42 0x100429b8a10942f 0xdfa508c9270f7a))) (q (q (w 0x28424a5c6691296 0x14dc49387bd151a 0x100620089270f7a 0xeb2396c6a10e59) (w 0x29da293c52b0a4e 0x14ae2e285cd0852 0x83e35686bd041d 0xa8a35ec2b70c41)) (q (w 0x13fc280846707ce 0x249e2f3860a8547 0x284623a80ff0975 0x13fa50fc5e70b89) (w 0x37c1684a778272 0x832541c34d06a2 0x1a2a546c6990d76 0x48a2f6c5ed06ea))))) (q (q (q (q (w 0xe9c51d4aa3808e 0xdd452f4adf8746 0x11dc34f4a5f86e6 0x1b7c3d989e70416) (w 0x1efc285850913ca 0x173c2de87790f6a 0x141c2f644778b6e 0x2b9623885be93cf)) (q (w 0x1a1a573c24b0d11 0xe9c51e4ae98be2 0x13ba575ca790a56 0x16c4b94aed82c2) (w 0x10f41ec83ca92e7 0x2bc624b889a95df 0x5aa579c3fd1479 0x119c2828af5824e))) (q (q (w 0x110c1d7807b096a 0x9041114af7887a 0xa3435586c295f3 0x25c04989008d87) (w 0x23bc37383f895f7 0x1b9e203843c87f3 0x2baa57ec6050705 0x49c5304aeb880a)) (q (w 0x2c06293850095ff 0x12dc25a8025077d 0xeb42f582f09607 0x19dc20f89a68bd7) (w 0x221644285cc934f 0x127c5784b058812 0x2c1e1e0843c95e3 0x287a399c7330d19)))) (q (q (q (w 0x38427c43ff87fe 0x101444d850109f3 0xa1414486a0943f 0x16640db857e9613) (w 0x186e30d82fc9617 0x1ef2586c10702d9 0xb5c15d4b0f9432 0x2c4e03d84449623)) (q (w 0x263258ac021077d 0x1024221498d8846 0x12040a08504962f 0x2c6e212860a9633) (w 0x179456a899b0759 0xe841d384da9337 0x2c7e1ef84da963b 0xb3a3ccc4250f31))) (q (q (w 0x2c6c52142cf85ca 0x1e663cc89909637 0x1842590c2cd06a9 0x108c4c94b238bca) (w 0x189431686850b8a 0x1f043db870b08fe 0x18d41a284fe88ff 0x264e323847b0d12)) (q (w 0x188a592c6c90571 0x4c44e94b27854e 0x25ca4e9c127140e 0x155c52285b908b6) (w 0x174420087b50f7e 0x5b24b9c7c50f8e 0x5aa522c4b9162a 0x82c09685bb00aa)))))) (q (q (q (q (q (w 0x1acc5248a44962b 0x150422d86df11de 0x290a522c5150a26 0x164c0b6807b139e) (w 0x273e20087b90cca 0x1eec524c507143d 0x1ee43de8b0f0a1a 0x4fc5314b298802)) (q (w 0xefc3d984b514c7 0x23bc0008b150d66 0x1ed43df845b148a 0x145428985070ef2) (w 0x1ef4587850d0f76 0x25cc2a085d10802 0x1ee43e38a1f0f8a 0x145428985070802))) (q (q (w 0x1ef4587850d0f76 0x2c3a4b9c7cb0f92 0x287e20087b91492 0x273a522c46714ed) (w 0x1eec31c86591456 0x2ca43de8b0f0a1a 0x25ce3e489730f96 0x15f434883d711dd)) (q (w 0x5ac08284b300a6 0x119c27f812702d2 0x19bc30f861d019e 0x2bdc1f385bd0b6e) (w 0x1efc4b987c30aae 0x144c28387790f6a 0x2c3c28687bb0a2a 0x1f1420087b90f7a)))) (q (q (q (w 0x131c3e487cb1652 0x82c2de49738f7a 0x28ae2408a76939f 0x292625b810715c5) (w 0x13fc09389dd15c5 0x1eec4b98a4908ce 0x141c3de87cb0a1a 0x2c3c3de8541161e)) (q (w 0x1ec416489d28f97 0x5ac45888c50f66 0x39c0c08158918b 0x23140b5875b140e) (w 0x102411148c580f6 0x279c4f285c50b8e 0x15043de49738bca 0x2bd446249d3961e))) (q (q (w 0x2c0a462c07b15f6 0xe024f2c8ef0d66 0x116c4f249e786ae 0x10043da87bf0f8e) (w 0x2c3c284850b13cb 0x1eec3e484710f7a 0x18dc30e4a078aea 0x281c4b9894d0aaa)) (q (w 0x11c43de8b0f0a0e 0x10043dc87bb0f92 0x4bc34f4a078f96 0x11041f384f3018a) (w 0x941d786df118a 0x12dc25a845b0e76 0x24e44b987c708be 0x1de43da87bf140e))))) (q (q (q (q (w 0x1f2c28384010f72 0x1ef458785090a16 0x11063dd87c908e2 0x25aa462c3a71521) (w 0xebc25a4a078b46 0x279428388c513e6 0x2c3c28585090aea 0x1f243dd84710882)) (q (w 0x10043dc87bd0f96 0x11dc1fa869e93cb 0x941da80c70dbe 0x155c25b84b50c46) (w 0x11043e289e50f86 0x1f2c3bc87b50f7e 0x1ef458785090a16 0x15043dd87c908e2))) (q (q (w 0x287c220cb0f0f7a 0x15064ee87b088ef 0x119c27f81270cb2 0x27962208b0f0a0e) (w 0x131c4f286591395 0x182c3e349cb8f7a 0xebc2be85930bfe 0x2bfc2db84450b9e)) (q (w 0x226c1f387c50aae 0x2c3c28384fb09fe 0x1f0c22084010f72 0xa8a2ffc7c91396) (w 0x11dc3e2855709f2 0x1f2c58785070bfe 0x1f0c20087b90882 0x2332220c7c91396)))) (q (q (q (w 0x18a452f870b0b4a 0x25cc2f2894d0d16 0x1cac56144778a0e 0xf342ca85ff8dba) (w 0x1f1c32a847f0f86 0x1ee43da87bf08ee 0x110430a866d0802 0x1eec284850b0f96)) (q (w 0xeb223bc7bd161e 0xe9c208447f947e 0x18a61e5847f14d6 0xf4029804f0151) (w 0x9d42cc8ac71382 0x118c27280fb0212 0x12d425c86131586 0xf6c351872b0de2))) (q (q (w 0x1b7435883af13a2 0xe841e689f30dbe 0x1f0c50787c70c52 0x11dc32b86550f62) (w 0x1ed43df87c10f6e 0x19b420087b90ef2 0x142c22086150f96 0x1ef458787bb0a12)) (q (w 0xe9c2fb403d93a6 0x2a657e866a809f 0xff447084f909f5 0x18a632a844088ef) (w 0x18d406f8345059d 0x1ec58642cf89fe 0xf0c385c4450d47 0xeb428084071202))))))))) (q (q (q (q (q (q (q (q (w 0xb3c23d848109f2 0x1f043db86570f62 0x1a2420087b908ee 0x1edc2ae8b0f0a0e) (w 0xf43e58441143e 0x49c2a042cf8c52 0x141c32b862509fe 0x1104167803d161e)) (q (w 0xb3e1e18444807b 0x1ef458785430079 0x110623884b6807b 0x12d227cc47109e5) (w 0x5d454b454188e2 0xf643ad844500f6 0x154452a8a3b1386 0x1edc3e084010f72))) (q (q (w 0xd3a314c03d030a 0xf6426f47799172 0x1ee401e8adf088a 0x3e422047b18802) (w 0x1efe03d8a968f6b 0x5c40c1875b0f62 0x1ec601e85490a9e 0x1ec4e18a970eb5)) (q (w 0x28ec2a883d9088a 0x1ee401e87b10a6a 0x5cc3db87c10802 0x1f042a889c30eb6) (w 0x14d4314873b0f6e 0x267a39dc03d0f62 0x22e41a947c592fa 0x290c30584090b82)))) (q (q (q (w 0x11c43e486570f8a 0xf0c4de87b309da 0x110c22283e707b6 0x28ec3db84010f72) (w 0x60c3ad87bf007a 0x1cec0b88147029a 0x141c29a85230f76 0x51e314803d0f62)) (q (w 0x1ed21a9c8df0bd5 0xf426c875b097a 0x1edc3e08adf06a6 0x17ae3e4803d028e) (w 0x1f0446f887d0a9d 0x1f1c01e81470f6e 0x1cee1ec89f28c53 0x1ee42f586290742))) (q (q (w 0x23122f5c7bb0802 0x1edc3e08a3b11be 0x27ca314c03d028e 0x1ec61d083d915aa) (w 0x10043dc85eb0c52 0x1b3436f45eb828e 0x14dc2a446298572 0x51c01e85eb0f67)) (q (w 0x1d6c18f8ae28bd7 0x165433586d509b2 0x12f43e386550f86 0x51a3dac03d0bd6) (w 0x1ed601e87b50f66 0x1ecc1d0899b0e75 0x1ed436a87b70f82 0xf420087b90bd6))))) (q (q (q (q (w 0x5c454b45eb828e 0x111403d89c30eb6 0x152423b8a3b07b2 0x51c2f585210a9e) (w 0x10043dc87b70f82 0x1924343403d807a 0x10060718486828f 0x11de32186410e0d)) (q (w 0x1b7a2f5c42700f1 0x23b4333464388ae 0x1d6e22987d28dab 0x1ed628683710fc9) (w 0x1cf23dbc21b06a1 0x1f5a3dcc7d308aa 0x66a3dfc7e108a2 0x1f0611c832705b6))) (q (q (w 0xd523adc75b0e79 0x167438347c3843a 0xca41bf47c58b36 0x4a4096869e8f8f) (w 0xc8c1b1837e8f97 0x9dc13c869890fb 0x4ac097869c9137 0x14c629a85309203)) (q (w 0xc861ac832106fd 0x25ce13b82790335 0x266e1a882e506a9 0x1f6c009800f0efd) (w 0x272e09f8350933f 0x267a4e9c3e713b1 0x161c135499f8012 0x283e1b8868a93cb)))) (q (q (q (w 0xd4250fc09504e1 0x7bc2d54a3b843a 0x297e04d84469493 0x9ca548c4970909) (w 0x1a2254bc95b03b2 0x1544e64ac785ca 0x2b8e01c827295bf 0x38628080e109f5)) (q (w 0x15762ae86350cb5 0x17342e384250819 0x13741d184e095ef 0xdc456684fe89bb) (w 0x267a270c52d027e 0xb341a7499f8fb6 0x295652a89c2959b 0x2bee1b8813702b1))) (q (q (w 0x57a57ec09904e1 0x76257fc15b01a6 0x72c1354b0f83de 0xd4406f834c962b) (w 0x56412480789653 0xf041d6424982ae 0x2cb647484fe9657 0x1ba2597c2e905a1)) (q (w 0xa443084b318d5a 0x2cd64dd88509667 0x19e259bc0db032d 0x11543a34b398bb2) (w 0x2cf611889229677 0x9ca59fc21b15a5 0x17125a0c1950326 0x173257cc5cd15f2)))))) (q (q (q (q (q (w 0x221c3334b43880a 0x6f40da8922968b 0x2d261598620968f 0x2d2e1f385cf0b91) (w 0x248a5a6c2b305f5 0x16f25a7c38d0aca 0x182c42e4b5187ce 0x2d561e7858096a7)) (q (w 0x199a5abc24b0bf5 0x2b2c1a74b598c72 0x121c24c85009597 0x12642434b5b941a) (w 0x2d7e0dd884896bb 0x2d8652183db0889 0xe8c2928a731659 0x6c412d4a7392de))) (q (q (w 0xaa41af833a965b 0x2d8e31c884286bf 0x23da5b2c3c111bd 0xf6447b4b6787b6) (w 0x2dae2ab861e96d3 0x2db62e384250b99 0x2dbe04680810e85 0x97a5b8c08d02d9)) (q (w 0x2d7c3eb4b738376 0x2dd603a80be96bf 0x21a23dfc7bf0fa5 0x17a42e34b7788a2) (w 0x5c405f88b696f3 0x2df61db843896f7 0x2db42e38b5706a1 0x2dfe1ae833a96af)))) (q (q (q (w 0x1afe106869d0d7d 0x218400780090e19 0x3c00487829703 0x64c1354b838fe6) (w 0x6bc0078009032a 0x9ac0318a7a970b 0x4c5c14a7b84de 0x2e1e5948a7a9707)) (q (w 0xd425c2c0131709 0x12943284b87970e 0x14125c4c68b0d0e 0x157c57b4b8b81c6) (w 0x2e3e175834c971b 0x7ae0f881eb04d5 0x12125c8c36f1505 0x25b43284b938932))) (q (q (w 0x2b9e573868492db 0x1cfc3f784530fd5 0x9cc10a8930972b 0x2e662f88b32972f) (w 0x2566109895906a1 0x193a171c2e3171d 0x114c4a1464f92da 0x208c228883e9287)) (q (w 0x2e3e2f2860c92db 0x1e9a5cdc4510ea1 0x2e7642c874f051e 0x2e7e28289a9081d) (w 0x1d3a5d0c50d09dd 0x114c3a24ba388a6 0x25d44184ba59046 0x1eb44f8886c974f))))) (q (q (q (q (w 0x2ea62b386390c7a 0x1d4a5d5c63910e1 0x1f4a5d6c7550c72 0x155c3ee4baf876e) (w 0xfc41f489c09763 0x2ed621485f69767 0x173257bc21d15ed 0x19542ae4bb7843a)) (q (w 0x209459d884c8abb 0x250c5cd87429677 0x1a2259dcb3b1287 0xbbc5cdc687176a) (w 0x2ee60e48a1e976b 0xa4c0e4809504d1 0xbc01a82709777 0x2efe10a8b78977b))) (q (q (w 0x78416d841d130d 0x181c33c8677046a 0x102c09e8500930f 0x2f0e1ae86789783) (w 0x9fc5e2c5950c0d 0x2f26024811c978f 0x289a4e5c3711395 0x2532513c2d7018e)) (q (w 0x184a4dac5e5136a 0xfbc2784bcb852a 0x2f3e09f84fe979b 0x16b25e8c3730d11) (w 0x81c2dc4bd387be 0x29f62678a7c97ab 0x160a5ebc06b0289 0x11c42764bd98aae)))) (q (q (q (w 0x2f76267875e97b7 0x1d625efc4cf0eb9 0x92c3084be1899e 0x131c267876897c7) (w 0x2f9e1f7887297cb 0x2fa63ba84c9109d 0x2fae138806504d5 0x9c25f6c9c30aa1)) (q (w 0x2d825f7c1f503de 0x10442214b618742 0x2cda5f9c3a117e3 0x2fd61a783510436) (w 0x2fb25fbc5230a9d 0x3ac0924bed8a6a 0x2fee04687d297f3 0x4925fec64b0759))) (q (q (w 0xf7e2d583df07c6 0x157a1f1c3950ac1 0x1842f5455f8ada 0x17ae2b885f88ac3) (w 0x1e9a2fcc3911319 0x6445a747a78026 0x26ce47289b2931b 0x1afa1c4c38907f1)) (q (w 0xeac53943f9831a 0x28e61d08a388d7f 0x285a383c5690e0d 0x159c3e24a178736) (w 0x149629289928f8b 0x2d1a23bc56908ed 0x159c4f849938316 0x29ce40a8b9c93e3))))))) (q (q (q (q (q (q (w 0x2a825a3c63b1751 0x1b42064aa191ca 0x1e9a5a7c5c50b8e 0x3459f47a7835e) (w 0x285e1d08a16967f 0x17da3e3c17f0f8d 0x1a9c0474b9d8482 0x189c55d4ba98d2e)) (q (w 0x2e0e3f98b829577 0x13fa5ffc405111d 0x8e444c4c018a0e 0x30162ab857e9807) (w 0x2c3a603c4050885 0x1d522c4c0390b12 0x302e4198c0988a6 0x1b4606c2410451))) (q (q (w 0x2fac6064c0f8b82 0xe8448d4c0d84d6 0x304e1db85809823 0x183260ac7130ab5) (w 0x21b260bc56f0ae2 0x75a60cc833076e 0x184260dc1a50cb2 0x30442d54c1d981a)) (q (w 0x307e5f988f69823 0x15f2610c06d0885 0x16544364c238c2e 0x309e04c8444984b) (w 0x171c2e2806d0445 0x30a635c81c08447 0x2702615c4a901dd 0x30be1de8c2d876a)))) (q (q (q (w 0x57a618c09d1239 0x2db42fd4c3381d6 0x16544354c358b8e 0x30e60098b40986f) (w 0x280a61dc3ef0b79 0x17c43084c3d880a 0x310610a826a987f 0xd3a621c0630141)) (q (w 0x28841a74c4581b2 0x311e48485489443 0x1872624c5f10d15 0x16943094c4b88e2) (w 0x17c43278ae8989b 0x313e290868a95d3 0x2192181c3030699 0x2e02432c8610c72))) (q (q (w 0x3c00988db0c72 0x171a432c8650012 0x4c0cc4c51843a 0x314e2b68009001e) (w 0x64a62ac2bf0f4d 0x18e443a4c578026 0x1abc3674c5990ee 0x316e2ab89ee8d9f)) (q (w 0x2bbe577838f0879 0x199a62ec2650885 0x2e2c1a74c5f8b2a 0x23cc3ef4b8b8282) (w 0x1eaa479c5cf0ba2 0x1eae1ca8391073a 0x2832630c13f0a01 0xa5c1374a0d8816))))) (q (q (q (q (w 0xd441b68c5498c7 0xafc1a54c6586aa 0x2541394c6786d2 0x31ae06c835498d3) (w 0x1b7a5dac1a91769 0x133c2204c6d8896 0x31c626f854898df 0x2e6c5c4804f0ca1)) (q (w 0x31ce0e78272809f 0xd32633c13b18cd 0xbc1874c758592 0x13c1238b8898ef) (w 0x30d412385c698f3 0x31f63558c2898f7 0x30463088c110c25 0x300263fc3e70a09))) (q (q (w 0x1946104c0188ce 0x320e2d186129903 0xf2a642c14114f5 0x321e20289a1071e) (w 0x1992644c4c70a8d 0x322e38387c50996 0x323618f80fb05fd 0x314a647c2b305f9)) (q (w 0xd3a648c2e303d6 0x4c3ac4c9386d6 0x1db4004876d001e 0x14040938340992b) (w 0x3c0048724992f 0x2ca264cc8590026 0x240ca4c9b8426 0x243c64c9d8026)))) (q (q (q (w 0x327e4148013001e 0x32862b785710c15 0x20d2651c5571075 0x1f7a652c82507de) (w 0x1e52653c7cd040e 0x32a600780130012 0x14018822904dd 0x32b607c875e9957)) (q (w 0x32be08380f90eb9 0x1c22654c8471951 0x215400780130012 0x2e060098b809963) (w 0x2482659c1070f99 0x540a24cb5883a 0x23421c4cb78022 0xbfa65dc3b71973))) (q (q (w 0x9fc1c04cbd820e 0xc640ba837e997f 0x10ae21585fa9983 0x15ac0ef82dd0335) (w 0x330e046882485bb 0x5640aa80750a79 0x3316040816c8a7b 0xa7a5a4c4711691)) (q (w 0x331e05d80b703e6 0x137a664c1750edd 0x141c0ad44a18942 0x33360e482709997) (w 0x4c4667c08102d5 0x334e11b867899a3 0x293266ac5130db9 0x8744e54a4d86c6)))))) (q (q (q (q (q (w 0x33660fe85ba99af 0x1b7a66dc6030cf1 0x173266ec5150a26 0x145466a4cdf8816) (w 0x338622d8cdc99ab 0x96c12e801f0389 0x3396161834e99c7 0x1a82673c0230385)) (q (w 0x19e2674c31d062a 0x181a675c6070cbe 0x338a676c6670ce2 0x2432671c6990d6e) (w 0x1ec5274cef812e 0x2d460fe8b5099e3 0x70e34c86b70385 0x2412321cb090c85))) (q (q (w 0x26c13749058122 0x33d620280e099e7 0x2cb267bcce90dbd 0x73c1384b2d83fa) (w 0x3374547854699f3 0x21f41bf844d0d42 0x33f60c080bc99f7 0x140267fc7cb02d5)) (q (w 0x1a425a8c35516a2 0x1ab455f4d01825a 0x2afe0c1854e8d5b 0x19e2681c17b06fd) (w 0x141c2a948919122 0x295652a85509a0b 0x9c2683c0490759 0x6c41354d0980f6)))) (q (q (q (w 0xe9c28f8af29a17 0x2bce0d882688a3f 0x1a42686c5a10c25 0x7f41364d0f8206) (w 0x344613a838084db 0x15325c7c5a3171d 0x1a0c3084d139386 0x2c3e0188b0e9a2b)) (q (w 0x2afa68bcc4d0759 0x60c2a64abf8a6e 0x346e35b86989a33 0x2be268ec6371299) (w 0xeb2442c405110a 0x347e30889090852 0x348618e81b305f5 0x348e13081670601))) (q (q (w 0x1a64680c1291a01 0x343e07e8d0e9a4b 0x8140dc81b3132d 0x143433d420583fe) (w 0x34a6103833a9a4f 0x66c2ac863d0c3d 0x21434e4d2b8e22 0x1542794d2d8112)) (q (w 0x34c632386889a5f 0x34ce25e81710a99 0x244a24fc49f1a3d 0x14dc68c4d35830a) (w 0x34e666a89729a6f 0x172611d82470b91 0xcfc19d80cb1621 0xbbc17586869623))))) (q (q (q (q (w 0x34f62ab86229a77 0x34fe5f5822904d5 0x7d44664d41838e 0x351628386889a87) (w 0x1912588cb1106fd 0x1916333866b0926 0x10fa55bcab70bc5 0x9d45914d4787ce)) (q (w 0x106c39185e29a93 0x352e5ea85bd0d42 0x15426a6c5570b79 0x61c2a789fd1a3e) (w 0x353e04688b09a3f 0x2f126a8c5a50759 0x237a3cfc5950f3e 0x254c2a44a17942e))) (q (q (w 0x33c667885ba9aa7 0x2fe26aac1870a9d 0x19c2e44d578656 0x3566238892e8b93) (w 0x2b6251aca350579 0x279c1a74ad98436 0x1a5c35481349ab7 0x1aa634e8972826b)) (q (w 0x9c26aec06b087d 0x9c401e4d5f813a 0x1ec0d882571ac3 0x32c51a4d6384ea) (w 0xa1c1c14a35831e 0x1b3e36783669acb 0x26c4ad4d6785b2 0x20b4228886e9ad3)))) (q (q (q (w 0x24de1db89369ad7 0x1a626b6c0470241 0x22c09a4d6f8626 0x8746344d71810e) (w 0x112425f892098d3 0x2741394d73889a 0x20c422987529aeb 0x84c147826e9aef)) (q (w 0xc6c194875c9af3 0x35f63c781349af7 0x2dc26bfc21916f1 0x71c1384d8181f2) (w 0x3c64e4d838526 0x12bc2774c9d835e 0xeb42f7868a9b0b 0x1b8c1df4d879416))) (q (q (w 0x151c6c281689b13 0x5a427384b69b0b 0x28841a64d8b8a8e 0x2e064308b809443) (w 0x28726c6c31b0e79 0x1c7250ec06d0b82 0x1b744b94d8f8d22 0xc9c5264d918646)) (q (w 0x36160988d849b27 0x2b22624c3751891 0x159c3324d95879e 0xd6c0cd4d978ad6) (w 0x366636e8323064e 0x24826cdc1070fa9 0x116c36f4d9d8256 0x5ec1c14d9f8a12)))))))) (q (q (q (q (q (q (q (w 0x368e22d88ee9b43 0x142c6d2c41709e1 0x36a603980b69b4f 0x324a6d5c07302b5) (w 0x33726d6c00f18aa 0xba43d34daf949a 0x1400381449b63 0x36d64f487e49b67)) (q (w 0x55a6dbc1310f99 0xdd46d54db980ea 0x36ee075811a9b57 0x36f6075837302b1) (w 0x1bce36c86f308c5 0x1aa26dfc0ff02d1 0x1aa613f885b102e 0x3372551c32d1545))) (q (q (w 0x9fc4a04dc1889a 0x371614d8c829b87 0x22469689011b7d 0x372614d8c4c9b8f) (w 0x372e09d81370f29 0x93a0ffc1ff04b9 0x17a603982190bd2 0x304a6e6c4510ff1)) (q (w 0x131c3354c138376 0x11c44d74dcf8636 0x374e1db85829ba3 0x375641685d1105d) (w 0x267a6ebc31b0fa5 0x37343f54dd98636 0x24009870e9b9b 0x200444c4ddb801e)))) (q (q (q (w 0x22626eec8370f1e 0x377e3d2885b102e 0x3786439850d1079 0x1e326f1c243187d) (w 0x12f408f4de588a2 0x37a623589209bcf 0xfcc1f5844d037a 0x32ec5088bd9096a)) (q (w 0x1b7a6f5c3b7098e 0x2240b3869f1b4e 0x30b425c4ded810a 0x165c5614c2d896e) (w 0x1a7c284872b0dbe 0x3fc4f485471b8e 0x2240428c2d02ca 0x58c6d24c2d898e))) (q (q (w 0x131c616850b0a8e 0x12ae10384aa985b 0x11026d2c2e50d15 0x13ca576c47115da) (w 0x37be0978dc787ea 0x7d46f8c23b1939 0x20b457288669be7 0x2e8e5d1882c9beb)) (q (w 0x1fe26fbc4c70cd1 0x21ba6fcc7f518be 0x1ff26fdc7f9040e 0x2343f54dfd9162) (w 0xe44205819c9bff 0x132407c8d8a9c03 0x3c00487908993 0x21746ed4d8b8026))))) (q (q (q (q (w 0x380e1db88689bb7 0x38163fc8d4f107d 0x1dda6c5c8391b15 0x36043bb4e0789aa) (w 0x151c2868c0a9c13 0x382670488329817 0x3ba6eacdd51065 0x3be0aa815b094e)) (q (w 0x2be2253ca7f02d9 0x2ddc4154a7f880a 0x107424a85fe96ef 0x151c2ca889508b6) (w 0x88e2f282228bff 0x2f3c1a786bf0801 0x210a200c13f0a5a 0x4c442146bf9bfa))) (q (q (w 0x4c439f4dfd8ffa 0x5b40b480810e8a 0x383603780ba9c17 0x383e43b89ad10e9) (w 0x38463fe820710e5 0x3154432889510a9 0x2252709c2bf1bb6 0x2eb644b8751175a)) (q (w 0x315a70ac2210b99 0x315e00781af0012 0x208a55ccab91321 0x5a40468dff0262) (w 0x277c3444dff82da 0x386617482d29c2f 0x2daa70dc03903ad 0x387643a886f18b2)))) (q (q (q (w 0x96a5d5c5d11755 0x11444164e1f9326 0xa8e2ab82a29c43 0x10aa711c1950b99) (w 0x62c16e424d849a 0x10ae1758bb485bb 0x311251cc39d1471 0xa642f44bb581b6)) (q (w 0x288e2978a228bd3 0x2a32574c1a915d1 0x15a45444a8d831a 0x1ab62b486ac9513) (w 0x81252ac18114a9 0x20046be4205831e 0x33160bc8cc4988b 0x2c0255bc569156d))) (q (q (w 0x63c4cb4b0192de 0x10061b88400932f 0x288a2f4c36d0bd1 0x305c24f4a238c8e) (w 0x20ac5d38894893f 0x38744344c17905e 0x2eb622f8bac9afb 0x121c24c83a71529)) (q (w 0x150440d4a95973e 0x31644ca4e1d870e 0x2f1441f4e258ee6 0x38a61208c9c9c4f) (w 0x23a434488c517f9 0x6c41874e2b835a 0x38be11d82269c5b 0x137a718c5d11095)))))) (q (q (q (q (q (w 0xc3a719c55113fa 0x309260dc2e51836 0x20ea71ac66b135a 0x38de25c8441076e) (w 0x1cee2a8873b1c65 0x1cea71cc5d11789 0x92c61a473b8d02 0x38f616481969c77)) (q (w 0x2e1a71fc4c70fdd 0x2c92720c21d0f56 0x38d461b4b258006 0x30645ec4c378cd6) (w 0x21e471ac87310da 0x39165b386129c87 0x214261bcc371c1d 0x2f8c6084e47898e))) (q (q (w 0x2a3602d8a8c97c7 0x96a724c4e90b75 0x1c1c4c34e4b8aee 0x261e03d88b08e0f) (w 0x1e52713ce271075 0x10b26f2c70f1bca 0x131c654407180e2 0x393e263884c9c9b)) (q (w 0x3272728c63d13e1 0x29bc3fd4e538426 0x39563fe87f90fea 0x2d6272bc1c717d5) (w 0x381c44587750b2a 0x222661b84d51112 0x2fa445c1951869 0xca44544b5980e6)))) (q (q (q (w 0x396613f825a9c0f 0x1ddc3b78a6f0ee9 0x92c5944e5b8ee6 0x22241948e5a9cbb) (w 0x222632b853f17ca 0x26460fcc1f0889 0x1c2453788da9cb7 0x24c6104e5f8e1a)) (q (w 0xd5c60b813b06a2 0x398665f8bad08a2 0xd5c1878b2d18e9 0x9fc61b8cbf0622) (w 0x397c08582c9007a 0x5ec01e88891cc2 0x29344b98380965b 0x31d62a38cdd19aa))) (q (q (w 0xc8c332859702f6 0x21a462c8e0f064e 0x1e9440b885b10ee 0xd2a596c03d165a) (w 0x384c1a5c38106ae 0x227c6b48d7904ea 0x11440488c17120e 0x2d5a6b4c21b175a)) (q (w 0x3a40904e139276 0x23fc1ec83dd1962 0x35e422283af11ee 0xc3c04c81b1038e) (w 0x2eb42288311182e 0x397c08582c9186e 0x5ec4448b2d1ad2 0x20fc531861c87bb))))) (q (q (q (q (w 0x151c4f485570a0e 0x384a444c86910de 0x39743874a638436 0x298c10e85c7186a) (w 0x298c0bd888894c7 0xf7443b8c5910ea 0x195c2638939165a 0x281431c8cda87bb)) (q (w 0x2226436886b06ba 0x66c584835b0701 0x225424a86dd0dbe 0x22242ca887f1102) (w 0xc8c22b845b1b2e 0x5ec61b8547064e 0xe02444c3dd1caa 0x19e44f8823702f6))) (q (q (w 0xc8c28a85130cca 0x205c3d28c37126a 0xd7443a8c5910d2 0xf7472a888910ee) (w 0x24c58b43dd898e 0x298e0488e0c9113 0x36b21eec65707b9 0x48258bc35106de)) (q (w 0xcb46b64b2d82a2 0x2c5c10b8dac975b 0x305e203882a962f 0x1a365e385cf0d19) (w 0xe0431b850706ae 0x30d613f88950a8e 0x13a6b4c357197d 0xd3c1108217057e)))) (q (q (q (w 0xf7432b821786a2 0x20726b4c03d1ad2 0xd3c0ca82cb0882 0xd526b6c37106a2) (w 0x25bc0ca8dad966e 0x3c40858d6d0f22 0x116c6f6825c9c1b 0x22542a380ff092a)) (q (w 0x6241c287911ada 0xd3c0fe82c90da6 0xf413f89e706a2 0x1c241648d5a9adb) (w 0x356e01e827f1ada 0xd441a782c90329 0x356c4b789e71adb 0xf413f83dd1ad2))) (q (q (w 0x18dc283868c9ab7 0x1a3601e88950a8e 0x1c226b4c13b1ab5 0x279c3464e13826e) (w 0x35a401e827f1c26 0x5ec26383dd1ab6 0x195c1b882168d1b 0xdc46b6421787ba)) (q (w 0x1c3c6b4c0151ab7 0x85e34683dd042e 0x384e09d81370e1d 0x20ea10bc68d042e) (w 0xf2346c7f5111a 0x1dba72ac4c7186a 0xf472a8e5d9c0e 0xc8c2b48c029cbf))))))) (q (q (q (q (q (q (w 0x115c43f8881064e 0x165465f88a9178e 0x30d426884d31807 0x1245058daa986b) (w 0x60403780b7198e 0x215400888970126 0x397c61a84511056 0x30d60bd83dd007a)) (q (w 0x21434f8d9f1b09 0x4c46d388b10112 0x17fc31d88949b0b 0x21fc601856909a2) (w 0x300e2ca845b178e 0x367e07381810235 0x214c407879d1b09 0x361641d80c10fea))) (q (q (w 0x56419481810edd 0x32fc1ab88971152 0x131c4ef84ff01ae 0xf7472a87091b0a) (w 0x30d601e8c35042e 0x36ac0ac83730025 0x39c02380491416 0x30d60bd8c349b0b)) (q (w 0x116c36e8aa71151 0x369c1ad83590a12 0x20ec553ccbf0a8e 0x214c407879d024e) (w 0xf461a8c030fea 0x4f410b83dd0cda 0x2a9a72ac4c7186a 0x1fd4429880f0f3a)))) (q (q (q (w 0x2a9e336803d1806 0x131c55381391075 0x49c3368c030e12 0xf41ee8217186a) (w 0x387a553c17b1caa 0xb64063835b0d52 0x21bc6fd84ab067e 0x4c442d88170f4a)) (q (w 0x1d4444484ab8ff2 0x1aa6668882f0112 0x20fc702888d1166 0x300e02687f9007a) (w 0x234130857b0871 0x21bc6fd882f0b7a 0x15ee1f3840b080e 0x300c2bd852d0a01))) (q (q (w 0x21a410b83dd007a 0x3814354457b954e 0xf441f816902d6 0x21a4093804d0ff2) (w 0x85c553857b027a 0x2b0c1e78c228af7 0x37b426385970cca 0x27344de84f30a12)) (q (w 0x369c255872b0b5e 0x4c404480851a5a 0x20fc702888d1166 0x1fe442d88170f4a) (w 0x37ec6a644ab8182 0xebc41789a110de 0x120443a84b51976 0x140427f83e708ce))))) (q (q (q (q (w 0x12ac26385470a0e 0x12d2255c70f0cda 0x1994561857d0c2e 0x118c1cb8597079e) (w 0x34b4348872b0dde 0x2040468089010a 0x1e942a3841d02d6 0x131c09380c1102e)) (q (w 0x19b42bd870f0956 0x21a410b803d07ba 0xd4210bc17b154e 0x23ba255c21b06e2) (w 0x23c22d85090d4a 0x15ee228854708be 0x1a841c082391789 0xc8c24a86df1612))) (q (q (w 0x22044a28895064e 0x185e6cb859510fe 0x22c42bd801d0d19 0x185c40787f51076) (w 0x151c6cb845708b6 0x14022bdc04d098e 0x116c2838617182e 0x131c228854708ae)) (q (w 0x12ae25582510af6 0xf722bdc21f19bd 0x185a255c2170956 0x131c2a3845708b6) (w 0x114444f882a8c2f 0x1c22255c4ab0c2e 0x2b72346c6171ad2 0x5ac0298341054e)))) (q (q (q (w 0x4143b78d010d3e 0x123c47786df01f2 0x12e425a80f108ce 0x20ac04c8445075e) (w 0x114422b845b112e 0x214c407879d0a8e 0x1c2426380c10fea 0x85c1ee868d0c2e)) (q (w 0xb241aa468d8956 0xf9c27946a5843a 0x277c4aa46a98886 0xc4433549cd81ba) (w 0x131c16489cd061e 0x2a9e30b8708939b 0x264354865711f9 0x20ec22888971056))) (q (q (w 0x85c30b868d024e 0x12ac3468aa70272 0x185e29684fe8957 0x2faa255c17b0955) (w 0xd5c0e3838104ea 0x1a3610d8351162e 0x1a9c226845d011d 0x3fc34f86970dbe)) (q (w 0xd6c4f8408f803a 0xca43e383210cd6 0xe046cc83828d4f 0x376a44bc0a708ba) (w 0x36ac05d80eb0526 0x1d44037818102ae 0x14243538773112e 0x205c3d285470a0e)))))) (q (q (q (q (q (w 0x369c263807b10b6 0x1fe441f81311166 0x1a42553c85d0d1a 0x12405b4beb818e) (w 0x19a419487730302 0x2abc2458495075a 0x100c4178943089a 0x1404033840700c2)) (q (w 0x205c2a38507083a 0x138c008885d10b6 0x19b429f8aa71c9e 0x393c706440390d2) (w 0xca40e38773061e 0xdbc6818ddb0622 0x35b4164835706d6 0x5410b83dd0a7e))) (q (q (w 0x367a4a1c4ab0e1e 0x340c6ed8311008e 0x36ac0ac835706e6 0x1dcc3a880e70302) (w 0x142407886a7112e 0x1e9441f888d1166 0x1074283885b102e 0x26dc0b54aa78a8e)) (q (w 0x1114437807b0aae 0xebc1db882f080a 0x119c2408875096a 0x2a9c07084ff07ce) (w 0x1c3c26385470a0e 0xf7420189430ff2 0xf762558869042e 0xd5c61944038276)))) (q (q (q (w 0x9d41478381001e 0x60405b80bb008e 0x1a9c44b87730ea2 0x1e942a385070a12) (w 0x131c42e885b102e 0x20fc3fc8da71166 0x4f4031805d024e 0x12ac43482170806)) (q (w 0x195c43a440387ba 0x23c02a84f308e2 0x216c40b87a504a2 0x5ac41f8da702d2) (w 0x49c41f85470a12 0x85c1ee853f1c9e 0x100c38781390956 0x85e0bd83dd0956))) (q (q (w 0x1a821eec09b0d25 0x12a40ae440386b6 0xd3c174865100be 0x141c1b8868906a2) (w 0x188a02fc5471816 0x1a7c254c18f0322 0x41407f83b50dbe 0x12ae23884410a82)) (q (w 0x7f4353c5cf0b75 0x5ac1a8868b09d2 0x1ea44388c2d06e2 0x365c4f484ab10f2) (w 0x151c28585090a0e 0x3fc1e789209287 0x21ac2208541020a 0x14246cb89430f3a))))) (q (q (q (q (w 0x131c70e85470a16 0x1a324a1c04d007a 0x1a32553c87910c2 0x2a9c255886d10aa) (w 0x38746cb85090a16 0x131c026854713d2 0x2ea4a1c6571286 0x27a402f8e090302)) (q (w 0xf41c08275098e 0x17c14a826e80bf 0x15c41ab8061001e 0x17345828b7918ce) (w 0x171c56d8947127e 0x24e410b89430442 0xf34535405f8cae 0x1ec040844308c6))) (q (q (w 0x1a7c09a86f702d6 0x208c253810501fe 0x200402685fd1bd6 0x151c562878f106e) (w 0x131c41e883b0aae 0x165c06786289287 0x18e4332861f0c3a 0x1a34421887d0a26)) (q (w 0x151c56289430f76 0xcc417a883d0aae 0x20ec41c88371002 0x18e433c468d898e) (w 0x251c2e783571086 0x1a3411085c715b6 0x195c49c805f1082 0x244631405f842e)))) (q (q (q (w 0x1a3648f8c1a8443 0x188c1e7863d0c51 0x12d406089438c3a 0x236c553c55708e2) (w 0x142c6f0887910da 0x27a470e8d970a12 0xbd45bcc4c70a8e 0x302e2388d3c9807)) (q (w 0x205440e82a70e12 0x300c6ad8acb002a 0xdfa601c05f0662 0xd5c1e783811b22) (w 0x1eb46b68471096a 0x1424285882110f2 0x151c4f48e1d1b2e 0x356a60bc03d098e))) (q (q (w 0x305c2f285c50722 0x17c49c82171806 0x17341c881969807 0x305e352821d06aa) (w 0xe7c1a78abb1c2d 0x305c5bc8d5b06e2 0xbd4198805f1272 0xdfa55dc4c71806)) (q (w 0x207c5a38383046a 0x19ac334850b10f2 0x2aea5a3c54713d2 0x165c63a4abb8cae) (w 0x26b443e8665064e 0x179455c4c038c72 0x141c60188431596 0x85c3dd84c70a8e)))))))))) (q (q (q (q (q (w 0x20e43c788371002 0x17c3c8883b0592 0x18a23ddcabb1082 0x144c332861f0b2e) (w 0xc3a314c63910fa 0x71c1968ab98216 0x324c4e380130ece 0x2b1431488431732)) (q (w 0x200419882f50a8e 0xb240608839106e 0x20f4263883b0aae 0x24e442087bb182e) (w 0x2aec02f8791042e 0x12ac436405f8cae 0x142470e804d10f2 0x353c41546298a16))) (q (q (w 0x27cc25587f50f77 0x1342a083af118a 0x1ea461688b09577 0x387455d886b0ff6) (w 0x18a428585090a0e 0x131c4f485471b2e 0x18a610b805f007a 0x2adc11c84e9067d)) (q (w 0xc9c2ab8bd50b7a 0x37843d6886d0646 0x1ff47088879168e 0x13a62a3850b13d2) (w 0x12e425b87a9185d 0x2aee220886b0882 0x21e460dc5ed0445 0x150460d8c189847)))) (q (q (q (w 0x131c49c8b051846 0x131c4f485470a0e 0x18a610b805f0c52 0x1ea460dc08f1161) (w 0x142c28484ab0ff6 0x9440268c238a8e 0x1e7460d87f4985b 0x38746cb8abb185a)) (q (w 0x1342a385090a16 0x359260dc4c704a2 0x17c60d4c2d864e 0x142c44b46298c52) (w 0x207c3aa86bf0a12 0x151c43187fd0f5a 0xd043c04c1b93d2 0x18a2617c18d031e))) (q (q (w 0x26e446646298cae 0x26e62a38507129a 0x1502619c2951cad 0x142428584711286) (w 0x1f9c3f882f50a8e 0x1fd43fb85570182 0x1fec3c1853f1c7e 0x250e6f784aa8fcf)) (q (w 0x20c261ac4711bea 0x110a633cc351a9e 0x10446338cd1930e 0x365c31487e7118a) (w 0x141c10b85fd09d2 0x38742a3850b0a12 0x13ca66fc05f007a 0x1a44581813307e6))))) (q (w 0x941e788ef0d66 0x219c06084410a82 0x1e74384886b11fa 0x18a43f38e1d19be) (w 0x151c28585091b2e 0x319c3dd413380be 0x319e70e8cd10f77 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(30,1425454),(37,7822338328240803946633),(39,76473487395749536770457772),(47,569518311428350450714188455968),(56,8707854107422429126795),(71,16617317549039901249022677280012492810),(84,62128313008160),(112,120960977551507),(119,56826155070414719626133644),(153,2698708711537370295776199373563008728320114720),(154,222849156487367540645478612998),(163,1139544312226742453),(196,80273610948643),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,873793445264703622),(208,873797843311214726),(215,107214464712872),(224,10846928735012546469894),(225,2069053383298060412922936460328966),(226,10847144912192706764806),(234,819750800968704134),(235,1035923583082487942),(236,1035927981128999046),(245,101716571013289),(255,265738769448411150),(256,2170465435547780508135207559380998),(258,247607957310063223079140941863),(260,63227824873528),(262,10994520702001000833034),(263,2150183021712667094620374800023562),(264,10994736881380184383498),(267,1080990366688133217),(272,1085463728873414795),(273,76473450479738993033724076),(274,1053944579064430763),(275,1053937981860438154),(276,1053944578930204810),(277,1053944579064422538),(292,66498447071047290813808778),(294,138554573168781),(310,792729752825872427),(336,131953275027600),(337,76472675644390716010750055),(348,11289668611578937106450),(349,282280554095039643588122443794),(350,11289920815357093109778),(359,113812943519879),(360,1089971177462849682),(361,1089973376486105234),(366,1819518574713471015),(369,102816753819818),(376,1139543762471190740),(385,846779546699489450),(400,32439150051353),(421,6899884017769867771936),(425,626470808561485763231843156162),(431,562982392705753130),(450,80273610948675),(452,262473514573395310948597170186),(460,14794739153262386675778),(479,12027736546106405347334),(484,126457663258823),(485,1035941727306318018),(494,120410416210059),(495,70428415323580756971954324),(497,16242262243),(507,12175256455500821782538),(508,163425616307353245215308726278),(509,12175328519691929477130),(511,1085496717980852429),(512,139104463052987),(513,123616354679162591376637986),(518,981897982156300426),(519,1053955576194228362),(520,1053962173263995018),(521,1053962173398212746),(533,1139542662825058485),(544,63228026224662),(571,309520375071023889232731373602),(572,12470512453668838203410),(575,76473450457222096153542850),(577,133055538430163),(578,119860996235410),(579,133055135768722),(580,133055538421906),(591,1085489020795371696),(592,134704738664600),(595,113805359317014),(596,7718191139),(597,2332732150294538081240659421315082),(612,53332421115929),(622,15034163352),(624,139104530161851),(628,2810223327230622354981838527153003703499612192),(636,63228026109978),(651,309519165665512367493443190818),(655,1089994819580321997),(658,9335147000265996673211),(659,1026942225773822146),(661,9298240006267967611082),(664,1026944424931295426),(670,5111721883152100232447106214953105),(672,63228026224710),(684,194620672491619),(685,194621209395299),(686,73753441168069977045385394),(687,1859767),(688,111611974123661),(701,1058470171944280203),(708,128106460790951),(710,133056142303399),(719,13282160193960348811304),(723,131957033582792),(724,131957033582760),(725,128108541313192),(726,131957033337000),(728,37783212025555049519997010),(735,56630755082319),(737,8670992143371883397274),(740,1058443230822129803),(751,13429734148749316948012),(752,2515288693821595256373964144181282),(753,13429788193594314162220),(756,1085496715363328145),(757,1135037413930541228),(758,139103993299117),(762,1135039063399416012),(763,1080994218401956012),(764,1026942225639629000),(765,1135039063399170220),(767,2515301075337719083077889469988896),(779,139102919475354),(781,4317056072838673784854),(788,4665494006011051093925733092515872),(801,2292159902540046336915620455915554),(802,13724936099872842907700),(806,138554908754132),(807,1103514965451964596),(808,134706416484532),(809,16443482301),(832,123708816752792),(838,467997858884264306003884032134),(840,14351864145614343323654),(841,120410415939723),(842,14499438098204019736582),(843,14647012050793696149510),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,9597018144),(850,8670811988390866796691),(851,130299309146154),(852,932323194298843162),(853,14499591230488700059682),(854,277331515939561726010775109666),(855,14794739135668052885538),(856,14499591248083033849922),(857,3187015),(858,1058448728581857446),(859,3186983),(861,3186987),(862,522480784196984851),(863,9298140900131283927054),(864,3350827),(865,2271877479334687806636249575604240),(867,3186995),(870,3350835),(871,307039355139028688265558687778),(873,80273610948709),(874,1008906379874599008),(875,3252579),(876,14647165200672710262850),(877,3252597),(878,14942313105852063088706),(879,15052993570294320398402),(880,3285347),(883,120410416398475),(885,3318091),(889,277328795044819874247185285136),(890,3285329),(892,3187027),(894,3318099),(899,11419275138694105665279225301307527153371190722594),(900,1035908187906162790),(901,113812741480480),(902,1089951383434608754),(903,1080944184179867760),(914,1053922586415644778),(915,932355086310826123),(918,13761721467540317995042),(919,15705358563),(920,15637995687),(921,9335115471769533120691),(924,1085493967456698536),(925,8634089656272888791192),(940,684627416971264024),(941,927841588460920886),(956,73449401725068866288173190),(957,5906251831),(959,819735405792378934),(961,837749804301860922),(963,1824012830639751234),(964,409872651369660486),(966,927821796849270862),(968,981864992377716826),(970,1008886590141939808),(972,76171219020333937954742472),(973,64080595611984007657504902),(975,522479686430548029),(977,563013732679909480),(979,1026919683100868776),(981,1135039063264878779),(983,1135006073687965820),(984,9335137988668561154249),(985,16980386008),(986,57128644878783260614418486),(987,846779546028163211),(988,927841588461051958),(989,22107821764912141937359432795688000840462493933600),(991,1080987069697146934),(992,14905460158896376586274),(993,1058448728716075162),(994,309519165997612314212440637474),(995,6510051353),(997,15089733922307694616582),(1011,329432215763759919269775567589906166792224),(1074,9298248983227028275317),(1085,13429788191944845393964),(1086,8389042208),(1087,6980165699),(1088,6980165667),(1089,26391433527313),(1090,8670987648569691291822),(1091,1035951067181686880),(1092,129206508986507),(1093,5111761502371808633840335143911558),(1094,50031738748950),(1095,113813010899089),(1096,8892123345789683310652),(1097,1008908577555570715),(1098,63779258556504),(1099,16617317549039901249081224075772305423),(1100,2028448957264014187371642338213922),(1101,14315123789751940145186),(1102,13893189703),(1103,13892804747),(1104,120960977592459),(1105,1058448728514674830),(1106,463901001410535466),(1107,113812742398087),(1108,62126165450784),(1109,50031738937376),(1110,13892698183),(1111,13892116495),(1112,50031738748942),(1113,53332421337102),(1114,481917598943272974),(1115,15033565217),(1116,8965991420966902775942),(1117,3691397158),(1118,15100805213),(1119,68723436617776),(1120,68726724976693),(1121,1135039612953878729),(1122,1139543762806735053),(1123,139104596893867),(1124,68723436617760),(1125,68725986779192),(1126,139104396075240),(1127,247617025176151133020431597584),(1128,247617025508246573941046968386),(1129,1139543212648317130),(1130,139100771729562),(1131,55314591967526261657600136),(1132,85221144477754),(1133,1134987379708313724),(1134,8301854576272678551606),(1135,9335079445721964413122),(1136,1139531116141191322),(1137,139103322202272),(1138,14765744323),(1139,16980418780),(1140,9335079443522806939842),(1141,123157516853302),(1142,123157516910649),(1143,14315123807345938333762),(1144,16980418748),(1145,500184299868763656465291255862),(1146,932353986195153040),(1147,126457260597382),(1148,481935743771099215),(1149,1035947768780996691),(1150,1089997568291422291),(1151,62129319755814),(1152,14942272563556993163270),(1153,8634085096041432768608),(1154,842269899086766219),(1155,932347939015483531),(1156,132505715417264),(1157,8892371093803075444872),(1158,127007485706375),(1159,16174678121),(1160,16174678125),(1161,16980385952),(1162,132503567728809),(1163,833263249520951440),(1164,1695939),(1165,1135037413930401964),(1166,113809588076679),(1167,102816753819802),(1168,2028448957264014187361744988487686),(1169,2028404384168011861222355525255174),(1170,481917598876090382),(1171,132506923630797),(1172,57128534099271516419178632),(1173,828762947891413043),(1174,113810661818503),(1175,68727194927154),(1176,8633913992245169733770),(1177,15101296673),(1178,68727195009084),(1179,463924642990972975),(1180,16242229475),(1181,129207784136843),(1182,1058466322848465038),(1183,129207784038539),(1184,3691380768),(1185,19109822912281630997710075573343715394),(1186,62129319903288),(1187,1139543212648317098),(1188,9335043356444288893010),(1189,1139531657909829664),(1190,1139544862318485724),(1191,9335110971469111836861),(1192,626470808524592267935048097930),(1193,134706416525492),(1194,990912328639144083),(1195,139104060407989),(1196,842269349196808334),(1197,96218677321870),(1198,517946946456313882),(1199,139104060145781),(1200,15101296729),(1201,127007486189710),(1202,788222854663643278),(1203,132506990731465),(1204,130299309342794),(1205,16175136817),(1206,1080983771161567322),(1207,14698438810),(1208,128100017651782),(1209,14905419600110645796898),(1210,1135020363647705166),(1211,139103322202328),(1212,1058466323049865370),(1213,1040455772025438313),(1214,131953073455153),(1215,131951059410991),(1216,563012083009683516),(1217,102816283836459),(1218,123709823819987),(1219,78621188775968),(1220,8412728729038447247554),(1221,2028466290842674116885172300472338),(1222,29922832695026112912244742),(1223,1080963428250878096),(1224,1085497268005273800),(1225,2089335797133173826439968242941962),(1226,7785087001),(1227,2028404386284037923462673126735878),(1228,1094477526070542490),(1229,102816485294234),(1230,990912329109119178),(1231,819754099772031030),(1232,129207314800838),(1233,1139544861244612796),(1234,819734300642893839),(1235,2535588436399407120580972233949250),(1236,120410617782426),(1237,2147696665),(1238,68727194976312),(1239,563003285842837578),(1240,2028466290842674116885172300431366),(1241,8634067138824709456076),(1242,1139543212648267957),(1243,34760565358550211042435099),(1244,9335137998006355951648),(1245,563012083009732682),(1246,50583642390587),(1247,414381198798962703),(1248,247615513981974117185715519494),(1249,8412728726838417309849),(1250,16174096433),(1251,132497056989209),(1252,134702725243050),(1253,139102919286954),(1254,542274261241319553656658075680),(1255,481939041164943371),(1256,132506990485703),(1257,113812741644303),(1258,102815746965565),(1259,43432856961041),(1260,113813011087375),(1261,1085496717980950733),(1262,3691249690),(1263,121502545149984),(1264,1035925232752582790),(1265,123709823385689),(1266,1049465718582927530),(1267,12683968544),(1268,563003285842886688),(1269,5906153527),(1270,71032878431570647573921986),(1271,62129319985222),(1272,259998541189180248672323338274),(1273,1053962173465329862),(1274,851278747542053002),(1275,130307229155533),(1276,134697758548056),(1277,123709554892945),(1278,15101239456),(1279,50033282596923),(1280,463924642386665479),(1281,13893189767),(1282,68723436552224),(1283,132506654679089),(1284,16175169641),(1285,1139536064882999490),(1286,1058466323049701515),(1287,139104060407995),(1288,7718092819),(1289,3758546994),(1290,13355384887),(1291,42041744306580179925009874519949164738),(1292,794716),(1293,43432856993809),(1294,130305953980587),(1295,792729752825897095),(1296,8633923006042299809964),(1297,76473524289237686672859340),(1298,1139544312227045589),(1299,1378133375638200343),(1300,13282178212207149121608),(1301,133605428519059),(1302,15100805209),(1303,8633918497494601515146),(1304,132506990280809),(1305,1053958323832209555),(1306,282270278373146871828672757766),(1307,671769),(1308,126458535731405),(1309,1058449279075868826),(1310,1089992070801293514),(1311,9335137995266369102024),(1312,43434400546833),(1313,1135039612953886924),(1314,120960977100883),(1315,9335151511563212128460),(1316,128108541313191),(1317,15089733908563664945162),(1318,15089999657227509891106),(1319,13892698187),(1320,2028448958170856148560897942634506),(1321,15101296785),(1322,1026944423118971025),(1323,1053937981860438159),(1324,123616539322239865447612450),(1325,11878727712),(1326,12507189738243388162054),(1327,932356186829086859),(1328,9596829722),(1329,792729752423243915),(1330,120960976576539),(1331,2028461339082406254346342005555206),(1332,63228093358106),(1333,1035941727373426827),(1334,70730646931628245026169032),(1335,563013182924054616),(1336,48383209693209),(1337,4746529559774594979481672800354320),(1338,139104597278907),(1339,120960977617043),(1340,76171182131347190535807180),(1341,7158129430352400441490),(1342,7785078809),(1343,71032730817082911062605962),(1344,12684034080),(1345,8929070911221921120426),(1346,2028466290842674116884622544617478),(1347,8929291605748087423181),(1348,277331515939597768003812868140),(1349,2271889873848535090615370251567138),(1350,247610677356250354299502420008),(1351,563000536929370169),(1352,119861331779730),(1353,1745035281),(1354,73148646149313139567640714),(1355,8486322025257252274310),(1356,2068998919981883390543564107759622),(1357,120960977616923),(1358,120960977551387),(1359,10402324512),(1360,73148646153823889913397452),(1361,65288746528717261354746001),(1362,103366642786331),(1363,1639261319761298212024008533978748103200030774),(1364,481935193411280955),(1365,1062978719844114637),(1366,901257829432717505183217172523),(1367,307039356319764441765379637314),(1368,1139543212715376813),(1369,48383813828615),(1370,563013182924087388),(1371,307042983687456028022492430370),(1372,6789226075724599992467),(1373,599232495938510584920334843914),(1374,1139543762471190745),(1375,16980385945),(1376,7564079388915934544008),(1377,13724936099872843169876),(1378,58830449516621),(1379,1139544860908757171),(1380,12470512453669106647110),(1381,76473192009122789901680778),(1382,1094478076094660755),(1383,120409141239986),(1384,720655664502865969),(1385,8929066404872709161106),(1386,1139543212648243401),(1387,132506990616777),(1388,103366643802251),(1389,129205234262155),(1390,7748434236364347850899),(1391,262466865186225991416331493382),(1392,97315168149536),(1393,896312544523829383),(1394,517970588104065103),(1395,139104597278893),(1396,1139543762806472877),(1397,76171255940846431783051471),(1398,517964540790112289),(1399,126458401513674),(1400,1058466323519676623),(1401,792729753094307879),(1402,10402136078),(1403,71032730812578761746538634),(1404,8670987639222433071242),(1405,9335043396030130454675),(1406,932341891634348177),(1407,990895282853142668),(1408,1026941125121343642),(1409,12027736551604634632264),(1410,129207784562827),(1411,127007486197961),(1412,15089945614031377539106),(1413,56631425949737),(1414,3691249678),(1415,1049465169229701263),(1416,2312442300960211757623673771851808),(1417,13893156879),(1418,1040428282691272873),(1419,76472970648196653763477643),(1420,1094495119531794579),(1421,1135039612953886923),(1422,15034163405),(1423,128108138799316),(1424,1094477525197996179),(1425,139104396075184),(1426,1338782651207984607975840436797446),(1427,98414009008210),(1428,103366643761299),(1429,69823878752919380542677186),(1430,66801121378429599340478600),(1431,1103514961828012178),(1432,12212194965348715659298),(1433,132506990272685),(1434,76170591286032248228020298),(1435,873796744135131270),(1436,563013732276863021),(1437,131956429406352),(1438,16616688737389691836617105506075492358),(1439,8929066404873044705419),(1440,7158124910807975280774),(1441,1058470171944542378),(1442,8486511144002183233592),(1443,623994928297857516718162116640),(1444,522480784800964663),(1445,129204025663563),(1446,517946396499173414),(1447,8707921672962785788108),(1448,66499000594979886581244002),(1449,129757943210096),(1450,57181517455398),(1451,76171182131347188388020378),(1452,792728652911616136),(1453,73148092670419289255329931),(1454,133055739748498),(1455,8486511180284925698087),(1456,9298244509316563935374),(1457,1135026960717471834),(1458,626467483757213892971438072002),(1459,128108541304966),(1460,126458401448070),(1461,522480785875066930),(1462,129207784546474),(1463,113259361722383),(1464,43433863675926),(1465,463901001410535438),(1466,923334691372802184),(1467,1080990368231374945),(1468,2810223327230622354967332228974367394610200608),(1469,1008903082950590497),(1470,56630151036942),(1471,68723436568618),(1472,1089970077414260850),(1473,837768498281513018),(1474,8412526042313250930856),(1475,7158183480145401471146),(1476,1139543762470928564),(1477,986399381686542483),(1478,71032804599555056316268682),(1479,9335137998015349260457),(1480,76473487157030168680571050),(1481,121510666330258),(1482,1008919578712080442),(1483,6862977020473640075402),(1484,139104395583661),(1485,9335151511563211866284),(1486,1080994218401956011),(1487,8634062630277010899082),(1488,563003285842837530),(1489,1053955572166901857),(1490,981897978128900186),(1491,1135040160829710414),(1492,1582191371073917348503010435743750),(1493,8929278042715557077101),(1494,65288746528713412862705809),(1495,927841585709244470),(1496,8486321992267675230262),(1497,247615513981987629636415406086),(1498,103366643605651),(1499,1058470170803527855),(1500,792729753027223687),(1501,788223404620783751),(1502,96768768532615),(1503,1085496717980590253),(1504,129207382007947),(1505,68727262249019),(1506,62129655570480),(1507,62129655570479),(1508,65289410570967669760229521),(1509,132506721837225),(1510,481935743771074586),(1511,120960977617083),(1512,139104597278901),(1513,131957033476264),(1514,486447590205251631),(1515,981896331680506002),(1516,517972787932479526),(1517,63228093358154),(1518,102264782659642),(1519,100065759404086),(1520,684627416971264089),(1521,76171219020333935337275560),(1522,15033630809),(1523,9298212923638247186507),(1524,1089994265327452249),(1525,117570471157442691138142214),(1526,8412728729036769198233),(1527,128104850071694),(1528,8634058125027981770890),(1529,8634058125027780444298),(1530,58639839069350577686372486),(1531,15101288608),(1532,7969822201690503454856),(1533,927841582420713487),(1534,76473598022154291630325941),(1535,1058466322848276625),(1536,120406858768467),(1537,20771520166289605273564144963265249312),(1538,517972787999858726),(1539,129207314800782),(1540,1134986279256858703),(1541,517972787932651570),(1542,8744810635517526139046),(1543,130305752514731),(1544,76171219020333934464827560),(1545,468430991397412911),(1546,224308023345251),(1547,581900129672843494267743715462),(1548,1135033563760001095),(1549,623987673119838022937896222752),(1550,8892384588107202551974),(1551,70730646931628240864886918),(1552,113810930253963),(1553,2698643356219033505221669623061517587368304650),(1554,1135033558256984169),(1555,113812742463633),(1556,14462490573459618586630),(1557,1103480874954039442),(1558,2751725585),(1559,12482535450),(1560,113811198763143),(1561,1085468127255666827),(1562,318542514921338353827873975572872068431938),(1563,9298249016216268767288),(1564,4624869764775942602002249773301894),(1565,481939042305957930),(1566,129207314800775),(1567,139104395591853),(1568,1058442681200779430),(1569,927826745054322822),(1570,65889777844154180743282694),(1571,1085491220020011184),(1572,139104395952301),(1573,63779392733275),(1574,132504641470633),(1575,1139540463198101692),(1576,1062978719843836079),(1577,124806650757288),(1578,8412557571359201657000),(1579,1026919682631073959),(1580,1135040163111411824),(1581,517976086736068678),(1582,932356185419800747),(1583,63779258556472),(1584,120960977551547),(1585,1085463728873414798),(1586,8412557571358597644442),(1587,2698708711537045571699406779510687125620514848),(1588,8670811983992216232071),(1589,842270998262898835),(1590,123314603015258981706301506),(1591,63228025708566),(1592,1013430876666134680),(1593,824254950485901447),(1594,170157800778028173944324816849479867318304),(1595,6789226075724599910535),(1596,76473487395749536770457777),(1597,9298240006267967250602),(1598,2028374673607142817089751238328326),(1599,120410617364555),(1600,13892935819),(1601,132506654736553),(1602,66195846802871445708161179),(1603,1058472370967797960),(1604,6510313504),(1605,2535588436701749183877181948100642),(1606,3691298841),(1607,517946396499173398),(1608,8375664084311025746090),(1609,1139513522210095258),(1610,810742502202212376),(1611,8117553791805231087658),(1612,1053941280395296874),(1613,846779546028318867),(1614,1026919682631098536),(1615,927840490828922958),(1616,1974501),(1617,8486484121854260568154),(1618,8265123242997524987979),(1619,8633913996085943459883),(1620,1008905284121591904),(1621,70729023428980979902242951),(1622,102264782405655),(1623,12215058455),(1624,1035926881885814886),(1625,102266795671575),(1626,2028471242602572963435951522136070),(1627,119859855179931),(1628,43435675926575),(1629,56630151036975),(1630,3758546982),(1631,62126433886240),(1632,4026982425),(1633,1008919572671488015),(1634,3154296849),(1635,72541969418522507976229004),(1636,126454038577185),(1637,846764701211787357),(1638,792729753027199111),(1639,25840670949393),(1640,932356179647488032),(1641,563013729122656301),(1642,122408351372412926619615298),(1643,1139539913039372463),(1644,94015492808778),(1645,563013732679516209),(1646,123315045737123898500644930),(1648,123315045795672343192510530),(1649,16949685320931284596141119062757670946),(1650,846779546430816403),(1651,10847144907794660253719),(1652,15089887043596923011106),(1653,4612194984562935668784),(1654,4612194982363979513904),(1655,127007485730951),(1656,932304503674585103),(1657,932341891634380939),(1658,1058466873409659027),(1659,2028448957264014187374391855513634),(1660,824255500577259655),(1661,20771215915283922022706000197883019296),(1662,792717656788680840),(1663,123615100291544634634649606),(1664,14351864159359312551942),(1665,6510051384),(1666,123709554950237),(1667,68916594056362102688456841),(1668,96768768655375),(1669,96768768688167),(1670,132506654941360),(1671,14351864157160289263626),(1672,11878760480),(1673,68917073743771113484451993),(1674,1139543211708489904),(1675,72846193301954303540723881),(1676,123709823844505),(1677,10884029392041627942946),(1678,1139543212648267893),(1679,72846193360495599930253457),(1680,30239925592105),(1681,2029367053930761338907),(1682,2028404386283927211470834052063238),(1683,563013731606028348),(1684,481918149437308975),(1685,8194378238124608294704079677227042),(1686,14942159963120948363279),(1687,409872647812407307),(1688,1139544311153205436),(1689,123709822804001),(1690,16980385937),(1691,139103322177689),(1692,20771215915288153484462606280923930658),(1693,139104060121269),(1694,517972787932577842),(1695,8633913992795529773222),(1696,70729023460506727251017897),(1697,1139543212647915689),(1698,139104597016669),(1699,113812742193227),(1700,139104396075057),(1701,1382798666589732142444542366306068702817484834),(1702,517972787932512298),(1703,409871000759820320),(1704,72846377841457033391915177),(1705,1103514964714029236),(1706,123709823328401),(1707,7969817698090876084360),(1708,68727195000882),(1709,76471716269599640574312582),(1710,932353984919879819),(1711,932341891634348167),(1712,96768164479022),(1713,3288653839),(1715,307039355139028687715802873890),(1717,1080992567254663265),(1718,58639839069354975732777094),(1719,117269494108169190139822114),(1720,222853085791537283609600868367),(1721,2028481147634302775413469117235206),(1722,932341341542989959),(1723,1089984369185931361),(1724,842269349196734606),(1725,12215058489),(1726,76171255940845882294796338),(1727,1085496717980688557),(1728,43433863675929),(1729,824254950418817166),(1730,5132014189020592653715575726547081),(1731,76473450448206100000424124),(1732,14462706763836066160646),(1733,981883686357368922),(1734,100065222270992),(1735,13466420430076284846086),(1737,15089999657227510030370),(1738,12470512453669106647113),(1739,827480),(1741,119858981978135),(1742,16617195854582279560451134473835200518),(1743,6789090952341340954760),(1744,6510018608),(1745,117269973917192982993928258),(1746,1139540462862246067),(1747,53332421484570),(1748,779210706197266568),(1749,9335043388333549109393),(1750,58639802099289691528446086),(1751,2535548817784198423396314847182882),(1752,1103507265045233832),(1753,119859250946183),(1754,76169041687463665823301664),(1755,837769592356388891),(1756,8117490718327079862417),(1757,6789217058628868161672),(1758,9335043392731595620505),(1759,2147696659),(1760,123315045737123898500702274),(1761,62126098341920),(1762,132506654679185),(1763,481935193410846731),(1764,132504641413265),(1765,1008909131271159904),(1766,1080977172749623354),(1767,6980116535),(1768,563013181850214474),(1769,56631426146342),(1770,9298240005716868702286),(1771,113261912113209),(1772,819754099772031033),(1773,1080962878159519856),(1774,539769061058762446553242501160),(1775,594245071879327059109264850984),(1777,139104395698349),(1778,8855446074956612452486),(1779,6789122479188201341017),(1780,19109680885889549608608827686720192518),(1783,58829979664395),(1784,1026919682966642856),(1785,1049464069583937707),(1786,70730646877534465385259096),(1787,7785422904),(1788,8855473085557246476344),(1789,8855491099955487432747),(1790,1135026965348057115),(1791,8043708259918338588694),(1792,8670956114573656211590),(1793,1080990361922953287),(1795,62125561348121),(1797,8043618164836046995478),(1799,9298249016208349921336),(1800,9298212957725321977899),(1801,1080966725309087856),(1802,1058470170803527819),(1804,1103514962096447634),(1805,1035937327380496551),(1806,133047014588483),(1808,1053955570086527073),(1809,71032730740514567887077510),(1810,9298249016211034472504),(1811,8855473103148895911984),(1812,1067478468093370536),(1813,626470808782806145974608036021),(1814,828762948696719399),(1815,1053939631262097546),(1816,8634085101539662078048),(1817,123708481208472),(1818,76170960747889306391961638),(1819,8486484121852985335830),(1820,563012083009773616),(1821,76171182140359338062487722),(1822,7158178974346951868550),(1823,123157785288762),(1824,76171182131326297667141807),(1825,76171255913822083896803366),(1826,1085493967389589638),(1827,138553498501209),(1828,3984978656214789734427),(1829,3874280180669672185898),(1830,1008905284121591897),(1831,131956428636249),(1832,2373326681574384249572409773228066),(1833,8412557569709665771688),(1836,62125561430054),(1837,579425459663898567307565285510),(1838,8486186883179006517280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ce32b84c70265 0x25cc350807b03fd 0xc9c22286df0dba 0xebc1e78c190646) (w 0x1eb440f8541168e 0x142c43c88630ffa 0x131c2a389e90a12 0x251c11e8ae883ff)) (q (w 0xd7469342238446 0x88c0ff481f8c72 0x4cc02f803d1272 0x306a099c657042e) (w 0x21e42a08c191cb6 0x1fda0ffc4c713d2 0x1fd43c187fb154e 0xebc4c38444954f))) (q (q (w 0x1c3457285410f1a 0x26424c3c4c70e12 0x10f41d083a9084a 0x365c61a4cdf93e6) (w 0x1e746f78690986b 0x23bc66f8df5186a 0x15041d78025079e 0x3046cb84710882)) (q (w 0x225c6318752986b 0x30d43d488b100f6 0x365c70e8aa7130e 0x8a42a385090a16) (w 0x85c17a81ff1732 0x17c3148133098e 0x111404c8c1a83ff 0x21e42a083af1832)))) (q (q (q (w 0x236a44bc4c713d2 0x207e3c1870d103e 0x225e02f88970265 0x239c00982950c21) (w 0x277c4c3c5e5136a 0x251c2e28391032a 0x7fc44b8b990bca 0x85c0998629098e)) (q (w 0xe9c23f41339272 0x18a6194899483ff 0xb4a099c6570265 0xedc41148979b4a) (w 0x164c5b3857d087a 0xf9c2e7883b0c16 0x81c2ab8d4d0b72 0x300c42189b9107a))) (q (q (w 0x20ec3c788371002 0x265626388410fda 0x199433c823713e1 0x18e41ae8a0510fa) (w 0x30d62a3841d0a26 0x15fc22e86dd05b9 0x8844f887450cd6 0x11ac2dc81fd0406)) (q (w 0x225c311861f0b9e 0x1e3c41b8801054e 0x21042ab87ed098e 0x38dc2538822912f) (w 0x337c4114d6581e2 0x6c45ec83af076e 0xcac44b8d65061e 0x362c41e876705aa))))) (q (q (q (q (w 0x210c5cc89b9138e 0x151c283841d186a 0x1fb441d878f1002 0x1e4461984c71082) (w 0x225e10b8995007a 0x30ce14a81c704d5 0x10441db83cb1045 0x120c4628bd90746)) (q (w 0x3a418780e50362 0x30cc00982c10656 0x8a441e87670216 0x210c5cc89b9138e) (w 0x200c2a38c350a0e 0x20ec41c878f1002 0x3426388410fda 0x85c4ca803d112e))) (q (q (w 0x365202fc05f0266 0x9e44b98c750dfa 0x151c502851310fa 0xddc72540e9898e) (w 0x173c6fb866517aa 0xd5c344868b0c6e 0x17a099c207098e 0x345ad405f8cae)) (q (w 0x1edc6b642c180da 0x1ede2058b5a8dfb 0x33ea352c6a5182e 0x18e45d3881b0f52) (w 0x206c3d48c74974f 0x2e9c332862107ae 0xe0413c82771b2e 0x12d263ac37f0646)))) (q (q (q (w 0xa9c63a8cfb9832 0x1b41a8835506ae 0x300c46d4c75880e 0x1c240c483850e1a) (w 0x365c2338a3318ea 0x151c28384ff0a02 0x34441374c75807a 0x345ad806700da)) (q (w 0x224644886649acb 0x1c342dd82c91305 0x224431c866f10e2 0xf9c2a3838104ea) (w 0x1bf41ab82170a02 0x260e4ef805f12de 0xb242ab850716a1 0x21b443c88730a8e))) (q (q (w 0xd5c6b2898311b6 0x17c4b78c750dfa 0x35b416083509307 0x343db42c192de) (w 0xe14601870c8f6f 0x2d4636987090312 0x75c0f789e10c19 0x140406e85c1061e)) (q (w 0x19ec188850709fe 0xb241aa863906fe 0x22442028ba698eb 0x9d413b82790a02) (w 0x217c2a383810a0e 0x2d4601e8b5118ea 0x1404233840519f5 0x2e9e2a3850709fe)))))) (q (q (q (q (q (w 0xb041ab87b716a2 0x24e410b89830d4a 0x2b2a160c4c700be 0x1b44e546a5832e) (w 0x13fc2808a330d4a 0xb044b785470a0e 0xb0410b89b900be 0x27340ce46a5898e)) (q (w 0x184c5c2859303de 0x35941b5838104ea 0x1bf44ef88e706ae 0xb043528b9912de) (w 0xb06263821700be 0x1a96497818f1805 0x1a947088d4d10e5 0x281443e8d388f6f))) (q (q (w 0x260e3ce87f510da 0x1fec43c87a901d1 0xe1c1e789830f6e 0xf9c6cb8547096a) (w 0x141c27f850108ce 0xb0401e84e30a8e 0x1a9441840e980be 0xe1c1e78983076e)) (q (w 0x119c20284b51832 0x141c6cb84ff0a02 0xb04074803d0a8e 0xe02074c4c700be) (w 0x337452686a119a6 0x119c30e8191071a 0x19946cb84ff07ae 0x26b42838323064e)))) (q (q (q (w 0x3352352c6390a8e 0x9ac0cd81b116aa 0xf9c2dd81fd0406 0x1404193866f0cbe) (w 0x141c43e837f1122 0xd74502854704ea 0x217c40d87a910e2 0x1ede35287fb10d6)) (q (w 0x80c1bf8327156d 0x16f42db863d0666 0x119c1f3861d0c46 0x141c20e84ff0a02) (w 0x1ff443985470aae 0x1edc43687ad10f2 0x341c6cf47b78bfa 0x1c346bb80dd08fa))) (q (q (w 0x1dd4188840b080a 0x1f1c1bf84ff0a02 0x21844b785470a0e 0x276c35287fb06ba) (w 0x1edc5d387b71272 0x85c02f82c101d2 0x3c425b40e9898e 0x121c2458aae8817)) (q (w 0x278462646a58cda 0x11f4187847f03ae 0xe1c1e786a501c6 0x239c20e84e3096a) (w 0x2b1a352c4670a0e 0x102c35242e985d2 0x13fc4a584670622 0x25bc2a38d970a0e))))) (q (q (q (q (w 0x131c10b80e900be 0x1a961b9815c8817 0x30cc06b85611932 0x111411487250132) (w 0xedc151882d080e 0xa8e1d7850109fe 0x121c348848b11dd 0x1b923dbc00d009a)) (q (w 0x1114581807b19fe 0x3fc3db840f085e 0xebc1c3879d0fea 0x119c25b84b5004a) (w 0x158435280128f6f 0x8a404c80d71866 0x20c420384450e1a 0xf3c3db83b70546))) (q (q (w 0x239c23384b5075e 0x365c27f8501118a 0x26e42a38507083a 0x102c07484c71732) (w 0x17e160805f042e 0x17a074c9d10879 0x12c1f2405f8cae 0x27a446d404b8b4a)) (q (w 0x17c26381370f22 0x210a151c05f0276 0x200441d88411806 0x30bc26384e91b2e) (w 0x85c2fe82a3007a 0x17a151c05f024e 0x2de446c42c18276 0x17c17a82c10662)))) (q (q (q (w 0x110c4f48e428583 0x1ac00682c1112e 0xa8c03182730362 0x1a6263805f00d2) (w 0x390a205c81f0f21 0x6c44f48c1b1cb6 0xa8c5a38311061e 0x1a420580d901be)) (q (w 0x1fb2034c05f0582 0x20ec4208843186a 0xb0403488010f1e 0x62461a4069898e) (w 0x1c3446d83850e12 0x4f4151c1390f06 0x17c03484c7027e 0x236c2388ba080d3))) (q (q (w 0x49c09b87910e1a 0x17c03489391276 0x34ba160c05f027e 0x21e4255840b88e2) (w 0x27a42848e1d10da 0x210c61a88d889d3 0x13a4400883b1082 0x151c20e8d9702d6)) (q (w 0xaea274c127185e 0xb0427442bb845e 0x388a274c4c700be 0x24ec15146a591ca) (w 0xb0427484c71272 0x250a034c05f00d2 0x151c2388da70a12 0x1c3436983850e12))))))) (q (q (q (q (q (q (w 0x49c09d87250f22 0xe440ca42a380be 0x17944a3893b0b8a 0x24e402f82170546) (w 0x131c02f813700d2 0x64c188830e8547 0x141c472894b032e 0x131c0b4854701e2)) (q (w 0x49c15181410286 0x20aa151c06900be 0x37d425584f307de 0x1eec61142c188e2) (w 0x110c160886b0ff6 0x225c55d85091c3a 0x18c0268bd7024e 0x151c20e805f028a))) (q (q (w 0x13626382a31b2e 0x10445578c67154d 0xe841e6838b091e 0x10741d788f7096a) (w 0x142470e87ba870b 0xe1466f841d0fce 0x342a38d97007a 0x131c03482f50cda)) (q (w 0x265410b82a3009a 0xe161518217007a 0x23dc1d0841119a1 0x371c16044ab99be) (w 0x23a160c4711bea 0xb0441888b1010e 0x3874553888d0956 0x151c20e8c2f0a12)))) (q (q (q (w 0x12cc30e408f9b2e 0xbcc0d886370b06 0x1d9c03d832b04e6 0x5a40b5855706e6) (w 0x210441e8d8b138e 0x8a4619808f1076 0xbd41c282511732 0x34c0068069024e)) (q (w 0x17c02680df098e 0x277a026c2a3042e 0xe440ca8987098e 0x88c49d85c51666) (w 0x17c02685e5128e 0xa8c10b80691272 0x81c099833e809b 0x4f439287830e12))) (q (q (w 0x23e2a38507024e 0x49c44f8a611681 0x184c5248c0c81bf 0x1a241ab838104ea) (w 0x26cc1d1849b1322 0x23c01e80df1542 0x141c47288c511ce 0x13410b805f0a8e)) (q (w 0x17c09c82a300d2 0x652047c4c7009a 0x24ec2e283910272 0x13404785e5128e) (w 0x17c10b893900d2 0x30ea026c17b0cae 0x264631405f8aae 0x23e14b8a6280d3))))) (q (q (q (q (w 0x37a206fc3111c59 0xab44c9413388ea 0xb060f882a48547 0x121a1c2c17111c5) (w 0x27449844ab892e 0x5d43b244e9839e 0x9cc0f88e528f6f 0x50c5ad47bb84e2)) (q (w 0xe9c54347e7801a 0x1e642b78b1a903f 0x224610e829c8f33 0x1f8244bc4070fcd) (w 0x6ec45d47b98f72 0x6640cf888a9287 0x260e2e885ba9117 0x182c0fa823b1121))) (q (q (w 0x2a5a448c6110b8e 0xf1c49e49878436 0x24f62f28b4e878f 0x20924cac13109dd) (w 0x5ec42549cd82f6 0x27860ba876893b7 0x1fba524c45110ed 0x2a3c6814a6388a2)) (q (w 0x6ec1304a878a8e 0x2a9e14b8910951f 0x362a55dc17b1069 0x212a563c29b0532) (w 0x20d25a0c825179a 0x6dc17f4b4792da 0x2f343a74b51863a 0x2d6e228882296ab)))) (q (q (q (w 0x21325bcc1850aa1 0xfbc4dd4ba19c62 0x2f5e6a78834974f 0x9c2601c1790e85) (w 0xc8c34c4c19852e 0x308e2f289909837 0xea617c27f06f9 0x35ec1c14c358362)) (q (w 0xb1410987a698cf 0x1de656c877898eb 0x31d61a88c75069d 0x2e0a50fc1d3143d) (w 0x89a668c2990536 0x1fba67dc06f00e6 0xa546664cff82f6 0x34be09b81989a0f))) (q (q (w 0x298e3f58a630ff1 0x22e409b81950699 0x34ba3bccad90ef2 0x2e844284ad98276) (w 0x4ec09b878c9a5f 0x353e10d81949a73 0x2e1a6b2c55515f1 0x35a61bf827506ae)) (q (w 0x364643481bb0fc1 0x1c7a6b4cd690705 0x5ec3eb46d78dae 0x23c64788c229b2b) (w 0xc1c0cb802f04e5 0xbc6394c238592 0xf2c2128a6c98e7 0x284c3ee4d998c22)))))) (q (q (q (q (q (w 0x76601881d89b4b 0x2c3e1358b0f04dd 0x15426e3c4550ea5 0x1c224fc54f093e) (w 0xa2c3a940718be6 0x37a606b815c9bc3 0x31926f5c0951aed 0x340874ded827e)) (q (w 0x334490410f800a 0x77c12d4921891e 0x8c0ef8b3c9beb 0x97c12e80c500ae) (w 0x2cf616d816d02d6 0x37de1038a0510f5 0x338a702c5d110f1 0x2cf41c04ce39bea))) (q (q (w 0x30c0b44b3d8706 0x20c2061c0f3022a 0x2fb42a74df5887a 0x38261ae851697db) (w 0x2952706c1790ea5 0x5ec427881d10c2 0x46405f4e0d9c1a 0x387603a8e1782ae)) (q (w 0x1dd270fc1711225 0xd02706ce0d02ea 0x61c6894e23840e 0x38c61ec89a09c5b) (w 0x228a140c2811105 0x247c1974883839e 0x31ae1648c6a9c6f 0x2e7a626cc4d1b31)))) (q (q (q (w 0x9ca721c14101ba 0xc1c62a826b0b92 0x168c23f45c98436 0x249e1d083a7124e) (w 0x1a226a8cd511199 0x363c2f14e4b85d6 0x1036211840c9b1f 0x3e00780091871)) (q (w 0x32042088c5d044d 0x26c6104c398476 0x3082112c2250452 0x27ca52bc22714ae) (w 0x1fe25b2c91916ca 0x155c4274c218566 0x4e46f484fe98bb 0x37a6139803c9903))) (q (q (w 0x178a729c3db13e5 0x80c6c74e558e3a 0x157c2ae4d8f8416 0x8cc19f4e578c6a) (w 0x14845504e5b8472 0x398629988c49cbf 0x1532731c1751b01 0x2f32732c537030a)) (q (w 0x17944d94e678a0e 0x1641514e698bde 0x148450b42a38196 0x4400a8016942f) (w 0x39b61f384389cd7 0x5a2737c4710975 0xa9c5094e71824e 0x39d61da857c9ce7))))) (q (q (q (q (w 0x26aa73bc1f50b51 0x11c43104e7982ea 0x13cc6f78d9c9cf7 0xee41d885110a1e) (w 0xec61f7878911f2 0x36762b585650c39 0x39f60c681910b79 0x1e246ce83870761)) (q (w 0xec61f78e7d08e2 0x12ea6cec08d02dd 0x10de279816f086e 0x235a6dcc5351b71) (w 0xf2021c043021a 0x33ec1a848d7999a 0xd5c283815899f7 0x3a0601b83e49cff))) (q (q (w 0xa7a741c4bd0a8d 0x19e2742c1a50352 0x358c17f4e878ba2 0x9bc0ec826a9d13) (w 0x3a2e13f8b7283b3 0x110c22283fd1655 0x3a361e089a09657 0x237c4fdc4d913f5)) (q (w 0x31c34d4e8f9aaa 0xdfc17d82ff05b2 0x3a461c18289050a 0x35a234dc2d90d35) (w 0x14dc2a64d69843a 0x3a560e98d749d27 0x27261b589c90d0d 0x2fb2545c1e51515)))) (q (q (q (w 0xfbc2dd4bed8306 0xdb41b48b849d2f 0x11c41f784f29d33 0x1f543e987df1d37) (w 0x394e1d08e529d3b 0x3a7e1e5842314d9 0x14c00e82031245 0x3a860b4816b067e)) (q (w 0x3a8e25f84c50dbd 0x1642636c44f18d9 0x12e2752c65507c6 0xb7c4914ea7876e) (w 0x4540f1801b046a 0x5b408b83830186 0x30e1ae867c8037 0x306a08ac6390ced))) (q (q (w 0xe041bf8283050e 0x78e4e084b4822f 0x111416fc3d90bf1 0xb7c2a845f98886) (w 0xb7e22184450a9e 0x71c491c3691bb5 0xc241aa4ea986da 0x73c40c86fc9d57)) (q (w 0x3aa60e78e131d52 0x1bf4756c17913cd 0x24403182750ea2 0x3aa440c827304d6) (w 0x376a757c21b000a 0xbac13581eb0486 0xc0e181830e9d63 0x9ac1a1804f1af9)))))))) (q (q (q (q (q (q (q (w 0x35f2759c2a70d6a 0x2df44174eb598f2 0x173403d809d07ce 0x21a475a88a3043a) (w 0xa4c3a88ead1272 0xa9c0d18eb304ea 0x91c2e38eb49d5b 0x376c109826b0486)) (q (w 0x195c32c89391d5a 0x1c3c15f82a71d52 0xc0a756ceaf0592 0x3aa4756830f1d62) (w 0xcb41b88e248607 0xc4432b82eb1bb6 0xc0c1098ea9061e 0xcb46ed4eaf9d5a))) (q (q (w 0x10ac0274eb18656 0x1dcc2678e0f0857 0x8741098eaf1d62 0x3ab418783110606) (w 0xdfa181cea90cae 0x5a4028801b8036 0x1e9440b817502da 0x5d40b64e0f90b6)) (q (w 0x31cc031870e9d53 0x384a639c30304e6 0x31ac1aa8c73039e 0x5e41c04c6b8606) (w 0x24413a875118e7 0xc1c139826b1846 0xc0c40c835718d6 0x9cc0318c2298d7)))) (q (q (q (w 0x31ac1a68351060e 0x1d42611c3031032 0x5e43b9884d14aa 0x9d41c0817502f6) (w 0x217440c830d04e2 0x1dca186c30306ae 0xbc387810b1d52 0x86c078830d00f6)) (q (w 0x383a186cc230606 0x4343b984cf0652 0xc2c1a780d90e1e 0xc34181821b01e2) (w 0x17e42a843039846 0x15046cd84b8861b 0x67c0ce829e8bf3 0x1f8c7068b0c833f))) (q (q (w 0x20fc09887f89847 0x383e21086ac98d7 0x384e3eb88ed05f9 0xd3a270c4e10801) (w 0x358c45d4e739ce6 0xd541ab82a706fa 0xedc036843906a2 0x3aa61f388250826)) (q (w 0x2a5c15389430f79 0x14036806706aa 0x195c3eb86551092 0x132c14588ce80db) (w 0x2e844a28bc50982 0xe8420a8799109a 0x3aa4217806d0822 0x1f5c3368845100a))))) (q (q (q (q (w 0x1954424865711da 0x213431b8b44882b 0x108c21281ff0d0a 0x214403684110742) (w 0x23b44238807082a 0x1572036c6550cae 0x12bc31b82fd054e 0x213444389450cce)) (q (w 0x119c1d084251322 0x49c03584f30822 0x201c41a88ed00da 0x195c3eb83e7108e) (w 0x4fc036c6551092 0xd3c32984fe83ff 0x17aa20ac6270c4a 0x2f1a2aec24b0d06))) (q (q (w 0x16ea2f5c84d1a5e 0x90446386111a5e 0x194e42581fd0476 0x189c32981ff06a1) (w 0x7fc1a7462787ce 0x132c67b41ff8c4e 0x18dc44a86670982 0x16ec69785d30d0e)) (q (w 0x904308884d110e 0x8b40fe823d0476 0x1f5c4228793100a 0x212c32a88490cae) (w 0x199c4af8d2e8c4f 0x21244268887178a 0x81c45246538caa 0x91c3298b330f7a)))) (q (q (q (w 0x195c47687d704ea 0x194e42586551092 0x1ef4452c1bb1979 0x1f5c0d1865303b2) (w 0x1fbc47683e70c4e 0x250e32b86551092 0xef413d8051132d 0x34a447f825b067e)) (q (w 0x213410381bb151e 0x92c0ec86110f7a 0x189c4a183570486 0x201411681a30fde) (w 0x195c3eb83e7108a 0x9ee42586551092 0x7fe13d836d03fd 0x81c2bf8d0b0079))) (q (q (w 0x184442688870b7a 0x22ea13dc8490aae 0x34a401e826b0362 0x19643eb89438566) (w 0xdb43f7827b12bf 0xd5c121824b047a 0x7fc42783e71096 0x1fbc4a1884a968b)) (q (w 0x1f5c0d48b451506 0x33de0ff884f0cb2 0x81c2dd85cf1711 0x2d340d8826b0f7a) (w 0x33dc1ae885111da 0xf9c0d48a830fde 0x1f5c5a2884b109e 0x1b5267bc1ff0cb2)))))) (q (q (q (q (q (w 0x16ec5d0860d0b26 0x18e45d0c1fd1096 0x90432788c710a2 0xf9c0d4865919ee) (w 0x33de5a281ff109e 0x184432786871a5d 0x155c0d485b70b9e 0x213c5a28cf71092)) (q (w 0x33de0ff884b07ce 0x19641538b6b1091 0x342e4278a83069a 0x34bc754c2910079) (w 0x212c2de85b7040e 0xbf4257892e9d5b 0x23b41598eaf935a 0x155c42486590fae))) (q (q (w 0x342c3f783e71d5a 0x193c34388510c72 0x33dc11d884f048e 0x6a442581ff168a) (w 0x214431c861e83ff 0xd341538b89168b 0x22fa67bc6150352 0xacc156899319c6)) (q (w 0x15430e861f019e 0x1a1c42888b50c72 0x8b40d4864f04b6 0x16f44228793100a) (w 0x8ec67b87ef040e 0x9d430a8243048e 0x111c41248bf9096 0x1ec2c18937075e)))) (q (q (q (w 0x21243eb8b730376 0x22fc42786550cae 0x21222c1c27503fe 0x22fe32c865718ba) (w 0x1a1c4768eaf10a1 0x2a0c3f782b30c9e 0x22fc3eb81a90c2a 0xa9c47682fa926f)) (q (w 0x21243f781bb069a 0x24dc42786550ca6 0x1f5c11d82470486 0x212c3de8583117e) (w 0x1f5c45b89408b07 0x160c14782750cae 0x2a0c45f8cf68ca7 0x90c123823b0352))) (q (q (w 0x8ee329884f1096 0x214431c835d1d0d 0x3176427864f0d0e 0x2134329823b0fde) (w 0x90c12385830522 0x2dfa11dc84b0352 0x2f543de458383fa 0x1a1c13585cf0ca7)) (q (w 0x18dc31c8851118e 0x1641a04d0b8c3e 0x81c690898d0b76 0x30344a187bd06b2) (w 0x8ec11685cf0482 0xacc45d81b10662 0x160c42849439096 0x250c3278687126e))))) (q (q (q (q (w 0x6c40118d0b0202 0xbd415988bb1c26 0x1854425823b0352 0x2ba42ca884c8203) (w 0x18e40d888510afe 0x160e30a861f1a16 0x1a442e7820b0b71 0x166442686990c22)) (q (w 0x2f642bf83bd0b2a 0x21143c98805045a 0x18e45e143bd9092 0x184442885cf0c9f) (w 0x194a49bc61515d2 0x213462e85cf181a 0xadc1de81b1126e 0x22fc4248583055a))) (q (q (w 0x6a408087d70cb2 0x1854425823b0662 0xef64af884a8203 0x81c69482a3067d) (w 0x15fc0d8826b0f7a 0x9ec2ab884d110e 0x8b41de88490c22 0x8ec4258845100a)) (q (w 0x40411e824b06ae 0x9ee44e88248203 0x92c1b786110bd5 0x2142151c8490476) (w 0x2f1c31c884d15d2 0x33dc15385cf0c3e 0x1fbc3de82a3069a 0x21242ab86150202)))) (q (q (q (w 0xdb45c342a39096 0x4043f788070546 0xdb454142a38476 0x18540d482a30cb2) (w 0x1dea151c1010fde 0xd3c6e5801914ce 0x24bc28782a7056a 0x11c41f683f50b62)) (q (w 0x21143c98805106a 0x2b3a1dec8510c72 0x2e841de8b8b05a2 0x18e442586590fae) (w 0xef630a8b8910a2 0x18442ab8d2f0b71 0x9045c483bd1092 0x1fbc15181fd047a))) (q (q (w 0x212c0d486150202 0x3962080c23b03fe 0x23fa151c7bd0376 0x6dc5a883bd8962) (w 0x25143c3835f0336 0x1fbc31388ed082e 0x8b40fe82a30426 0x1f5c4228793100a)) (q (w 0x213c32a88490cae 0x9ec47f42a38202 0xd7e3de81bb1826 0x7fc0d182a303b2) (w 0x212432b87d70476 0x4044278655110e 0x231c31b86d48547 0xa8c428835f03b2))))))) (q (q (q (q (q (q (w 0x8ec0ff81a3110e 0x195442486570fae 0x1602151c101109e 0x9ee0dd8c1304f6) (w 0xd7e1a682a71175 0x31c08480550d21 0xbec54785bb0d32 0x23b410388c105fe)) (q (w 0x9ec2cc835f0fde 0x21440ec87bd0376 0x17c42e7824b0482 0x1f5c151884d0c22) (w 0x213c32a86571092 0x201411681a30202 0x7fc42588450f26 0xacc1a041018476))) (q (q (w 0x7fe1e285908213 0x29c211dc2951629 0x1f0c72b4241899e 0x540a08481082a) (w 0x12ec246847884f7 0x81c12d42a38972 0x66a1afc7fb10e2 0xd6458843c586b2)) (q (w 0x9e40118d011136 0x5b4130816b04ee 0x5aa258c207116a 0xc4c18b835b1a4a) (w 0x5b41c183810206 0xcf41ac86988b07 0x35ba2d8c1671a1e 0x16c40b482fd1a02)))) (q (q (q (w 0x87c2e645b1932e 0x8dc70744098812 0x21c04585b08bd7 0xe0c2c1835b062e) (w 0x3dc44645838702 0x194e0c08bc88c4f 0x228a3decd431645 0x22fe10e826f03d2)) (q (w 0x2be09080af023d 0xd4a460c13702a9 0x20d21a9c4d709b2 0x1e9a26bc17b0a6e) (w 0x302c41549378522 0x250e4118831105a 0x21224afc17b13c1 0x300425b49039206))) (q (q (w 0xedc73749e18a8e 0x2e411f822694cf 0x21045b5883c8173 0x20ba538c62108e2) (w 0x5ec4234b1184fe 0x5c405a88b696d7 0x2e8624e8486816b 0x184a5e1c9190ffd)) (q (w 0xb3c4f645898b12 0x2f266a08b8493db 0x30061c78391088d 0x75e0eb8e1b114d) (w 0x238c2a787b111bd 0x1a22453cca10aa2 0x1ec05e44a18942 0x304e4548874981b))))) (q (q (q (q (w 0x320a62ec3471909 0x6a45c84cf7852a 0x311e62383ac9723 0x342e5ce8b910bed) (w 0xb3a55cc2c91571 0x15c47144d21812e 0x75e0e681d69a83 0x288a567c371159d)) (q (w 0x14a44624a23874e 0x23160c28db88a53 0x390a40fc429103d 0x32844c84d43801a) (w 0x35be48c83ca9323 0x69c6a84a6b94d6 0x249e1d489269aa3 0x83a007c1af001d))) (q (q (w 0x159c545420f831a 0x17d668585f49517 0x12a264c1770991 0xe2c490404b8746) (w 0x342e0c08e1c9243 0x23a099c38b0265 0x6346c7408f8302 0x36e61198df69b1f)) (q (w 0x249a4f6c00b13d9 0xb3413d4927873a 0x37de0c18bf684f7 0x246a709c3c30759) (w 0x105431a4e1b8496 0x333604e8ccc882b 0x18d672b83950c69 0x2ce2684c2751a11)))) (q (q (q (w 0x49c665436186c2 0x39b259cc4f309da 0x240c2bf4ccb876e 0x23f270ec849109e) (w 0x22fa47ec62114e2 0xba43d34a71927e 0x29c65388af685d3 0x182a2fdc5fb169d)) (q (w 0x2db42f386111be6 0x1d9c07b87d48bcf 0x51402e815e969f 0x2db6194875e80bb) (w 0xa826f9c3710ef1 0x4c43f54e29816e 0x8540ec4e439046 0x1c00680a09caf))) (q (q (w 0x2f9e5f388429cdb 0x20944258d2f1d2d 0xb5c51a4e6f906a 0x213444386d49d5b) (w 0x3abe18d87cc8dab 0xcfa758c31b0fc1 0x179c49e4eb38262 0x3ad618d88c88bcf)) (q (w 0x3ade4178e070ec9 0x20ba75cc50d1065 0x19245e84ebb811a 0x17602e815897a3) (w 0x2a2a75cceb91045 0xa5449b4ebd93e2 0x3afe13e8744926f 0x2d762808b5d0a09)))))) (q (q (q (q (q (w 0x1c5658186b30e29 0x35062e28d410b99 0x21e2760cca117d9 0xcfc1a0835d0566) (w 0x380e701882e9d87 0x37a2762c1070fb9 0x3b12763c1b10376 0x12dc25a877b175e)) (q (w 0x37066e08546975f 0xcec02b822f041d 0x1084468420f867a 0x227644e84ba9d93) (w 0x316a765c9410fbd 0xbb408e4c5b876e 0x32841524ecd8246 0x1cf2767c1a70356))) (q (q (w 0x5a408387d31436 0x3b4e26789c69da3 0x187276ac207067d 0x10742764ed78ab2) (w 0x17945128d509db3 0x35460bc873c944b 0x1f5276dc1790e89 0x371c43a4db79b6e)) (q (w 0x3b7614a8b8e9b8f 0x25fc3a881791679 0x3b7e3d2885b102e 0x39ee74b8e7b10e1) (w 0x3ac2314c6290ecd 0x354a770c37f197e 0x2b9e29b8ae70352 0x20ea6a9c3290e69)))) (q (q (q (w 0x1882771c83d18b6 0x3b962388a69154a 0x38a2773c65715cd 0x2f4c2a84245848a) (w 0x38a61778e4a97a7 0x8741ca83910b99 0x105c20f85b69c97 0x79c0ef857e9dd3)) (q (w 0x5c42a788b69dd7 0x34c629c8d309ddb 0x3bbe3fb85570fe9 0x1f5a5d8cbb10fbd) (w 0x38c41d64ef193ba 0x1ef414e4af195e2 0x22e43e14e319646 0x27ee4fd89889de7))) (q (q (w 0x24f62f28aab1279 0x25a2555c8ad17b1 0x5e43a8496987ce 0x1d043a58bec9deb) (w 0x5d40bc8ef78e6a 0x11c44ca4ef9916e 0x3bf60c28bf69df7 0x27fa77fc18513f9)) (q (w 0x27444149ff88e2 0x1eec09f891e9107 0xafc618830e8f77 0xdc1874f01839e) (w 0x195c5ae84470692 0x3c0e0e78d75013a 0x16ec6a685d110d9 0x2eac43e8c8a9e0b))))) (q (q (q (q (w 0x1d3c4398bc502f2 0x3c1440987a110ce 0xf0c63c83ad0916 0x2c187803b0686) (w 0x30c432c827503fa 0x76c14a81f30606 0x35d41098f01001e 0x195c441809d04e2)) (q (w 0x38141814bab839e 0xc3c15f893718f2 0xd5c3ba85bb021a 0x21c41c183810652) (w 0xf9c1fe8bab1c1a 0x35d40fe87bb1e06 0x2740e7827104ea 0x3c0a3ddc6571106))) (q (q (w 0x5e41f383830622 0x218442a88591a9a 0x9d46ba81fd0e96 0x196404e81cf04e2) (w 0x1d2e3dd86571106 0x106c11c8b3107ed 0x20459e47bb8ad2 0x2cc640d875310ab)) (q (w 0x8041a68475164d 0x155c6a68eeb03fa 0x15a41c68ce31662 0x89c2dd85bd045a) (w 0xb6c1ab835103fa 0xf417a83830702 0x2e8412442279cfa 0x5c445b852309fe)))) (q (q (q (w 0x2d741f383fd044e 0x195c3a58019027e 0x173c518857e844f 0xf9c6a685b704a6) (w 0x1d4c3a685571406 0x89c13a897f04fa 0x195c3a5803d0cb2 0x215613e8854844f)) (q (w 0x215c3d0874f02f2 0x1d2c01e82271026 0x25c6034227987a 0x28c619489448e97) (w 0x2cd2593c4970239 0x2cd6426884b1206 0x148c2a584ab09fd 0x37b414d8b348957))) (q (q (w 0xfc6a680bd03fa 0x257c423884b1092 0x4fc5ae83e70956 0x5c43a58659012e) (w 0x89c0bd86571c1a 0x2e671780b88a97 0x12aa59ac7991405 0x89c32b813f030a)) (q (w 0x2e0453787ae8957 0x35f41498e4d1962 0xd4415382bf1c5e 0xe041888357061e) (w 0x2dc13a80730706 0xe40168037017a 0x195c32c8097088a 0x2e44ea8cbe94df))))))))) (q (q (q (q (q (q (q (q (w 0x3c145c040b9807a 0x35e414981fd14e6 0x35f405c8d7504e2 0x25c05282a7057e) (w 0xa4c71b40b98cb2 0x2e4517830f04e2 0x111401c802d006e 0x195c04b8a6f0302)) (q (w 0x2e469087988173 0x196409f8b5d07ce 0x152c11386570e96 0x1e6422140b98956) (w 0x1400380b8844f 0x239c17440b989c2 0x138667c803c8957 0x188c30f847116c5))) (q (q (w 0x242e082e28a97 0x10f42088d7f1122 0x16ac00283a10786 0x15bc32b89390172) (w 0x7dc2d4865903ee 0x181c76f42e38cb2 0x9740fe85c70b9e 0x25f422289f300f6)) (q (w 0x33341d083c3007a 0x24e42d485a71cee 0x21522d3c5930cae 0x1d34407879d10a6) (w 0x20dc625885e8b53 0x36623a5c56b0aca 0x2c5f985ab03ea 0x2e400286590b4e)))) (q (q (q (w 0x1e640198cde8f33 0x1e6605c86590b4e 0x27563a28d590ea9 0x220442a49f38ea6) (w 0x1d2c2d489f310fe 0x345c4fe817114df 0x182418782a718aa 0x1114448802f0062)) (q (w 0x15bc2c9800b1c62 0xb8c2d38d7f07fe 0x195c32c89390172 0x22463cc8883007a) (w 0xa9c22288f518ed 0x35fc2c98e3114de 0x24e405c82e30b4e 0x220c01e86570cb2))) (q (q (w 0x224644888b70f32 0x144a389f511e1 0x5c44fe80b491eb 0x7d415388f514de) (w 0xdc2d583ad061e 0xf0c0198039005a 0x35fc01e80791122 0x169c3cc888307fe)) (q (w 0x24e405c80050016 0x15bc2c986570cb2 0x165467640b585c6 0xb8e0bc874d0eaa) (w 0x3bd417185371dd9 0x25fc1c188b706fa 0xb021ffc3110cb2 0x73c6ba82710426))))) (q (q (q (q (w 0xb061ff803d013a 0xb8e1c182e306f9 0x21ac43c8e3910e1 0x210c330854087ff) (w 0xb8c1ff88fd0c72 0xc3c153834318f2 0xa941d78037034a 0x9c4109844504ea)) (q (w 0x73c6ba88830606 0x196405c8657013a 0x302c3a742e38582 0x3b6c0bc85a78e9a) (w 0x204c3d08b3c8f33 0x16a42d38c0b0102 0x200442a87448b4f 0xf43cc85a70f1e))) (q (q (w 0x1964171874b12fa 0x2cc22d3c6570172 0xf42d387a91c1a 0x195c171874b12fa) (w 0xbc48e45a78172 0xc3c018892c8b53 0xb042d382a70b52 0x75e0eb830e8b4f)) (q (w 0x27d41a2837116ad 0x49c27c4799800a 0x20062e6835107ce 0x204e1f385611671) (w 0x3504223802d03f5 0x97403d8813005b 0x11c440081fd0432 0x2d40b88e0d1db6)))) (q (q (q (w 0xa844be803d0582 0x169c3cc8309057e 0x195c32c893905c6 0x2044f948138172) (w 0x1ec01685c11712 0x2cc2016c1fd04ba 0x389c40088918f52 0x204c01685c70b9e)) (q (w 0x25f401e82c1016a 0xafc153874b0542 0xb8c2d387990612 0x2e432b86591272) (w 0xa860408750805b 0xb8c01685a903ad 0x27ca016c6590582 0xd5c1a88127199e))) (q (q (w 0xa9c77c86570702 0x7a43de85c1061e 0x109448b829d0822 0x184c3058275048e) (w 0x1401e85a91406 0x2d601680b50172 0x27416786591669 0x75e01680b51106)) (q (w 0x75c7678a3f1871 0x9c46ba82cf0cb2 0x220c04e80b9039e 0x2132016c02d016a) (w 0x2d63b483291152 0x1e9411a84951ca1 0xe0c3348875102e 0xca43358e070f8e)))))) (q (q (q (q (q (w 0x1f020ebc547083a 0x2f1c054845b0dba 0x1d843b98509197e 0x10740eb87670eae) (w 0x2e43a580b50a8e 0x2a205acbe512be 0x2d4434876f0652 0x21a205ac95f17ca)) (q (w 0x14bc4f641d79cba 0x2b9c31b894b1736 0x3894334885d06ae 0x25c1948e0706fe) (w 0x233a123c0b5005a 0x22541da841f0c76 0x1dcc14ec541178e 0x91c3b387610eea))) (q (q (w 0x2d429f874b014a 0x10bc05c81d7005a 0x2f1c20f88ce848f 0x1d843b984cb0982) (w 0x75c12384cf0583 0x2e4217874b014a 0x75e01680b50a7e 0x1d843b982c10539)) (q (w 0x383466481750ece 0x1d2c05a853f03ae 0x10bc01e802d014a 0x257a05ac0b90cae) (w 0x38ca0ebc17105be 0xb404b82cf030a 0x107428486f2848f 0x1da42a08547076a)))) (q (q (q (w 0x1dd40eb824717ca 0x1dac3b787610eda 0x25c052842f0ece 0x75e2fe80b9005a) (w 0x8d413c863d1bb9 0x19ac24a83d7083a 0x151c1bf83830cd2 0x271a14ec841106a)) (q (w 0x91c0eb895f17ca 0x2b4205ac657016a 0x59c0b08b3d0302 0x213c23884f90976) (w 0x10420ebc8050f26 0x21e451f837111e2 0x15044308e0d13d2 0xf9c3a581d7098e))) (q (q (w 0xb3c01f8445075e 0x2e401680971406 0x2b1c67e41d7800a 0xa74188830f057e) (w 0x75c41a817b098e 0x111401c803f021a 0xe605c802d012e 0xf20ebc50d0229)) (q (w 0x3b0405a86570072 0xa7a01cc0b50016 0x2f452a8245034e 0x128c7094247830e) (w 0x10c551803b163a 0x91414f81a703d2 0xfc123810d017a 0xe40c0800b012e))))) (q (q (q (q (w 0xe632c80b5005a 0x30e418783a918a9 0x35d44af83830622 0x360c13882751af2) (w 0x31a405c8445006e 0xb404b8039039e 0x3a7c1d38c70816b 0x145f980b51872)) (q (w 0x19641388d750016 0x25c01c81cf18d2 0x30e205ac0b9005a 0x7a60c3888f1582) (w 0x37c462a832b061d 0x20e47268540848b 0x7a412281ad10c2 0xfc32b803b075e))) (q (q (w 0x9c46bc80b5021a 0x73c6ba8c691b06 0xb404b80b90072 0x158412685c4805b) (w 0x31ac73c87728073 0x1ddc6fe89aa816b 0x7a61958dba8173 0x136a122c65705a5)) (q (w 0x2a8c01d80ed0786 0x36a400481cd0086 0x25c01f8b6b03d2 0x7360868171116e) (w 0x1dc127842902b5 0x91e24e8b2680ef 0x13a2122c245061d 0x1141f2424d800a)))) (q (q (q (w 0x7344af40458786 0x1404d8986839b 0xa7621885ba849f 0x349a14fc1a5131d) (w 0xb061bf85470cc2 0x190433484910ced 0x166c1be8a4d0dbe 0x198c38342d38c0e)) (q (w 0x284a16fc323064e 0x12f43bd42e38636 0xf0e71d85c68613 0x2d440db83bd0cd5) (w 0x1d3a1dec595063a 0x18fc76b43e58516 0xfbc34e89b10e22 0x30ec3d0442987e2))) (q (q (w 0x3402251c18d0322 0x13a60b6816900fe 0x166e0c681910b71 0x23e22d3cce10a8d) (w 0x378231fc50f08d2 0xc8469246f3830a 0xf0c63d8e408643 0xebc61a43c3843a)) (q (w 0x1da6678816c8ec3 0xca40bf88a90f91 0x12541eb8ebc8f33 0x19a433582e1046a) (w 0x151c20e837f0706 0xca40bf881b0f52 0x5fe3ba879909aa 0x224226ac52d18c1))))))) (q (q (q (q (q (q (w 0x1d4c0be827d10be 0xe0a0bec7750f92 0x213a3ccc77502ea 0x127c0be817f030a) (w 0x9d40bf884f103a 0x5d43e48c130f32 0x5f63ba83290eea 0x9f443a8d1f0ea5)) (q (w 0x2074430827504fe 0x2cc20bfc17d0f92 0x217c3d4817f14aa 0x5f43e4881d10c2) (w 0x33ec0ad417f9c1a 0x4923ccc181027e 0x12425e80b7029e 0x1e6428385270a8e))) (q (q (w 0x20744308181180e 0xd5c188884f02fa 0x20c403d88a9197e 0x9fc40d8b3d011a) (w 0x217c3d4817f1c1a 0x2fac71147998f92 0x77c34c8d0102d2 0xd6c603887106be)) (q (w 0x32fc16d87990ff6 0x224042807b1152 0x206c59e808d1062 0x217c3d48e0d04fe) (w 0x1a446d141df8f92 0x26f427985090192 0x2234098844307ce 0x1ec42784570ff6)))) (q (q (q (w 0x2344188089010a 0x383413f881b167a 0x1f2442f87a902fe 0x5a406484f286bf) (w 0x1f060958dbe8f33 0xd9a3e3c8411c1a 0x38344548cbf05b6 0xd7c19886d10f92)) (q (w 0x114073819e86bf 0x12425e8125017a 0x122c28483ad0a8e 0x331c36f807500de) (w 0x181c0c0845b0b26 0x217c40d822d0472 0x17f40be881d10c2 0x213c13f8457197e))) (q (q (w 0x38343e488a90622 0x3a8c4f4412582fe 0x213c22b812506be 0x224042869f1082) (w 0x20c40ef87c71a5a 0x206c59e807b011a 0x217c0bf8e0d04fe 0x1e62092c7a90f92)) (q (w 0x131c427419f8256 0x143456141df82fe 0x383442785471592 0x118c1cb83d702fe) (w 0x1bec0ef8547083a 0x1a44001872b0dde 0x10bc052884f1a5a 0x2140928445075e))))) (q (q (q (q (w 0x383440d8b3d0112 0x1f2442f87a902fe 0x77c07f84b886bf 0xd7e22283af06be) (w 0x2142588bcf0ff5 0x301c37d88710006 0x206c3d4884108f2 0x119c70687c910be)) (q (w 0x95435388708007 0x21e40b58b230c22 0x123c001850d09ce 0x12e425a80ff020a) (w 0x110c1f387c913d6 0x141c13a8445075e 0x5fc706884f0a8e 0x77c1af812510ea))) (q (q (w 0xc4454088c08007 0x39c08e80af0156 0x5f445987fb0302 0x24c04b870d109e) (w 0xc03d816d01e2 0x55a057c17f1c1a 0x47432980ab0a4e 0x2bc420818101ce)) (q (w 0x1c340be881d10c2 0x5b40788093012e 0xc03d816b024e 0xc446cf40af9c1a) (w 0x55c1ab80ab1a06 0x141c0c080e702b2 0x49c05784bd0a8e 0x5b40b5870d01e2)))) (q (q (q (w 0xc03d80970126 0x5fc706884f02fa 0x7ec0768b1e8007 0x1cc5c08043065a) (w 0xfc01880bf03d2 0x2ae0be818102fe 0x2f2057c1811c2d 0x39c08c870d0156)) (q (w 0xeb2055c17d0302 0x25cc02486dd0916 0x340c18883230236 0x1bc055815906ae) (w 0x21846858c23015e 0x9d45b880f1103a 0x217c3d4881b167a 0x1f24046816b024e))) (q (q (w 0x1134224817d0302 0x151c28380031062 0x2ae0bf8e0d109e 0x47c0ac83111501) (w 0x1cc0258b80815f 0x2f405f83ad0066 0x2074430803f16ea 0x17cc216404b8302)) (q (w 0x12402383ad1702 0x1bc05d80bf00ce 0x3b4075804b0e1a 0x141c05580af01ce) (w 0x213c40e88610a8e 0x2dc4078812510ea 0x1ea440d8b3d04ea 0x2340b5812710be)))))) (q (q (q (q (q (w 0x38343e480031062 0x2ae0be818102fe 0x2e0403b815100e1 0x19c0248047075a) (w 0x1bc05d80bf00ca 0x3b4075804b0e1a 0x60440e886101ce 0x14f424586de8097)) (q (w 0x21e41ab8449149a 0x149c505837f089a 0x194c08f80af0622 0x60405584bd0096) (w 0x213c0be881d10c2 0x2dc4078812510ea 0x206c59e827904ea 0x5ac093885f0f52))) (q (q (w 0x1f240018831011a 0x2152001c17f1c1a 0x1f2442f881b0f52 0xe00187531c1a) (w 0x12e7188de315d1 0x2432032cdcf0fc5 0x19643f14071813a 0x2ae20f85e080ef)) (q (w 0x114443a82211aed 0x5b2057c8310006 0x2b4c2e488bf00f6 0x3407888610f86) (w 0x39c208cc0030436 0x34088411f9c1a 0xc1c1a54125800a 0x26c13a8273024a)))) (q (q (q (w 0xc10d8e0d19e6 0x86c05780f1023e 0x2cdc1a5409b8006 0x9bc1398275006a) (w 0x5a40b6812700f6 0x2be0788003103a 0x27040c0807f0ea5 0x108c213815717d2)) (q (w 0xf9c20885d7135e 0x217c3d484430ed2 0x14403d88710a7e 0x21044f483d502da) (w 0x23e208fce0d02d2 0x20c404584491382 0x27a428683d5023e 0x21c442f87a91082))) (q (q (w 0x38340b4816d00a2 0x1bc403f8462823f 0x124c36f86b10d3e 0x19ec4c083d50bae) (w 0xf9c1ab85470b76 0x10bc2218bf50a0e 0x1ea408f8d4312aa 0xc40e885f1036)) (q (w 0x30405781fd10e2 0x1c3406880dd01b2 0x5b4028807b0136 0x2be70680f102d2) (w 0x2bc43c837117e9 0xc40e870d01b2 0xa5c43a40af8136 0x30c44188d7708a2))))) (q (q (q (q (w 0xc0578bbd0006 0xd401788a2815f 0x2cdc06c87c2806b 0x2bc01a80d18e1a) (w 0x26e001881d0136 0xc01a881d01a1 0x24e2068c119015f 0x18c49d88a30b16)) (q (w 0x383400180af01a2 0x3c4706816880c7 0x275c41840af824e 0x86c4828cf30ea6) (w 0xc043f140d18006 0x6c407882a7060e 0x5b403d82730696 0x86c07880d104ea))) (q (q (w 0x2be70680af0006 0x1c3406c881d1b59 0x76c14640d1815e 0x2e042e885d90702) (w 0x1b141b8836910f2 0x275c0b4808b1202 0x94440d87a902da 0x210474b83570006)) (q (w 0x3c470688311a86 0x84c0fe806310e2 0x3640018bf501a2 0x46640e80af0e1a) (w 0x21d42e88e491301 0xe045f782750c26 0xdc41b488791702 0x21d208fc00306ae)))) (q (q (q (w 0x11144c083db1486 0x141c290898910f2 0x47c42084ff1352 0x21840b6816900f6) (w 0x18c43880f11c1a 0x34410981fd01ba 0x1c3406c8bf506ae 0x26c427881d015e)) (q (w 0x1f8a031c0030232 0xd5c1a7830b1282 0xc5de82750702 0x18c0788169024e) (w 0xc6c03b40639c1a 0x1fec43c835d06fe 0x9c42c4844480ef 0xe0c37989128137))) (q (q (w 0x11cc07f8436815f 0x35a446487fa81a3 0xc6c7068003103a 0xd4466c88708233) (w 0x318409f83e71476 0x151c42085070cea 0x28143fd84c713d2 0xe041ab800310f2)) (q (w 0x8e473d411f9c1a 0x31544208a711062 0x10040168637054e 0x73c2af8689061e) (w 0x25043f18659009a 0xc9c367822d0462 0xc430885f0f52 0xc441c082db06ae)))))))) (q (q (q (q (q (q (w 0xcc43368e0d0706 0x151c2838063023e 0x6a417440639c1a 0x73c122830f034a) (w 0x132092c007021a 0x1dd409281518cb2 0x18c4a083290fc6 0xc43085470a0e)) (q (w 0x47c70683830622 0xf5c5454063898e 0x163c47f886a823f 0x2bf422281b1075e) (w 0x117c41887530132 0x7620bec00308a2 0x5fe1338031009a 0x11140fe829d1061))) (q (q (w 0x21ac2c0817f04de 0xc0f785870e62 0x184c2c986110b9e 0x37d20bfc17d10ea) (w 0x77e1f383af0862 0x196435865900c9 0x7f42dd81df0b02 0x173c001817f04d6)) (q (w 0x164c59188710c22 0x9d40be88750c26 0xb8444c417f80c6 0x199c11a83d509a2) (w 0x37aa0fdc37f0cd6 0xc6c3f1804d005a 0x105c032857503f6 0x9ac13881fd0b76)))) (q (q (q (w 0x5fc0d881dd183a 0x184c2e788710b26 0x5f443a86111646 0xc42f881b0f52) (w 0x19603182751c1a 0x117c4188c270ea5 0x4d20bec00308a2 0x40c43888c907de)) (q (w 0x206c3d481190636 0x1f8a0bfc0591c1a 0x5ac0b6817f02a2 0x20c438684390182) (w 0xc04c8091012a 0x1ec03288791c1a 0x1b74268854682ff 0x117422c819b19aa))) (q (q (w 0x7ee43e8c2d0506 0x7460e781d10099 0x1fec1ab8aa513b9 0xc6c45d88c906fe) (w 0x9c40d881d10fc6 0x1d4c001827502fe 0x18c032887903f6 0x1ea440d885f1c1a)) (q (w 0x5ac02983f882ff 0x3f43388aa50b76 0x199c45d82ff0206 0x8d436181e503ba) (w 0x23241bf87fb06ae 0x1ea408c831b10e2 0xc128885f1036 0x54208cce0d10fa))))) (q (q (q (q (w 0x1f8c0e88271012a 0x1d4c0bf81df0232 0x206c3d485fd03f6 0x9d4706800310be) (w 0x466032887900c6 0x21ac43883c300ed 0x16340fe85810b76 0x9c413783e70362)) (q (w 0x1d4c1d780990886 0x180c302817d1062 0x46443a845108be 0xc031827500ca) (w 0x74c63440639c1a 0x1de3798a0480cb 0x5a41bf833505f9 0xc6c74489408233))) (q (q (w 0x38343f18c23020e 0x1bfc15141518cb2 0x2074430853082fb 0x1fea0bfc063109e) (w 0xc43c83c300ee 0x24e4031884f1c1a 0x285a03bc87502a2 0x9941ed8549088a)) (q (w 0x2c8c4a388cd15aa 0x77e49c85e51322 0x255c4c885211ca5 0xa541488b810c16) (w 0x18c42781df0c22 0x544430881d0006 0x270c4e3877483bf 0x383440e8861097a)))) (q (q (q (w 0x1ecc116c063109e 0x18c42781df0bde 0x9bc2e08b9c83bf 0xa2c3a98099111e) (w 0x213c2998bc504ea 0x77c43a800300c6 0xa362e7815110d6 0x21844e18a310ee9)) (q (w 0x21ac031884f103a 0x2bba14ec4bd02a2 0xa342a4829d084a 0x77c43a8063109e) (w 0xa741d382f102a2 0x21d4031884f0a92 0x18c427853703be 0xca4267894a83bf))) (q (q (w 0x213c70680ae851b 0x3a3c3ba40af80c6 0x207443083291b8e 0x77c4188063109e) (w 0x17bc4c841df8bfa 0x213a16dc3a10547 0x2ba174c0630a6e 0xba42a440af83be)) (q (w 0x8b20efc063109e 0x21d40ef815105b6 0x35543ba40af815e 0x30dc14583290ea6) (w 0x2bc031884f07fe 0x1dc0a88875097a 0x60c3ba4077815e 0x1dc25e8e0d138e)))))) (q (q (q (q (w 0x1de031884f0a9e 0x1dc11683a102fd 0x21d429a829c82ff 0x18c427807702fe) (w 0x2fb4769877480ef 0x213c706881d10c2 0xf0c1ff417f80c6 0x38340018a050ff6)) (q (w 0x21d405788791272 0x213a001c15102fe 0x1d4c03b806316f2 0x5fc43a80030516) (w 0x18e32f837e8007 0x12e203bc13102dd 0xf9c4db40af899e 0x185c29684670a02))) (q (q (w 0x11bc3114151824e 0x1c7c34886d9055e 0x18042f18ab70e3a 0x154010823703ca) (w 0x3014130825b07a6 0x5fe2ab85bd0836 0x3a1a0efc6550005 0x5c445e41e58c72)) (q (w 0xa762ab8ba6845b 0xabe284850b11dd 0xacc0848a650c41 0x1cf404187d285d3) (w 0x1dcc07d87e0860f 0xc2e2908b6481f7 0x12ec23884cf0ecd 0x15cc6d8434b8972)))) (q (q (q (w 0xd9e29084fe86bf 0xe9e2d583db19bd 0x1da1e9c52111c9 0x109421e4077811a) (w 0x1006590800287ff 0x5aa185c5330615 0x5e43a64423811a 0x10b611b86ac884f)) (q (w 0x10c60bc81750e69 0x10de0c7818b0601 0x11c4237c6390c39 0x14442ed86768963) (w 0x4bc1f884f289cf 0x34609580d08a67 0x14f63fc89ef0fe9 0x7841598313041d))) (q (w 0x16061488c40841f 0x42415982590601 0x162604687fe8b0f 0xa2c6c6570005) (w 0x2c5858a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1982578),(4,1026919682631073927),(7,8412526041763293757582),(9,1026919682631073939),(11,657604719695413264),(13,2028458857761423481440725421441034),(22,113812004331655),(26,1058448728514551943),(28,76171182131347187381174413),(30,1425454),(33,6752269527285920596103),(34,8560262141533687586951),(37,9335142504913779933328),(38,126456119214177),(39,76473487395749536770457772),(46,66498963705999737239011474),(47,4243233078744281899050),(49,64328477147168),(50,8671010148973494280327),(52,1085481321395208337),(54,73450877626741395356606560),(56,127007485976711),(59,409871000759820310),(71,1085463727732564107),(77,8892262988718240293006),(84,62128313008160),(85,307042076882518938999410982946),(87,4697825302),(90,1080983769819840624),(92,9298140900133163728928),(97,68726725247035),(104,6107553811),(111,824256598410469415),(112,120960977551507),(116,1085497266461556937),(119,56826155070414719626133644),(125,1080963976328511511),(128,128657894252640),(132,517946396431958042),(135,10201784459),(138,68727195140188),(139,14315123794148979900433),(140,265743168031686678),(143,33853797224860848480419874),(146,5132014196879569847026981633466503),(153,284756435243629658348332335110),(154,222849156487367540645478612998),(163,1139544312226742453),(168,76472638282502367680618523),(190,15053056623987235405842),(191,1382802750310584181911351040286974821047517218),(196,80273610948643),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,50032745381907),(208,873797843311214726),(215,107214464712872),(224,10846928735012546469894),(225,2069053383298060412922936460328966),(226,10847144912192706764806),(230,1008920128266493985),(232,100617059360865),(234,819750800968704134),(235,563013182588461147),(236,8486322025807343861928),(239,1892466),(241,2028466292051489242523460824023046),(242,563013182924087356),(244,6752323570481449058440),(245,101716571013289),(253,309515236545801049269525020689),(255,8560329705973458714759),(256,2170465435547780508135207559380998),(258,247607957310063223079140941863),(260,63227824873528),(262,10994520702001000833034),(263,2332739577933629964770504813715502),(264,10994736881380184383498),(267,1080990366688133217),(272,1085463728873414795),(273,76473487400253688703828142),(274,1053956124741828779),(275,76171219020333936545431694),(276,1053944578930204810),(277,1053944579064422538),(278,15100256289),(285,1085494515534741673),(288,4698071065),(290,56221839838157080735432850),(291,7859263322892843270280),(292,66498447071047290813808778),(294,8634008573885799587975),(295,8486434621845811880075),(310,792729752825872427),(317,1094495118525063315),(320,62125561430033),(326,139102985125913),(334,37783175123059703584350287),(335,131953543487632),(336,1080943082922696719),(337,1139543212312600776),(343,117269494288334069109948482),(348,11289668611578937106450),(349,2312442299146564760276648040136722),(350,11289920815357093109778),(352,4612122918174885117984),(354,102816485367922),(359,113812943519879),(360,1089971177462849682),(361,20771479613849797588214764032659619874),(365,139104396034253),(366,1819518574713471015),(367,20771540473458009415776258130446852130),(369,450610),(372,66499000275189672045895722),(376,1139543762471190740),(385,1080966727188471920),(387,927841588460568591),(388,14563295287),(389,76473192207308664719777999),(390,8412728729037641613454),(400,16616688732435513717128868009200525318),(421,981868289368571926),(425,626470808561485763232178651289),(431,134702188298408),(432,563013732276854829),(435,1139534415481421978),(450,139103322202145),(452,262473514573395310948597170186),(460,14794739153262386675778),(467,72846414757473075492151464),(472,563013182521303119),(478,62129319632937),(479,12027736546106405347334),(481,9298240006267967332527),(482,122105197404644304371384354),(483,8671010166567827783815),(484,126457663258823),(485,1035941727306318018),(489,139103322202307),(494,120410416210059),(495,70428415323580756971954324),(497,16242262243),(498,1053921485226065969),(507,12175256455500821782538),(508,163425616307353245215308726278),(509,12175328519691929477130),(511,130306021105862),(512,842266599142613106),(513,123616354679162591376637986),(516,1058470171138973835),(517,517963986671624203),(518,995415378242396298),(519,1053955576194228362),(520,1053962173263995018),(521,1053962173398212746),(522,73450582456313818746601626),(529,43433863675930),(531,126453501706273),(532,11419263973348417458889450578661860031988794277894),(533,76473487395749536770498732),(534,277331515939561726011110653986),(536,10201727009),(539,3691274262),(544,63228026224662),(567,68727195058258),(571,309520375071023889232731373602),(572,12470512453668838203410),(575,76473450457222096153542850),(577,133055538430163),(578,119860996235410),(579,133055135768722),(580,133055538421906),(591,1085491218274975904),(592,9335043412525489553560),(593,128648968003619),(595,113805359317014),(596,7718191139),(597,1139531664017686696),(600,68727195058267),(612,6510305305),(618,139102919409851),(619,1139532216390074401),(622,15034163352),(624,824255498362609710),(627,563013732679770189),(628,117570471193471488761184273),(636,63228026109978),(651,309519165665512367493443190818),(655,1089994819580321997),(658,9335147000265996673211),(659,1026942225773822146),(660,1139543762806726861),(661,9298240006267967611082),(664,1026944424931295426),(665,50033282637835),(670,8855473085556038615098),(672,63228026224710),(677,1135026960583114802),(684,194620672491619),(685,194621209395299),(686,130307833176253),(687,1859767),(688,111611974123661),(701,1058470171944280203),(704,1085496714558021798),(705,247611886577249404253492232224),(707,34758794277445106273533967),(708,113262784274447),(710,1499250),(717,7248633891),(719,13282160193960348811304),(723,1010196855158147835432710717472),(724,13892771975),(726,131957033337000),(728,136123914096138964260731154650879536218118),(735,56630755082319),(737,8670992143371883397274),(751,13429734148749316948012),(753,13429788193594314162220),(755,626470506330030860124707995828),(756,1085496715363328145),(757,277331515939638287204775952418),(758,139103993299117),(762,73148867591322213893497014),(763,1080994218401956012),(764,981884782043136070),(765,623994324019996184319509495980),(767,2515301075337719083077889469988896),(779,139102919475354),(781,4317056072838673784854),(787,409860005374984217),(788,119856968925274),(794,1099011915446370482),(799,563008783401001039),(801,2292159902540046336915620455915554),(802,13724936099872842907700),(806,138554908754132),(807,68727195140155),(808,134706416484532),(809,7969898747490334834833),(832,123708816752792),(838,467997858884264306003884032134),(840,14351864145614343323654),(841,120410415939723),(842,14499438098204019736582),(843,14647012050793696149510),(844,14315123789751604543522),(845,2312442301262406305528384630046738),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,9597018144),(850,581900130890490747562029564038),(852,932323194298843162),(853,14499591230488700059682),(854,277331515939561726010775109666),(855,14794739135668052885538),(856,14499591248083033849922),(857,3187015),(858,1058448728581857446),(859,3186983),(861,3186987),(862,522480784196984851),(863,9298140900131283927054),(864,3350827),(865,2271877479334687806636249575604240),(867,3186995),(870,3350835),(871,307039355139028688265558687778),(873,80273610948709),(874,8855473106452397064288),(875,2990435),(876,14647165200672710262850),(877,3252597),(878,14942313105852063088706),(879,15052993570294320398402),(880,3285347),(883,120410416398475),(885,3318091),(890,3285329),(892,3187027),(894,58639839069354977142194310),(899,11419275138694105665279225301307527153371190722594),(900,1035908187906162790),(901,113812741480480),(903,1080944184179867760),(906,13319008636764303245384),(914,1053922586415644778),(915,932355086310826123),(918,13761721467540317995042),(919,15705358563),(921,9335115471769533120691),(924,1085493967456698536),(925,8634089656272888791192),(933,16242131045),(940,684627416971264024),(941,927841588460920886),(944,5534662808035803062311),(948,7637438494102201303062),(956,8965991421517195763846),(957,5906251831),(959,819735405792378934),(961,837749804301860922),(963,1824012830639751234),(964,409872651369660486),(966,927821796849270862),(968,981864992377716826),(970,1008886590141939808),(973,64080595611984007657504902),(975,522479686430548029),(977,563013732679909480),(979,1026919683100868776),(981,1135039063264878779),(983,1135006073687965820),(984,9335137988668561154249),(986,57128644878783260614418486),(987,113259898847265),(988,1080977172481572918),(989,2211005499581924213504224828604426),(990,139104396075177),(991,1080987069697146934),(992,6107168787),(993,1058448728716075162),(994,309519165997612314212440637474),(997,15089733922307694616582),(1011,1089991519904424075),(1039,133056813555917),(1066,3689646078158121992209),(1074,9298248983227028275317),(1085,13429788191944845393964),(1086,8389042208),(1087,6980165699),(1088,6980165667),(1090,8670987648569691291822),(1091,1035951067181686880),(1092,129206508986507),(1093,76171182131329593450250374),(1094,50031738748950),(1095,113813010899089),(1097,1008908577555570715),(1098,63779258556504),(1099,1089991520239968395),(1101,14315123789751940145186),(1102,113813010137110),(1103,13892804747),(1104,120960977592459),(1105,1058448728514674830),(1106,56628607377455),(1107,9335137992516180656288),(1108,62126165450784),(1109,50031738937376),(1110,13892698183),(1111,13892116495),(1112,50031738748942),(1113,53332421337102),(1114,481917598943272974),(1115,15033565217),(1116,8965991420966902775942),(1117,3691397158),(1119,1058448728514699406),(1121,1135039612953878729),(1122,1013422626436186257),(1123,139104596893867),(1124,68723436617760),(1125,68725986779192),(1126,139104396075240),(1127,247617025176151133020431597584),(1128,247617025508246573941046968386),(1129,1139543212648317130),(1130,139100771729562),(1131,792726452680319022),(1132,85221144477754),(1133,1134987379708313724),(1134,8301854576272678551606),(1135,9335079445721964413122),(1136,1139531116141191322),(1137,139103322202272),(1138,14765744323),(1139,16980418780),(1140,9335079443522806939842),(1141,123157516853302),(1142,123157516910649),(1143,14315123807345938333762),(1144,9335137998015282348220),(1145,500184299868763656465291255862),(1147,126457260597382),(1148,481935743771099215),(1149,1035947768780996691),(1150,73148646198859329988091954),(1151,62129319755814),(1153,8634112177563386011744),(1155,932347939015483531),(1156,132505715417264),(1157,8892371093803075444872),(1159,16174678121),(1160,16174678125),(1161,16980385952),(1162,132503567728809),(1164,1695939),(1165,1135037413930401964),(1167,102816753819802),(1168,2028471242300489109506482273075206),(1169,8855288438526039097456),(1170,481917598876090382),(1171,1139543212648145065),(1172,57128534099271516419178632),(1173,828762947891413043),(1174,113810661818503),(1175,68727194927154),(1176,8633913992245169733770),(1177,15101296673),(1178,68727195009084),(1179,8892357563211104788655),(1180,16242229475),(1181,129207784136843),(1182,76473450479738995382894798),(1183,129207784038539),(1184,3691380768),(1185,73148646198859336027586610),(1186,62129319903288),(1187,1139543212648317098),(1188,9335043356444288893010),(1189,1139531657909829664),(1190,1139544862318485724),(1191,9335110971469111836861),(1192,626470808524592267935048097930),(1193,134706416525492),(1194,990912328639144083),(1195,139104060407989),(1196,842269349196808334),(1197,96218677321870),(1198,517946946456313882),(1199,15033630753),(1200,15101296729),(1201,127007486189710),(1202,788222854663643278),(1203,132506990731465),(1204,130305751867490),(1205,16175136817),(1206,1080983771161567322),(1207,14698438810),(1208,128100017651782),(1209,14905419600110645796898),(1210,1135020363647705166),(1211,139103322202328),(1212,1058466323049865370),(1213,1040455772025438313),(1215,131951059410991),(1216,563012083009683516),(1217,563012083009536042),(1218,123709823819987),(1220,8412728729038447247554),(1221,2028466290842674116885172300472338),(1222,29922832695026112912244742),(1224,132506990723272),(1225,2089335797133173826439968242941962),(1226,50583642456123),(1227,2028404386284037923462673126735878),(1228,1094477526070542490),(1229,102816485294234),(1230,990912329109119178),(1231,819754099772031030),(1232,129207314800838),(1233,1139544861244612796),(1234,819734300642893839),(1235,2535588436399407120580972233949250),(1237,2147696665),(1238,68727194976312),(1240,2028466290842674116885172300431366),(1241,8634067138824709456076),(1242,1139543212648267957),(1244,9335137998006355951648),(1245,563012083009732682),(1246,50583642390587),(1247,414381198798962703),(1248,247615513981974117185715519494),(1249,8412728726838417309849),(1250,16174096433),(1252,1139540460647653546),(1253,139102919286954),(1254,123159127375905),(1255,481939041164943371),(1256,132506990485703),(1257,113812741644303),(1258,9298140877040935911440),(1259,43432856961041),(1260,113813011087375),(1261,128657893703713),(1262,3691249690),(1263,121502545149984),(1264,8080367511959618453526),(1265,123709823385689),(1266,1049465718582927530),(1267,12683968544),(1268,563003285842886688),(1269,5906153527),(1270,71032878431570647573446791),(1271,62129319985222),(1272,259998541189180248672323338274),(1275,130307229155533),(1276,134697758548056),(1277,68917073748282959448973457),(1279,63228026110011),(1280,463924642386665479),(1281,13893189767),(1282,68723436552224),(1283,132506654679089),(1284,16175169641),(1285,1139536064882999490),(1286,1058466323049701515),(1287,139104060407995),(1288,7718092819),(1289,3758546994),(1290,13355384887),(1292,794716),(1293,43432856993809),(1294,130305953980587),(1295,1040428282691068039),(1296,8633923006042299809964),(1297,9335147007963584798933),(1298,626471111014333120970506125481),(1299,1378133375638200343),(1300,13282178212207149121608),(1301,133605428519059),(1302,15100805209),(1303,8633918497494601515146),(1305,1053958323832209555),(1306,282270278373146871828672757766),(1307,671769),(1308,126458535731405),(1309,1058449279075868826),(1310,1089992070801293514),(1312,43434400546833),(1313,1135039612953886924),(1314,120960977100883),(1315,9335151511563212128460),(1316,1135039055814991951),(1317,15089733908563664945162),(1318,15089999657227509891106),(1319,13892698187),(1320,2028448958170856148560897942634506),(1321,15101296785),(1322,1026944423118971025),(1323,1053956123936522411),(1324,123616539322239865447612450),(1325,11878727712),(1326,12507189738243388162054),(1327,932356186829086859),(1328,9596829722),(1329,1080987069697179706),(1331,517970588103991318),(1332,63228093358106),(1333,126457730367627),(1334,70730646931628245026169032),(1338,139104597278907),(1339,120960977617043),(1340,76171182131347190535807180),(1341,7158129430352400441490),(1342,7785078809),(1343,71032730817082911062605962),(1345,8929070911221921120426),(1346,2028466290842674116884622544617478),(1347,563003285909766176),(1348,277331515939597768003812868140),(1349,277330306866150144393750085666),(1350,247610677356250354299502420008),(1351,463901001343385614),(1352,119861331779730),(1353,1745035281),(1354,73148646149313139567640714),(1355,8486322025257252274310),(1356,2068998919981883390543564107759622),(1357,120960977616923),(1358,120960977551387),(1359,10402324512),(1360,73148646153823889913397452),(1363,132502896386157),(1364,481935193411280955),(1365,7637591620891941068838),(1366,901257829432717505183217172523),(1367,307039356319764441765379637314),(1368,1139543212715376813),(1369,48383813828615),(1370,563013182924087388),(1371,307042983687456028022492430370),(1372,6899911046515263742099),(1373,123159932780577),(1374,1139543762471190745),(1375,16980385945),(1376,7564079388915934544008),(1377,13724936099872843169876),(1378,58830449516621),(1380,12470512453669106647110),(1381,76473192009122789901680778),(1382,1094478076094660755),(1383,139102919286962),(1385,8929066404872709161106),(1386,1139543212648243401),(1387,132506990616777),(1388,124807120380038),(1389,129205234262155),(1390,7748434236364347850899),(1391,262466865186225991416331493382),(1392,97315168149536),(1393,896312544523829383),(1394,517970588104065103),(1396,1139543762806472877),(1397,76171255940846431783051471),(1398,517964540790112289),(1399,126458401513674),(1400,71032804604064704868483266),(1401,792729753094307879),(1402,10402136078),(1403,71032730812578761746538634),(1404,8670987639222433071242),(1405,9335043396030130454675),(1406,932341891634348177),(1407,990895282853142668),(1408,1026941125121343642),(1409,12027736551604634632264),(1410,129207784562827),(1411,127007486197961),(1412,15089945614031377539106),(1413,56631425949737),(1414,3691249678),(1415,8597218666330316988586),(1416,1080977165501472815),(1417,13893156879),(1418,1040428282691272873),(1419,76472970648196653763477643),(1420,1094495119531794579),(1421,1135039612953886923),(1422,15034163405),(1425,139104396075184),(1426,1338782651207984607975840436797446),(1428,103366643761299),(1429,69823878784447326914625678),(1430,66801121378429599340478600),(1431,1103514961828012178),(1433,132506990272685),(1437,131956429406352),(1438,30225580676782081947467790),(1439,8929066404873044705419),(1440,70730425516595134570651674),(1441,1058470171944542378),(1442,9298167882694641057842),(1443,1080987070502649946),(1444,522480784800964663),(1445,129204025663563),(1446,517946396499173414),(1447,981884784526180375),(1448,56628540153878),(1449,129757943210096),(1450,70727473524130233870139408),(1452,792728652911616136),(1453,981897976048525402),(1454,1089991519904153746),(1455,8486511180284925698087),(1456,9298244509316563935374),(1459,128108541304966),(1460,126458401448070),(1461,15369764897),(1462,102264782405689),(1463,113259361722383),(1464,43433863675926),(1465,463901001410535438),(1467,1080990368231374945),(1468,15101264017),(1469,1008903082950590497),(1470,56630151036942),(1471,68723436568618),(1473,837768498281513018),(1474,8412526042313250930856),(1475,7158183480145401471146),(1476,1139543762470928564),(1477,986399381686542483),(1478,71032804599555056316268682),(1479,9335137998015349260457),(1480,9335142475223409205418),(1481,121510666330258),(1482,1008919578712080442),(1483,6862977020473640075402),(1484,139104395583661),(1485,9335151511563211866284),(1486,1080994218401956011),(1487,8634062630277010899082),(1489,1053955572166901857),(1490,981897978128900186),(1492,1582191371073917348503010435743750),(1494,65288746528713412862705809),(1495,1035941176207409234),(1496,8634112154473641828406),(1497,247615513981987629636415406086),(1498,103366643605651),(1499,1058470170803527855),(1500,792729753027223687),(1501,788223404620783751),(1503,1085496717980590253),(1504,129207382007947),(1505,1597518),(1506,62129655570480),(1507,62129655570479),(1508,579424854020289055635369484460),(1509,132506721837225),(1510,481935743771074586),(1511,120960977617083),(1512,139104530170037),(1513,1080992018774425760),(1514,486447590205251631),(1515,67707889111224370044723232),(1516,517972787932479526),(1517,63228093358154),(1518,102264782659642),(1519,100065759404086),(1520,684627416971264089),(1521,76171219020333935337275560),(1522,15033630809),(1523,9298212975317508284491),(1526,125359426650265),(1528,8634058125027981770890),(1529,8634058125027780444298),(1531,15101288608),(1532,7969822201690503454856),(1533,927841582420713487),(1534,76473598022154291630325941),(1535,1058466322848276625),(1536,13893132430),(1537,113259361976353),(1538,517972787999858726),(1539,129207314800782),(1540,1134986279256858703),(1541,517972787932651570),(1542,792721505079328783),(1543,130305752514731),(1544,76171219020333934464827560),(1546,224308023345251),(1547,581900129672843494267743715462),(1548,1085463728604979342),(1549,14315123792500383612962),(1551,70730646931628240864886918),(1552,8855274888140710928435),(1554,1135033558256984169),(1555,113812742463633),(1556,14462490573459618586630),(1557,1103480874954039442),(1558,2751725585),(1559,62126433959983),(1561,1085468127255675049),(1563,9298249016216268767288),(1565,481939042305957930),(1566,129207314800775),(1567,139104395591853),(1569,927826745054322822),(1570,65889777844154180743282694),(1571,596756016009297068013580206256),(1572,139104395952301),(1574,596757829582484920745732735145),(1575,1139540463198101692),(1576,1062978719843836079),(1577,124806650757288),(1578,8412557571359201657000),(1579,1026919682631073959),(1580,1135040163111411824),(1581,517976086736068687),(1582,66195846811884692344004763),(1583,63779258556472),(1585,1085463728873414798),(1586,8412557571358597644442),(1587,100065759068192),(1589,1080983769819512859),(1590,15053052125886106165314),(1591,63228025708566),(1592,1013430876666134680),(1593,4026925073),(1594,73450656103665879947215002),(1598,2028374673607142817089751238328326),(1599,120410617364555),(1600,990912327162421388),(1601,132506654736553),(1602,66195846802871445708161179),(1603,1058472370967797960),(1604,6510313504),(1605,2535588436701749183877181948100642),(1606,3691298841),(1607,517946396499173398),(1608,8375664084311025746090),(1609,1139513522210095258),(1610,810742502202212376),(1611,8117553791805231087658),(1612,1053941280395296874),(1613,846779546028318867),(1614,1026919682631098536),(1615,927840490828922958),(1616,1974501),(1617,8486484121854260568154),(1618,8265123242997524987979),(1619,8633913996085943459883),(1620,1008905284121591904),(1621,70729023428980979902242951),(1622,102264782405655),(1623,12215058455),(1624,1035926881885814886),(1625,102266795671575),(1626,2028471242602572963435951522136070),(1627,119859855179931),(1628,43435675926575),(1629,56630151036975),(1630,3758546982),(1631,62126433886240),(1632,4026982425),(1633,1008919572671488015),(1634,3154296849),(1635,72541969418522507976229004),(1636,126454038577185),(1637,111607343079438),(1638,932341891634372743),(1639,25840670949393),(1640,8892168412026620747834),(1641,563013729122656301),(1642,122408351372412926619615298),(1643,1139539913039372463),(1645,563013732679516209),(1646,123315045737123898500644930),(1647,8892384612299277197510),(1649,16949685328359529442341665865445228578),(1650,846779546430816403),(1651,10847144907794660253719),(1652,15089887043596923011106),(1653,4612194984562935668784),(1654,4612194982363979513904),(1655,127007485730951),(1658,1058466873409659027),(1659,132506654728361),(1663,123157785034785),(1664,14351864159359312551942),(1665,6510051384),(1666,123709554950237),(1667,1085463728806281351),(1668,96218407903247),(1670,132506654941360),(1671,14351864157160289263626),(1672,11878760480),(1673,68917073743771113484451993),(1674,1139543211708489904),(1675,72846193301954303540723881),(1676,123709823844505),(1677,10884029392041627942946),(1678,1139543212648267893),(1680,113812943544455),(1681,2029367053930761338907),(1683,563013731606028348),(1684,481918149437308975),(1685,8194378238124608294704079677227042),(1686,14942159963120948363279),(1687,9298240005718076661856),(1688,139104530112700),(1689,123709822804001),(1690,16980385937),(1691,139103322177689),(1692,927844337978490958),(1693,139104060121269),(1694,517972787932577842),(1695,8633913992795529773222),(1696,1058470170803470504),(1697,8634062628076712550547),(1698,139104597016669),(1699,113812742193227),(1700,139104396075057),(1701,1382798666589732142444542366306068702817484834),(1702,517972787932512298),(1703,7158178969948368552070),(1704,100065222246433),(1705,83572547854352),(1706,123709823328401),(1707,7969817698090876084360),(1709,76471716269599640574312582),(1710,932353984919879819),(1711,932341891634348167),(1712,96768164479022),(1713,3288653839),(1714,8670879544034477555811),(1715,307039355139028687715802873890),(1716,8670843515787280842784),(1717,1080992567254663265),(1718,58639839069354975732777094),(1719,126457730384072),(1720,222853085791537283609600868367),(1721,2028481147634302775413469117235206),(1722,932341341542989959),(1724,842269349196734606),(1725,12215058489),(1727,1085496717980688557),(1728,43433863675929),(1729,824254950418817166),(1730,5132014189020592653715575726547081),(1731,76473450448206100000424124),(1732,14462706763836066160646),(1733,981883686357368922),(1734,100065222270992),(1735,20605305834445075151186452002658992134),(1736,8855473083357954695207),(1737,15089999657227510030370),(1738,123157516566561),(1739,827480),(1741,119858981978135),(1742,43433863626774),(1743,6789090952341340954760),(1744,6510018608),(1746,1035927976698904626),(1747,53332421484570),(1749,9335043388333549109393),(1751,2535548817784198423396314847182882),(1753,119859250946183),(1754,76169041687463665823301664),(1755,981886985562406939),(1756,901253294632512176744873418784),(1758,9335043392731595620505),(1760,1010196854678518973768973959200),(1761,62126098341920),(1762,132506654679185),(1764,132504641413265),(1765,1008909131271159904),(1766,1080977172749623354),(1768,563013181850214474),(1769,56631426146342),(1770,9298240005716868702286),(1771,113261912113209),(1772,819754099772031033),(1773,1080962878159519856),(1775,594245071879327059109264850984),(1778,8855446074956612452486),(1779,6789122479188201341017),(1780,93469629595694),(1782,8412701688746569187496),(1783,58829979664395),(1785,9335146982671662833798),(1787,15101288601),(1788,8855473085557246476344),(1789,8855491099955487432747),(1790,1135026965348057115),(1791,8043708259918338588694),(1792,8670956114573656211590),(1793,1080990368231456839),(1796,309519165665512367493443182626),(1797,8043618164836046995478),(1799,277331515939638287204440408098),(1800,9298212957725321977899),(1802,1058470170803527819),(1804,1103514962096447634),(1805,1135037413930401981),(1806,73148646198862627717513254),(1807,16980385825),(1808,1053955570086527073),(1809,481917599077490714),(1810,9298249016211034472504),(1811,8855473103148895911984),(1812,139102986379445),(1813,626470808782806145974608036021),(1814,68917073743771113484394641),(1817,123708481208472),(1818,76170960747889306391961638),(1822,7158178974346951868550),(1823,123157785288762),(1825,981897980947316763),(1826,1085493967389589638),(1827,138553498501209),(1829,129205704024239),(1830,1008905284121591897),(1831,131956428636249),(1834,14315231909132372639788),(1835,71032878224385271357874344),(1836,62125561430054),(1837,59927343505434),(1839,626470808524578760987007107276),(1840,1139543762806776013),(1841,5301985305),(1842,139103322177681),(1843,995354347628519450),(1844,76473450488742895968469198),(1845,107212048482320),(1846,113259563843727),(1847,623994323983093688972834766890),(1848,10402136086),(1849,846779544618074167),(1850,57181517660233),(1854,7181254691),(1855,720660612707491901),(1856,8560262138231797121159),(1857,119303521927200),(1858,131953543487662),(1861,508963386433069070),(1862,1058472920723611849),(1863,9335079445720152088721),(1864,2312474499490454489182211777249312),(1865,139103322177696),(1866,1040445325121503367),(1867,486447589735653418),(1868,8412566580757278351528),(1869,517972787127246874),(1870,70730204155713530599227418),(1872,145657469730896578290034604044681839067154),(1873,15052993577442018426946),(1874,1053969871657287846),(1875,56630755057686),(1876,132503030833198),(1877,842273747042099354),(1878,282270278373169389826809610246),(1879,102266795671609),(1880,131953610063929),(1881,50031806079018),(1882,68723436609568),(1883,8855364980471941685280),(1884,9298140911124588765262),(1885,1080977167783157775),(1887,981863889644167215),(1889,9298248916698722025498),(1890,126456051843095),(1891,765690008891220007),(1892,269901155251897012058617086018),(1893,1053942375476756512),(1894,7969808679346279465096),(1896,927841588460388378),(1897,16173498393),(1898,481918149437284378),(1900,50033282621514),(1901,119856431841313),(1902,9335137998015349252265),(1903,1080943082922696718),(1904,1080963970153963552),(1905,70730646931577661383458895),(1906,6936818008624502374491),(1907,139103321907373),(1908,7181451341),(1911,8634112156672665083962),(1912,1008906378531831834),(1913,601709890642776143012215996550),(1914,131951059927073),(1915,123704721997840),(1916,1179681),(1917,63228093358139),(1918,15101288593),(1919,15101239441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa163c2c70005 0x1854326458f8c92 0x172630a86508b57 0xf8a2f0c8b90005) (w 0x18cc00143e38c2a 0x18b631680028be7 0xb42317c62f0005 0x191c00142d18c2a)) (q (w 0x11ee23d80028c67 0x121a241c6150905 0x185424444878c2a 0x120624080028913) (w 0xa318c6310005 0x185432d462b8c56 0x189631280028c8f 0xa165c2cb0005))) (q (q (w 0x18544a842cd859a 0x193630a89388c93 0xa328c61512a5 0x185417846559446) (w 0x195e30a8aa085e3 0xa32dc6151479 0x185455e46759632 0x1a9e30a8aea8cef)) (q (w 0xa292c5250005 0x185459f46c59456 0x1bce56680028da3 0x316237dc61515d1) (w 0x185443246ff8c2a 0x1c7e30a8b888e1b 0x147a027c615009d 0x1854541451f8c2a)))) (q (q (q (w 0x1cc630a8e248e57 0x38aa3a9c615186d 0x185411147758c2a 0x1e6630a881e8447) (w 0x1f9a294c6150a51 0x185444b47a98c2a 0x1de63bc80028f67 0x39823e3cc750005)) (q (w 0x266400147c98c2a 0x1f9e30a8a948fc7 0xa3fdc6151cbd 0x185459746358c6a) (w 0x9ee13d80029003 0x17d2036c06d0005 0x18544a145f58c2a 0x204e30a8ad2900b))) (q (q (w 0xd4a40bc6151c39 0x105400143538c2a 0x206e30a8b90882b 0xa40ec61516b9) (w 0x2894001481f9be6 0x21065e880029063 0xa427c6151d85 0x1854025485f9a62)) (q (w 0x218630a88fc8097 0xa3a5c6150e95 0x185470c48659de6 0x10ae30a842a90d7) (w 0x3552001c1470005 0x353c1a8414793f6 0xc641bf46158de6 0x1a242f78bfc90e3))))) (q (q (q (q (w 0x1f4a43ac1ad0d16 0x155c2dc48799d2e 0x2246415882d1107 0x225e74b8ca30b71) (w 0x1fb244cc4c71069 0x1f7a45cc7eb1d2e 0xb84310487990f2 0x56a45ec2ad1a52)) (q (w 0x30120a2caff028a 0x116c32148c18b2a 0x23d61598e228c87 0x196a47ec08b02dd) (w 0x1f6c5f64901933a 0x3b2433c49058fa2 0x35ea486c639126a 0x241625e89ad120a))) (q (q (w 0x13fc093838502d1 0x28dc22084670faa 0x1d7429b84bd195e 0x1f9455f89050fca) (w 0x32bc4f04905920a 0x1f5c25e875d02ee 0x26b20bbc13f120a 0x2bec08d87e50622)) (q (w 0x121c26d80e707c2 0x141c0788bcf092e 0x1f5c25e854713c2 0x5ec26dc13f120a) (w 0x5de0bb89050fae 0x1a44097840b02d5 0x4142a383cf055e 0x5ec48bc44101fe)))) (q (q (q (w 0x1f3c3be87d90bf2 0x1f5448287d7097a 0x1f5a0bbc177123b 0x5ec28389051d06) (w 0x2c0a49cc9050fae 0x1a8437186df091e 0x18141c0835b0d56 0x1f643f0889508a2)) (q (w 0x10743e687cf0efa 0x12f448287d70a8e 0x197c193832307ae 0x1b7c20183809287) (w 0x1f52201c45b0c86 0xcec098861902a2 0xcee101835b067e 0x14641e784e30bf1))) (q (q (w 0x1abc35087050dbe 0x1f844a687df0676 0x18ec31c87e50806 0x199419183270c6e) (w 0x1f3c3be87d90cd6 0x12f42a3841d0f9a 0xcee48287d702f6 0x1b7c1ad8a590705)) (q (w 0x18ec31e80630cbe 0x18744668bb080c7 0x28a424787e50aea 0x1a8438b86df19ba) (w 0x1f3c3be87d90d56 0x17f448287d7097a 0xd6c4b583808807 0xc8c19389430806)))))) (q (q (q (q (q (w 0x164c1eb80630cd2 0x5ec2a3841d0676 0x12f43e7877d0fb2 0x5dc3e689050fae) (w 0x23144e140639272 0x1f6c52a8d9482ef 0x53c2a9433b8fa2 0x14c403a8d128807)) (q (w 0xcec6a846198092 0x270c201811c8677 0x5d43ae407580ea 0x35ec00d433b8676) (w 0x3e426789ab025e 0x1f3c3be87d90226 0x5b200dc75d0676 0x100e03d8113995e))) (q (q (w 0x153c291801b0fa9 0x1f443ed818514aa 0x32bc19d84a68037 0x25844a544a797be) (w 0x24e61f38bda8d5f 0x275c4a8cbed195d 0x1f443ed801b0e7a 0x129a4a9c7d30676)) (q (w 0x254c48285510306 0x1f6c5f684a692a7 0x6c18344a78fa2 0x25440b6401b894e) (w 0xcec3e887db0036 0x129e2298d8c8037 0x25462f8852d1561 0x30fa4b0c3750df5)))) (q (q (q (w 0x19a24b5c8b70532 0x18dc4b58551097a 0x25ae0b885f10d0e 0x17c44b582430c21) (w 0x25f60bd880692d7 0x25024b5c31b12d5 0x7624c3cb2304ea 0xdfa0ecc1a30426)) (q (w 0x26661ab898f8636 0x199a4cec31b0ccd 0x25ac4c749a99412 0x1a1c31b89a892d7) (w 0xc6c2f8896b06ae 0xbf467382fa92d7 0x1f3445887d49353 0x12f40788440935f))) (q (q (w 0x34ec0018bf91b3e 0xe1b9804902e2 0x26de4e688f913b5 0x119c23882c70c69) (w 0xc2f2867f136e 0x282c29684d70a0e 0x257c45b801516d6 0xe9c05686128007)) (q (w 0x242c06c81550886 0x104400987b11d9a 0x342f285f10d06 0x14ec02480e70a5a) (w 0x2b600a8a0b1b92 0xa641ef8d3b0025 0x2b44b386110c16 0x2dac50581711b92))))) (q (q (q (q (w 0x257c0738015116e 0xa645ac40038006 0x2b46e48012815b 0x257c50580490006) (w 0x540b888b716d6 0x4443048e808007 0x355c7668bf91a76 0x2b4001829b1952)) (q (w 0x1e520aac1710092 0x53c037811d005e 0x5c40aa8b7b017a 0x22dc0bd895f0092) (w 0x14ec001897d075a 0xb1431a414f8a72 0x2bb4098858f0fde 0xa6c65487b11682))) (q (q (w 0x12f456a8a911212 0x124056817b029e 0x257c26b897d075a 0xc2838171116e) (w 0x2dac29d852d0a72 0x2b626389448007 0x257a0a7c58702dd 0x1c6451441558a6e)) (q (w 0xb1e26487d68533 0xf7e23584950c39 0xae2264c3d71ce9 0xb5c23a89f106c2) (w 0x1b2c30e861f0cca 0x2abc36e8639135a 0x1f745d883df0992 0x10743e7877d0fb2)))) (q (q (q (w 0x1f5c25e833b0a8e 0x79223ac7df120a 0x1b7438c8a291b5e 0x26b433283d703ce) (w 0x1df43ec85130c72 0x24143eb84bd0f9e 0x11c458141e7883a 0xa6229cc57509af)) (q (w 0x1f3c3ec8cd50c72 0x123c38a8a288533 0x1acc29c453b892a 0x107429d8aaf11de) (w 0x15d425e866d0a8e 0x1f5c19d87cf0fb2 0x151a29cc5fd120a 0x17f429c87e50532))) (q (q (w 0x1f5c19d8575097a 0x79c3ef4539920a 0x15d44f487d515e2 0x151c3e987db0fa2) (w 0x24143eb84bd0676 0x12544a1866483cf 0x1f643ea8aaf09b6 0x2a422d841d0f9e)) (q (w 0x117c39e84dd0302 0x24143eb87e10a8e 0x135a26dc4bd0676 0x1f6426d82af0d66) (w 0xcec22d85470f9e 0x24143eb87e1097a 0x1f5226dc57503ce 0x267c2a083730eea))))))) (q (q (q (q (q (q (w 0xf3c4b0873d1b8a 0x1f9429c83cd08ba 0x1f4425e81e709b6 0x11d20f3c9050fae) (w 0x114c3e981e715e2 0x137403181810e7a 0x247427187db0fa2 0x2c72031c9050fae)) (q (w 0xb42031c063120a 0xd3c0ac82e701aa 0xb9e24b848283cf 0x1f5a22ec63914f9) (w 0x126424144759b6a 0x1940cc8af68907 0xf5e1eb866480cb 0x12662ac86d70bbd))) (q (q (w 0x1fca26dc1830aa1 0x29a4772892f066a 0xd5c291883908e2 0x69c3d7870d126a) (w 0x137628381ad0356 0x12f426784db0ed9 0x25144c8885c8a73 0x32c42b883a51bb2)) (q (w 0x14e40d681a70356 0x137626e858d03be 0x1db43bd84bd1a31 0x188229cc47114fa) (w 0x1e6c3f982b3148a 0xd5c0fe8e950e56 0x101c0f285d10b76 0xe942b686a710b2)))) (q (q (q (w 0x17f43d7880d0752 0x6ac0d381ad05ea 0x14ee1d5865b07ce 0x31440fe82e90fe5) (w 0x20e429d86570b8e 0xeac1d4856d0a72 0x6b438684dd0ae2 0xbd432381ab034e)) (q (w 0x22a469989ac85d3 0x6ac0d381ad1bb2 0x13743d782e9007a 0x6ac0d381ad05ea) (w 0x132c18a870685d3 0x158c44a8c5f0982 0xef42ca88090f2e 0x15340c1876c8757))) (q (q (w 0x37644a284bd099e 0xbd40d581a7035a 0x69c17481df1962 0xba626e81ad0356) (w 0x130426582df18bd 0x19643868cb1112a 0x158c17487db0b1a 0x69c3d788090f2e)) (q (w 0x15bc5a981ad0356 0x14dc47342e98ae2 0xf9c4de42e985d2 0x69c2b681ad1a82) (w 0x20e43f988e70a0e 0xfd40538ba8877b 0x26f4459801d0192 0x2dac1c0888d132a))))) (q (q (q (q (w 0x211c4048797085e 0xef442c835705d2 0x14b428387f31072 0x239c2b885730d0e) (w 0xfbc4de40a784a2 0xef442c80a71052 0x14b428387f31072 0x4c476a40a791ce)) (q (w 0xef442c80a7007a 0xd5c3f9852d1072 0x239c2b885730d0e 0x15cc1b88686814f) (w 0x220a053c0a70ae2 0x374441c43bd8ba2 0xf9c228882914f2 0x211c1d4856d1a82))) (q (q (w 0x6b405387af05d2 0xea642e81ab034e 0xf9c2288d6f1051 0xea442c85571376) (w 0xba442383a510ba 0x6b40538cb10f5e 0x33aa1d4c1ab034e 0x19cc67485bb045e)) (q (w 0xeac05685470b4e 0x20e464388590ba2 0x39346b789e907ce 0x1e5c2b183a51962) (w 0x69c05387af1012 0x114441481ad0356 0xba44238ca110ba 0x19646ec43a58fb6)))) (q (q (q (w 0x29c3d783a9135a 0x6ac0d68e4d1942 0xe92053c2e9034e 0x29e05381df0b1a) (w 0x29e05382e916d5 0x1320d3c523179d 0xa9c5bf41ab849a 0xc6c26380a8835b)) (q (w 0xe9629188e485d3 0xea605383d31d1d 0x24c1d5c17b0f29 0x1ecc24444dd916e) (w 0x22b425d44898b1a 0x14ee45487f88a73 0x3c42b1cb1302d9 0x2de477e8a908adb))) (q (q (w 0x15be06e895f0862 0x4343ca8a55002d 0x15b40bd81790ade 0x15b605380dd0726) (w 0x101c5fb84dd087d 0x55a21fc171000a 0x137445b806f1aba 0x55a2b7c171000a)) (q (w 0x15ba030c06100d6 0x121424e81710aa6 0x1ae21f8a911726 0x37424283a30e4d) (w 0x604705443f8ada 0x3c421f803d00c2 0x12745c9810f00d6 0x3742b68489090a)))))) (q (q (q (q (q (w 0x297c705803c80c3 0x1bc7388156887f 0x1224030843f0302 0x3c45c98485093a) (w 0x3742b6810f00d6 0x12ea030c56d0dce 0x3c41d7806b88ce 0x16a4088406180c2)) (q (w 0xa02030c06101ba 0x2a3a087c8771c22 0x18e47234281840e 0xeb221fc6670cd6) (w 0x29c46f43ad814e 0x12260538648890b 0x270a2b6c0a711d1 0x29c009456f814e))) (q (q (w 0x2605380088027 0x282a293c0a70a4d 0x29c3d34571814e 0x161e0538b8c8ae7) (w 0x31522d3c0a71709 0x29c63245a9814e 0x177e0538a548b8f 0x2c02304c0a71939)) (q (w 0x29c23f460b814e 0x19260538b1688ff 0x2622339c0a70f8d 0x29c2984683814e) (w 0x3e053800e8a63 0x37b236bc0a71c59 0x29c74c46e7814e 0x1c360538bec8e0f)))) (q (q (q (w 0x345a38ac0a71d1d 0x29c5e44719814e 0x1db60538c568e4f 0xd4a3bac0a713d9) (w 0x29c6c34353814e 0x1e6e05389368f2f 0x179a3d3c0a71655 0x29c18645e7814e)) (q (w 0x1ec60538af0861b 0x311a0a3c0a7028d 0x29c09247b3814e 0xc2e053830a824b) (w 0x5da3e3c0a71b09 0x29c30c4177814e 0x1d605380748c33 0x11e2053c9151821))) (q (q (w 0x12ec24680cd14ba 0x14404583b71d4e 0x39ca23cc16d02d2 0x284a3edc35706f2) (w 0x3a3429347f391da 0xbe617c83829013 0x2812406c1070975 0x20a61ae88c9041e)) (q (w 0x203241ccd490705 0xe0a423c38b070e 0x18c427f485982f2 0x16343e7485d8a42) (w 0x2b542a448df908e 0x30f402648e78a42 0xc2e185854891d3 0x1f3e42386590f9d))))) (q (q (q (q (w 0x25e2423cb070c15 0x3c40308169024e 0x242e56d8d6c9213 0x24561c18d0902d9) (w 0x187425a865d10fd 0xe341c387cf101e 0x30aa1c3c8df0716 0x56e0ad815d0306)) (q (w 0x5aa1c5c67f0a91 0x33921c6c087025e 0xa2c42c465d86d2 0x203e18187f88f9f) (w 0x216613b82790d41 0x22fc4ac899b001d 0x13dc345487f843a 0x237e0d18e5689ef))) (q (q (w 0x3ab248ec921096d 0x2c341808cbd00a2 0x1d8a49bc38713ba 0x201c3bc494382ea) (w 0xe1c321496186ae 0x26261ac84d10c87 0x8dc13f8279156d 0x20bc6eb88a8936f)) (q (w 0xbe43ec8b3c9377 0x2dc4046825f0316 0x2c343f042f9870e 0x343c16c86989387) (w 0x95c04282ff05f6 0x250413b82791386 0x1f843d2885b1dc2 0x1dca4e1c3871d62)))) (q (q (q (w 0x95c49b49c782ea 0x41c0b683830112 0x4ac0108a9893db 0x5a425d84c500a2) (w 0xe1c238844102da 0x27d6083844093e7 0x165c2be83d10cc9 0x24f649e89b48b2f)) (q (w 0x13b427980511969 0x132c26089b10872 0x1e724fdc38708e2 0x27f60c581911ba6) (w 0x11341c68d0f055d 0x179a504c3870a8e 0xe1c52845e7927a 0x14b41b98c809417))) (q (q (w 0x1ec093887e942f 0x1caa511cb0d13ba 0x28ba512c36d0432 0x185c43b4a2b8606) (w 0x21340bd898f06ba 0x120409c84ff0a46 0x28c62c687e10ff2 0x1c2f085c30829)) (q (w 0x12042828a31002a 0x1cba2e1c00d0272 0x17842e1841503be 0x12045188015000e) (w 0x167a2e1c00d0272 0x10d425c4a318e36 0xb740df869c947b 0xe1c0838a130602)))))))) (q (q (q (q (q (q (q (w 0x148c50c884c947f 0x38c09c84ff0a0e 0x5ec0d3884c9433 0x294675d8b0c948b) (w 0x4e428284671139 0x1524727489d820e 0x119c27a877b097a 0x21340bd870a94ab)) (q (w 0x1a0c727470b834e 0x1c2c1d783c10972 0x41c44e8a5512aa 0x16aa385c7e1002a) (w 0x188a252c4a50a5a 0x170c0068a7f0aaa 0x19c443b45ab88ce 0x263402c852d0b76))) (q (q (w 0x188c11a81b30372 0x188445e88b5124a 0x21bc6fd88f51a52 0x13d4221807b0b56) (w 0x1fe415980c108ce 0x199227ac03d0b86 0x1bfc2c985231c9e 0x6c42e786870b22)) (q (w 0x34a449285bb06ae 0x1fe46fd82b3094a 0xf9c01e87e10e16 0x170c4bc83e310de) (w 0x4e4282843b00f6 0x12961648a2a8877 0x129221dc6590875 0x85c42644a5801a)))) (q (q (q (w 0x196400385230e17 0x149a44ec13909fe 0x5427f843b12c6 0x1a3c43b443b8272) (w 0xf9c2dd85cf0ce2 0x13d431085010c6e 0x34a41ab843b08ce 0xacc09c886f1bf6)) (q (w 0x10ee01e85c30ff2 0x4e421d85ab12f1 0x10ee2e187f90566 0x13d623381070a71) (w 0x196429ccd3d10d1 0x21bc23384f50fc2 0x2ea22d5c5c3180e 0x9bc010827518e6))) (q (q (w 0x7f4105833317b2 0x21a44988d4d0362 0x342528659101e 0x94421787a50182) (w 0x170c09c8c0710de 0xe1c03d85ab07ce 0x35344b188688667 0xacc3fc835503fa)) (q (w 0xeb42d583330fc2 0x38c23e83e707fa 0x5403d8c0710de 0x1ec22185c30272) (w 0x24c40d88aaa8667 0x1f8432c830310d2 0x34603886f09ea 0x54437f44f58b86))))) (q (q (q (q (w 0x21a42ab861d02d6 0x1014296852a8b57 0x19342d5886f19ea 0x170c32c880f1dea) (w 0x13d404c833308ce 0xccc77a816c8b57 0x1f8408384f50132 0x301c51943338b56)) (q (w 0xccc0068007013e 0x28cc3518c0689eb 0x157c4a7852a8b57 0x28ac6b6840519ea) (w 0x4e40068015000e 0x231436b467181c6 0x5ec4e3884d0a46 0x35c09c80150b56))) (q (q (w 0x13d433887e10666 0x10ec5b9886889eb 0x16ae27a8333007a 0xa8619982a10079) (w 0x19c601e88b510dd 0x16ac32686590fc1 0x344bf867114fe 0x13d43fc8333007a)) (q (w 0x1c2a150c2a10b86 0xa8400386591dfa 0xacc21d85388543 0x119c43782a10fc2) (w 0x170c27a87f90666 0x19341e0860a8543 0xa842028a7f1342 0x4e4006833309ea)))) (q (q (q (w 0xbd475842a18b86 0x170c07887f9191e 0xc6407b8c8e8667 0x394073877301ef) (w 0x28643fc85c30666 0x19a2199c1390542 0x1f821e0ce4f0dfe 0xcce1508333113a)) (q (w 0xdfc19982a11489 0x12941a783571d62 0xccc09c82a112f2 0x28641a742a19432) (w 0x39c3b943338272 0x2dc407880e51b02 0x291409c82a1105e 0xf43e18b9e8877))) (q (q (w 0x4e4150800d0876 0xc440bb83c08877 0x540c08d9f023a 0x5de02385c30272) (w 0x3b7c06b80dd06e2 0xccc75d8e630ee6 0x20bc21d87c3007a 0xcca1e0c1390542)) (q (w 0x8641aa44f586d2 0x4e41e084f51bb6 0xccc1b689228433 0x1d440e589648783) (w 0x5b44eb803d00f6 0x13d6083882f14a2 0xdc40bb8cc10ee5 0x380c1e084f51dea)))))) (q (q (q (q (q (w 0x12943f081070976 0x119c19983570432 0xa8421d80d701ba 0x21ba0bbca190272) (w 0x133c75342198aae 0x3e4150882f10d2 0x1d2199c6590ee6 0x37dc19940758c32)) (q (w 0x1dcc07b87e08667 0x5dc3fc83331bee 0x35cc51e40f78b86 0x5a40b6812d0116) (w 0x1e94060817b070e 0x3dc426882f10b6 0x41c0bb87f90542 0x1f8432c821682ef))) (q (q (w 0x1c07b884d02ee 0x154426c853081ef 0xd5c43841778a9e 0x4dc37981750543) (w 0x15e40ef88688667 0xc7c646866b0482 0x5cc3a88b79097a 0x20fc19987f90c4e)) (q (w 0x5dc3b9417381ee 0x153a0b9c01502e6 0x16343f04177861a 0xa8430a417382e6) (w 0x5c400a8007026e 0x1d443b98cc5007a 0x16343f08107030a 0x1fe2120c1730306)))) (q (q (q (w 0x16343f082410c4e 0x5cc0b881830ee6 0x1dca0b9c0f7107e 0x31ac00a89ab0e1a) (w 0x31bc41f424181ee 0x3dc078810b0ee6 0x120c0ab42a182e6 0x1dcc073807501ca)) (q (w 0x21543a88185146e 0x1e9400a84710542 0xc0c01e883f10b6 0x3dc12081370592) (w 0x356a03ac38702e6 0x3400a8007026e 0xe1c42a803c82af 0x3bd400a85de8483))) (q (q (w 0x1d603a81750ee6 0x3dc41f84bd13e9 0x15440b980750fc2 0x17d2186c1830543) (w 0xdc43458a3b13ee 0x277218fc537026e 0xfb45ed433398d6 0x1fc34888ef0a22)) (q (w 0x288c586812f10de 0x216c3d280c11526 0xf41c380f7107e 0x13342618333198a) (w 0x5c40c287510882 0x1d43f081070542 0x1dcc07b883f02e6 0xc7c43b407f861a))))) (q (q (q (q (w 0xccc220807f097a 0x6143a88cc5007a 0x1f8408382a102e2 0x3dc41f817300ea) (w 0x154425e844080eb 0x5ce4ee87e080ff 0xa861f78aad1875 0x1e1a100c3870401)) (q (w 0xe1c34b430d870e 0xf061c3869c863f 0x292a21dc3870d3d 0xe1c5574483870e) (w 0x130e1c386d8894b 0x1b721ccc3870731 0xe1c47744cd870e 0x13661c386de899f))) (q (q (w 0x1a4227ac3870d61 0xe1c34a4531870e 0x145e1c385168a73 0x1f122bcc38711a1) (w 0xe1c23b45ab870e 0x170e1c387ca88ef 0x264a1fcc38707f1 0xe1c4f845f5870e)) (q (w 0x189e1c38a888c33 0x3352338c3871915 0xe1c66e4691870e 0x1a5e1c38d2c8d2b) (w 0x265a34ec3871a1d 0xe1c680469f870e 0x8161c382048d47 0x269a09ac3870269)))) (q (q (q (w 0xe1c51a46b1870e 0x1b661c38d708daf 0x2cf22ffc3870bfd 0xe1c70446dd870e) (w 0x1bce1c38d8e8dbf 0x16c2385c3871d41 0xe1c2c145b1870e 0x1d461c388ce8b07)) (q (w 0x31b23c3c3871d45 0xe1c5d447c5870e 0x21c61c38dc08f97 0xb7a42ac38710a9) (w 0xe1c16942df870e 0xc861c3832085a7 0x2c92214c3870851 0xe1c274489d870e))) (q (q (w 0x5fe1c3817e89d3 0x36ba0fdc38703f5 0xe1c15748b5870e 0x23161c3890c855f) (w 0x11e2467c387122d 0x364417f4387870e 0x213223cc7e1007a 0x6a451248d182f6)) (q (w 0x23be6558d3e8353 0xcde1c0833704b9 0x227c40e490d82d6 0x101e2c68407001a) (w 0xe041bf828b1b19 0x1f64120873c922f 0x3ad43fb49238efa 0x13724a7c8730fbe))))))) (q (q (q (q (q (q (w 0x25563498005001a 0x25524b1c17117ed 0x248a4aac17117ee 0x2554049816d020e) (w 0x101c1ee869300f6 0x24c67a86a48127 0xf7607080930332 0x113417082351515)) (q (w 0x19a43358d030706 0x14c4267440782f6 0x1a960bd88508d27 0x30ec2db823307f1) (w 0x24c401e423387de 0x24c6188837e9247 0x25561e7841d1241 0x186e18d861b0cd1))) (q (q (w 0x1cfa4b2ca3d02d9 0x33b43bb49938f9e 0xdf466481750b2a 0x9fc27049978706) (w 0x1a62270c99704ea 0xe041c18365064e 0x25460c499790fa 0x142af8af69343)) (q (w 0x14dc25549a7813a 0xbbc29b8688938f 0x271e4e3830f05d6 0xbac176853502b9) (w 0x1fac22a880e82bb 0xbb64ea86bf16fe 0x7a60b881e90861 0x57418782a705da)))) (q (q (q (w 0x244e385fb0072 0x36cc04a802900f6 0x161c10a81fd0c9a 0x73c04e8659000a) (w 0x1cd201cc9a7005e 0xe0c145816d01f2 0xc441968431016a 0x1ec01c81a5048a)) (q (w 0x1c01781cf012a 0x32b45334039934e 0x23243f687eb0fea 0xcb421880b58172) (w 0x5760d282450622 0xc445b681ad061d 0x1afc38680b5816a 0x179c0ae800903d2))) (q (q (w 0x161c0fe82150072 0x2c00380050c9a 0x254014807b039e 0xbc4d38659013a) (w 0x332c40e402f8b1a 0x3e4093876f0eca 0x1c34218816d02d6 0x24aa01cc00b000e)) (q (w 0x5761bf833d0622 0x163432c8039005d 0xbe03d8095013a 0x9c412281f1001d) (w 0x6b627087308073 0xbbc4d186590b1a 0xe4188832b05d6 0x73c0038005172e))))) (q (q (q (q (w 0xca45bf877683d3 0x51c4d181ad16da 0x1634153886b05ca 0x2c0f48659061e) (w 0xe414f827303fa 0x1c4518005172e 0x7a60e7802f04e2 0xec059803f0d01)) (q (w 0x2ce2fd83a10792 0xa7c0598eff0ee9 0x1c0028b970072 0x228c2af865904e2) (w 0x2ce0f481cf005e 0xd2c23889951959 0x10401d83af1c4e 0x1a1c28384850b9e))) (q (q (w 0xb9405987150956 0x2c187858d10d6 0xe414f81a504ea 0x9c40038005172e) (w 0xbc45181e90cb2 0x5541c14041839e 0x16340d683111c52 0x196402083110656)) (q (w 0x2e5c01c827104ea 0x73c01788a3000a 0xf6401d4041800e 0x2ce2a88e3307c2) (w 0x9cc0fe80b50171 0x163432c80b302e2 0x2ce0e7802f1146 0x110c16785c11321)))) (q (q (q (w 0x2c38680b2816b 0x9cc0208659016a 0x2d449e802f039e 0x145cb803904e6) (w 0x1042c686590c9a 0x73c01788a3000e 0x170456b89908073 0x196413985491202)) (q (w 0x16340e7802f0072 0xe601c85230082 0x1eb40b483250641 0x28141ad877710c6) (w 0x641c0838316da 0x434078827104ea 0x73c01788a30072 0x4c45fb87668083))) (q (q (w 0x1d7c3bb835d067e 0x7f4020817102ea 0x228c01c810d04e6 0x153a020c1cf005e) (w 0x325a059c17102aa 0x18dc6078629066a 0x1a24345888d02d2 0xe041c1835716da)) (q (w 0x10405981fd0a6e 0x9d401c80f1021a 0xbc451827304e2 0xfcc4e7402f839e) (w 0x21342ef87728073 0x206477a817b02ea 0xcf417b81688083 0x1f40438462816b)))))) (q (q (q (q (q (w 0xabc27a85310de2 0x1a6205cc5090a16 0x10141ee41558a62 0xb9c07241ad987a) (w 0x1cc1ba815e81cb 0x57e2e88e9680e7 0x41c0f4c31b191d 0x8aa122c78303e3)) (q (w 0x19643e8422b95f2 0x77c0ca824504e7 0x7542d68590848b 0x29a20eac21d11a6) (w 0x25f40b442e58a0e 0x3a5c5e142e78a6e 0x41c1738a0f0b9e 0x7540fe877f0e4a))) (q (q (w 0xe3c1c88659034a 0x9140cc81950736 0x324c093833111b2 0xa9c17141d5848a) (w 0x19643bf81d505cf 0x12f45968be083ab 0x41c25b804f148e 0x4442d181f703f2)) (q (w 0x66472581cb0b22 0x17243bf839d071e 0x181a0fcc1af073e 0x9fc12d81b112f6) (w 0x171446985cf0e1e 0x231c0fc803d0912 0x7f40ef85c908e2 0xe441cf838f0332)))) (q (q (q (w 0x19640ca8791048a 0x5ec4ee41d583aa 0xf4c3ca896f024e 0x19643bf819503aa) (w 0x91409f896e83ab 0x131c22041f9832a 0x1dfc3ca81df020e 0x9160fc87910cb2)) (q (w 0x11743b1818300fd 0x75446d8195020e 0x1dfc12281f90f22 0x220a03fc1df0cb2) (w 0x162401e417f82fe 0x2a3a0eac03d151e 0x7f43bf81d513b2 0xf403f8709071e))) (q (q (w 0x136a0eac1950722 0x7e63c88ae5097a 0x3602122c393034d 0x9140fc87591286) (w 0x13d4378846483f3 0xbae026879484b7 0x75448c878d03f2 0xf40cc83910456)) (q (w 0x7560ca807f0e12 0x16343bf81fd151d 0xf403f870903aa 0x10bc0ca803d0b12) (w 0x6520eac1951786 0x12fc4d841f99786 0x11c40688789098a 0x1282115c3b715ca))))) (q (q (q (q (w 0x14dc0c28e651b7a 0xd7440381af1042 0x1f441ab822b1b06 0x32dc0988109067e) (w 0x205410e82150f06 0x1b4c0c481fd00be 0x7e40ea81950736 0x8ae3c8807f0e12)) (q (w 0x107c1ea89c10975 0x1c9474b83b71d4e 0x59c09887e91c96 0x654369818903fa) (w 0x22c03f870903aa 0x1f42176c1f9010e 0xbb40b481070b1a 0x1d041158791032a))) (q (q (w 0x7e404581950106 0xc6c17f422b80f6 0x3a9a177c1b105db 0x3ac0b881111bce) (w 0x4461478293035e 0x8e4676869f0d9d 0xbfc0db8bc50b2a 0x44418882fd06fa)) (q (w 0xa4c38781af05aa 0x9c460c8275051e 0x6243bf894305de 0x512088c7090da6) (w 0x8fc11e87251cce 0x7e40ea82150426 0x14dc02e41458f22 0xcfc1ae83571042)))) (q (q (q (w 0x17c392405d8f06 0x3ac02e858d1c96 0x360c4a18145035e 0x7e40fe897d0222) (w 0x7543c8807f0e12 0x58c3a08171032a 0x20c045808702ca 0x1ec0fc81950456)) (q (w 0x236c1ae833e80bb 0x206455385ba81d7 0x1c940fe84510866 0x1d0472582450f2a) (w 0x7e402e81d50106 0x14b40754111832a 0x1744b788e5024e 0x4443c181fd032a))) (q (q (w 0x3ae29688e480bb 0xa5c30885f10451 0x114c40c874111a6 0x7541c8819908a2) (w 0x6541d2879503f2 0x150c57a85028223 0x18442e780c30a0e 0x114c40c8741052e)) (q (w 0x236c1c8839308a2 0x1e0c02e81f90222 0x6541d2879503aa 0x184414b87408223) (w 0x246c228881908a6 0x84c0758e4b073a 0x7e40ca81d50222 0x5140d38806828b))))))))) (q (q (q (q (q (q (q (q (w 0x4460ca81110726 0x1c240a2c3ef16f9 0x1c9402e81f900fe 0x1e440ea81951c96) (w 0x22cc3c1407f8222 0x4443c8805d00fe 0x6be27584ba8313 0x22c20eac35d1d65)) (q (w 0x208429b87831266 0x201c03f878303aa 0x17408887910312 0x1f8202ec1fd032a) (w 0x14c3e5407f9842 0x113434e82ae8313 0x14343d68863071a 0x7e6545866683ab))) (q (q (w 0x141c28689b50ff9 0xdcc2b88874842b 0x8f6283894a8457 0x133a11fc531055d) (w 0xe3434e8a0909a2 0xd6c0ee86c2848b 0x263c4a088bb06b2 0xbbe29c86e284e3)) (q (w 0x1ce07380730025 0x23b217bc90f0cd5 0x5ec4244325894e 0xd2e1ae89348657) (w 0x5a1b9c0750e1d 0xde4647437582f2 0x9a401e437992ba 0xe6e034803c84d3)))) (q (q (q (w 0x13621cec0990079 0xe8c4c8439f8d42 0x886110803c8793 0x36321f0c2970079) (w 0x3a1405d441f82f2 0x10ce13f86dc8177 0x66c2a182350cf9 0x115c23b84cd0c0e)) (q (w 0xc54332845b0c82 0xc76263866b063a 0x117618f86e907f5 0x223423bc4490489) (w 0x128609389e08913 0x5a2253c12f0711 0x845ec44c58256 0x1642de44db803e))) (q (q (w 0x84c01e44e180ae 0x13ae4ac803c8427 0xf227ac55512e1 0x33dc01e4503917e) (w 0x8f611e85468a17 0xf229aca230079 0x3a9c664454390fe 0x3054264455f8f6e)) (q (w 0x12da2b8cbb30876 0xf8459145878c36 0x168e46785408b23 0x5aa2d6c20b0a61) (w 0x107448e45c189c2 0x151c1e7802100a2 0x20d425c816902da 0x1726220878f106e))))) (q (q (q (q (w 0x151c413878b12a9 0x5b4028802112ca 0x209425c84b702d2 0x259441544b99d4e) (w 0x1acc15745fb8972 0x151c2a083cf09ae 0x2b2437c84ce89af 0x151c20e8513089a)) (q (w 0x5ac02c8b7c8c37 0x11342df8133010e 0x3a9c2a38105083a 0x1a7e5db803c8d03) (w 0x20d2359c4511c9d 0x2b7c0b546d39126 0x83a371cda709f2 0x1972107cc8f06ee))) (q (q (w 0x1e04340465d826e 0x1bc63f58e3f0fe2 0x1a0237cc0f70e1d 0x1144359886910b6) (w 0x1eb42d146b393fa 0x27a2384c4c713d2 0x1742e64731898e 0x10ea3acc0150722)) (q (w 0x369c3c380ff020a 0x37bc3bac4d713e6 0x76614881d88f07 0x219c3fa81310f05) (w 0xa463ce883b11f6 0x1e0e41e87a10b45 0x1e1e3d285a3107d 0x2b444a82dd1181)))) (q (q (q (w 0xf7c26484cd0f0e 0x151c20e87830aae 0xb7626b883a815b 0x1b7226bc8550e85) (w 0x22ac3fe478992fe 0x1f523c6c8430fca 0x3622407c7df0762 0xb942a9486b8a72)) (q (w 0x150425d84bd02c2 0x9822a9c47102e2 0x2d2243ac18d0316 0x102c458487f8c72) (w 0x1f5c3e68db70eea 0x1b4a205c4710952 0x102c08389dd13e6 0x102e238874b0952))) (q (q (w 0x17fa3bac9dd1d39 0xc6c08c4893898e 0x1f743ec85fe9167 0x231e14788de917f) (w 0x2b72467c4511bad 0x1f6430d48db8272 0x346c4d4461b8fa6 0x239643e889a91bf)) (q (w 0x3b52137c26f0079 0x4bc4e048fb86ba 0x134404586929203 0x9d412282f702da) (w 0x1e047578383089a 0x4ac6db84490fe2 0xbde1c686d30262 0xb94624895718a5)))))) (q (q (q (q (q (w 0x243e2f285e71dba 0x1fc43e6844d0489 0xa8442b491b8892 0x9c248ec71d0aca) (w 0x243c3ba492b8566 0x24ce32c842f05ee 0x11340fcc36503f1 0x263c31c887d0706)) (q (w 0x36dc6fe87811d5e 0x1f9249ec6d30262 0x5a44df850d03aa 0x3ad442841d582d6) (w 0x7543f789438fae 0x17f42ba8933127a 0x114c13841d58cb2 0x1fb43ea82b31267))) (q (q (w 0x7543c78837106a 0x75612885fd0cb2 0x193c2588e5b0931 0x276c1f4890f0d4a) (w 0x11c40988aa909e6 0x15d40ea8abb19fe 0x10e20eac42f0bfa 0xfbc16a8201004a)) (q (w 0x17c43fb8b831172 0x18445918c830b9e 0x136224cc7f1085e 0x27a41608a4d09a2) (w 0x9e424c86bf0a1a 0x112422686dd04ea 0x22c4369812b0fe2 0x21d421784231bfe)))) (q (q (q (w 0xb060ea803d011a 0x12c430e8d1d0d49 0x276c21d87130ab2 0x2aa429981050a0e) (w 0x11c40688077132a 0x21d42ba82c119fe 0x1de0ea803d011a 0x167c31d899d0389)) (q (w 0x14e438d84d90d72 0xb0613c80230876 0xf041fd80251971 0x98419c8d2b0dd6) (w 0x9dc16089250933 0xcdc096812904f2 0x113422484231bfe 0x20dc41a8abb0fda))) (q (q (w 0xf4046887500ee 0x10bc2fe857503aa 0x246c3f7407783be 0xfbc0cf853083ab) (w 0xe343ec87df099e 0x122434e891c8a73 0x26fc284844d0a72 0x5a41c684a30892)) (q (w 0x1d7a244c16b0116 0x1c34284c10718de 0x1dc32c87cd0fd2 0x2234083801a8b3f) (w 0x167e03b859f0cb2 0x154428384bd15d9 0x167c35fc1710a9e 0x2d3a2cfc1df00ee))))) (q (q (q (q (w 0x61424f46eb8e1a 0x5d438687668e37 0x462487c8031173 0x19643ea831b0dd6) (w 0x167c40187ed121e 0xd744ae407780ee 0x1bae4878aba8b3f 0xe0a48dc4850a91)) (q (w 0x38fc2d1491d864e 0x255638a873e927b 0xd6c0ee820b0b61 0x25040848b4d0206) (w 0x375c44688b112ba 0x1fac721882d0fa6 0x102a105c8270f16 0x3ad441949578aea))) (q (q (w 0x1ff24acc7eb0fa6 0x2f724b8ceaf135a 0x1dec455897b8e1a 0x102c2388bc30036) (w 0x102e03b85750cb2 0xf123bdc9870f99 0xf0408b8c2d06b6 0x1ec35443c58a62)) (q (w 0x22ae23881311162 0x1842205c40b03bd 0x173c33c499595c2 0x265631c835d132a) (w 0x19644cec1f10fa9 0x102e0ef840b0fda 0x1edc3ff870d1399 0x33fc386875e8f6f)))) (q (q (q (w 0x1a9447d89da934f 0x1c3439d48fb807a 0x33fc36983788e77 0x1edc48c8171114e) (w 0x196419d810700ee 0x1a924d8c40b02f6 0x3bea43fccff10fe 0x177c2a7875f0a0e)) (q (w 0x5c40ba89b110fe 0x1edc77c89190dd6 0x102c32c833b00ee 0xccc3f0407783be) (w 0x102e22880770667 0x20bc43fc2e90fa5 0x3bc403b86590816 0x196403b8a630262))) (q (q (w 0x1422205c077168e 0x199a284c7e90e2a 0x14243fe86390c0a 0x1fe44a087cf0e7e) (w 0xcca302c7cd1d5e 0x254a4d8c0770cb2 0x1964302888d020e 0x1d12302c0770816)) (q (w 0x210c5a789bf8e2a 0xc6c75a8c8f0f9e 0x1fb441f86590faa 0x1dc20586051006) (w 0x181675780a88817 0x1964205842f12ad 0x181671f860492af 0x20fc41a82e90fa9))))))) (q (q (q (q (q (q (w 0x255e32c807712ae 0x11c4276850714a5 0x1f3c39f888f07ce 0x1f347578dc3007a) (w 0x102c32c89571362 0x1fb2205c40b1156 0x102e32c840b133a 0x1de20580770081)) (q (w 0x196419d810706f1 0x102c0bd8cff0da6 0xf041dc854092af 0x14cc2ac8711061a) (w 0xec425884e701a2 0x1d7c38a87fd0c72 0x1fc43c087eb0e7e 0x1d9a4cec4710fd2))) (q (q (w 0x1d9e4018edb0bbe 0x5e44ce813106f1 0x1fb21bcc10702ea 0xcec083837903d2) (w 0x15d403b89570cb2 0x1c3421840778816 0x1cfc2ef875e83d3 0x107c64743798fd2)) (q (w 0x264354441f8676 0x4c40a7803d083e 0x196419d810706f2 0x102c0ba817908e2) (w 0x255c3b3895700ee 0x1b2a03bc40b02ea 0x1dc0ef414f8782 0x159c2b4860680ef)))) (q (q (q (w 0x102e1038ce286f3 0x2a220fc6050ff1 0xb0424c460591d6 0x21d40b6812d0252) (w 0x1124211827704f2 0xb064198863089a 0x24d433c85150d59 0xb041ae863910fa)) (q (w 0x21d419b827904ee 0x1a8c4728a048583 0x224413878b1066 0x383c33c4499811a) (w 0xd7431c887d126a 0xb0413c827710a2 0xb0624c8875066e 0xc961c183251bad))) (q (q (w 0x179430882750cb2 0x28144a087e48933 0x1d6e32c875a8d53 0x30243ad831b1195) (w 0x20ca3adcb950932 0x1d6c41387d31052 0x12645ca86590b5e 0xb0616084228eb7)) (q (w 0xb04413878b09ad 0x2e5424c89430eb6 0x16bc03b84e30aea 0x2e0a24cc6590bfa) (w 0x15b44da8cd1171e 0x1fa42f2895112ce 0x134c1b181f889af 0x3abc3c0897106fe))))) (q (q (q (q (w 0x135c4a087fd0c72 0x1dc2ba87cd0fde 0x7e624c86590bfa 0x25743e984230b21) (w 0x126c1ab84ff024e 0x15b41d6894d0d16 0x3ac29485e512ce 0x78466986c286c7)) (q (w 0x18e443e8a051192 0x1f643be87e506ba 0x1b0c0ee8b4c89af 0x2942fe835b06b2) (w 0x263c43187ad0636 0x135c18d88cb1282 0xd8c2d784e30582 0x196424c80a503f2))) (q (q (w 0x25642ba80770bfa 0x196424c81f906c6 0x7e41b1894300ee 0x7e603b86590932) (w 0x156431142c194c6 0x1c3c00c85c30e26 0x185c2968bc108ce 0x3dc3d285af024e)) (q (w 0x1dc03f87e113ba 0x7e432c84510aea 0x18ec35e43638582 0x14c426c81690192) (w 0xd6c34c86a10d46 0x115c22d8089010a 0x10cc65f8323064e 0x196443f44999152)))) (q (q (q (w 0xd8e0fc8363105e 0x114475888c910ed 0xd8c16081f90cb2 0x196441487d289af) (w 0x209c3c588330932 0x16bc1b184d7105e 0x237a1b1c2c103f2 0x135e1ad83590512)) (q (w 0xacc6e1898f0b06 0x209432c87d711da 0xd8c4268793108a 0x7e62ba81f90582) (w 0xb060e2805704c1 0x21d420386a31835 0x41413c82771b2e 0x2344b28423121a))) (q (q (w 0x77a1b1c451098e 0x22c2d841f983f2 0x5b41428289010e 0x41c2c344078b06) (w 0x160e2b681ac8ab3 0x164664485070359 0x323a0fcc1f900ee 0x1af647685b1820e)) (q (w 0x7e43f787138fae 0xbc20fcc1df0cb2 0x41c08c42f18bca 0xea45ee894a8eb7) (w 0x20a615a86d88ebf 0x41c0b4816d05fa 0x1e043f587cd1d5e 0x41c459487f89c6)))))) (q (q (q (q (q (w 0x196443f89531197 0x21fe0ef81f900ee 0x10140d68b070d05 0x1dc0fc83a510fe) (w 0xc1a586a483f3 0x1b7c35243a58a0e 0x141c293852d079a 0x1af419d487f92fa)) (q (w 0x5ec67f86590d7b 0x91a472c1f911bf 0x23940ef494d807e 0x7e60fc807712c6) (w 0x250a472ce3f12e1 0x14b432c88e51912 0x21424a8c50700ee 0x33fc0bd852d0696))) (q (q (w 0xd2e03b850712a2 0x1f943d688631255 0x1df419386c29257 0x232443e83610fb2) (w 0x254649586391d6a 0xdfc1c08a071bb1 0x126c115868906ae 0x31244d986570746)) (q (w 0x25424abc0eb0a52 0x250c354836308a6 0x255c4ac894f11ca 0x1dc2ba85fd0cb2) (w 0x10ca1a5c34b03f2 0x108c4d443639986 0x77434c86b70d46 0x2d341ad83590206)))) (q (q (q (w 0x1fc4a0898f0232 0x1e9442d87e11d62 0x15d42288453905e 0xe0c15984d691cb) (w 0x375c3e989bb1a06 0x114c47288270f16 0x135c4c748e58aea 0x370c4a082b309af)) (q (w 0x1e4c42287d711da 0x1964531845311ca 0x189a1a5c5750696 0x33fa229c513046e) (w 0x237c1a546278d7a 0x136426888708697 0x47a35ec449089a 0x19a433582350c7a))) (q (q (w 0x1f347578941131e 0x47e2ba87811c7e 0x1c5c11583cd1451 0x1a243558dd90c6e) (w 0x17f41ab835b0df6 0xc8c193877d1b2e 0x17c411489e48e2f 0xe0413a86110c26)) (q (w 0x24c2ba8cf70e2e 0x16ea438c94b1232 0x3841c083e7136e 0x33bc6e2877f0e2e) (w 0xf465388550e7a 0x19b44a5832310e2 0x141c20e80930aea 0x1df448c8d971912))))) (q (q (q (q (w 0x1c5e26385590fbe 0x18e414cc3d70531 0x131c2ac87170fca 0x1c4c2fe85751912) (w 0x1dc2fe8659023e 0x12d208fc34b03f2 0x111425283af08d6 0x131c22b845b1b2e)) (q (w 0x190c50283d79912 0x365c27187a70916 0xf2235c919098e 0x11ac03d80990866) (w 0x181422f83230e7a 0x365c2ac877d0fc2 0x196420f8713098e 0x237c1a58077023e))) (q (q (w 0xd2e7348610823f 0xd8a08fc11f03bd 0x5b21b1c8450f26 0x12840b4441f8206) (w 0x62c72c87a488d7 0x17c42c78dd88917 0x1e5a250c68b0d12 0x163e1ab86890c66)) (q (w 0x226a302c08d0865 0x5ac19b88750d46 0x47c2918076866f 0x1e0441487ea8c67) (w 0x323c17e816d02d2 0x254c3868d7b020e 0x196408f807709c6 0x13f4093859e8c87)))) (q (q (q (w 0x1fa41e987d11042 0x18cc32183930722 0x77c32c811f00ee 0x15bc6bd894a89fb) (w 0x14842948977097a 0x196408f807707a6 0x1fe43af89928adf 0x47c03b85211d5e)) (q (w 0xc2a2b7c56f0cb2 0x1c346bd459f920a 0x15bc2cf81070232 0x196403b83d309fa) (w 0x1e9a0fcc11f03f2 0x7e40ef44fd8132 0x1c346bd8a1283f3 0x196400d811e8adf))) (q (q (w 0x1fa44bd89708b3f 0x22cc0fc8659023e 0x258c0ef859f020e 0x20d203bc077023e) (w 0x329427c411f9682 0x14c438e41f9906a 0x134150819f0032 0x3bbc22483ef071a)) (q (w 0x1fac3f787f70f9a 0x2242150c7ed0f02 0x223444c459f912e 0x12a411f46338bf6) (w 0x15042388085079e 0x208a11fc5471162 0x8fc3c7883b0d02 0x38a41874541807a)))))))) (q (q (q (q (q (q (w 0x73c61980090956 0x13400282290a82 0x131c2a385071892 0x3fc08280f10e96) (w 0x1dc32685e70c66 0x7e60fc884a8013 0x19342f380090da6 0x36dc244400980ee)) (q (w 0x243ea87d70fa6 0x1dc32685e70542 0xbc2004c5fd0cda 0x1dc2f2852d0792) (w 0x1bc43fa42a18012 0x1321e4c7ef05e3 0x140420784ab800a 0x220a2a0c423024e))) (q (q (w 0x20ac10385571292 0x26cc2338541105a 0x1c9c1ab8d108a83 0xe8c24d822b0d12) (w 0x14b44d98c490cae 0x24940de83368937 0x21144248cc3117a 0x126c01e85411096)) (q (w 0x3ac29689b308ce 0x2429482a10792 0xce4385433780ee 0x173c6818883064e) (w 0x18dc344868506ae 0x188c30e82b7055a 0x2ec429689b308ce 0x1f5c3ec877d0fbe)))) (q (q (q (w 0xa841e483370fba 0x2603b80090a52 0x2c8c13a82970649 0x1934111800905ea) (w 0x8bc6b342a180ee 0x263c02f8b0b05fa 0x1fd477781d51282 0x1e043f587f71d5e)) (q (w 0x1dc17a87ed0fe2 0x8be098848883ab 0x8bc3c788371265 0x208a156c2b305ea) (w 0x234140420b8416 0x8bc156883b107a 0x286c138422f85ea 0x1b4c3c9884517ae))) (q (q (w 0x754159820b045e 0x187a0eac07705ea 0x8d4367863d05b2 0x3bbc4a0898f1616) (w 0x19b43f887810fea 0x18dc4cc86888417 0x14b44d984670c42 0x754294820b0566)) (q (w 0x19b403b80090542 0x8542a340098bfa 0x2746838e3f001e 0x1fb41118bbf009a) (w 0x1fbc32688d3080a 0x75600480770ef6 0x341c00789df1369 0x20d444c804d013a))))) (q (q (q (q (w 0xf9c1118bbf13fe 0x82e32688d3080a 0x234c20288ab0fa9 0x7544c3820b0c9a) (w 0x10420eac00900ee 0x1cfc6908d6f05b6 0x14126803d10aa 0x82e3c087f1009a)) (q (w 0x34846b789691321 0x93401e88550e7e 0x1fdc3c087f1009a 0x3abc71f823c842b) (w 0x1fbc7778215045f 0x8560ea800900ee 0x16f42db819f0de5 0x9c644688b1003a))) (q (q (w 0xa066d3807b149e 0x1416782a317e1 0x22c475f890c8543 0xf4150807b012e) (w 0x2403b804d049a 0x9c2150c21503aa 0x9c62db89bd0842 0x212c458807b149e)) (q (w 0xa8e2fe8903106a 0x1f7c5d88281135d 0xa8c15087d51b6e 0x242fe866d00ee) (w 0xf2140c21503aa 0x232c140426d84da 0x10c64c4281842a 0x1dc4115818101da)))) (q (q (q (w 0x11fc4c88ed30be2 0xf442a874f1a42 0x215c3d0804d049a 0xefa076c0eb0fbe) (w 0x80c25a83971a9a 0x1a6437284670a32 0x1a8c2e184ff0e02 0x60628384e3024e)) (q (w 0x2adc34c85ad0b75 0x3fc0c0870b06b6 0x11ac1918327020a 0x322420e8d97047a) (w 0x17f43368e7d098e 0x1dfa076c0ed085e 0x141c50180e1009a 0x24c07683e71912))) (q (q (w 0x854140807703e2 0x285a076c00903aa 0x256c631801300f2 0x2e6412682290f2a) (w 0x1c842f140798126 0x1a5c2de835b0836 0xf41038ed517aa 0x17f433680ff00f2)) (q (w 0x1ec0b487931096 0x2bcc01e407982d6 0x23d45a6822904ea 0x1f5c476896b1282) (w 0x5440b5807b00f2 0x24c07689031096 0x75410a82810a52 0x24f2004c0770012)))))) (q (q (q (q (q (w 0x1fb43f787810fe2 0x11443c585a280f3 0x1d2c263896d0f0e 0xedc4fd40ed8012) (w 0x22c07f84710b7e 0x212441288b1111a 0x3b441a8793108a 0x3fc371418180ee)) (q (w 0x27fc25241d5803a 0x280c22d863b07ce 0x10743c382dd112a 0x1343a584c71912) (w 0x7544464215885e 0x1df43ea8db71162 0x1a8c41b869883ab 0x95c13642818262))) (q (q (w 0xa040b5810900f6 0x6c40c5802303ba 0x9d408c835906b6 0x250418d898f1176) (w 0x1dc10a81d50566 0x106456f4109885e 0x7453489ff01fe 0x1e4c458888d03ab)) (q (w 0x10bc08488350da6 0x16bc004866d0302 0x246e6410980f2 0x117c5ff873e8303) (w 0x19343fc8181110a 0x60603b80090212 0x1dc10ac6b3105d 0xc44092876484db)))) (q (q (q (w 0x12e44a2850701f2 0x1acc2638c891056 0x1e2c24c40f9809a 0x70a092c451104e) (w 0xa14144810306b2 0x2504203898f1176 0x214c3ce87dd0566 0x262405441c39056)) (q (w 0x1f4c6eb8941131e 0x16544408451104e 0x49401e80f90386 0x1dc0c0800904da) (w 0x49629681ac81f3 0x2df207cc10901f2 0x119c1f384bb02ce 0x49c29686170a02))) (q (q (w 0x112c43d4181876e 0x14c45e2835b0e3a 0x4140438d6302ba 0x6040b4816b01e2) (w 0xedc50888ff0362 0x21243c985af0cda 0x1f120aec8250fde 0x250431e863b1612)) (q (w 0x20940ae87d70daa 0x213408488450f26 0x49403b80f90012 0x175405640f98212) (w 0x1e411f8bd5107e 0x17243c180ff0aae 0xf43a58291098e 0x3e410b8019049a))))) (q (q (q (q (w 0x3b421780770012 0x26bc45789ee80f3 0x1e419987dd1762 0x2403b80f901da) (w 0x2403c833305d2 0x14c423684ce80f3 0x2aa41d98ac5033e 0x209408f8ca50072)) (q (w 0x21143c9884b106a 0x23041d780271626 0x212442689ef1162 0x20d4369884b0fde) (w 0x2407c80791206 0x18ec252403980ee 0x116c5bb8d97112a 0x85464484c7083a))) (q (q (w 0x138c00480770cda 0x1eec2de40798072 0xc8c193808504b2 0x10cc5e388c1197e) (w 0x1fe43fa8eef0a76 0x1dc3f887810fee 0x26dc48e8ab6815b 0x119c09388bd1cb6)) (q (w 0xf9c20d84fb0a02 0x155c29685bd0b72 0x1e94434886f1bf6 0x1e7420540ed8cda) (w 0xd02084c86710a6 0x1a8c2988db9056e 0x15a435086990e46 0x4242ca8bc71102)))) (q (w 0x243422b8327010a 0x9fc454835906b6 0xf405680ed197e 0xbd410b8019049a) (w 0x2b621784e300ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1139543211910078497),(4,9335137991965014908960),(7,810744151738220686),(9,98967590600851),(11,657604719695413264),(13,15100985398),(22,113812004331655),(23,1058469619772547207),(26,1058448728514551943),(28,9335061427472814727200),(30,1425454),(32,16107044897),(33,6752269527285920596103),(34,8560262141533687586951),(37,9335137998011523793011),(38,126456119214177),(39,76473413581726354863652979),(46,94018043199622),(47,4243233078744281899050),(48,14161666199),(49,119309226369078),(50,4766938251050350465139613189152906),(52,1085481321395208337),(53,14160543766),(54,70730425570697160346714208),(56,127007485976711),(57,626464157440065782947601604753),(58,131956496031856),(59,1892538),(60,76472823159814102717308960),(63,8855274924974552252467),(71,1085463727732564107),(73,14698537099),(77,8892262988718240293006),(83,76171219020333935068840108),(84,62128313008160),(85,307042076882518938999410982946),(86,42041703724424975593456331881257377824),(87,4697825302),(89,139103321653281),(90,2213875032562933694490),(92,18611220422137665891997206309010268166),(93,72542227681946739164692620),(97,68726725247035),(104,6107553811),(111,824256598410469415),(112,120960977551507),(114,539807447921874420545266802803),(116,1085497266461556937),(117,16980336835),(119,56826155070414719626133644),(123,131956093378672),(124,9335110970367250685984),(125,1080963976328511511),(128,128657894252640),(135,76171182126821594299228177),(136,986382336437338246),(137,100065758937102),(138,68727195140188),(139,14315123794148979900433),(140,265743168031686678),(143,70730425570698803507068954),(153,284756435243629658348332335110),(154,27202970916778938684489734),(162,481941791085027342),(163,1013430325701976209),(167,1382623778508455942),(168,76472638282502367680618523),(170,247603725516224686323537100806),(171,139100771770515),(173,606658629444603825720178917516),(175,4612194984015260409898),(185,1080963973643501594),(187,123708950970510),(190,15053056623987235405842),(191,20605366676720917908702815054700265506),(192,1139531109160837147),(196,193132550362018013742803050502),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,50032745381907),(208,873797843311214726),(211,123709756686523),(212,1058448728984494195),(213,70730646882077102843486305),(214,129207382008015),(215,409868802474598422),(224,10846928735012546469894),(226,10847144912192706764806),(230,1008920128266493985),(232,100617059360865),(234,2332739575214210953411596384395279),(235,563013182588461147),(236,8892366574258851537069),(239,1892466),(241,2028466292051489242523460824023046),(242,563013182924087356),(243,66497856896849516015337587),(244,123708078424097),(245,101716571013289),(248,7718002743),(252,70730425570698804782170138),(253,37782621648648007791673361),(255,8560329705973458714759),(256,264949393471234821048244518918),(258,30225322453892447301099559),(260,63227824873528),(261,344405803064016111182263442852699064188960),(262,10994520702001000833034),(263,284758249259471808259711942678),(264,10994736881380184383498),(265,102815948431406),(267,1080990366688133217),(268,8855491060922825105507),(272,1085460978416574510),(273,76473450479738993033724019),(274,1053956124741828779),(275,76171219020333936545431694),(276,1053944578930204810),(277,1139543210299244725),(278,15100256289),(279,76472823069739909938364448),(281,2170460491344405912926764312641542),(285,1085494515534741673),(286,1139464037944721440),(288,783681313025818641),(290,16617317566371968862434698710594355223),(291,7859263322892843270280),(292,66498447071047290813808778),(294,8634008573885799587975),(295,8486434621845811880075),(301,33853612730416107618893840),(308,792727004046802990),(310,594278926303777242313824935968),(311,96768432914478),(312,307042983613768152361946538016),(313,15503745078),(317,986391134476591218),(320,539759690702924679678257225734),(326,139102985125913),(332,30242472492544142431416841398645358646),(334,37783175123059703584350287),(335,131953543487632),(343,14315123814493904920648),(348,11289668611578937106450),(349,2312442299146564760276648040136722),(350,11289920815357093109778),(352,5963280979563838061115823297224710),(354,102816485367922),(355,1008906378196467737),(357,102816619585650),(358,102816350888050),(359,113812943519879),(360,819754100241612915),(361,2535581007550024119649624467505186),(365,139104396034253),(367,2535588436701417165011750259990562),(369,450610),(370,121503753134106),(371,1466423),(372,62128916979744),(373,8486511180838037700742),(374,3691298838),(375,1472695771055865862),(376,569520125518069636814835499040),(379,4888615377510972600032317604626459),(380,819698566112337952),(385,1080966727188471920),(387,927841588460568591),(388,14563295287),(389,9335106470618532085967),(390,222657816240204),(398,309519165813122362623295504417),(399,1787947744971800582),(400,2028387050589462625693962239942662),(405,126458870415393),(413,12214255649),(421,76473450412181151943344304),(425,76473229073769164979773555),(431,134702188298408),(432,563013732276854829),(433,8265069148673967251488),(435,1139534415481421978),(441,1080987614889164912),(442,657604719695413281),(444,7584129072),(450,139103322202145),(451,34458186293663515101364246),(452,262473514573395310948597170186),(453,1139545411805782232),(454,50033080926219),(460,1805998431794724936),(461,1085481321059459118),(462,113809185431598),(463,247613398103517349159771635746),(466,8892339571348287741985),(467,72846414757473075492151464),(468,1139534415480955025),(469,1008886590141939745),(470,116561924391106),(472,563013182521303119),(478,4612203994514123972650),(479,12027736546106405347334),(480,1823976541990764550),(481,9298240006267967332527),(482,247605840767438092857222709254),(483,8671010166567827783815),(485,1035941727306318018),(489,139103322202307),(491,512550097706054259509973172256),(494,8670960626971927199878),(495,63228496027733),(496,132503030603822),(497,15705333875),(498,1053921485226065969),(507,12175256455500821782538),(508,17531121683048928624328710),(509,12175328519691929477130),(511,130306021105862),(512,842266599142613106),(513,100065759846432),(516,1058470171138973835),(518,995415378242396298),(519,1053955576194228362),(520,1053962173263995018),(521,1053962173398212746),(522,68312389427989571186147442),(527,30238717362183),(529,43433863675930),(531,126453501706273),(532,1393953121746632990587091135090559083788517382),(533,76473413581726355199197299),(534,277331515939561726011110653986),(536,10201727009),(537,4169414546461900931086),(539,3691274262),(541,1841990940500246534),(543,1135030259118047288),(544,63228026224662),(553,2535578531972398459317551496757297),(558,262470491963684835303855570950),(565,986341650613927958),(567,68727195058258),(570,76170591596771825752129568),(571,2028481148238765712253927414824983),(572,72544035498902454085812246),(573,120410819158130),(575,9335137995265295319234),(576,120410684416114),(577,1841990941439803402),(578,1139534415615557826),(579,116562393710707),(581,131944549793827),(591,1085491218274975904),(592,626470505776448369735714619449),(593,128648968003619),(594,37480390175752495332687944),(595,2150183033501095941553142800908315),(596,7718191139),(597,126456119255137),(600,68727195058267),(609,1787984033285242952),(610,50029926727699),(612,6913015881),(614,1824012830304206920),(615,1747451636638908488),(618,139102919409851),(619,153824579533597497379618405026180018487328),(620,1837523629186318408),(621,517972787932028935),(622,8265073670418691309601),(624,58830448975883),(627,563013732679770189),(628,14351832620417891352593),(629,842268248410013742),(634,128108339191878),(635,9335115471219240435867),(636,63228026109978),(638,69823546711526053099462801),(641,1058448728111824942),(644,626465668818597622583981981751),(645,132506654679086),(651,37783101277528365172490274),(655,1013430326574817395),(658,9335070435223637811314),(659,121510733349058),(660,1139543211574403187),(661,9298240006267967611082),(664,1751918947952836614),(665,50033282637835),(666,1058448720460628000),(668,318534537220809780375818313409131662540806),(669,8855274856800871374880),(670,8855473085556038615098),(673,1058448727105191982),(677,1135026960583114802),(681,1013373144184438817),(684,7718240311),(685,194621209395299),(686,130307833176253),(687,8486430098998421626902),(688,111611974123661),(689,113812741292054),(694,1139532216458084546),(695,1013416581000519730),(696,1271286773155658908997376718672984199883997190),(697,98968060395688),(700,30226687684112130608037960),(701,1058470171944280203),(704,1085496714558021798),(705,9335110967619881599170),(707,63227824627734),(708,113262784274447),(710,1499250),(711,76473450412170705508384829),(712,1058466322847637536),(715,63778587426889),(717,7248633891),(719,579425459663894030720105799722),(721,34760307099634528222986272),(723,810744701695393960),(724,842273747646120104),(725,37783101318067909449646114),(728,63225878478903),(735,56630755082319),(736,481939038346002443),(737,1842004685469474822),(739,842273747042107546),(740,8265123192968470331414),(751,123708078497937),(752,7158178972145177116786),(753,13429788193594314162220),(755,9335137998015014060238),(756,1085496715363328145),(757,277331515939638287204775952418),(758,139103993299117),(761,124808731189362),(762,255045873156951779398740230154),(763,1080994218401956012),(764,981884782043136070),(765,8486511193478528237590),(767,307043588298061411508531429408),(770,4169414564054959407136),(772,98967590625448),(773,120410080870554),(778,58639839069350577686233202),(779,139102919475354),(780,31738103172507353634668578),(781,34231312599528916117567998507539152928),(786,16443400306),(787,8264979114615846469665),(788,119856968925274),(789,134704335839346),(790,15235440754),(791,15235178610),(792,14161436786),(794,1099006966033170546),(799,563008783401001039),(802,13724936099872842907700),(803,15436529779),(804,9334894775043940892811),(806,15436898419),(807,68727195140155),(808,134704738500723),(809,7969898747490334834833),(810,9335133493865563725938),(811,70730278001253119375802483),(813,990912328773484659),(814,12550840467),(824,309520072839568992171567939618),(825,6936818041063652671602),(826,986399381619105906),(827,1139540462862540915),(833,1013431426891710658),(838,467997858884264306003884032134),(840,14942425704640249831496),(841,247613398103517339262421909510),(842,15053106169082507141192),(843,1823983689890152463),(844,14315123789751604543522),(845,2312442301262406305528384630046738),(846,1751930493898776586),(847,1058470170803527726),(848,15089887040847405711394),(849,1751932692922064902),(850,138553498501153),(851,76171182131347190535807091),(852,1135007165615308832),(853,14499591230488700059682),(854,277331515939561726010775109666),(855,1139534415547269152),(856,309520072802662002024044462152),(858,1058448728581857446),(859,3186983),(861,3186987),(862,15053106169082507026464),(863,123702776389665),(864,3350827),(865,2271877479334687806636249575604240),(866,120960977100914),(867,3186995),(870,3350835),(871,307039355139028688265558687778),(872,6899902034917157068915),(873,1008926175781453851),(874,8855473106452397064288),(875,34456525915544701768908806),(876,27203745788120274437292047),(877,3252597),(878,3689565013364829323278),(879,37783101277528365172482082),(880,3285347),(883,986391135013650600),(885,14630469665),(890,3285329),(892,1080984316354281584),(893,1139543209493766259),(894,58639839069354977142194310),(895,1135039055345377392),(899,851283145722814632),(900,9297676982088853315616),(901,17780452833154253255857309269333590034),(902,15101083801),(903,1080944184179867760),(906,1139534413803233425),(908,8892285518812213018793),(909,1085491218274975889),(911,1139540460714754163),(914,1053922586415644778),(915,70729023460508926341406892),(917,6936818044912748806259),(918,13761721467540317995042),(919,15705358563),(920,68725987041312),(921,9335115471769533120691),(924,1085493967456698536),(925,8634089656272889069728),(933,14630674533),(936,30226687643573136355033104),(937,9298240003511738368056),(940,1058470170333364358),(941,32439351566368),(944,5534662808035803062311),(947,1013429768965857304),(948,7637438494102201303062),(950,98967590600871),(954,70730204155713530599047194),(956,7158183480145334026354),(959,819735405792378934),(964,72540862289556782375501838),(966,9298140900135176994848),(968,981864992377716826),(970,1008886590141939808),(971,9335137985368885313724),(972,130306826412147),(973,1085466478256726191),(975,522479686430548029),(977,563013732679909480),(980,986399381619040371),(981,1135039063264878779),(983,1135006073687965820),(984,8670956122272788218050),(985,72846082657523057020125360),(986,57128644878783260614418486),(987,13825064993),(988,1080977172481572918),(989,2211005499581924213504224828604426),(990,139104396075177),(991,1080987069697146934),(992,6107168787),(993,1058448728716075162),(995,626456298684305470666107396233),(996,1139543211977056371),(997,193132550029904561722414415878),(999,7583760401),(1005,842257796807712801),(1009,842273747041992818),(1011,70730241049186286936604787),(1017,1008906378532020274),(1021,626468390340871112955428175987),(1024,1103481976277581939),(1026,70730646931627689296642098),(1028,8671010167668145250498),(1030,5503500343),(1031,70730204047595803461148726),(1033,6899902032168378056819),(1035,70730646958599258543751206),(1037,9334894774494520754291),(1038,986399379404505203),(1039,9334926302440825340018),(1048,626470506330017337229587062898),(1052,1139543212646924320),(1056,139102986346610),(1059,1040451924339015834),(1063,9297676959546045972506),(1066,450385803542265873),(1068,15089887040847741313058),(1070,9335065931621728469106),(1071,139102516641906),(1072,8634112174264918368306),(1074,581890458266250536891381235826),(1077,252563344724350982228952563718),(1082,3154403342),(1084,70729761325728686972256298),(1086,8389042208),(1087,554663938831566937438927732769),(1088,6980165667),(1089,517973337956999210),(1090,8670987648569691291822),(1091,1035951067181686880),(1092,129206508986507),(1093,76171182131329593450250374),(1094,50031738748950),(1095,113813010899089),(1096,70730646877534465519370282),(1097,37480906774665699647037472),(1098,63779258556504),(1100,123159932780633),(1101,14315123789751940145186),(1102,143617366974359995321851920390),(1103,13892804747),(1104,120960977592459),(1105,1058448728514674830),(1106,56628607377455),(1107,9335137992516180656288),(1108,62126165450784),(1110,13892698183),(1111,13892116495),(1112,50031738748942),(1114,309515236545922659105659748386),(1115,15033565217),(1116,1013429775945646113),(1117,3691397158),(1119,4665404856495090850590331383496736),(1120,517976086736068646),(1121,1135039612953878729),(1122,309519770128440199103352733756),(1123,8671005642625088069777),(1124,68723436617760),(1125,3959873568),(1126,139104396075240),(1127,927841586380546105),(1128,131956428636193),(1129,1139543212648317130),(1130,139100771729562),(1131,792726452680319022),(1132,85221144477754),(1133,8080619758073335169171),(1134,8301854576272678551606),(1136,1139531116141191322),(1137,139103322202272),(1139,9335137998014946959561),(1140,8671005662968200749153),(1141,123157516853302),(1142,123157516910649),(1143,8633913992795529773191),(1144,9335137998015282348220),(1145,500184299868763656465291255862),(1147,126457260597382),(1148,481935743771099215),(1149,76170960720850112078946330),(1150,43432454307847),(1151,62129319755814),(1152,247615513981974117185715658758),(1153,8634112177563386011744),(1155,932347939015483531),(1156,1058466322848079904),(1157,71031550085839609885048966),(1158,265738769448304654),(1159,123709688594465),(1160,16174678125),(1161,16980385952),(1162,788221198013300758),(1163,819734304602423328),(1165,1139534415280013506),(1167,102816753819802),(1168,2028471242300489109506482273075206),(1169,8633913987295756763182),(1171,1139543212648145065),(1172,57128534099271516419178632),(1173,5111617867775464488880825163841552),(1174,113810661818503),(1175,68727194927154),(1176,12415631392),(1178,68727195009084),(1179,34456525929048354161082374),(1180,111608148492379),(1181,129207784136843),(1183,129207784038539),(1184,3691380768),(1186,62129319903288),(1187,1139543212648317098),(1189,1139531657909829664),(1190,64383085141138172070207623),(1194,76472859999259057157783568),(1196,9298086856939648172064),(1197,96218677321870),(1199,15033630753),(1200,67706745768906410875945021),(1201,15101288481),(1203,132506990731465),(1206,1080983771161567322),(1207,14698438810),(1208,9297996782743581294650),(1209,14905419600110645796898),(1210,1135020363647705166),(1211,139103322202328),(1212,1058466323049865370),(1214,15033983009),(1215,131951059410991),(1216,563012083009683516),(1217,563012083009536042),(1218,123709823819987),(1219,1139543212646916128),(1221,2028466290842674116885172300472338),(1222,29922832695026112912244742),(1223,4026982432),(1224,132506990723272),(1226,1085436237391028256),(1227,14315236406130836258848),(1228,12684025888),(1229,102816485294234),(1231,819754099772031030),(1232,1085463728604979335),(1233,1139544861244612796),(1234,819734300642893839),(1235,873800586183843864),(1237,2147696665),(1238,68727194976312),(1241,8634067138824709456076),(1243,37480722140563735369343010),(1244,9335137998006355951648),(1247,76472860107349846261448720),(1248,247615513981974117185715519494),(1249,1080963973643624480),(1250,16174096433),(1252,1139540460647653546),(1253,139102919286954),(1254,123159127375905),(1256,132506990485703),(1257,113812741644303),(1258,9298140877040935911440),(1261,128657893703713),(1262,3691249690),(1264,8080367511959618453526),(1265,123709823385689),(1267,12683968544),(1268,563003285842886688),(1269,5906153527),(1270,4206118888374182207520),(1271,62129319985222),(1275,130307229155533),(1276,134697758548056),(1277,2332724719934145447309703498579974),(1278,15435685923),(1280,463924642386665479),(1281,13893189767),(1282,68723436552224),(1285,247613398214215838445227622410),(1286,1058466323049701515),(1288,7718092819),(1289,3758546994),(1290,13355384887),(1291,1139531114395885708),(1293,43432856993809),(1294,130305953980587),(1295,1040428282691068039),(1296,8633923006042299809964),(1299,1378133375638200343),(1302,15100805209),(1303,8633918497494601515146),(1304,15053047625036465766440),(1307,671769),(1308,126458535731405),(1309,1058449279075868826),(1311,289709101062001113308600614922),(1312,43434400546833),(1313,1135039612953886924),(1316,1135039055814991951),(1318,15089999657227509891106),(1319,13892698187),(1320,8855364958480165625888),(1321,15101296785),(1323,1053956123936522411),(1325,11878727712),(1328,9596829722),(1331,517970588103991318),(1332,63228093358106),(1333,126457730367627),(1334,70730646931628245026169032),(1338,139104597278907),(1339,120960977617043),(1341,7158129430352400441490),(1346,2028466290842674116884622544617478),(1347,563003285909766176),(1350,247610677356250354299502420008),(1355,8486322025257252274310),(1357,120960977616923),(1358,120960977551387),(1359,10402324512),(1369,48383813828615),(1370,563013182924087388),(1372,6899911046515263742099),(1373,123159932780577),(1375,16980385945),(1376,7564079388915934544008),(1377,13724936099872843169876),(1378,58830449516621),(1381,76473192009122789901680778),(1383,139102919286962),(1388,124807120380038),(1393,896312544523829383),(1394,517970588104065103),(1399,126458401513674),(1403,71032730812578761746538634),(1404,8670987639222433071242),(1406,932341891634348177),(1410,129207784562827),(1411,127007486197961),(1412,15089945614031377539106),(1413,56631425949737),(1414,3691249678),(1415,8597218666330316988586),(1416,1080977165501472815),(1417,13893156879),(1418,1040428282691272873),(1421,1135039612953886923),(1425,139104396075184),(1428,103366643761299),(1433,132506990272685),(1437,131956429406352),(1441,1058470171944542378),(1442,9298167882694641057842),(1445,129204025663563),(1448,56628540153878),(1450,70727473524130233870139408),(1453,981897976048525402),(1455,8486511180284925698087),(1456,9298244509316563935374),(1459,128108541304966),(1460,126458401448070),(1462,102264782405689),(1463,113259361722383),(1464,43433863675926),(1467,1080990368231374945),(1468,15101264017),(1469,1008903082950590497),(1470,56630151036942),(1473,837768498281513018),(1475,7158183480145401471146),(1477,986399381686542483),(1484,139104395583661),(1485,9335151511563211866284),(1486,1080994218401956011),(1487,8634062630277010899082),(1489,1053955572166901857),(1490,981897978128900186),(1494,65288746528713412862705809),(1495,1035941176207409234),(1496,8634112154473641828406),(1498,103366643605651),(1500,792729753027223687),(1501,788223404620783751),(1504,129207382007947),(1505,1597518),(1506,62129655570480),(1507,62129655570479),(1509,132506721837225),(1510,481935743771074586),(1511,120960977617083),(1513,1080992018774425760),(1514,486447590205251631),(1516,517972787932479526),(1519,100065759404086),(1521,76171219020333935337275560),(1522,15033630809),(1523,9298212975317508284491),(1529,8634058125027780444298),(1531,15101288608),(1533,927841582420713487),(1536,13893132430),(1537,113259361976353),(1538,517972787999858726),(1539,129207314800782),(1540,1134986279256858703),(1541,517972787932651570),(1542,792721505079328783),(1544,76171219020333934464827560),(1547,581900129672843494267743715462),(1548,1085463728604979342),(1551,70730646931628240864886918),(1554,1135033558256984169),(1555,113812742463633),(1556,14462490573459618586630),(1558,2751725585),(1559,62126433959983),(1561,1085468127255675049),(1566,129207314800775),(1569,927826745054322822),(1570,65889777844154180743282694),(1572,139104395952301),(1574,596757829582484920745732735145),(1575,1139540463198101692),(1576,1062978719843836079),(1577,124806650757288),(1581,517976086736068687),(1582,66195846811884692344004763),(1583,63779258556472),(1585,1085463728873414798),(1587,100065759068192),(1589,1080983769819512859),(1592,1013430876666134680),(1598,2028374673607142817089751238328326),(1599,120410617364555),(1602,66195846802871445708161179),(1604,6510313504),(1608,8375664084311025746090),(1609,1139513522210095258),(1610,810742502202212376),(1612,1053941280395296874),(1613,846779546028318867),(1615,927840490828922958),(1618,8265123242997524987979),(1619,8633913996085943459883),(1620,1008905284121591904),(1623,12215058455),(1624,1035926881885814886),(1625,102266795671575),(1628,43435675926575),(1629,56630151036975),(1630,3758546982),(1631,62126433886240),(1633,1008919572671488015),(1635,72541969418522507976229004),(1636,126454038577185),(1637,111607343079438),(1638,932341891634372743),(1639,25840670949393),(1643,1139539913039372463),(1645,563013732679516209),(1647,8892384612299277197510),(1655,127007485730951),(1658,1058466873409659027),(1666,123709554950237),(1670,132506654941360),(1672,11878760480),(1674,1139543211708489904),(1680,113812943544455),(1681,2029367053930761338907),(1683,563013731606028348),(1684,481918149437308975),(1687,9298240005718076661856),(1690,16980385937),(1691,139103322177689),(1692,927844337978490958),(1695,8633913992795529773222),(1697,8634062628076712550547),(1698,139104597016669),(1699,113812742193227),(1700,139104396075057),(1701,1382798666589732142444542366306068702817484834),(1702,517972787932512298),(1703,7158178969948368552070),(1705,83572547854352),(1711,932341891634348167),(1712,96768164479022),(1713,3288653839),(1714,8670879544034477555811),(1716,8670843515787280842784),(1717,1080992567254663265),(1719,126457730384072),(1722,932341341542989959),(1724,842269349196734606),(1725,12215058489),(1727,1085496717980688557),(1728,43433863675929),(1729,824254950418817166),(1733,981883686357368922),(1734,100065222270992),(1737,15089999657227510030370),(1739,827480),(1741,119858981978135),(1742,43433863626774),(1744,6510018608),(1746,1035927976698904626),(1747,53332421484570),(1749,9335043388333549109393),(1754,76169041687463665823301664),(1755,981886985562406939),(1758,9335043392731595620505),(1761,62126098341920),(1762,132506654679185),(1764,132504641413265),(1765,1008909131271159904),(1770,9298240005716868702286),(1771,113261912113209),(1773,1080962878159519856),(1775,594245071879327059109264850984),(1778,8855446074956612452486),(1780,93469629595694),(1783,58829979664395),(1788,8855473085557246476344),(1790,1135026965348057115),(1792,8670956114573656211590),(1793,1080990368231456839),(1800,9298212957725321977899),(1802,1058470170803527819),(1805,1135037413930401981),(1807,16980385825),(1808,1053955570086527073),(1817,123708481208472),(1818,76170960747889306391961638),(1822,7158178974346951868550),(1823,123157785288762),(1826,1085493967389589638),(1827,138553498501209),(1829,129205704024239),(1831,131956428636249),(1834,14315231909132372639788),(1836,62125561430054),(1837,59927343505434),(1842,139103322177681),(1845,107212048482320),(1846,113259563843727),(1847,623994323983093688972834766890),(1854,7181254691),(1855,720660612707491901),(1861,508963386433069070),(1864,2312474499490454489182211777249312),(1865,139103322177696),(1866,1040445325121503367),(1867,486447589735653418),(1869,517972787127246874),(1874,1053969871657287846),(1875,56630755057686),(1876,132503030833198),(1877,842273747042099354),(1879,102266795671609),(1880,131953610063929),(1882,68723436609568),(1883,8855364980471941685280),(1884,9298140911124588765262),(1885,1080977167783157775),(1890,126456051843095),(1891,765690008891220007),(1893,1053942375476756512),(1894,7969808679346279465096),(1896,927841588460388378),(1897,16173498393),(1898,481918149437284378),(1900,50033282621514),(1901,119856431841313),(1904,1080963970153963552),(1905,70730646931577661383458895),(1907,139103321907373),(1908,7181451341),(1911,8634112156672665083962),(1915,123704721997840),(1916,1179681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b63fc82e90f99 0x250418d8dc309ad 0x214c3ce87dd0566 0x284c3f0410990d2) (w 0x1eea03fceb100fe 0x6d42de8359010a 0x3b842198bc7024b 0xebc613803d194e)) (q (w 0x1cf45d888c113de 0x117c21787df0fb2 0x1dc08485951102 0x2b4076807f05d2) (w 0x138c00480f900f2 0x10d441240798072 0x81c0928cbe80ff 0x10bc0498923178e))) (q (q (w 0x5ac0d8807b00fe 0x21340a889ef1182 0x212c3f787931092 0xe427180791206) (w 0x2603b800901f2 0x1a8201cc07705e1 0x19e42e183271cb6 0x1af41ae88c910fa)) (q (w 0x214c3ce886d0c72 0x7444d08c0880f3 0x234665407f809a 0x193403f803d15f2) (w 0x13400c8079000a 0x19ec229867880f3 0x18e4224835d140a 0x17f42d7844d00f2)))) (q (q (q (w 0xc9c28a842c80f3 0x281443e867b0cf2 0x25d4056c35d1192 0x16bc03c878b1066) (w 0x1a8c50d40798bfa 0x7740dd86c30d32 0x22ec1ac835b037e 0x218c3d682b3131e)) (q (w 0x10b2076c86d0fca 0x21f433c877d064e 0x3ad4224835d1192 0x256435480ed0c72) (w 0x242fe803900f2 0x17aa01cc0770b5e 0x21f433d8679064e 0x18e41ae88c9140a))) (q (q (w 0x1e63f7879310a2 0x17f42d780090072 0x134426986b08073 0x22d2076c50d13d2) (w 0x263c33381150b32 0x1f3475785cf09a6 0x101447485c512e2 0x1fd431c80ed0fda)) (q (w 0x19343f887810ffa 0x218c38440ed8b5e 0x1e3c35640f99086 0x349c1938515046e) (w 0x232443e8a870cf2 0x3e431c835d140a 0x40c3518698824b 0x213c616828306b2))))) (q (q (q (q (w 0x1f94495898f041e 0x7f432788630f5a 0x17142e686a90b9e 0x221420288e904a2) (w 0x16bc32680ed024a 0x16bc004807900ee 0x199a01cc0390bfa 0x225426884d305be)) (q (w 0x1ff43fa85950c72 0x1e63f887810ff2 0x114441986a701f1 0x20fa076c64d10ee) (w 0x131c693883b112a 0x3e603b863906ba 0x30f41368cdb1409 0x3e431c835d009a))) (q (q (w 0xe403b807901da 0x134c16f40f98012 0xc6c44a87d90efa 0xdfc08485131d62) (w 0x3e431c835d150e 0x2403b807901da 0xc8c33840ed8072 0x24d41bf82890922)) (q (w 0x16541ae87a3140a 0x21344288639112a 0x3b43f787931092 0xe600480770072) (w 0x4542eb81fb08c5 0x1bd434886bd132e 0x1b2436586cd0d8e 0x1344774861881db)))) (q (q (q (w 0x263c4b8866706ca 0x3b415c82f50636 0x21f42cb861f019e 0x1e431c861d0bfa) (w 0x1fdc3fe87f51dde 0x20ca03cc7f10f02 0x178a03fc1ab00fe 0x1a8c486871d04ee)) (q (w 0x20ca076c423011a 0x106c1f380ed1406 0xf47088bd50b7a 0x17f4026801900fe) (w 0x21b443985570f5a 0x1fc0f887e480ff 0x1dc004803900f2 0x2b63d080ac80ff))) (q (q (w 0x3b60e88b331a7d 0x4b4094818f02a9 0x3b401e8ed51a52 0x173c2b48237015a) (w 0x9d419183270cf2 0x13400c8a0506fe 0xe7a076c35d0bfa 0x1f743ec877d0b2e)) (q (w 0xc8c19383611762 0x2b428a85130636 0x18e41ae8a8706fe 0x17f403f863901da) (w 0x1dc004803900f2 0xfc086803a80ff 0xca44198777012e 0x134723866b08a2)))))) (q (q (q (q (q (w 0xc6c21f40ad984a 0x6c41d780ad0fca 0x117c46089ef0eaa 0x21cc43b8557184a) (w 0x180c43740ad90da 0x377c2ab859681db 0x8dc07681e510d2 0x2a1c33c85150a26)) (q (w 0x23240f0863910fa 0x1fc056835d140a 0xe4004807700f2 0x2b14247839e80f3) (w 0x21f42cb836103c2 0x281430e837f126a 0x2124428863906ba 0x212c3f78793108a))) (q (q (w 0x2401c80791206 0x8dc2dc400980ee 0x1c343b740398406 0x2744222840c80f3) (w 0x23c4345826511ce 0x1fe10f85e51646 0x1fc1ab8d490701 0x1934111894711a6)) (q (w 0x5aa03fc00900ee 0x3cc19083c100fa 0x1a6436184e901ea 0x12f45bc40ad8336) (w 0xa1c33580ed8eaa 0x1c6c3aa40f38b32 0x9d407980ad10aa 0x1c343bb83290706)))) (q (q (q (w 0x1ff42fe835906b6 0x3ce41087ad10c6 0xdfc194870d0eed 0x3ce436882101e6) (w 0x1fe004807700fe 0x16da07ac7e90e19 0x173c2cc8883151a 0x34fc0d88611180a)) (q (w 0xb5412887f70fe2 0xb6417e40f98e4e 0x1f3458581070d9e 0x1e043f88b9901f2) (w 0x8d413a8eef0fea 0x42607a8b6d0706 0x173c60282531105 0x9d430986110b26))) (q (q (w 0x2db41c18109007a 0x3d63fa87f701ea 0xa0c01e8b9901f1 0x9d438a873f10aa) (w 0xdfc1c08eaf16da 0x1e043fa8eef01ea 0x1fc00487e90fe2 0x204403c40f580ee)) (q (w 0x198c0118ea681f3 0xedc5ec857d0382 0x24c0d041098aae 0x158464a8cdf142e) (w 0x6145778c3316d2 0x229c12682250a92 0x14dc35c81090eca 0x1dac3ab875d0d56))))) (q (q (q (q (w 0x94407c87630ee2 0x42603b8abf1732 0x1d9439a8185114d 0x2340408abf1786) (w 0xddc084803d121a 0x2418d8329064e 0x1ce2092c35b06b2 0x20440a8c7b30746)) (q (w 0x14dc0a8415584ea 0x9c20a8c5ef034a 0x20543c8855707de 0x4400a8bc307a6) (w 0x18442f7815502a2 0x6c39388ef034a 0x9d42fe85b10a6e 0x352a0aacb990706))) (q (q (w 0x1cdc3a48557040e 0x14dc529874f0e9a 0x55401e827d04f2 0xd641ad81250706) (w 0x1dc03f85fd0012 0xa0c3a040f581ea 0x1c9c308810902a2 0xca419180771732)) (q (w 0x294c00d8275064e 0x3bda084c0090a6e 0x294c084803d04fa 0xe044c783290a6e) (w 0x1fc00480f506fe 0x1fe004807701e6 0xddc5e282390155 0x1cfa055c323064e)))) (q (q (q (w 0x25143e784bd1cca 0x1e043f880090156 0x1dc3fa807f0ff2 0xa2c4aa40f38b5e) (w 0x1fa41bf838116da 0x175442a8c7c81eb 0xddc38a8bc50e7e 0x2db418d8323064e)) (q (w 0x3d43c087f10fd2 0x1fb428481c08213 0x1cfc35589a30d72 0xa1414486370c7a) (w 0x14ec1c18df90f9e 0x230429e80270212 0xd5c07987f71dde 0x1e043fa87f901ea))) (q (q (w 0x1dc03f80090fe2 0x1d5c055876e81e7 0x42619487730ed6 0x49640883531a6d) (w 0x18dc2e7879f1031 0x3a4c344868b06a6 0x42409285370306 0xa32084c3570b5e)) (q (w 0x2b20a8c76f0a6e 0x216c3b9859912fe 0x317c3338e650f4a 0x1a244a58637097a) (w 0xd641ab81510a6e 0x252a056c38306b6 0x2b429b818313c6 0x34d439a41098212))))))) (q (q (q (q (q (q (w 0x54619487730516 0x22344588ae503a9 0xd4c40187850262 0x60c2a688e3097a) (w 0xe040a881250a6e 0x1fc2d7810906fe 0x426079800900ee 0x174c347830d13f1)) (q (w 0x2f140cd85370b9e 0x1dcc3b587570ede 0xc9c1bb8abf0ee2 0xd6c1ac83570652) (w 0x5460138c28824b 0x2b20aacd350e99 0x27ba056cabf024a 0xe413f86ab02a2))) (q (q (w 0x1d5c3b785571182 0x2afc3b887730ed6 0x263c1918329064e 0x424056837f0702) (w 0x1dc03f800901e6 0x1d4c3e780ec8073 0x1eb4431886d0156 0x1d52056c5af10ee)) (q (w 0xca414587770bbe 0x24056837f0702 0xe443b882100ee 0x43c23040ad80fe) (w 0x174c1e781c10846 0x2f1437b86b90d46 0xddc35086ab0d32 0x1eb4431831b064e)))) (q (q (q (w 0xd64013887310ee 0x1362076c7fd06b6 0x317c584849307a2 0xd6407683830ea6) (w 0x23043d688630ffa 0x21b4439855713de 0xa1463e40ed90ee 0x263c65f8323064e)) (q (w 0x3ba4076837f0702 0x155c46089ef004e 0x1eb443b80ad10e6 0x1dc01c886d10c6) (w 0x9e03f80090a7e 0x2db41c189c50ccd 0x1fa438680270c72 0x164c44040398012))) (q (q (w 0x108407c860d0d5a 0x78419485cf046e 0x232449a867904ea 0x21f401c835d140a) (w 0x17f401380770c72 0x2db201cc5af0012 0x45203fc7e90e1a 0x123430c85d7158a)) (q (w 0xdfc4d6866706ca 0x3bbc30e887d00fe 0x18e43c087f50fee 0x1dc0048039132a) (w 0xc340cd4009804e 0xe619385db0bba 0x165433387a310fa 0x1e043fa87f9112a))))) (q (q (q (q (w 0x199203fc6390fe2 0x1e74300819b061a 0x2b611b856910d2 0x19c2076c7a50d59) (w 0x165444a88810922 0xc8c0f080ad01da 0x8dc49a842106fe 0x281431c835d0cf2)) (q (w 0x165c2478dde815b 0x174443485570c3a 0x19e42108237015a 0xdfc49a81e10646) (w 0x1fc1ae8639140a 0x2601380770012 0xcd449a848f1189 0x16343e640278262))) (q (q (w 0x38fc2ff407f930e 0x14fc03f80ad98d6 0x1fe3fa87f11bfa 0x37e2076c9271061) (w 0xd5c05586890c6e 0x2e0c0768c6b01ea 0x1fbc29b88410bda 0x1fa46fe85af00fe)) (q (w 0x1fe3fa87810fe2 0x243f5858d05ed 0x8ba076c53f0fda 0x14fc03b80ed0416) (w 0x1fc46fe853f015a 0x1dc004807f0fea 0x1c345b686ae80ff 0x2b63f785370fd2)))) (q (q (q (w 0x22ea03fcdfd00fe 0xcd40818281036e 0x263c08c823506b2 0x4c43c789410636) (w 0x3b42c68db681db 0x1dc03f81311076 0x1634117407f8012 0x1ff405680090a7e)) (q (w 0x263c19a8da4815b 0x118a076c7dd0636 0x12d41ad83b5022e 0x119c37786990b7e) (w 0xc9c27f877d0d46 0x107408381050646 0x278411e8d970a0e 0x163407684c71912))) (q (q (w 0x2122076c5fd024e 0x1d6c3eb407980f2 0xc2400d40f391da 0x14b42c680f30a92) (w 0x1dc076861708ce 0x118a076c1270012 0xed420281ab0482 0x1bdc2df84b51066)) (q (w 0x140424187e508ce 0x10740b3810709fe 0x391c64489e10a0e 0x21b42fe81270a7e) (w 0x28da07ac7ad10c6 0x148c3bb84ff08ce 0x3b407a88510e1a 0x49c056812d12de)))))) (q (q (q (q (q (w 0x3ac2076c07700fe 0x1254334858d117e 0x119c25a83cf094a 0x141c20e810709fe) (w 0x131c6448d9713c2 0x2403f812709c6 0x163203fc0ed00ee 0x232c00d40ed8012)) (q (w 0x2b403f80ed01e6 0x2df40b3838680ff 0x3e61ed899081eb 0x23ac6d3844d03c5) (w 0x1c541db80870fae 0x1f643be87d10fa6 0x32bc4ee8ed11d8a 0x5a40b5801d1b36))) (q (q (w 0x42603b80090b1a 0x2332087c07d0789 0x2e207cc5e501f2 0x10446448a6b079a) (w 0x11143eb80f905b6 0x43c39e85df0886 0x277407f87d90efa 0x4246008d9b195e)) (q (w 0x5a40b5807b003a 0x2403b85fd0b1a 0x3e64ee87be8173 0x277426388bf0fc1) (w 0x2b405c80090213 0x2e603b80ed00fe 0x1cf208ac7151af5 0x1f643be810f030e)))) (q (q (q (w 0x277407f80f311ba 0x5ac00e80b9195e 0x2b403f80ed02d2 0x2b4076878c815b) (w 0x179c27a88cc815b 0x113424786928173 0x32246eb8baf010e 0x163c6e484a0822f)) (q (w 0x301c3ef870b06ae 0x10741918327022e 0x23ac644823d0a0e 0x43c39e83a90fae) (w 0x277407f87d90efa 0x5ac00e807b195e 0x1fc0b48cb301d6 0x1dc00480ad01da))) (q (q (w 0x1f5c1d4873c81d7 0x1f843be8893021e 0x277476280ff0fb2 0x2b465980eb195e) (w 0x5a40b5801d0012 0x2b603f807701da 0x5a405681070fc9 0xf203fc07f01da)) (q (w 0x6fc36b4095812a 0x277465e8a13025e 0x1fd43f687cd1d5e 0xaea056c00900ee) (w 0xcf419f80eb81fe 0xc9c6db87d902d2 0xd7435488c91d6a 0x2443e80ed015a))))) (q (q (q (q (w 0x89a056c07f0cda 0x1a6c17e410f96c2 0x41409a411796a2 0x3d41c38059018a) (w 0x25cc4cb40f589c6 0x21f404286970a62 0x105c02c845c8233 0x19e202cc1050872)) (q (w 0x1b62092c56b0ad2 0x4d617e816d0196 0xd940658b510d35 0x41c0a8c37f05fa) (w 0x1e043f8800900fe 0x3abc3e680770fea 0x3b43e689dd01da 0x1a541e784b482bb))) (q (q (w 0x59c27f848308ce 0x23ac64489e10a0e 0x3ad43be801b01e6 0xd740928127025a) (w 0x1fc05680ed02ba 0x5a419180ea815b 0x2b405a833d067e 0x28141bf81e1024a)) (q (w 0x2403f815d06ba 0x1fe07485828013 0x1fa056c7bd18a5 0x27ea03fc4050bca) (w 0xedc0688a67020a 0x26457c40b595ca 0x3a645b88890886 0x14c426d810502dd)))) (q (q (q (w 0xf7c15b851b0e02 0x240c6058def0962 0x2d44e680e91096 0x29a427c83e70832) (w 0x1fbc03b832b0c9a 0x11c40bd88450f26 0x5ec55d86d30012 0x177c66440e98012)) (q (w 0x132c26082de81d7 0x3ce3f489a681db 0x4c4487412582ea 0x49600480e9024a) (w 0x494487822d14d1 0x3be2074c0e90012 0x1ec0a241258bbe 0xedc05c80bd1096))) (q (q (w 0x32a414d8047104a 0x5c40018c491082 0x2e645b895f1576 0x2f62788b4b0cf9) (w 0x21c75384cb1381 0x13cc5be81650116 0x12ec265898a82bb 0x143c0ae84e50b7e)) (q (w 0x60e1db80d10a22 0x7f40c180bd023d 0x2e4352835d067e 0x209442287931576) (w 0xc3456140b982f6 0x13bc278846907d2 0x47e37087290e22 0x57418684e50b7d)))))))) (q (q (q (q (q (q (q (w 0x47e388811f083a 0x2f341f7841d02b9 0x60c227851682bb 0x5742ad811f06ba) (w 0x2e4426859513de 0x1e4c55d8825076e 0x35ba05cc17b108a 0x32a46e487bd14da)) (q (w 0xc62482db1082 0x14c42ad8a008007 0x5bc267871100a6 0x12bc265830d095a) (w 0x111403d816e823f 0xcea0cdc3af0966 0x66c4f581ab8b1a 0x14442d78473023e))) (q (q (w 0xcfc0fe80bd0a1e 0x35bc1e68388823f 0x47c27983e700b6 0x16bc05e85110a1e) (w 0x47e19f81fd085e 0x7f408f806911f5 0xc352835d067e 0x21143c988b71576)) (q (w 0xe19580b902f6 0x1b6c26184cb1585 0x123c20e851b0e06 0x165408fc4f309e2) (w 0x27bc04c8d648337 0xf9c21e8443075e 0x66e0bd88890336 0x6d628d83990e09)))) (q (q (q (w 0x5bc4e0801f11fd 0x7e25784cb095a 0x7c4a2858d11d9 0x6d20e0c8450f26) (w 0x6d20e1c4cb0982 0x225425a8495076a 0xfd40e084ef0386 0x66c425811f07da)) (q (w 0x16540bd8845116e 0x66e00480770656 0x2514337837b1789 0x132c3a841b5912a) (w 0x2f44ed41c1836a 0x143c0e040bd9302 0xcfc0fe80bd0a22 0xc426819b06ba))) (q (q (w 0x3a40bc80b9085e 0x1fbc03b832b1576 0x240bd86d3108a 0x109c40880ea8007) (w 0x2e6001800900ee 0x240ba813101e5 0xfc40828570817b 0x11cc4fe815d1d4e)) (q (w 0x3ac57787b681d7 0x13bc2788d9707ce 0x294c2a88507097a 0x2e405e81711df2) (w 0x1dc00480e90006 0xfc400f80ea8173 0x13bc2ca88810896 0x41c0d5401f89e2))))) (q (q (q (q (w 0x15e424881b4817b 0x3a6227844b0dbe 0x240ba80b90ecd 0x1141d540038006) (w 0x91c07381f7075a 0x18425e811d0246 0xff425b80470126 0x14042338ca9139a)) (q (w 0x185c6de8dab0302 0x25f44af81710a5a 0x1160b08127116e 0x132c260841704b5) (w 0x2e60748ea716fa 0x187430f8597004d 0x18e41d281ad1206 0x11435280b9139a))) (q (q (w 0x1e4c422816102c6 0x5e40bd84e30656 0xeac69083ac804f 0x22dc4be848108f6) (w 0x28fc3eb40eb8126 0x18d4153858d0bb2 0x1e4c061867b0c6e 0x141c4bc884b06ba)) (q (w 0x28e401380eb09fe 0x2734094812d024e 0x58c02286a50172 0xcac3c9884502c2) (w 0x9e0bc817b09c6 0x19340f286a713b5 0x107426c40c38d4a 0x170c26584c11302)))) (q (q (q (w 0x101400c84b71096 0x13fc28083ab08ce 0x213443f80c30d8a 0x2e44e68093004e) (w 0x58c02286a506ba 0x138c0bc812702c2 0x5ec42287930656 0x119c14b834a804f)) (q (w 0x1166ce84bb007a 0x91c09e803f0755 0x196c28080e109f6 0x3c40b28b7d07ce) (w 0x22dc4af8171008a 0xc29687ef004e 0xcac0bd8825076e 0x5ba022c00900ee))) (q (q (w 0x46a05cc171181a 0xcb45bd85010292 0x41c5be833b07ce 0xa6c05c80f102ca) (w 0x1144208ca9008e 0x22dc4af81711892 0xc29687ef004e 0x1dc195817b104a)) (q (w 0x112c09940458012 0x5bc47e84bb010e 0x25341d54047889e 0x196c07084fb0173) (w 0x3c40b28b7d07ce 0x5c44818bc1008e 0x21143c988b712be 0xedc4f7817b0a5a)))))) (q (q (q (q (q (w 0x16bc2ad40478656 0x2b0418689b30e22 0x4f41d5803f0896 0x1ec233861709f6) (w 0x5c40b78ea70976 0xedc4f788b712be 0x213402380bd0d8a 0x21141958825008a)) (q (w 0x14b403b87ef004e 0x116001800902f6 0x36f408d832d00e5 0x4e407387c70216) (w 0x257c0b881cd0756 0x11e04988b712fa 0x31240d682291d8d 0x1b141d580970656))) (q (q (w 0x1cb2039c8b70126 0x165419f864506b6 0x1cc3e5884d00a6 0x2d7c0df82a90562) (w 0x2d4465e82fd02de 0x189c3eb88ed020e 0x14b4022842f008e 0x1e4c19581790d4a)) (q (w 0x5ec3f78027108a 0x11603b80090006 0x12ec04384cb0265 0xedc0b78ea711fa) (w 0x16cc2e589da808f 0x11c0b28b7d07ce 0x24d433c84210b9e 0x7f4195864d0c72)))) (q (q (q (w 0x33c21d817c808f 0x5bc47e84bb010e 0x11942da84c880e7 0x10ec37686f707f6) (w 0x3fc5be841700b6 0x11c0398165020a 0xcac0bc83b701d2 0xcf40bd88450f26)) (q (w 0x34ba023c35d067e 0xeac67a88fb00d2 0x24d40e686790a0e 0x19b445b86270c72) (w 0x24c1ae833f03fa 0x9c0228047139a 0x1dc271817b0fde 0x23ea02dc0030012))) (q (q (w 0x1a645b8c0718c6 0x5bc1d580f111b5 0x3ac034807b012e 0x24c45b895f1472) (w 0x8140c4816e80d3 0x23b40838cbd0562 0xeac00c81cd0fae 0x1a4426887f0d8a)) (q (w 0x11c4e6809300b6 0xcf419f82a703fa 0x9c022866d06ba 0x5e43f78793108a) (w 0x2400184e302f6 0xc004896300ee 0x2643a86dc8007 0x9e18b82890705))))) (q (q (q (q (w 0x2702022c08b083d 0x5a2023c44f0896 0x27a44b6405b826a 0x1ce263846a80d3) (w 0x17e203bca150ac5 0x2b8c54b4097875e 0x8447f40bd888e 0x8608181bf02da)) (q (w 0x26a061cd470b79 0xb5c36b40998132 0x6ec044830105fe 0x1460b4816d00a2) (w 0xe5400580110eb1 0x3a623d84fe8137 0x3ae426380691491 0x16941d640699912))) (q (q (w 0x119c63f85bc81d7 0x71c01e40f38c46 0x47610e803c8207 0xf2091c1cf0079) (w 0x74c01e409d813a 0x4b60e4803c8253 0xf204fc251013d 0xa5401e413184d6)) (q (w 0x4d610d803c8267 0x28a09cc2670079 0x99401e40a384a2 0x246048803c827b) (w 0xf20a4c1cb0079 0xa3c01e41658526 0x606131803c82fb 0xf20c4c9070079)))) (q (q (q (w 0x1ad401e419b92b6 0x6b6599803c8357 0xf20dacafd0079 0x94456541bf8da2) (w 0x70e58a803c8383 0xf20e3cb990079 0x2eec01e41c9970e 0x73e53d803c8397)) (q (w 0xf20e9c1eb0079 0x228c01e41d595ee 0x7862d3803c83bb 0xf20f1c88f0079) (w 0x23cc01e41eb98c6 0x7de66b803c83e3 0x331a0fdcc9b0079 0x324401e420384a2))) (q (q (w 0x81e642803c840b 0xf2105cd750079 0x35e401e420f9b06 0x86e619803c842b) (w 0x1a3210ec6fd0079 0x15ec01e421f84a2 0x89660b803c8447 0xf2047c08f0079)) (q (w 0x19cc01e42278ef2 0x8b61288a2e8453 0xf2117ca1f0079 0x94452b4237961e) (w 0x3e007803c847f 0xf2120ca3b0079 0x1c1c01e42478f86 0x96e1288a20849b))))))) (q (q (q (q (q (q (w 0xf2131c3030079 0x102401e426598a2 0x9ae13d803c84cf 0xf2136cd690079) (w 0x3a5401e423b8476 0x9ee62e803c84e3 0xf213ecccd0079 0x2ee401e42818f36)) (q (w 0x12e128804a8507 0xf2038c0710079 0x219401e42879832 0x93e127803c8513) (w 0xf2146c3c30079 0xd401e428f9abe 0xa46725803c806b 0xf2149c81f0079))) (q (q (w 0x74401e42958b02 0xa5e6a7803c83a3 0xf20ecc1d90079 0x185401e406580ca) (w 0xa8e48a803c8543 0xf2154c9610079 0x94423c42ad9796 0xace4d0803c8563)) (q (w 0x2ea017c02f0079 0x26401e40bb84a2 0x2f605e803c8133 0xf2128c8c70079) (w 0x92c0d6403d89fa 0xade13a8d60835b 0x187a15dc1711d25 0xf7216ac56b0aca)))) (q (q (q (w 0xb5e2028c3d0a56 0x262143c39d050d 0x202467a409987c2 0xb7e202881c85bb) (w 0xbc61ee8b070ad9 0x209a17bc27f0c0d 0x35ac425430388a2 0x86610c88688613)) (q (w 0x1e2a186c28b0701 0xc5e0c6878f00be 0x121a190c18d0915 0x185c0ac849d01ce) (w 0x131c11e41598a5a 0x1f603e85c0847b 0x28c2192c3e1093d 0x11d43ea4327949a))) (q (q (w 0x3b8405588a8865b 0x22a406f8e588667 0xcd6328838a81bf 0xbc604d840505e1) (w 0x110a19bc0930df1 0x51c65743399636 0x1340e882b2867b 0xd0619189b6867f)) (q (w 0x36d21a5c4cd12e5 0xcc4001435391d6 0x375c22888ec8663 0x272c14643599d62) (w 0xd6e001811d0c9a 0xd520fbc1f70005 0xd76001811d027e 0xd740fb862f0519))))) (q (q (q (q (w 0x6620fbc00306b6 0x2f433a869f013a 0xc08e824f080a 0xc29a87e0817b) (w 0x19342c680bc8333 0x2f600184050d3e 0x2e6a1adc0951675 0x2874399435d9002)) (q (w 0x1354567852d0c2e 0xd86001813f06e2 0xa15fc2bf0005 0xb1400142c38586) (w 0xdae1b58002858b 0xa1b4c3690005 0x1784001411d823a 0x50e0a1800286ef))) (q (q (w 0xa0a0c1410005 0xd24001413f827e 0xd161a280028693 0xa09dc13b0005) (w 0xd340014137826e 0xd461a88002869b 0xa1a7c34f0005 0xd54001437186e2)) (q (w 0x846198821086ab 0xae215ec3310579 0xcc410642b98662 0xb2e1658002841b) (w 0xa109c2130005 0xb340014135826a 0xb261648002859b 0xa1a1c3430005)))) (q (q (q (w 0xdb4001436f86de 0xd1e1a3800286db 0xa1bdc33111b1 0x247c00141898312) (w 0xe2633a8002870f 0xa1c5c5250005 0x100400143958f6a 0x6ae0d58002872f)) (q (w 0xa1cccb290005 0x70400141bf837e 0xe7e19883f88383 0xa0e4c1c90005) (w 0xcc451341d583aa 0x7760ee80028747 0xa1d2c4eb0005 0x272c00143a9979e))) (q (q (w 0xf0e2d480028767 0xa1e2c5c70005 0x7c400143c9941a 0xf365da800283e3) (w 0xa1e7cb8b0005 0x324c00143d38f56 0x7ee0fd800287b7 0xa102c2050005)) (q (w 0xcc43674207840e 0xf7e1988c4487bb 0xa10ac2150005 0x372c00143e98bd2) (w 0xfc6324800287db 0xa10ec21d0005 0x894001421f843e 0xfd63d48002844b)))))) (q (q (q (q (q (w 0xa1fccd390005 0x2b640014227844e 0x8a6114800287f7 0xa116c22d0005) (w 0x1f8c00144019c2a 0x10263958002880f 0xa120c2410005 0x350c0014247848e)) (q (w 0x103637380028817 0xa208c9c90005 0x96c001424d849a 0x10661988e9084b7) (w 0xa131c2630005 0x9ac001426584ca 0x1b6036800284d7 0xa20ec5030005))) (q (q (w 0x3aac001426d84da 0x109e5678002883f 0xa13dc27b0005 0x35fc001442d9026) (w 0x105620a8002886b 0xa228cab90005 0x29d400144539036 0xa26144800288bb)) (q (w 0x2272127c24f0005 0xa3400144618662 0xb60168002851b 0xa01ac0350005) (w 0xa4400144639336 0xa4e14980028523 0xa14bc2970005 0x76400141e783ce)))) (q (q (q (w 0x196032800283b3 0xa150c2a10005 0x1f6c00141a7834e 0x11ce71e800288cb) (w 0xa23ac65d0005 0xcc449b44798a86 0xaa615480028907 0xa243c33113d9)) (q (w 0x14d400144899216 0x6a60d480028917 0x8ca0abc1570005 0x235400142338662) (w 0x3d619880f48007 0x16a0a8c33102a1 0xcc408b405b8662 0x1461988050822f))) (q (q (w 0x1cf20cdc19b001d 0x66a186c7e1061a 0xe962318331874a 0x2774586812700f6) (w 0x14e029839e891b 0x185c5ce862b0d1d 0xdc4213852d11c2 0x41c039448f827e)) (q (w 0x7dc323848e8927 0xddc2408414892b 0x260c3ef4499852e 0x126e03981070fca) (w 0x5464ee810702a1 0x216c43488771d62 0x214224ec7e10f4a 0x21143c988ed02a2))))) (q (q (q (q (w 0x293c24d87d71092 0x9ac088809d093a 0x4d40fe864703ee 0x5941414151892a) (w 0x209407a89dc84d7 0x1efc24988490f26 0xe9207ac64702a2 0x24c3bf813f013a)) (q (w 0x322428386c5091a 0x54424687d682a3 0xd420a8c0f50c8e 0x5443df8a9f1332) (w 0x123c1d940f581ea 0xa0e6cb831c82a3 0x1a9426385951102 0x54419d832b0082))) (q (q (w 0xc760fb80f50c8e 0x190426584170ea1 0x1b543e789450b76 0x211447688511a5e) (w 0x276c18e884d1092 0x191c07a8151085e 0x3b1a0a8c1fd03ee 0x23b445b8cbd073a)) (q (w 0x3d419d831d1092 0x41c035415182a2 0x273409f83b7173e 0x7dc19d81350656) (w 0xbf20a8c15101ea 0xb9c1aa431d8636 0x3d419d8151027e 0xc44030830e81eb)))) (q (q (q (w 0xd5c1f3837f0a0a 0x205c1a785bd0362 0x50442588871206 0xb414b821708e6) (w 0x4d40fe82630b1a 0xb9e09a87e682a3 0xc3a20bc217000e 0x4fc20b442b8856)) (q (w 0x316c42444178b1a 0x105c412858d1096 0x3d413181f702a2 0xbac0a0835482a3) (w 0x105e049802d08e6 0x85c091835b1bd1 0x209462d884a86b7 0x1634131835b1092))) (q (q (w 0x7dc07a8151082e 0xd5c0f2858c82a3 0x98c213834f0d4a 0x7f420b435b827e) (w 0x155c62d80f3139a 0x98c1ad82a70596 0x544195813f13b6 0x3aa07ac1f701ea)) (q (w 0x9f2075c2ad08fa 0x23b41bf41518266 0x9f62638bae83ef 0x103c0998d150a01) (w 0x4741b585290c12 0x28e41d642ad826a 0x9f41adc09d059e 0x120423d81f70222))))))))) (q (q (q (q (q (q (q (q (w 0xd3c20a835708ce 0x4743978647026a 0x240c0794415827e 0x29043a340f39096) (w 0x119c13e87d7104a 0x8a41358151173e 0xd241a1864706ee 0x3d408e8135082a)) (q (w 0xd5c688827a82a3 0x2fa13dc34d06aa 0x4c40f68153029a 0x38c140801314ee) (w 0x90421684631cda 0x122c3eb40bf88f2 0xf24316840081c7 0x73c09682891c02))) (q (q (w 0xb3414085730262 0x764323827b058a 0x66a0a6c15101ea 0x1574307419b94c2) (w 0x4b40ce80670a02 0x73c0e4826f046e 0xb3414085730262 0x534323827b058a)) (q (w 0x53607a81d902a2 0x25412380bf0511 0x22dc09f808f03d6 0x76408e80bd12be) (w 0xedc03540bf81ea 0x41c04c89cd173e 0x22dc195813f011e 0x53419d80bf12be)))) (q (q (q (w 0x86c206406b81ea 0x353442540bf823a 0x38402683e71092 0xf6c00981331a2a) (w 0x874239858d017e 0x105c088821303fa 0x53a070c093005a 0xdfc1d1807d020a)) (q (w 0x240c079874702da 0x1ec02687931096 0x163401682871ac2 0x1f40818c1080fb) (w 0x30410e835703fa 0x84c049811101c2 0x3d405f802d082e 0xe74107407d80d6))) (q (q (w 0x87403e88b7049a 0xe0203ec06b005a 0x1f413a83e1116e 0x1ac016821d06ae) (w 0xf3c3f3407d81ea 0x14a409a82ad081e 0x38420f813081c3 0xc3a079c0bf038e)) (q (w 0x29e60880a70206 0x4d43f382c90816 0x53607980bf0426 0x74415389031689) (w 0x3cc0a683550262 0x279c1a7414d817e 0x9d475481330786 0x1a920a6c58d029a))))) (q (q (q (q (w 0x2e7c079846708de 0xcac04783e10aae 0x5344ed895f116e 0x3d405f807d0b1a) (w 0xd5c1a6406b80d6 0x1ae09f806a80fb 0xa3a047c2c3009d 0x22fa05fc09d125a)) (q (w 0x11141d784c713d6 0x19b41b882a1013a 0x3cc758823c81e7 0xdc4135822881e7) (w 0x6d207ac8b70526 0xe0c3a381b104ea 0x1e4c47687cf0832 0x3cc3eb884d108a))) (q (q (w 0xa8a079c64701ea 0x1d143a4874308ee 0x9ac6c687370e7a 0xa84114845f025a) (w 0x9f2096c45b06e2 0x1124022844d1382 0x20fc3f0882f071a 0x1ac09687a510b6)) (q (w 0x4b60bd80f30c8e 0x67c01382e11319 0x1f5c0fb8021071a 0x1b5407a80279092) (w 0x329474b85bd0baa 0x2134412884b106a 0x1ac0fe811d025a 0xd42079c0f30c8e)))) (q (q (q (w 0x3ce07980f586e2 0x4b626382e90659 0x1ac0798647093a 0x16542cd8282829b) (w 0x10419585d1098e 0x53419d89db0d4a 0xcc20a7c0f3023a 0x118c1aa8197013a)) (q (w 0x1b40f14151872e 0x213447687cf0e8e 0x93c0a8811d029e 0x532036c64700d6) (w 0x474737414d82f6 0x19c433c414f83fa 0x3a9c18a86610982 0xa9c0838a1316a2))) (q (q (w 0x53c1a8835506ae 0x21243c9882510a2 0x1b40a687d7109a 0x25a036c06b01e6) (w 0x5ac03d8445098e 0x25e036812700d6 0x1b4093866d0211 0x4b40b94097812e)) (q (w 0x1b4093806b012e 0x27ac457816e812f 0x25c19d84c7020e 0x1f4a04bc06d024e) (w 0x3ce3ee87d500be 0x752084c6031281 0x233c136414d9276 0x133a0ccc0970332)))))) (q (q (q (q (q (w 0x134434e87cb07d6 0x166c2dd80a900aa 0x116c084831b01fa 0x14a02ac01d08be) (w 0x250407e8055050a 0x5a40b587bf003a 0x25c0b983090606 0x7603681270332)) (q (w 0x14e4118ee3107d 0x1563268471029a 0x23fa00ec17b0039 0x23b41d783831ac6) (w 0x49c0b5807b088a 0x74426806d1092 0xdc25e8ecc812f 0x9ac6548445128a))) (q (q (w 0xfb41ce8215007e 0x5c44af88b711da 0x2124426806d012e 0x9c1194037803a) (w 0xe0c1c686d5050a 0x329401088ed033e 0x212442687d71096 0x772010c825106a)) (q (w 0x5ac2bf807b0362 0x49c010814d0aaa 0x8642688871092 0xd3432682c51951) (w 0x4740a68251083a 0x329405a811e804f 0xdc404a80271096 0x49c33688b707da)))) (q (q (q (w 0x20d43c988451092 0x2d400f4027904a 0x8401388510306 0x221c41a8037104a) (w 0x213442488450f26 0x1ac0368127003a 0x5b4083830c803b 0x8603d839d003f)) (q (w 0x6fc0ea402786ae 0x49c3ba4037829a 0x25e01a83fa80db 0xa054cdd51121) (w 0x10440564109854e 0x2b608e89470bca 0x1f9208fc48b0fa9 0x2b408f87310916))) (q (q (w 0x1cc43f240ad83b2 0x1ac056801c823f 0xe6c45b40ad81c6 0x38e08e801d015a) (w 0xa2201bc64d006d 0x7ac0ea809507f6 0xdc05688b70442 0x74035811d01c6)) (q (w 0x2b618d823c806f 0x217c04e82cf0f2d 0x7432383710526 0xb843d683dc81c7) (w 0x76c333856b0c72 0x5ce3098c110b26 0x25044c78275046a 0x740c1c1d90636))))) (q (q (q (q (w 0x1a820ccc03701c6 0x134426c887d185a 0x27a422c85d909a6 0x1f543f2873d03ae) (w 0x6643be87d90fbe 0xdc071801d0132 0x2fc113419980d6 0x25044c7827506ae)) (q (w 0x30b452641998332 0x134c2688a8709b2 0x1cf44f4850d08b2 0x1df43ec87d50fca) (w 0x38c00e80990332 0x5cc154419980d6 0x25041b28275017e 0x1f5c0ec81f711da))) (q (q (w 0xdc071819910a2 0x7404c88b7003a 0x2b605687d481c7 0x5ce08384c70bf5) (w 0xfbc2248ab30a71 0x1f7c3e988eb089a 0x2b423481730efa 0xdc071806b04fa)) (q (w 0x1af45858a4c815b 0x20f4421898f0aae 0x208c3c788371076 0x1b0410641738faa) (w 0xe3435e8d270462 0x1f4c3f2863901e6 0x5cc0c187d90fbe 0x38c03580ad003a)))) (q (q (q (w 0xaf445d40f3806e 0x293436680fd036e 0x263c35e887d00b6 0x20dc41d88430636) (w 0x45a02dc8230f1e 0x1124226819f048a 0x21b4439883307de 0x8d439887ad10c6)) (q (w 0x16c18d8941131e 0x16c08f87d480b7 0x38c03580ad01e6 0x244474b405b806e) (w 0xe3413a8235073e 0x32940cf8941008a 0x20d4412884b03ee 0x74035805b0fae))) (q (q (w 0x57200ec03701c6 0x15140b189fd108a 0xedc1f789eb16fa 0x276c1958abb139a) (w 0xdc071801d0676 0xb4026401d80d6 0xdc25581d4806f 0x99c1f6822480b7)) (q (w 0x2b6326801d005a 0x7540a6893f08f1 0x1ac326805b015a 0x16e00e858d003a) (w 0x302c1f6810910a1 0x20d442589030962 0x16c01680371092 0x98a01bc01d00d6))))))) (q (q (q (q (q (q (w 0x131c2d140ad96b6 0x98c181831701c7 0x98c71080ad16ee 0xcac62d89cc815b) (w 0x2b613180ad13b6 0x23e2079c78b01c5 0x14c426c82af08da 0xe34226819f0876)) (q (w 0x3cc1f784a30892 0x643a58ba3174a 0xcfc45b804d067e 0x16c00e806b015a) (w 0x2d4412405b806e 0x21244228793106a 0x1634035803700b6 0xdbc0fd401d803a))) (q (q (w 0xdb430440378026 0xeb202dc40d06d2 0x1474074406b859e 0x1cbc1ad8498815b) (w 0x2b404980bd02a2 0x18b411140ad803a 0x17cc0d340bd8792 0xc40988281051a)) (q (w 0x118c42e80bd0512 0x7408e8479048e 0x2f609a84988063 0x1cbc05e863106a9) (w 0xe92074c6470062 0x3a4282806780ce 0x2f41cb8355032e 0x3a632380310e5e)))) (q (q (q (w 0x2ebc25e85230a91 0xc40028b9f08ce 0x191c074801d015a 0x3ce58687b881d3) (w 0xdfa07ec343009d 0x20f2084c917022a 0x45641d8843077a 0x358208bc13d1c89)) (q (w 0x47e3098c1103de 0x82a08ac115107d 0x42204ec09d125a 0x5ce03a815d86ae) (w 0x47405f8403183d 0x7c443c4183826a 0xd5c03d801e8333 0x60c1508c1f0e2a))) (q (q (w 0x47409a80e9017e 0x1a2a00fc647003a 0x1ac242842513ce 0x4f45f98c1f0886) (w 0x4d4074801f04ea 0x191c00e811d0caa 0xa840b98296803f 0x5ce16283da80d7)) (q (w 0x235c135807b01e5 0x182400e806b003e 0x1ae109864702e6 0x5940798941060d) (w 0x182400f806b04ea 0x7e109864702e6 0xa841ab8021183d 0x3a408e81350c8e))))) (q (q (q (q (w 0x9d44a0801a80d7 0x7403580bf01e7 0x120c0228dd680d7 0x3582022c107197a) (w 0x2c34022807b0362 0x1f540cc87e4808b 0x7f4323849d008a 0x3a40358413003e)) (q (w 0x740798135023a 0x4cc022801a803f 0x5cc3048133189a 0x7c109811d01d2) (w 0x6a022c647003a 0x47c03d806b961a 0x279c11440bf803a 0x11405f82750266))) (q (q (w 0x191c08e8213003e 0x1161278150803f 0xd5c00e898f0035 0x1f8200fc01f06a2) (w 0x7943f040bf8212 0x4c2074c7df0fca 0x6a079c1f303da 0x7c00e812713ba)) (q (w 0x4261b8834c803f 0x77208fc137039d 0x5a2014c0290056 0xc2015ced1067a) (w 0x752018c647027e 0x91c022862f127e 0x191c018811d08f2 0x7c04c81e8808b)))) (q (q (q (w 0x2741fd4099803a 0x7470f8099051a 0x266022811d003e 0xd3204ec1650861) (w 0xa9c1888d7b1252 0x7740d88301197a 0x49c08e816f00f6 0x46c04e4151820e)) (q (w 0x52c1b6820518a6 0x54204ec17106d2 0xa401a833b02e2 0x11404c814d07f6) (w 0xdd2018c01f0062 0x5c439d4035826e 0x7c01880ad008b 0x11204cc647003a))) (q (q (w 0x7c00e8099027e 0xec443640318062 0x5c419281e88133 0x177c25e855e815b) (w 0xcec0838ef916f2 0xa5c135860882a3 0xc40a841738426 0x219a00fc01d003e)) (q (w 0x4540548a670132 0x2660fe83508063 0x376c64f829d0f5d 0x5466c58cb11932) (w 0x32520c1c11d0211 0x1c3409383691356 0x60c146821b015a 0x11cc112834d0496)))))) (q (q (q (q (q (w 0x1634326826504ce 0x47400f801d005e 0x11cc326893e8307 0xbc23c8247080e) (w 0xbe08e801f003a 0x19342c64199827e 0x60c00f8199029a 0x24c4187402f805e)) (q (w 0x16c0d3810300c2 0x11cc10e8357003a 0x16e00f802d0126 0x60e0b6807b1ac1) (w 0x16e00e896300b5 0x67422881b51aa5 0xa2c0f081890206 0xdfc1c0831104ea))) (q (q (w 0xb41ab836906da 0x7c016821d04c6 0xbc00e805b008a 0xdac075803680b7) (w 0x4f4308403786ce 0xa5c01b810f1c36 0x87423983551472 0x7400f802d0126)) (q (w 0x4d408b8c1e806f 0x3ae66f801f005a 0x3aa4087c3c306a9 0x3ac10d83a70c26) (w 0xbc02d801f006e 0x1a1433b8624806f 0x14842808549143a 0x16e09a8b9f003a)))) (q (q (q (w 0x51c3aa81e50e9d 0x45e3418c7081d7 0x195c28389351c69 0x6c407581170742) (w 0xe04188828b061e 0x11cc131801d06fe 0x2e7c14b847d0816 0x7c10e8357026a)) (q (w 0x258c39780bd00b6 0x16e0178037003a 0x16c00387e70b19 0xbc01b801f026a) (w 0x207403387e680b7 0x16c20383550592 0x16e00f802f006e 0x19e15f80fd0595))) (q (q (w 0x9d418780f10305 0x2f61bf83810622 0xbc00f80670005 0x60412640678426) (w 0x3ae1ab80bd0206 0x113c5f380b50851 0x11c40b0810509e6 0x45405484a30062)) (q (w 0x98c07580318e96 0xd3c068858d03fa 0x16340fe80a9022a 0x34401840eb803e) (w 0x3aa018c0a9022a 0xbc01b805b00ce 0x11cc13589d481d7 0x115407582a70786))))) (q (q (q (q (w 0x4d4033858d0152 0xbc01b81fd0426 0x19e02d801f04c6 0x40c1e240a981ea) (w 0x5940be83c281d7 0x254048847281eb 0x275407a80eb04d2 0xd54153880508aa)) (q (w 0x16c03384070152 0x7c131802f006e 0x19e773810e80b7 0x18241ab81030179) (w 0x24610983db069e 0x1c6429783350d11 0xa041a183c30c22 0x2b43e48091057e))) (q (q (w 0x7c00e805b0b1a 0xe1c18740918426 0x4f40c08133001e 0x1f9c06e82c9014e) (w 0x84c00f858d173e 0x604608400f826a 0xd3a053c2130206 0x20f2054c0bd06ae)) (q (w 0x167c3d08867016a 0xb5440286110b9e 0x2a415382bf0502 0x7f4048800f014e) (w 0x7402d858d015a 0x3e0178037003e 0xd5c1c0827517c5 0x86c0338351006f)))) (q (q (q (w 0x16c056802f001e 0x1632007c01f003a 0x7c62785f70f32 0x3c1a38213005e) (w 0x4e4215405b803a 0xb414b80d9183e 0x4d4109802f003e 0x16c00783470692)) (q (w 0x219c25e889480cf 0x173c2fb859f13ee 0x244172868a8123 0x7f4093806700a6) (w 0x2e6c31b801f04c6 0x3c1a38213005e 0x7c2c6805b003a 0xc4452d8d6080b7))) (q (q (w 0x1ec0788067861e 0x3a048c16b02d2 0x4dc14b40a9827e 0x3c00f802d01b3) (w 0xa5c091806681bb 0x5a403d80f1026e 0x2a406e803102d6 0x3c1a481fd024e)) (q (w 0x16c017801f04c6 0x1eca018c01f0b1a 0x34c179864b0cfe 0xc143b682970c22) (w 0x19c08181230302 0x5ac0b4807b01e2 0xd2410981270f92 0xc42c680ad068e)))))))) (q (q (q (q (q (q (w 0x16e00f800f003a 0x2b41a481270121 0x7402d80a7001e 0xc600f802f0062) (w 0x42415f8345009d 0x3b9c0178031001e 0x7c2c6801d003e 0x9d4530826e80b7)) (q (w 0x3c093807d0702 0xe7401a40678062 0xb4033889f183e 0x2a4017801f001e) (w 0x72c0218430806b 0xda41b68151033a 0x5c4017801f0296 0xd34007813b026e))) (q (q (w 0xc4054803500ce 0x227c239403580b6 0x7c01a800f005a 0x5ac03d8de88087) (w 0x13e44978be680cf 0x4fc029880500aa 0x49c01a82a70086 0x163402d802f001e)) (q (w 0x1db405e4035803e 0x3b9c1a6835706d6 0xd3410d80368087 0xd4056821b0086) (w 0x7400f802f0062 0xb2414081ce803b 0xc401a801d057e 0x3582007c00f003e)))) (q (q (q (w 0x3a200ec1491a22 0x18241ed801f931e 0x3c1098021003a 0xbe1a78357048e) (w 0x276c21381e50d49 0x3dc1a78357005e 0x74126402f848e 0xd5c010838104ea)) (q (w 0x23ac238880c803b 0xd3a010c5f91132 0x22b4010401d803a 0xbc00e88b7073a) (w 0xd5c00f401d801e 0xd5c0ae801e805f 0x1d4123834f0063 0xf41244035803a))) (q (q (w 0x148c0d3847d01ae 0x1140b8851f001e 0x91c09a801d006a 0xd60388296803b) (w 0x3c0ef800f003a 0xe0403d82b6803b 0xda40b94037961a 0x743df8037116e)) (q (w 0xa5c1a783570252 0x263c05f4037801e 0x91c1a78357003e 0xec43a7401f806e) (w 0x5cc6018edb0eaa 0x7c001817906d2 0x7409a834f0fce 0xd641bf401f848e))))) (q (q (q (q (w 0xde1a7801d06ae 0xc201ec3f30781 0x7c01b8075048e 0x1d0c0af87448063) (w 0xd3a01bc75507ca 0x39fc55a40318062 0xc352804103ca 0x91c4ed895f01ce)) (q (w 0x2de401b404382e2 0xc6c2ac837d097a 0x7f41ab896302f2 0x1d41a78003048e) (w 0x7c018833b0086 0xd5400781df003a 0x7e01a800e803b 0x7c161811d01f9))) (q (q (w 0x1f5a018c213003a 0xf9c24d40358fe6 0x3ac201bc3cf01ee 0x3a942c9843f025a) (w 0xd401b8021075e 0x6a021c11d03fa 0x52401880430ade 0x7c10982c30c12)) (q (w 0x3c00e82a70686 0xd0c109835c803f 0xd0c109808f023a 0xdc3f34031823a) (w 0x6a01bc03500d2 0x7c018803705c6 0xd0c09a81fd054e 0x11200fc11d003a)))) (q (q (q (w 0x46c218403192c6 0x79c2838ab4806f 0x5c44ed86a50082 0x7c171833a8087) (w 0x3c0ef801d054e 0x1161b88240803f 0x44c090848d00c5 0x90c152820501e6)) (q (w 0xe74146858b0356 0x354120847900f6 0x4c2029c42d01b6 0x4c12180558b16) (w 0xa3421684630482 0x16e007801f008a 0x28402d81650385 0x10b4003804500a6))) (q (q (w 0x740078479037e 0x9c1d24045803e 0x15ca013c01f06a2 0xd42029c45308c6) (w 0x7c00e8053005e 0x594736402f808a 0x5240e182d11bd2 0x3c013802f034a)) (q (w 0x4a013c01f003a 0xd44231842d06da 0x36c01b402f803e 0x3cc168816501aa) (w 0xbc0d281c303a6 0x74007802702e2 0x7600781df003e 0x18442c283ff1c35)))))) (q (q (q (q (w 0x161419c401f8c26 0xd3c00f813d088a 0x3c285860907b6 0xb0c109801d023a) (w 0x142c3048071052e 0x9e109801d001e 0x1822017c11d05cd 0x3c109850b06d2)) (q (w 0x203c3e94037803a 0xdc1a740458fca 0x210c0718850806f 0x1a62d081fe80b7) (w 0x1d6083831b0545 0x4a403a88790fa9 0xb0c34382970b9e 0x142c070860906be))) (q (q (w 0x84c0fe801d001e 0xdc1a18027023a 0xa9c171804480eb 0x142c30482c3005e) (w 0xdc109800f003a 0x9e08e802700ea 0x142c14b84750c11 0x2b445b83e1045e)) (q (w 0x740078213004e 0xbe0298354804f 0x15ca01bc02706a9 0x8ec1a88463035a) (w 0x9c007801d006e 0x36200ec00f03be 0x74013c00f00e2 0xae01580f8806f)))) (q (q (q (w 0x1dd400e8037024e 0x47400e8127006e 0x12f415d81f880a7 0x4fc083817b0b0e) (w 0x2d5476d4075824e 0x15345bc85071806 0x5ec0bc84bd029e 0x1d409f81070b0e)) (q (w 0x14c0b8833b004e 0x9e08e801d024e 0x4a403882b31da1 0x49c0078141052e) (w 0x1a2029c027003a 0x4dc11582970252 0x3c2858609001e 0x4741f180270426))) (w 0x69803a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16980000922),(4,450386354170494990),(7,15436628014),(9,98967590600851),(11,657604719695413264),(13,15100985398),(14,106664842969134),(15,76171219020334486301155504),(16,1008926175513174086),(19,8855310953775329337390),(20,129201811284014),(21,72543629778630223346270234),(22,13893034119),(23,9334872249898978459763),(24,1053966021755944993),(26,123157516910642),(27,932351787708801070),(28,309519165997589798962478874658),(30,122407687195038582313205766),(32,16107044897),(33,5111761502069503364944283342626849),(34,76170960693846114755829814),(35,279804675381667571473770954758),(37,9335137998009510289455),(38,126456119214177),(39,76473413581726354863652979),(40,4206321549807121072150),(41,66195846780350694764691488),(42,1040456320304889902),(44,2150158271073016068084368297574414),(45,623989487689069003502730362912),(46,94018043199622),(47,4243233078744281899050),(48,14161666199),(49,119309226369078),(50,581901641973919711972111237166),(51,765703199205359642),(52,9334926299691777679406),(53,123707272200206),(54,70730204155713533284081696),(57,120403033063446),(59,932293505068564502),(60,1035934573768998936),(63,9335137998014544208066),(73,14698537099),(74,79724190687278),(75,1058470717404930094),(76,12617728043),(77,1925315),(78,4604574974865019169052754880872481),(79,648596970684858415),(81,927820147581829167),(85,307043285808352090816887857186),(86,1085491218273910817),(87,4697825302),(89,139103321653281),(90,4243215062696504975394),(92,37222704557682281503701266400101351457),(93,72542227618888097842954287),(97,7637843837314480750634),(104,6107553811),(111,55314923963861595010187296),(113,4243201550248355053600),(114,539807447921874420545266802803),(118,37783212016544001772953634),(119,56826155070414719626133644),(125,1080963976328511511),(128,128657894252640),(136,986382336437338246),(140,309515234700982517363571286022),(142,15771983918),(143,873795096142897198),(146,123708078497825),(148,127004801294382),(155,1269907),(157,1269899),(159,1794203),(160,14698111123),(161,14698111115),(162,481941791085027342),(163,1013430325701976209),(166,8670987648019868114990),(170,1139537164662259728),(171,16980041875),(172,76472638611294281295667315),(173,606658629444603825720178917516),(187,123708950970510),(191,20605366676720917908702815054700265506),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(205,6641602579132921937946),(206,873791246241448070),(208,873797843311214726),(211,15101288658),(212,129204831494259),(215,409868802474598422),(224,9335106441476708581423),(226,10847144912192706764806),(228,873801693615439918),(230,1008920128266493985),(231,7158129427602614665262),(238,129203757498414),(239,1892466),(240,810744701494034478),(242,563013182924087356),(245,1085460978416599086),(256,264949393471234821048244518918),(257,72541895577494771071025199),(259,8080547699380926505006),(260,63227824873528),(264,1342130966025822218),(267,1080990366688133217),(268,8855491124144945102947),(271,57128497300358411217584175),(278,1053940179675463727),(279,1040428280677720110),(285,1085494515199189038),(287,1053956123802296367),(301,1053945678844493871),(312,1040445324785672238),(313,15503745078),(328,15772180526),(330,1085496714423746606),(331,873792345753042990),(332,30242472492544142431416841398645358646),(335,131953543487632),(344,72544035498868365467181078),(348,1378131176279400466),(349,139103322177569),(351,12282405043),(352,5963280979563838061115823297224710),(355,1008906378196467737),(361,2535581007550024119649624467505186),(362,7718346802),(363,9298240006267967594703),(365,139104396034253),(366,8671010166567828209811),(367,8670956116771672834163),(373,8486511180838037700742),(374,3691298838),(375,1472695771055865862),(376,9335110974217756729478),(379,62129655578671),(380,819698566112337952),(385,113257281790049),(388,1080992568463442026),(389,9335106470618532085967),(398,3691397142),(399,1787947744971800582),(400,16106512419),(403,2535578530763325079249585648762914),(405,126458870415393),(409,39880531579138626599483461024092536864),(411,1080984320984793200),(413,12214255649),(416,37480722140566484148412450),(419,12684976283),(421,247613398103517349160107237410),(422,12617924778),(425,76170591596775124488339488),(426,11946770586),(432,139102919442603),(433,8265069148673967251488),(435,1139534415481421978),(436,1548469),(437,16980091061),(440,2072765),(441,1080987614889164912),(444,7584129072),(445,10402971738),(450,139103322202145),(452,120410080436338),(453,1139534965237260402),(454,50033080926219),(458,6973688968326947758134),(460,12617859219),(468,14765744338),(469,1008886590141939745),(470,116561924391106),(472,563013182521303119),(473,16980336810),(479,12027736546106405347334),(480,1823976541990764550),(481,100617327837352),(483,8671010166567827783815),(485,1035941727306318018),(486,12617703571),(487,120410080772243),(489,138554573152451),(491,512550097706054259509973172256),(493,139100369076378),(494,37480390031616413851254818),(495,8043185754948442865670),(496,132503030603822),(500,132506923147409),(502,123155705282656),(504,1139511322314227851),(506,120410080370803),(507,12175256455500821782538),(508,113260100632654),(516,846776797584769139),(520,139104060088490),(524,282284484801071862511349022752),(529,43433863675930),(532,1393953121746632990587091135090559083788517382),(534,819748601005752435),(537,4169414546461900931086),(538,132506923581613),(539,3691274262),(543,1135030259118047288),(544,63228026224662),(553,1139510772894089331),(558,16980541660),(560,16322417255883433553510406),(562,84666489430049),(565,986341650613927958),(569,873798945037435014),(575,9335137995265295319234),(579,513441147537186848),(580,8670843516337574330502),(585,120403033251872),(595,2150183033501095941553142800908315),(596,7718191139),(600,68727195058267),(610,50029926727699),(615,1747451636638908488),(620,1837523629186318408),(622,8265073670418691309601),(624,58830448975883),(627,563013732679770189),(635,9335115471219240435867),(636,63228026109978),(645,132506654679086),(655,1013430326574817395),(659,121510733349058),(664,1751918947952836614),(665,50033282637835),(677,1135026960583114802),(681,1013373144184438817),(684,7718240311),(688,111611974123661),(707,63227824627734),(708,113262784274447),(710,1499250),(712,1058466322847637536),(715,63778587426889),(725,37783101318067909449646114),(740,8265123192968470331414),(751,123708078497937),(755,9335137998015014060238),(762,255045873156951779398740230154),(764,981884782043136070),(767,307043588298061411508531429408),(770,4169414564054959407136),(773,120410080870554),(781,34231312599528916117567998507539152928),(788,119856968925274),(799,563008783401001039),(803,15436529779),(806,15436898419),(809,7969898747490334834833),(833,1013431426891710658),(840,14942425704640249831496),(844,14315123789751604543522),(846,1751930493898776586),(850,138553498501153),(859,3186983),(861,3186987),(862,15053106169082507026464),(863,123702776389665),(866,120960977100914),(867,3186995),(878,3689565013364829323278),(885,14630469665),(893,1139543209493766259),(895,1135039055345377392),(902,15101083801),(903,1080944184179867760),(906,1139534413803233425),(911,1139540460714754163),(914,1053922586415644778),(919,15705358563),(920,68725987041312),(933,14630674533),(936,30226687643573136355033104),(944,5534662808035803062311),(948,7637438494102201303062),(959,819735405792378934),(964,72540862289556782375501838),(970,1008886590141939808),(984,8670956122272788218050),(985,72846082657523057020125360),(987,13825064993),(991,1080987069697146934),(992,6107168787),(996,1139543211977056371),(1021,626468390340871112955428175987),(1038,986399379404505203),(1052,1139543212646924320),(1056,139102986346610),(1059,1040451924339015834),(1066,450385803542265873),(1068,15089887040847741313058),(1071,139102516641906),(1072,8634112174264918368306),(1077,252563344724350982228952563718),(1082,3154403342),(1086,8389042208),(1089,517973337956999210),(1093,76171182131329593450250374),(1097,37480906774665699647037472),(1098,63779258556504),(1100,123159932780633),(1101,14315123789751940145186),(1103,13892804747),(1104,120960977592459),(1106,56628607377455),(1107,9335137992516180656288),(1108,62126165450784),(1114,309515236545922659105659748386),(1115,15033565217),(1116,1013429775945646113),(1120,517976086736068646),(1121,1135039612953878729),(1122,309519770128440199103352733756),(1128,131956428636193),(1129,1139543212648317130),(1141,123157516853302),(1142,123157516910649),(1147,126457260597382),(1148,481935743771099215),(1152,247615513981974117185715658758),(1153,8634112177563386011744),(1156,1058466322848079904),(1161,16980385952),(1165,1139534415280013506),(1168,2028471242300489109506482273075206),(1175,68727194927154),(1178,68727195009084),(1180,111608148492379),(1184,3691380768),(1187,1139543212648317098),(1199,15033630753),(1201,15101288481),(1203,132506990731465),(1209,14905419600110645796898),(1210,1135020363647705166),(1211,139103322202328),(1214,15033983009),(1218,123709823819987),(1219,1139543212646916128),(1222,29922832695026112912244742),(1228,12684025888),(1231,819754099772031030),(1234,819734300642893839),(1244,9335137998006355951648),(1247,76472860107349846261448720),(1249,1080963973643624480),(1254,123159127375905),(1257,113812741644303),(1261,128657893703713),(1262,3691249690),(1267,12683968544),(1268,563003285842886688),(1271,62129319985222),(1281,13893189767),(1285,247613398214215838445227622410),(1288,7718092819),(1302,15100805209),(1308,126458535731405),(1313,1135039612953886924),(1320,8855364958480165625888),(1332,63228093358106),(1339,120960977617043),(1346,2028466290842674116884622544617478),(1357,120960977616923),(1358,120960977551387),(1373,123159932780577),(1399,126458401513674),(1410,129207784562827),(1414,3691249678),(1416,1080977165501472815),(1417,13893156879),(1425,139104396075184),(1441,1058470171944542378),(1455,8486511180284925698087),(1459,128108541304966),(1460,126458401448070),(1463,113259361722383),(1464,43433863675926),(1470,56630151036942),(1494,65288746528713412862705809),(1507,62129655570479),(1513,1080992018774425760),(1516,517972787932479526),(1519,100065759404086),(1522,15033630809),(1531,15101288608),(1533,927841582420713487),(1538,517972787999858726),(1539,129207314800782),(1541,517972787932651570),(1559,62126433959983),(1569,927826745054322822),(1572,139104395952301),(1577,124806650757288),(1581,517976086736068687),(1587,100065759068192),(1604,6510313504),(1615,927840490828922958),(1620,1008905284121591904),(1623,12215058455),(1628,43435675926575),(1629,56630151036975),(1630,3758546982),(1631,62126433886240),(1633,1008919572671488015),(1636,126454038577185),(1639,25840670949393),(1647,8892384612299277197510),(1655,127007485730951),(1666,123709554950237),(1670,132506654941360),(1680,113812943544455),(1681,2029367053930761338907),(1698,139104597016669),(1700,139104396075057),(1725,12215058489),(1728,43433863675929),(1737,15089999657227510030370),(1742,43433863626774),(1744,6510018608),(1761,62126098341920),(1762,132506654679185),(1764,132504641413265),(1770,9298240005716868702286),(1771,113261912113209),(1778,8855446074956612452486),(1780,93469629595694),(1793,1080990368231456839),(1817,123708481208472),(1818,76170960747889306391961638),(1827,138553498501209),(1831,131956428636249),(1834,14315231909132372639788),(1845,107212048482320),(1854,7181254691),(1861,508963386433069070),(1869,517972787127246874),(1874,1053969871657287846),(1876,132503030833198),(1880,131953610063929),(1883,8855364980471941685280),(1885,1080977167783157775),(1893,1053942375476756512),(1896,927841588460388378),(1897,16173498393),(1900,50033282621514),(1907,139103321907373),(1916,1179681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a4022c9dd0089 0x740938053006e 0x8bc14b4037823a 0x2b445b813707c2) (w 0x740078027006e 0x5ac03d803a804f 0x77a01bc16901e2 0x1022013c00f004e)) (q (w 0x4ec0d0888b06e2 0x3c138803b826e 0x1a6013801d00a7 0x1dfc0cb89990699) (w 0x740a18141004e 0x37a4019803680e3 0x3c03881290052 0xde013801d024e))) (q (q (w 0x19a038c58b03b9 0xdc0a681270b16 0x3c00e802700d2 0x9c44ee877e806f) (w 0x5040a1802b00cf 0x9c00e8127001e 0x4dc09d80668057 0x9c00e800f024e)) (q (w 0xac036801c80cf 0x66a015c03700ce 0xde09b813b0342 0x3c13881270352) (w 0x314a033c027003a 0x1a64a385e50822 0x81c036c3e11da1 0x9c015801d024e)))) (q (q (q (w 0x1a203ec06700eb 0x1540a6406988a6 0x74013806700fa 0x310c0384055801e) (w 0x1f40a6805507c2 0xac007801d00ce 0xd34153854a80ab 0x4a414a8c5306d2)) (q (w 0x5342aa806900aa 0x8ec00e806700fa 0x15600780270056 0x19e0e4836b03c1) (w 0xd341cc889f032d 0x49c229819b06d6 0x722034c00f04e2 0xac0348055003e))) (q (q (w 0x7e00e800f004e 0x9c400f8ea9006d 0x9c015801d024e 0xde03a801f801e) (w 0x49c229806d00cd 0x9c015823b003a 0x112015c01f001e 0x7c02a801d024e)) (q (w 0xfb200fc02b006e 0x9c4029817b0062 0x7c013801d001e 0xa7c04e84088057) (w 0x73c03280970052 0x4dc09d803b029a 0x9c00e800f027e 0x1c92014c02b003e))))) (q (q (q (q (w 0x4ec1bd83f91d36 0x2f4a018c127026e 0x25475288b703ea 0x4a40e78de90066) (w 0xac0148031000e 0x5c4013801d001e 0x2b445b4029803e 0xac1f0811e8057)) (q (w 0x9c00e801f0052 0x3c32c800f03be 0x5040a181a0801f 0x7e19987dc803b) (w 0xbea013cdc31385 0x562014c2ab0626 0xd041bf402b86e2 0x106c38f83570702))) (q (q (w 0x19b444185bd0b9e 0x96412980088063 0xde6a482f88067 0x6f420d85311ca9) (w 0xee13088830b7a 0x250444d869d05fd 0x375c413878b0052 0x2482014c085011a)) (q (w 0xb6449a86790842 0x2f62022c0cf08c2 0x138402281bd004a 0x165c30f816d02d6) (w 0x5ec0ba8078808b 0x9641d780c280a7 0x15603d88c113de 0x20439b87490231)))) (q (q (q (w 0x234c1a384f680cb 0x19e2f389470bca 0x6ba034c17f17b1 0x106c22383f7075e) (w 0x1b62de85b907ce 0x2634155831305f9 0x1ec18f86e900da 0x59c0468089010a)) (q (w 0x1b600781b304b2 0xe0403682390ed1 0x3c176825704b2 0x32c18e406d82ce) (w 0x348a036c16700da 0x1b40c6818f0316 0x2502036c00f13ba 0xbfa014c02904ae))) (q (q (w 0x3b2c18d807184ae 0xa44ee806d02ce 0x3512036cb0d001e 0xeb4644836b0c96) (w 0x17c42f787d7133e 0x32bc6e286110e2a 0x2439e82751a1a 0x1df4323816d10aa)) (q (w 0x1d6007806d0fb2 0x3c3ec877d0865 0x1d403ec7e100f3 0x29dc3bf407580da) (w 0x12d428388a108ce 0x23ac1d78c890bf2 0x33bc18584450fae 0x1d45fd89a500f6)))))) (q (q (q (q (q (w 0x3c03680630c8e 0x1f5c07183d680db 0x1df43368d7b0e2a 0x1d600788a90fb2) (w 0x2c32047c3c705e1 0x12a014c00f0052 0x9c007404b8e2a 0xc6c0388c66804f)) (q (w 0x1b44c3802680e3 0x2fec01b807c8123 0x244036800f0fa6 0x1e6048807880fb) (w 0x151c28383950d15 0x12c04ac7d711d6 0x1fc3ea816d195e 0x3c03c87e10bca))) (q (q (w 0x12e048807d00da 0x17944b3891b0129 0x23c3ea80750fc2 0x1f4025807b134a) (w 0x3c036809100c6 0x804130404b8c8e 0x1b66e1800e80c7 0x13141df84a905dd)) (q (w 0x8444c83d1095a 0x11c41ef40758b92 0x301c1d78a110976 0xa44ee81671626) (w 0x2c34044808500f6 0x177c0384079801e 0x1da03ec00f0eaa 0x212a03bc1071c8e)))) (q (q (q (w 0xad408c407f80e6 0x39f40398845006a 0x1ec22183e700fe 0x3c083816d0112) (w 0x2a6c4ee407780ee 0x1a0c1d68549092e 0x1de03b88c30a3e 0x214083842f00e9)) (q (w 0x131403240758112 0x1f403881870e8a 0x20403b807502ee 0x15d40b6807b0112) (w 0x1e4083804b004e 0x9e00786470052 0x1af417c887d10b1 0x1f943e987d90efa))) (q (q (w 0x1c600d87d68053 0x12c013800f0052 0x12fc25384ec8053 0x11c41ea845714d2) (w 0x16443ea850d13d2 0x1f94014842f0fb2 0x1c42d7804b004e 0x22d46444029804e)) (q (w 0x32fc17b845b0b3a 0x1f643be87d70ba2 0x6c3ef87e50fc2 0x12c00787e10052) (w 0xa646444029804e 0x6c31c87d711d6 0x9c3f280290bfa 0x6e32385750096))))) (q (q (q (q (w 0x6a013c3610765 0x2ac41540298cb2 0x32fc13f83790c0a 0x3fc02c404b9152) (w 0x5ac05a8e0300e3 0x3aec417886902da 0x19b4190804b10b6 0x12e01485af001e)) (q (w 0x1d613f83790c09 0x21a405a8e0300b1 0x108c062807510b6 0x225203bc08d16e2) (w 0x2f1c43e83830072 0x20cc588882f12ea 0xc8403b882b104e 0xa42d7800f0096))) (q (q (w 0x96c15f804e8073 0xfc3b0857c8097 0x155c4608595021a 0x20ac75b807b16de) (w 0x85c19086050866 0x196418483630606 0xfe01c800f0036 0x133c19184d10411)) (q (w 0x138400c85310d32 0x113432c8219042e 0x108c13b8279018a 0x21bc36e844902da) (w 0x1e9475d882f109a 0x3c00d803f10b6 0x1c543b240198072 0x2f1c19487431baa)))) (q (q (q (w 0x1d41bc882b10aa 0xa4190827f1152 0xfe00c8039001e 0x3c38a8d810ee5) (w 0x116022861c809f 0x1e2402786ff10ee 0x21bc32c821910d2 0x216c3d28ebb105e)) (q (w 0x6c17a8019007e 0x18a00cc039001e 0x9e444d86b7038a 0xf0435b82c08073) (w 0x21d413c89731136 0x9842da861e807f 0x9401182b91972 0xe644d80390d8e))) (q (q (w 0x8c027c21104c1 0x226c01f86bb0002 0xe2000c277018a 0x24ba011c08d10ea) (w 0x22408c80cd0196 0x188201cc16902da 0x462031c0c70192 0x9d412e40758112)) (q (w 0x3c4a38b2303fa 0x18f431d834a80ef 0x108c05a807080f3 0x218c3d683b716e2) (w 0x1934046807710da 0xf6a038c5af001e 0x97203bcc9f0786 0x9d403b829b16de))))))) (q (q (q (q (q (q (w 0x251c0338b2303fa 0x6c21a80711066 0x3c014864d0032 0x1b7403c886080cf) (w 0x140e082a705aa 0x21d40268449089a 0x162118127011a 0x20d41b8809900bd)) (q (w 0x9c002884b1092 0x1fea002c423024e 0x1f241b38521130a 0x214c42a8154804f) (w 0x18a202fc08d10ea 0x23443a80b5137e 0xf441e4071801e 0x25cc05a8cbb020a))) (q (q (w 0x215436e80710c7a 0x108c062808d10ea 0x17c3a5800f16e2 0x108c0938005004e) (w 0x94c71a4005801e 0x155c13b84e10076 0x21b443188730dba 0x108c43a80c5000a)) (q (w 0x3c2fe808d16e2 0x187c31e8200800b 0xd545ec82a7004a 0x9e401d81fd04a6) (w 0x49c06284e104ee 0x155c0b6816b0dba 0x95412b8068804b 0x197c0198c04804f)))) (q (q (q (w 0xa9c15f861f0062 0xe0c1ab86fb04b6 0x155c01280270702 0x209c3c58833105a) (w 0x6c03380051056 0xa400780190bfa 0x1b7443e8000800b 0x162000c87510a6)) (q (w 0x23443a80c5076e 0x13a00ccb710846 0x9dc44d85f50d76 0x1182018c8750dba) (w 0x159416a857d0776 0x641c680310ace 0x21d4062800110fa 0xbd40468b710846))) (q (q (w 0x1992000c5af001e 0x24bc30f84af0aee 0x15c36382610572 0x5ac36e80311136) (w 0x6601c806310fa 0x25d401c806300ea 0x441588270f16 0x19b400782f50b5e)) (q (w 0x219c01186dc8003 0x314046887510a6 0x112011cb710846 0x18e443a80190aae) (w 0x13840de84608033 0x159442b82d5180a 0x21f401180190ace 0x108c43a80c50c72))))) (q (q (q (q (w 0x1d2011c08d16e2 0x25d400c803900c6 0x8c41588270f16 0xa4002866d0002) (w 0x600d82f5001e 0x159c2b482f710b5 0x24c239822c800b 0xf3406f4023801e)) (q (w 0xd5c1a681fd032a 0xc6239800f197e 0x85c01883731099 0xce016864d160a) (w 0xee0498031066d 0x212c48180550865 0xf60028849109a 0x1dba022cee70095))) (q (q (w 0x12e3a683290bbe 0x13e439855700a9 0x21a443780270049 0x1141ab8381197e) (w 0x3ba022c3210cda 0x61403785df0176 0x3609d800d001e 0x22403287c10e89)) (q (w 0x154006803080ab 0x1ec1ab804b009e 0x215421988a9197e 0xc8410b803d008a) (w 0x3c019803b0e96 0x8642588876801b 0xf4022800d107e 0xc8410b803b0e96)))) (q (q (q (w 0x40148033001e 0x6c000802d0036 0xc63d6805a801b 0x4640b5803f0db9) (w 0x21f401c80ff020a 0x63c0c8854a8067 0x3b4c2ef87768077 0x3724009403d8eaa)) (q (w 0x5041e7821f0796 0x2d0c2218111013e 0x10d400784051212 0x652009cb05005a) (w 0xb4582894702ae 0x46400c403f8c9a 0xe44248019820a 0xc4060804d0076))) (q (q (w 0x1163a582f505d6 0xe403180190065 0xec42a803d0c72 0x4c3a5803f008a) (w 0xbd40078b05005a 0x4014864d001a 0x51c19740138036 0xbac0788017061e)) (q (w 0x5a46678193033a 0x11cc0938141003a 0x5e00780930046 0x9c15389e70699) (w 0x4040128c0b047e 0x1e4c424884b106a 0x1d2c2fe866d009a 0x12c441a4019805a)))))) (q (q (q (q (q (w 0x64018804d1206 0x290a00cc74b005a 0x2da41d085490a6e 0x6466f8b6711ee) (w 0xa4009802d002e 0x400d800f001a 0x3609f802a8003 0x282a009c3850001)) (q (w 0x112c505401789ce 0x12ec29984c10033 0x1eb4238844101a2 0x6e42188771066) (w 0x5c4009800d12bd 0x11941be400d8002 0x104476827f0027 0x4fc5fb817b0676))) (q (q (w 0x76000800f02e2 0x6cc12e823107b9 0x9fc61780258556 0x21346618035197a) (w 0xcec33682bb11da 0x9e002832102f6 0x3674068812f002d 0x10455d86390982)) (q (w 0x6c1908021139a 0x142c384bd004e 0x4a00bc33b020e 0x3c41f827f0636) (w 0x10a468284ec8027 0x34425d83d10772 0x3674093801308e2 0x3c002832102e2)))) (q (q (q (w 0x4e0838587097a 0xaac0d985ab05a5 0x32f427386670982 0x20bc4ba882305fa) (w 0x5c0098dd71622 0x1425e80270036 0x41c00e85870642 0x3c2ba80010676)) (q (w 0x6cc19388c4800b 0x10fc65e84c10996 0x1a9442288ed0ab2 0x10dc0bd85fd0aea) (w 0x345fb833b020e 0x14000817109c6 0x2a1476c4005801e 0x1d2c26083b91416))) (q (q (w 0x1104095812f0976 0x14375816f08e2 0x3c3db808d086e 0x191c000833b020e) (w 0x2d455d40058cb2 0x4e3a5832b139a 0x1240518153016d 0xfd43058007079e)) (q (w 0x2df41f38501103a 0x2340b8895f027e 0x14c0b8800f17ee 0x43db8ef9000a) (w 0x21d42a98012800f 0xedc04680070dd6 0x3c00280530f6e 0x4fc42340058002))))) (q (q (q (q (w 0x11f403080b8800f 0x5c429383ad0752 0x4e4af88b70126 0x7941ab86590085) (w 0x1c20289db0082 0x4fc00686a5000a 0x73401140178002 0x5c326864705ae)) (q (w 0x340028001027e 0x5c4b18000802f 0x4fc16e82de802f 0x5bc4e984f28037) (w 0x30bc0b18024803b 0xc6c00e8035197a 0x131c190874b04fe 0x8422083af1c9e))) (q (q (w 0xcec0838abb08e2 0x18e42738750804b 0x941e884c70982 0xcec08380210882) (w 0x2aec45b80a5085e 0x3c32c88d10e96 0x9600280170002 0x41c0b88a2d0b0d)) (q (w 0x196401280010676 0x80a013c647004b 0xfb403783f10346 0x55c02683ab09ba) (w 0x5c40078027039a 0x445b8025000a 0x18e40768894804f 0x165401386a5087e)))) (q (q (q (w 0xc843a5832b11a2 0x3c00b8001004a 0x9435f88b8804b 0x4a00bc0170002) (w 0x1c00d83fd1186 0x400b8005001a 0x4ac0dc886a800f 0xc6c00e8cbd025e)) (q (w 0x11041d783d10952 0x41c238842f0042 0x142ba800f0676 0x196400080070dd6) (w 0x194a006c647000f 0x4c3d8810b01ce 0xfb451c802305be 0x1c77c895f009a))) (q (q (w 0x4002800d039a 0x32a40728bac8027 0x11cc1b4810b01ce 0x2c141f4848905d6) (w 0x6e02683ed0c9a 0x12c415380030d49 0x6c4ed89031816 0x1341f680130dd6)) (q (w 0x1c029800d039a 0x5c77c800512be 0x24e421e40038002 0x141c29183d90dd6) (w 0x4942a8854f1c66 0x1400081710006 0x77a001c58d0003 0xc643e940058002)))))))) (q (q (q (q (q (q (w 0x2dc400740078eca 0x2dc424387d2801b 0x1a009c00f0002 0x1e6578013001a) (w 0x35ec66481bb05fd 0x14003833b195e 0x1e000858d001e 0x35ec45480fb0561)) (q (w 0x14000858d001e 0x346bd8838801b 0x3a009c0010b1a 0x1f5a00bc001090e) (w 0x42c6801708d6 0x42c68d7b195e 0xb1c3ea401b97ca 0x35ec00d80170eba))) (q (q (w 0x117200dc0010b1a 0xdc409f884102b6 0xf6422280b10ac2 0x137c62487b30d8a) (w 0x25dc1c5852115de 0x6c16d88a70e5e 0x1400380010026 0x2bc3ae401b801a)) (q (w 0x6c66f83af002e 0x32bc00680051af6 0x4003858d0026 0x1c059895e800f) (w 0x2240668118800f 0x1f940b68169096e 0x5c3be87d917be 0x35ec003800f195e)))) (q (q (q (w 0x3322003c0010b1a 0xcec0078005114a 0x42c680071af6 0x2dc4028882a800f) (w 0x2d7a006c00f0002 0x14400740138b22 0x9fc12f40178002 0x6e5af8cc3109a)) (q (w 0x368200eca51001d 0x3c00d827f0636 0x6e3df8005003a 0x1e4c47684191099) (w 0x3c0098591108a 0x280c3bf40138002 0x101404983890026 0x4e00280010036))) (q (q (w 0x3600281070019 0x1f9200dc037001d 0x1f741db801b0c36 0x343eb88eb0fa6) (w 0x4c00284e30002 0x16445018794801b 0x420283890126 0x36000858d001a)) (q (w 0x4e3eb83530fa9 0x1b43be87d9003d 0x19b4002800f0b5e 0x1f8475884868037) (w 0x136200ec00f0002 0x22a465f84571b26 0x1f944f484d309a2 0x1df43ec87d70faa))))) (q (q (q (q (w 0x7400d800f00da 0x6e000858d001a 0x261c47589b90fad 0x1cc4436401b8036) (w 0x41c00b88491076 0x34009c0050026 0x1a006c0030036 0x3600680078e1a)) (q (w 0x145af88ed1979 0x6e19d800f02f6 0x360018007001a 0x41c24980171091) (w 0x2a7200ec005002f 0x2df4211850707ce 0x3c5fd87d30a8e 0x23ac00287dd0fae))) (q (q (w 0x34843bf401f803a 0x141c362838b08fe 0x17fc2a3873d0fc2 0x23ac00f809310aa) (w 0x1df43ec87d70fba 0x1cbc000866d003a 0x36002800d001e 0x25cc25a83b50d21)) (q (w 0x1d41d4800908ce 0x151c07f850710fa 0x1f943ee88eb00e6 0x5c3be87d90fae) (w 0x26002800f001a 0x3c000831b090d 0x11fc6e4899e801b 0x141c624884110be)))) (q (q (q (w 0x224c64483710fc2 0x1f5c3ee88550e7a 0x19b4006877d0fb2 0x4c002800f0002) (w 0x163400d80030012 0x2c000c0070002 0x161c980008007 0x2003c38f0001)) (q (w 0x5400040098022 0x361c880008017 0x2007c7850001 0x2c02e40119016) (w 0x2009c0090006 0x4fc282401587a6 0x379200bc005001a 0x6e00180090016))) (q (q (w 0xfbc31f80191971 0x244c4108015102a 0x1ac095812f02e2 0x1c3c17a810702de) (w 0x4008800f1006 0x9cc001800b0012 0x5c3ff85890036 0x124425b40158002)) (q (w 0xee4505890111f2 0x10e4097844f0896 0x34408383ef02de 0x32f200cc011001e) (w 0x1ec6f481b10636 0x196440a87d10032 0x5c40180150522 0xc000870f0ffe)))))) (q (q (q (q (w 0x5600580090026 0x200a00ec09b0001 0x18141db81a70aa6 0x6c74587d10b1a) (w 0x204438787ff0b12 0x440028001002a 0x2c0018009001e 0x8600281a6803f)) (q (w 0x41c1db80470975 0x205400c80870116 0x4401088030522 0x163200cc001001e) (w 0x6c00c87d118b6 0x1ffc00f8291102a 0x400a88110e1e 0x2600180090016))) (q (q (w 0x77a00ac1eb1cd5 0x200c403897d01c6 0x3c0088001002e 0x200c0a28810801f) (w 0x1624007c017001e 0x400e88150ffe 0x1ec04180148023 0xc00080090ffe)) (q (w 0x4400780038026 0x43ff801d102a 0x1600281a7001f 0x77c6ce81270859) (w 0x204432c87d1020e 0x1440183ef16fa 0x1ffc00e88150b12 0x1600080130016)))) (q (w 0x13e44108127005d 0x142c32c81df0762 0x200c1f78b7d1022 0x3c00280030042) (w 0x1ffc004801d102a 0x3421e80010026 0xe 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h31 h32 h40 h43 h55 h59 h60 h61 h78 h79 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u107 := (R u43 Z2170 43)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4083,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,Z1886,Z2872⟩,⟨(R u15 Z308 15),Z1192,Z2109,Z3222⟩,⟨(R u43 Z528 43),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2326 u111 111) u125 125),Z3742⟩,⟨(R u78 Z814 78),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3985⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4102,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,(R u34 Z1922 34),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R Z348 u79 79),(R Z1232 u96 96),(R u98 Z2157 98),Z3328⟩,⟨Z615,(R u32 Z1406 32),Z2358,Z3816⟩,⟨(R u82 Z903 82),(R u98 Z1735 98),Z2679,Z4007⟩⟩,⟨⟨⟨Z174,Z4130,Z174,Z174⟩,(R u82 Z1109 82),(R (R Z2007 u104 104) u119 119),(R u60 Z2977 60)⟩,⟨Z406,Z1264,(R u60 (R u43 Z2226 43) 60),Z3525⟩,⟨Z663,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u40 Z2446 40),Z3905⟩,⟨Z938,Z1778,Z2736,Z4027⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4148,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u40 Z2033 40),(R u60 Z3087 60)⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),(R (R Z2274 u107 107) u124 124),Z3642⟩,⟨(R u15 Z725 15),Z1509,Z2539,Z3926⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),Z2778,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z1894,Z2898⟩,⟨(R u15 Z317 15),(R u32 Z1200 32),(R Z2116 u107 107),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u43 Z532 43),(R u123 Z1382 123),Z2330,Z3756⟩,⟨Z830,(R u34 (R u1 Z1666 1) 34),Z2630,Z3992⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4107,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1074,(R u98 Z1948 98),Z2946⟩,⟨(R Z374 u136 136),Z1236,(R u98 Z2163 98),Z3445⟩,⟨(R u15 Z630 15),(R u60 (R u32 Z1413 32) 60),Z2363,Z3847⟩,⟨(R u82 Z910 82),(R u98 Z1740 98),(R Z2695 u124 124),Z4011⟩⟩,⟨⟨⟨Z185,Z4135,Z185,Z185⟩,(R u82 Z1119 82),(R u40 Z2013 40),Z2998⟩,⟨(R u1 Z421 1),Z1273,(R u43 Z2230 43),Z3559⟩,⟨(R u78 Z702 78),Z1490,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3910⟩,⟨Z949,(R Z1793 u107 107),(R (R Z2750 u119 119) u125 125),Z4031⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1176 u95 95),(R u43 Z2065 43),(R (R (R u60 (R Z3094 u59 59) 60) u64 64) u188 188)⟩,⟨Z488,(R u82 Z1323 82),Z2285,Z3665⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u78 Z1532 78),(R u34 (R u18 Z2560 18) 34),Z3931⟩,⟨(R u82 Z997 82),Z1854,Z2783,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1048,Z1903,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨Z329,Z1212,(R u34 Z2128 34),Z3317⟩,⟨(R (R Z564 u79 79) u107 107),Z1394,Z2337,Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1692 65) 98),(R Z2643 u119 119),Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4111,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),(R u40 Z1959 40),(R u123 Z2954 123)⟩,⟨Z387,Z1247,(R u43 Z2179 43),Z3493⟩,⟨(R u15 Z634 15),Z1447,(R u78 Z2368 78),Z3866⟩,⟨Z917,(R u43 Z1751 43),Z2706,Z4017⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,(R u40 Z2019 40),(R Z3015 u124 124)⟩,⟨(R u65 Z434 65),Z1285,(R u60 Z2235 60),Z3603⟩,⟨(R u78 Z716 78),(R (R Z1497 u95 95) u125 125),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3914⟩,⟨Z961,(R u34 Z1801 34),Z2755,Z4037⟩⟩,⟨⟨⟨Z283,Z4159,Z283,Z283⟩,(R (R Z1180 u95 95) u119 119),(R u43 Z2076 43),Z3195⟩,⟨Z512,(R u82 Z1332 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3690⟩,⟨Z777,(R u78 Z1536 78),(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨(R u82 Z1007 82),Z1867,Z2794,Z4057⟩⟩⟩,⟨⟨⟨⟨Z88,Z4096,Z88,Z88⟩,Z1058,(R u34 Z1910 34),Z2921⟩,⟨Z336,Z1224,(R u98 Z2148 98),Z3323⟩,⟨Z606,(R u32 Z1400 32),(R Z2354 u14 14),Z3799⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),(R u60 Z2656 60),Z4003⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),(R (R (R Z1984 u47 47) u55 55) u167 167),(R u60 Z2966 60)⟩,⟨(R Z402 u104 104),Z1256,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3500⟩,⟨(R u78 Z651 78),Z1464,(R u78 Z2374 78),Z3899⟩,⟨Z934,(R u43 Z1764 43),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4022⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1141,(R u40 Z2026 40),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),Z2267,Z3635⟩,⟨(R u78 Z720 78),(R u32 Z1501 32),Z2511,Z3921⟩,⟨Z967,(R u98 Z1827 98),Z2762,Z4042⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4166,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1187 32),Z2089,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u43 (R u15 Z519 15) 43),Z1349,Z2320,Z3697⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1618 32),Z2604,Z3981⟩,⟨(R u82 Z1012 82),Z1875,Z2804,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4084,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,Z1887,(R u40 Z2875 40)⟩,⟨(R u15 Z309 15),(R u32 Z1196 32),(R Z2111 u107 107),Z3223⟩,⟨(R u15 Z529 15),(R u123 Z1371 123),(R Z2327 u125 125),Z3745⟩,⟨(R u78 Z816 78),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3986⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,(R u98 Z1936 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R Z352 u79 79),(R Z1233 u96 96),(R u98 Z2158 98),Z3359⟩,⟨Z616,(R u60 (R u32 Z1407 32) 60),(R u78 Z2359 78),Z3817⟩,⟨(R u82 Z906 82),(R u98 Z1736 98),Z2680,Z4008⟩⟩,⟨⟨⟨Z175,Z4132,Z175,Z175⟩,(R u82 Z1113 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u60 Z2978 60)⟩,⟨(R u1 Z411 1),Z1267,(R u43 Z2227 43),Z3546⟩,⟨Z664,Z1478,(R u40 Z2450 40),Z3906⟩,⟨Z940,Z1779,Z2745,Z4028⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4151,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1156,(R u40 Z2034 40),(R u60 Z3091 60)⟩,⟨(R u65 Z452 65),(R u82 Z1316 82),Z2276,Z3644⟩,⟨(R u15 Z726 15),(R u32 Z1513 32),Z2541,Z3927⟩,⟨(R u18 Z982 18),(R u98 Z1841 98),Z2779,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4089,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1898,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨(R u15 Z318 15),(R u32 Z1202 32),Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨Z541,(R u123 Z1383 123),Z2331,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),(R u123 Z2635 123),Z3993⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1075,(R u98 Z1950 98),Z2948⟩,⟨Z380,Z1239,Z2166,Z3488⟩,⟨(R u15 Z631 15),Z1423,(R u78 Z2364 78),Z3848⟩,⟨(R u82 Z912 82),(R u98 Z1742 98),(R Z2697 u124 124),Z4012⟩⟩,⟨⟨⟨Z186,Z4136,Z186,Z186⟩,(R u82 Z1120 82),(R u40 Z2014 40),Z3010⟩,⟨(R u1 Z423 1),Z1274,(R u60 (R u43 Z2231 43) 60),Z3560⟩,⟨(R u78 Z703 78),(R Z1494 u95 95),(R (R Z2483 u104 104) u111 111),Z3911⟩,⟨Z950,(R Z1796 u107 107),(R Z2751 u125 125),Z4033⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1177 u95 95) u119 119),(R u43 Z2067 43),(R (R (R u60 (R Z3096 u59 59) 60) u64 64) u188 188)⟩,⟨(R u78 Z497 78),(R u82 Z1325 82),Z2294,Z3668⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z1533,(R u34 (R u18 Z2561 18) 34),Z3932⟩,⟨(R u82 Z998 82),Z1855,Z2787,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,Z1904,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨Z330,Z1214,(R u34 Z2131 34),Z3318⟩,⟨Z565,(R u32 Z1395 32),Z2341,Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1694 65) 98),Z2647,Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),(R u40 Z1962 40),Z2958⟩,⟨Z396,Z1248,(R u43 Z2185 43),Z3495⟩,⟨Z638,Z1452,Z2369,Z3868⟩,⟨Z922,Z1752,Z2710,Z4018⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4141,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1130,(R u40 Z2020 40),(R Z3017 u124 124)⟩,⟨(R u65 Z437 65),Z1286,(R u60 Z2240 60),Z3613⟩,⟨(R u78 Z717 78),(R Z1498 u125 125),(R (R Z2487 u104 104) u128 128),Z3915⟩,⟨Z962,(R u34 Z1802 34),Z2756,Z4038⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4161,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1181 u95 95) u119 119),(R u43 Z2077 43),Z3196⟩,⟨(R u15 Z513 15),Z1337,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3691⟩,⟨(R u15 Z782 15),(R u78 Z1545 78),(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨(R u82 Z1008 82),Z1868,Z2795,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4097,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1063,(R u34 Z1911 34),Z2922⟩,⟨Z342,Z1227,(R u98 Z2151 98),Z3324⟩,⟨Z612,(R u60 (R u32 Z1401 32) 60),(R Z2355 u14 14),Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1730 98),(R u60 Z2664 60),Z4004⟩⟩,⟨⟨⟨Z139,Z4127,Z139,Z139⟩,(R u82 Z1103 82),Z1997,(R u60 Z2968 60)⟩,⟨(R Z403 u104 104),Z1259,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3517⟩,⟨(R u78 Z652 78),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u78 Z2375 78),Z3900⟩,⟨Z935,Z1765,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4024⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u40 Z2028 40),(R (R u123 (R Z3068 u107 107) 123) u124 124)⟩,⟨(R u65 Z446 65),(R u18 Z1299 18),(R (R Z2270 u107 107) u124 124),Z3637⟩,⟨(R u78 Z721 78),(R u32 Z1502 32),Z2513,Z3922⟩,⟨Z970,(R u98 Z1828 98),Z2767,Z4043⟩⟩,⟨⟨Z300,Z1189,Z2096,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u43 Z522 43),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨(R u32 (R u15 Z787 15) 32),(R u32 Z1623 32),Z2610,Z3982⟩,⟨Z1021,Z1877,Z2805,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4085,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,Z1892,(R u40 Z2878 40)⟩,⟨(R u15 Z314 15),(R u32 Z1197 32),(R Z2112 u107 107),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u43 (R u15 Z530 15) 43),(R u123 Z1376 123),(R (R Z2328 u111 111) u125 125),Z3746⟩,⟨(R u78 Z818 78),Z1659,(R u123 Z2628 123),Z3990⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4105,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1071,(R u98 Z1937 98),(R u123 Z2941 123)⟩,⟨Z353,(R Z1234 u96 96),(R u98 Z2160 98),Z3382⟩,⟨Z617,(R u32 Z1411 32),Z2361,Z3823⟩,⟨(R u82 Z907 82),(R u98 Z1737 98),Z2692,Z4009⟩⟩,⟨⟨⟨Z176,Z4133,Z176,Z176⟩,(R u82 Z1114 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2990⟩,⟨(R u1 Z417 1),Z1268,(R u43 Z2228 43),Z3550⟩,⟨(R Z670 u79 79),Z1479,(R u40 Z2453 40),Z3908⟩,⟨Z941,Z1782,(R (R Z2747 u119 119) u125 125),Z4029⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1158,(R u40 Z2037 40),(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188)⟩,⟨Z455,(R u82 Z1319 82),Z2281,Z3651⟩,⟨(R u15 Z729 15),(R u32 Z1515 32),(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨(R u18 Z983 18),(R Z1850 u104 104),Z2781,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4090,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,Z1900,(R (R Z2907 u119 119) u128 128)⟩,⟨(R u15 Z320 15),Z1205,(R u34 Z2119 34),(R Z3228 u125 125)⟩,⟨Z546,(R u123 Z1387 123),Z2332,Z3769⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),Z2636,Z3994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4109,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R Z1955 u104 104),(R u123 Z2952 123)⟩,⟨Z382,Z1242,(R u43 Z2172 43),Z3489⟩,⟨(R u15 Z632 15),Z1428,(R u78 Z2365 78),Z3849⟩,⟨(R u82 Z914 82),(R u98 (R Z1745 u66 66) 98),(R Z2699 u124 124),Z4015⟩⟩,⟨⟨⟨Z194,Z4137,Z194,Z194⟩,(R u82 Z1121 82),(R u40 Z2016 40),(R Z3012 u124 124)⟩,⟨(R u1 Z424 1),Z1280,(R u43 Z2232 43),Z3561⟩,⟨(R u78 Z713 78),(R (R Z1495 u95 95) u125 125),(R (R Z2484 u111 111) u128 128),Z3912⟩,⟨Z951,Z1799,(R (R Z2752 u119 119) u125 125),Z4034⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4157,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1178 u119 119),Z2070,Z3177⟩,⟨(R u78 Z498 78),(R u82 Z1328 82),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3670⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u78 Z1534 78),(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨(R u82 Z999 82),Z1860,Z2788,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1053,Z1905,Z2912⟩,⟨Z332,Z1215,(R u34 Z2134 34),Z3319⟩,⟨(R Z588 u140 140),(R u60 Z1398 60),Z2343,Z3793⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1695 65) 98),(R u60 Z2652 60),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),(R u40 Z1965 40),(R Z2963 u125 125)⟩,⟨Z400,Z1251,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3496⟩,⟨(R Z643 u14 14),Z1453,(R u78 Z2370 78),Z3895⟩,⟨Z924,(R u43 Z1754 43),Z2719,Z4020⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4142,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1132,(R u40 Z2021 40),(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u65 Z440 65),Z1288,(R u60 Z2242 60),Z3632⟩,⟨(R u78 Z718 78),(R (R Z1499 u95 95) u125 125),Z2488,Z3917⟩,⟨Z964,(R u40 (R u34 Z1810 34) 40),Z2757,Z4040⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4162,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1182,(R u43 Z2080 43),Z3197⟩,⟨(R u15 Z517 15),Z1341,Z2307,Z3692⟩,⟨(R u32 (R u15 Z783 15) 32),(R u78 Z1546 78),Z2594,Z3937⟩,⟨(R u82 Z1009 82),Z1872,Z2800,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4098,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,(R u40 (R u34 Z1916 34) 40),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z345,(R Z1229 u96 96),(R u98 Z2152 98),Z3325⟩,⟨Z613,(R u60 Z1403 60),Z2356,Z3810⟩,⟨(R u82 Z901 82),(R u98 Z1731 98),(R u60 Z2665 60),Z4005⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4128,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1107 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u60 Z2969 60)⟩,⟨(R Z404 u104 104),Z1260,Z2223,Z3521⟩,⟨(R u78 Z653 78),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2376,Z3901⟩,⟨Z936,(R u43 Z1766 43),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4025⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4146,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u40 Z2029 40),(R u60 Z3085 60)⟩,⟨(R u65 Z447 65),(R u18 Z1303 18),(R (R Z2272 u107 107) u124 124),Z3639⟩,⟨(R u78 Z722 78),(R u32 Z1504 32),Z2537,Z3923⟩,⟨(R u18 Z971 18),(R u98 Z1829 98),Z2768,Z4044⟩⟩,⟨⟨(R u15 Z302 15),(R u32 Z1190 32),Z2097,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z524 15),(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2324 u111 111),Z3704⟩,⟨(R u32 Z794 32),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3983⟩,⟨Z1023,Z1880,Z2859,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z1893,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨(R u15 Z315 15),(R u32 Z1199 32),(R Z2114 u107 107),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u43 (R u15 Z531 15) 43),Z1381,Z2329,Z3749⟩,⟨Z821,(R u34 (R u1 Z1663 1) 34),(R u123 Z2629 123),Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4106,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1072,(R u98 Z1938 98),(R u123 Z2942 123)⟩,⟨(R u40 Z363 40),Z1235,(R u98 Z2161 98),Z3385⟩,⟨Z618,(R u60 (R u32 Z1412 32) 60),(R u78 Z2362 78),Z3845⟩,⟨(R u82 Z909 82),(R u98 Z1739 98),(R Z2694 u124 124),Z4010⟩⟩,⟨⟨⟨Z184,Z4134,Z184,Z184⟩,(R u82 Z1115 82),(R (R Z2010 u111 111) u119 119),Z2997⟩,⟨(R u1 Z420 1),Z1271,(R u60 (R u43 Z2229 43) 60),Z3553⟩,⟨(R u78 Z701 78),Z1481,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3909⟩,⟨Z948,Z1791,(R (R Z2748 u119 119) u125 125),Z4030⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1167,Z2064,(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188)⟩,⟨(R u78 Z486 78),(R u82 Z1322 82),Z2283,Z3661⟩,⟨(R u15 Z735 15),(R Z1525 u14 14),(R u34 (R u18 Z2557 18) 34),Z3930⟩,⟨(R u18 Z985 18),Z1852,Z2782,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4091,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,Z1901,(R (R Z2908 u104 104) u119 119)⟩,⟨Z323,Z1211,(R u34 Z2122 34),(R Z3229 u128 128)⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1388 u95 95),Z2335,Z3771⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1689 65) 98),(R u123 Z2640 123),Z3997⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1077 18),Z1958,(R u123 Z2953 123)⟩,⟨Z384,Z1245,(R u43 Z2174 43),Z3491⟩,⟨(R u15 Z633 15),(R (R Z1446 u96 96) u124 124),Z2367,Z3854⟩,⟨(R u82 (R Z916 u66 66) 82),Z1746,Z2700,Z4016⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4138,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1126,(R u40 Z2017 40),(R Z3013 u124 124)⟩,⟨(R u1 Z426 1),Z1282,(R u60 (R u43 Z2233 43) 60),Z3602⟩,⟨(R u78 Z715 78),(R (R Z1496 u95 95) u125 125),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3913⟩,⟨Z960,(R u40 (R u34 Z1800 34) 40),Z2753,Z4036⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4158,(R u78 Z275 78),(R u78 Z275 78)⟩,(R (R Z1179 u95 95) u119 119),Z2074,Z3194⟩,⟨(R Z509 u66 66),(R u82 Z1329 82),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3689⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1535,(R u98 (R u82 Z2583 82) 98),Z3934⟩,⟨(R u82 Z1000 82),Z1866,Z2793,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4095,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1057,(R u40 (R u34 Z1906 34) 40),Z2920⟩,⟨Z333,Z1218,(R u98 Z2145 98),Z3321⟩,⟨(R Z590 u140 140),(R u32 Z1399 32),(R Z2351 u14 14),Z3794⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1720 34),(R u60 Z2655 60),Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1089 18),Z1971,Z2965⟩,⟨(R Z401 u104 104),Z1254,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3498⟩,⟨(R u78 Z650 78),Z1455,(R u78 Z2371 78),Z3898⟩,⟨Z926,(R u43 Z1763 43),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4021⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4143,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1135,(R u40 Z2025 40),(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u65 Z441 65),(R u18 Z1290 18),Z2262,Z3633⟩,⟨(R u78 Z719 78),Z1500,Z2499,Z3920⟩,⟨Z966,(R u40 (R u34 Z1811 34) 40),Z2761,Z4041⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4164,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u32 Z1184 32),Z2083,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z518 15),Z1344,Z2311,Z3696⟩,⟨(R u15 Z784 15),(R u32 Z1617 32),Z2598,Z3939⟩,⟨(R u82 Z1011 82),Z1874,Z2802,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4101,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,(R u40 (R u34 Z1917 34) 40),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R Z347 u79 79),(R Z1230 u96 96),(R u98 Z2154 98),Z3327⟩,⟨Z614,(R u60 Z1404 60),Z2357,Z3813⟩,⟨(R u82 Z902 82),(R u98 Z1732 98),Z2670,Z4006⟩⟩,⟨⟨⟨Z172,Z4129,Z172,Z172⟩,(R u82 Z1108 82),(R (R Z2006 u104 104) u111 111),Z2971⟩,⟨(R Z405 u104 104),Z1262,(R u43 Z2224 43),Z3524⟩,⟨(R u78 Z654 78),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2435,Z3902⟩,⟨Z937,Z1769,Z2732,Z4026⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4147,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u40 Z2031 40),(R u60 Z3086 60)⟩,⟨(R u65 Z449 65),(R u18 Z1305 18),(R (R Z2273 u107 107) u124 124),Z3641⟩,⟨(R u78 Z723 78),Z1507,Z2538,Z3924⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),Z2776,Z4045⟩⟩,⟨⟨(R u15 Z305 15),(R u32 Z1191 32),Z2100,Z3220⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2325 u111 111) u125 125),Z3706⟩,⟨(R u32 Z796 32),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3984⟩,⟨Z1025,Z1881,(R u40 Z2871 40),Z4080⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
