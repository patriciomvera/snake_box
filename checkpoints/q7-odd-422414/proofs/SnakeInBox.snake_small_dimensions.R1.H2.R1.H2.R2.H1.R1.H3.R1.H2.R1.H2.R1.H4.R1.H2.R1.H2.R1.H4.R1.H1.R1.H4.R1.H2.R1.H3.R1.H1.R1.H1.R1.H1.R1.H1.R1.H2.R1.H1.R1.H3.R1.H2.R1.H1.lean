import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1450033) (lf 1089988771796639890) (lf 3129438)) (node (lf 97317584773263) (lf 3825655861) (lf 136904298930377) (lf 3408215)) (node (lf 101715094446217) (lf 56630151012359) (lf 1013430876934635680) (lf 3408255)) (node (lf 56628540137479) (lf 52232104534087) (lf 132507057856689) (lf 133054732320846))) (node (node (lf 84122371432583) (lf 32439284441139) (lf 1761367) (lf 3522845)) (node (lf 10403094675) (lf 136901614182553) (lf 14698569931) (lf 3309923)) (node (lf 10404368996933625331722) (lf 5973286983) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 7046832169) (lf 62127843434569) (lf 134706483585203) (lf 133056342933606))) (node (node (lf 13624254603) (lf 1089971177462849682) (lf 118761685926086) (lf 3408183)) (node (lf 99516339658901) (lf 846779546229620890) (lf 123709890977997) (lf 3375473)) (node (lf 121508719730837) (lf 50033081294923) (lf 136905372803273) (lf 131951865233436)) (node (lf 1342104577746755594) (lf 123709085573265) (lf 136905641074869) (lf 1342104577746755594))) (node (node (lf 112711552966797) (lf 9002857885867424759956) (lf 53332287234073) (lf 3547567)) (node (lf 118209782145171) (lf 103915929829532) (lf 53332555800657) (lf 3375481)) (node (lf 6509830161) (lf 6241755211) (lf 892973) (lf 123157516910646)) (node (lf 11879686285) (lf 63228026216531) (lf 136905574121688) (lf 11879686285)))) (node (node (node (lf 9799024774) (lf 7583703081) (lf 7852499029) (lf 3260675)) (node (lf 114910844559497) (lf 66524279136281) (lf 9150593986187843240136) (lf 3211609)) (node (lf 119309428072601) (lf 127007486189767) (lf 1884387) (lf 3539327)) (node (lf 15503532199) (lf 12322848423038629232654) (lf 1085497268139327664) (lf 131955757547606))) (node (node (lf 110512261177481) (lf 11289668611578937106450) (lf 52232775720983) (lf 3309861)) (node (lf 12013723795) (lf 1116994424494424216) (lf 53332555817037) (lf 3424615)) (node (lf 120407060603019) (lf 14027399367) (lf 66528037642343) (lf 126454038577176)) (node (lf 11342766217) (lf 62128917192781) (lf 133605898215603) (lf 136355683172466))) (node (node (lf 11476885643) (lf 3825639475) (lf 118211594469526) (lf 3211577)) (node (lf 954862087250813074) (lf 4094124061) (lf 123709890928797) (lf 3482023)) (node (lf 8117414157133615939724) (lf 5302214667) (lf 1080992019110232232) (lf 1687630)) (node (lf 12550758539) (lf 132505178579089) (lf 2039929) (lf 12550758539))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 123709622509781) (lf 3260741)) (node (lf 963870386017198226) (lf 3825606689) (lf 12986944728738600517712) (lf 3473785)) (node (lf 123705863905425) (lf 14027432139) (lf 16108069068) (lf 113262180548666)) (node (lf 15906218125) (lf 12470512451469814947858) (lf 136904768684216) (lf 15906218125)))) (node (node (node (lf 9597689991) (lf 16174686381) (lf 14295916693) (lf 3449251)) (node (lf 7674638247921714299016) (lf 8120639513) (lf 52233044189211) (lf 3539291)) (node (lf 7969822190145161576596) (lf 118211393151111) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 15503646887) (lf 114363102478534) (lf 1990771) (lf 126458467762266))) (node (node (lf 1138699) (lf 133602945179827) (lf 12617996333166656897046) (lf 3162411)) (node (lf 14161436819) (lf 1414163272303001626) (lf 6241869901) (lf 3342697)) (node (lf 981870491076804746) (lf 14564335817) (lf 66528037642313) (lf 1277980)) (node (lf 15637815465) (lf 62128917192721) (lf 66528306159669) (lf 15637815465))) (node (node (lf 1155085) (lf 12685058227) (lf 53332287348809) (lf 3522875)) (node (lf 47832446984211) (lf 499765) (lf 6510338139) (lf 3391859)) (node (lf 18143888220177) (lf 113813212455051) (lf 7315480619) (lf 1884262)) (node (lf 4094009387) (lf 132506252353681) (lf 66527500640313) (lf 4094009387))) (node (node (lf 113809185431687) (lf 101717107957911) (lf 136904298930391) (lf 3211591)) (node (lf 48930482233367) (lf 175925618933792) (lf 12986944727638820388896) (lf 3375485)) (node (lf 123156108083344) (lf 14832771277) (lf 62129722695729) (lf 126456320278586)) (node (lf 11879637135) (lf 120410819158163) (lf 1794235) (lf 11879637135)))) (node (node (node (lf 13355835527) (lf 132503030833297) (lf 16443482325) (lf 3277079)) (node (lf 1204243) (lf 101717107875993) (lf 12765570287405265141786) (lf 3440993)) (node (lf 1269787) (lf 1035941177416278150) (lf 128108608413863) (lf 136349106503696)) (node (lf 3288670247) (lf 113813011087502) (lf 1666395641519816754) (lf 126458870415456))) (node (node (lf 5033517067) (lf 102816619585683) (lf 119311441748167) (lf 3162419)) (node (lf 99516071190675) (lf 12685107355) (lf 6510321693) (lf 3457387)) (node (lf 1286173) (lf 14564270217) (lf 132506789404873) (lf 117658213859356)) (node (lf 8560118009301034123400) (lf 123709085573321) (lf 13724918087124272185396) (lf 8560118009301034123400))) (node (node (lf 95118293049483) (lf 12416622741) (lf 66526426882073) (lf 3440961)) (node (lf 118207768879251) (lf 103916399599773) (lf 6376087631) (lf 3539315)) (node (lf 53328528777233) (lf 119860459298954) (lf 199018181902378) (lf 102266795671606)) (node (lf 12684992683) (lf 8855446076609772716176) (lf 1693419987324829752) (lf 12684992683))) (node (node (lf 927820697673220230) (lf 101167352135830) (lf 136903762043033) (lf 3490127)) (node (lf 119307817394327) (lf 1745101) (lf 123709823844560) (lf 3506557)) (node (lf 1482925) (lf 14832738445) (lf 1657386792527921200) (lf 117661569302606)) (node (lf 96768433111182) (lf 133605092909203) (lf 208914994790492) (lf 96768433111182))))) (node (node (node (node (lf 1138823) (lf 3288702993) (lf 1089990970819895442) (lf 3162371)) (node (lf 97316510998665) (lf 3825655849) (lf 123709622395033) (lf 3424599)) (node (lf 119307280490633) (lf 12027664488512367419398) (lf 1859683) (lf 3441023)) (node (lf 1324114368224616454) (lf 12322848423588720623686) (lf 132506789224625) (lf 136353267253326))) (node (node (lf 110511187370119) (lf 63225610018867) (lf 52232775721043) (lf 3178789)) (node (lf 12013707411) (lf 833265998702641304) (lf 14698504347) (lf 3342691)) (node (lf 102814874558611) (lf 5973352521) (lf 127558852591782) (lf 113259898847256)) (node (lf 7046897705) (lf 62128917192783) (lf 16309313747) (lf 136354877866086))) (node (node (lf 10403045515) (lf 1089973376486105234) (lf 972895731106496662) (lf 3424567)) (node (lf 117108525703317) (lf 1548349) (lf 123709890977949) (lf 3408241)) (node (lf 6936696433977169445004) (lf 5302231115) (lf 136905372803241) (lf 136349911810076)) (node (lf 12550774955) (lf 132505178595473) (lf 136355885498580) (lf 12550774955))) (node (node (lf 774704907479523466) (lf 1499191) (lf 66526963769369) (lf 3178821)) (node (lf 118209782145159) (lf 4094107697) (lf 53332555800609) (lf 3408249)) (node (lf 88521223381137) (lf 6241787981) (lf 7584194637) (lf 126456051843126)) (node (lf 15906250925) (lf 63227757748243) (lf 136905574121656) (lf 15906250925)))) (node (node (node (lf 4764852231) (lf 7583703057) (lf 14564368595) (lf 3293443)) (node (lf 114910844690577) (lf 3825639449) (lf 9150562459341049888920) (lf 3359067)) (node (lf 119309428007049) (lf 127008023060679) (lf 1982691) (lf 83572547584016)) (node (lf 100616656707719) (lf 114912858300615) (lf 132506990543024) (lf 133055269191766))) (node (node (lf 756688309946753158) (lf 11289920813158069854226) (lf 52232641470535) (lf 3326245)) (node (lf 14161207443) (lf 1531963) (lf 6510321755) (lf 3457383)) (node (lf 120409073885339) (lf 14564270279) (lf 62129454243913) (lf 131951596797976)) (node (lf 15637749927) (lf 53331750395921) (lf 1099011914909499570) (lf 15637749927))) (node (node (lf 13624369291) (lf 4094107701) (lf 1777753) (lf 3359035)) (node (lf 954862087519248530) (lf 499771) (lf 123709890863261) (lf 3506545)) (node (lf 8117414155484147122316) (lf 6107521035) (lf 1117020816129196200) (lf 1753174)) (node (lf 102266125508746) (lf 132506252353737) (lf 66528306077785) (lf 102266125508746))) (node (node (lf 9731956875) (lf 1396146674501730326) (lf 136903762043093) (lf 3293509)) (node (lf 963870386017198214) (lf 175925887434800) (lf 12986944728738600517664) (lf 3539321)) (node (lf 88521156264080) (lf 14832738507) (lf 16108069036) (lf 117660227125306)) (node (lf 8707709976289488486540) (lf 120410953392339) (lf 1121530463204868280) (lf 8707709976289488486540)))) (node (node (node (lf 13355786375) (lf 11879653521) (lf 14832836821) (lf 3482023)) (node (lf 7674638256168252850316) (lf 94300641405253634983526424) (lf 12765570287955625001034) (lf 3318163)) (node (lf 7969822186296669536392) (lf 127007486173319) (lf 1612345848116068390) (lf 102264245534736)) (node (lf 15503515783) (lf 936862535504150670) (lf 64329148555315) (lf 131956025983066))) (node (node (lf 1812062219) (lf 102816485367955) (lf 12617969311018801217558) (lf 3244331)) (node (lf 7748434236364146507923) (lf 1414163272302936090) (lf 6241869853) (lf 3359083)) (node (lf 981886983818403986) (lf 15638077641) (lf 66528037642281) (lf 100066027552796)) (node (lf 12416524425) (lf 123709085573325) (lf 7852679221) (lf 12416524425))) (node (node (lf 86321394720907) (lf 12148170901) (lf 66526963769431) (lf 3350935)) (node (lf 47832446984199) (lf 499757) (lf 6510338135) (lf 3424627)) (node (lf 2214830105) (lf 120410282221707) (lf 199018853187658) (lf 1966192)) (node (lf 7315234859) (lf 8855446076609906966728) (lf 1693419988130267224) (lf 7315234859))) (node (node (lf 13892722831) (lf 101717107859607) (lf 123709622509721) (lf 3244363)) (node (lf 84122774184073) (lf 178126521466952) (lf 123709890961617) (lf 3391869)) (node (lf 160532187676712) (lf 15906513101) (lf 62129722499121) (lf 131953878499386)) (node (lf 11476983951) (lf 133604958691475) (lf 16242131130) (lf 11476983951)))) (node (node (node (lf 11208417415) (lf 132503030800529) (lf 14832803989) (lf 3244315)) (node (lf 5570224147) (lf 136901614297257) (lf 121510733439179) (lf 3490145)) (node (lf 50031738724379) (lf 1035945575462789254) (lf 127558852821190) (lf 85772107743256)) (node (lf 3825541159) (lf 1712209) (lf 1666395641519685682) (lf 131956428636256))) (node (node (lf 9597722763) (lf 133603213631667) (lf 119311441748119) (lf 3277107)) (node (lf 117108257235091) (lf 12550824107) (lf 6241820701) (lf 3506539)) (node (lf 85837127663781805736280084) (lf 15638012041) (lf 132506789404841) (lf 119857237147676)) (node (lf 1400875) (lf 132505178595529) (lf 136905641320661) (lf 1400875))) (node (node (lf 112710479093899) (lf 16443187381) (lf 66526963769429) (lf 3473729)) (node (lf 100615582834823) (lf 103916332548268) (lf 6376054863) (lf 3309941)) (node (lf 6509830173) (lf 119860593516682) (lf 1941613) (lf 113261912113206)) (node (lf 11611234445) (lf 1728595) (lf 136905641238745) (lf 11611234445))) (node (node (lf 44533509398543) (lf 101167352037526) (lf 136904298930389) (lf 3162451)) (node (lf 101715094462601) (lf 14228750536) (lf 123709823844512) (lf 3539325)) (node (lf 12081004712) (lf 15906480269) (lf 1657386792527724592) (lf 119860592590926)) (node (lf 11812552846) (lf 133605361344659) (lf 208914994790460) (lf 11812552846))))) (node (node (node (node (lf 1204359) (lf 7583703085) (lf 1089990970954113170) (lf 3195139)) (node (lf 114910844559501) (lf 3825655833) (lf 136904298930329) (lf 3490135)) (node (lf 119309428007061) (lf 12027736550504451858438) (lf 7718363235) (lf 3473791)) (node (lf 12282306727) (lf 12322848423588720623630) (lf 132506990739664) (lf 119861129461846))) (node (node (lf 92919001391241) (lf 63225878470707) (lf 48934106587159) (lf 3195173)) (node (lf 14161191059) (lf 1116994424628740248) (lf 990912328639266970) (lf 3359079)) (node (lf 120407060603027) (lf 7047094345) (lf 127008761233574) (lf 119856968712216)) (node (lf 11879653543) (lf 53331750412305) (lf 16309313715) (lf 133057014022256))) (node (node (lf 11476787339) (lf 1089973376620322962) (lf 118761685926038) (lf 3473719)) (node (lf 117110136316053) (lf 4094124085) (lf 121510733455517) (lf 3441009)) (node (lf 8117288054694580748428) (lf 6107553867) (lf 132506789159081) (lf 1490998)) (node (lf 11611234443) (lf 132506252353741) (lf 134706416484532) (lf 11611234443))) (node (node (lf 918828891648401546) (lf 31339772796967) (lf 66526426767385) (lf 3195205)) (node (lf 819738705199775878) (lf 4094107681) (lf 53332555735073) (lf 3424633)) (node (lf 123705863938201) (lf 7315529805) (lf 7584194605) (lf 131953610063926)) (node (lf 12684992653) (lf 63228026183699) (lf 136905573990584) (lf 12684992653)))) (node (node (node (lf 2617434119) (lf 11216124826914660876304) (lf 14832804051) (lf 3350935)) (node (lf 6493974569610265067656) (lf 8120639541) (lf 1794139) (lf 3391835)) (node (lf 6789122479188201341064) (lf 118210990497927) (lf 1892455) (lf 85771570872336)) (node (lf 127005875314855) (lf 114912858267791) (lf 132506722107568) (lf 136353804124246))) (node (node (lf 900812294115631238) (lf 102816619602099) (lf 52232641470487) (lf 3162407)) (node (lf 12013756563) (lf 32439015923739) (lf 53332555816989) (lf 3506535)) (node (lf 120409073868947) (lf 15638012103) (lf 66527500755017) (lf 133051108442136)) (node (lf 12416589993) (lf 62128917192777) (lf 2007157) (lf 12416589993))) (node (node (lf 13624500363) (lf 7852204085) (lf 53332287348821) (lf 3391803)) (node (lf 1237015) (lf 4094124085) (lf 1008927827197329612) (lf 3539313)) (node (lf 8117414157133615890572) (lf 12175256455500821782538) (lf 1117024664621220008) (lf 1785946)) (node (lf 1417261) (lf 123709085524113) (lf 66528306077753) (lf 1417261))) (node (node (lf 113809185431691) (lf 1396146124410372118) (lf 119311441764505) (lf 3342661)) (node (lf 963870385950048390) (lf 175925887434784) (lf 12986944728738600452128) (lf 3187075)) (node (lf 123156108116120) (lf 15906480331) (lf 15906472108) (lf 119859250413626)) (node (lf 11879669927) (lf 133605092925651) (lf 1990875) (lf 11879669927)))) (node (node (node (lf 10134610055) (lf 16174686377) (lf 16443449557) (lf 3547567)) (node (lf 7674638256168252850312) (lf 101717107974297) (lf 12765570287955625000986) (lf 3375457)) (node (lf 7969822190145161576584) (lf 127008023044231) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 127005875298439) (lf 114363102478478) (lf 64329148424243) (lf 133055537627226))) (node (node (lf 2885804043) (lf 133603213615283) (lf 12617996333166656798742) (lf 3309867)) (node (lf 46732801187861) (lf 12685107379) (lf 6510321749) (lf 3391851)) (node (lf 981886983818403978) (lf 14027399305) (lf 13282196222757367775272) (lf 102265050841116)) (node (lf 15637881001) (lf 132505178595533) (lf 8121131093) (lf 15637881001))) (node (node (lf 95117487743115) (lf 16443154611) (lf 53332287348761) (lf 3375425)) (node (lf 10256777027746147745798) (lf 499741) (lf 6510338127) (lf 3473779)) (node (lf 53328528777241) (lf 120410416439435) (lf 199018853187626) (lf 1982578)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 1693419988130267192) (lf 4094042157))) (node (node (lf 13892706443) (lf 100617327796375) (lf 136903762043081) (lf 3359055)) (node (lf 119307280507029) (lf 1679561) (lf 123709890896033) (lf 3416479)) (node (lf 1417385) (lf 14027432077) (lf 62129454063665) (lf 133053390143546)) (node (lf 96768433111182) (lf 133605361377491) (lf 7852630109) (lf 96768433111182)))) (node (node (node (lf 13355901063) (lf 1080961228892078224) (lf 16443416725) (lf 3277083)) (node (lf 5570256915) (lf 136901614297241) (lf 14832853203) (lf 3514795)) (node (lf 50031738707987) (lf 1646665) (lf 127558852821158) (lf 1245208)) (node (lf 7046766631) (lf 53331750412365) (lf 1666395090623021106) (lf 136354475212896))) (node (node (lf 10403029131) (lf 133602945163411) (lf 119311441649815) (lf 3326259)) (node (lf 99516339626131) (lf 12550824091) (lf 6241755165) (lf 3539307)) (node (lf 85837127663781805736280076) (lf 8560262142083443769480) (lf 136904835915977) (lf 123155772080156)) (node (lf 3959791659) (lf 114912858284177) (lf 136905641320629) (lf 3959791659))) (node (node (lf 95118293082253) (lf 12685058197) (lf 53332287332377) (lf 3506497)) (node (lf 118207768879239) (lf 103916332548252) (lf 1843297) (lf 3342709)) (node (lf 2214797329) (lf 1679437) (lf 925805) (lf 117659958689846)) (node (lf 15906218155) (lf 63227757764691) (lf 136905641107641) (lf 15906218155))) (node (node (lf 114908697059469) (lf 100617260679318) (lf 123709622493337) (lf 3293523)) (node (lf 119307280507017) (lf 1630279) (lf 123709823778976) (lf 3359103)) (node (lf 1368103) (lf 8707854109071898132620) (lf 1657386792259289136) (lf 123159127523406)) (node (lf 11812520078) (lf 1089990970954121427) (lf 208914994659388) (lf 11812520078))))) (node (node (node (node (lf 1204363) (lf 3288670225) (lf 6241820755) (lf 3227907)) (node (lf 114909770817673) (lf 8120639543) (lf 136903761928345) (lf 3539287)) (node (lf 101715631349897) (lf 118211393167559) (lf 194621209362531) (lf 3506559)) (node (lf 11342766215) (lf 12322848423588720590862) (lf 132506990739632) (lf 126458199326806))) (node (node (lf 110511187435657) (lf 63225878437907) (lf 52232775721031) (lf 3227941)) (node (lf 10403111059) (lf 1116994424628641944) (lf 1810525) (lf 3408231)) (node (lf 102814874558603) (lf 7047159881) (lf 1908841) (lf 123155503644696)) (node (lf 12416524455) (lf 62127843434513) (lf 16309182643) (lf 136355548954736))) (node (node (lf 13624270987) (lf 1482805) (lf 118761685827734) (lf 3522871)) (node (lf 117110136348821) (lf 4094124077) (lf 121510733389981) (lf 3457393)) (node (lf 8117414157133615939732) (lf 50033081278475) (lf 136904835670185) (lf 1523770)) (node (lf 102815948431499) (lf 123709085556881) (lf 136355885252788) (lf 102815948431499))) (node (node (lf 918828892453732493) (lf 1396146674501828646) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 963853893275631750) (lf 4094042145) (lf 53332287299617) (lf 3449251)) (node (lf 123705863938193) (lf 7315628109) (lf 132507057627309) (lf 136351656640566)) (node (lf 15906349229) (lf 12470404365078758055954) (lf 1121530463204868280) (lf 15906349229)))) (node (node (node (lf 4765048839) (lf 11879686289) (lf 16443416787) (lf 3416479)) (node (lf 7674566190327676371080) (lf 8120639529) (lf 52233044189267) (lf 3490139)) (node (lf 7969714099905612644488) (lf 127008023109831) (lf 1612345848116297798) (lf 1179664)) (node (lf 12282290311) (lf 113813078204559) (lf 1085497268139327664) (lf 123159932829786))) (node (node (lf 900812294652502150) (lf 100617462112403) (lf 12617996333166656897094) (lf 3211559)) (node (lf 14161240211) (lf 1414163272303001642) (lf 6241869909) (lf 3539303)) (node (lf 120409073868939) (lf 13490512009) (lf 66527500754985) (lf 136349643374616)) (node (lf 11879653513) (lf 53331750363153) (lf 8121131123) (lf 11879653513))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 66526426882133) (lf 3473723)) (node (lf 47832447000599) (lf 4094124061) (lf 995415378645057692) (lf 3359091)) (node (lf 1318945) (lf 120410416455883) (lf 7315677259) (lf 1835104)) (node (lf 3288703019) (lf 132505178546321) (lf 66528305946681) (lf 3288703019))) (node (node (lf 9731956871) (lf 101717107957927) (lf 123709622509769) (lf 3162439)) (node (lf 1253401) (lf 175925887369248) (lf 12986944728738332016672) (lf 3219847)) (node (lf 123156108116112) (lf 13758980237) (lf 1974385) (lf 123157785346106)) (node (lf 11879669903) (lf 118211795902611) (lf 1990843) (lf 11879669903)))) (node (node (node (lf 11208351879) (lf 16174686353) (lf 14564368533) (lf 3383707)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 12765570287955624935450) (lf 3408225)) (node (lf 7969822190145161560200) (lf 963883583378350214) (lf 128108608643239) (lf 126453501706256)) (node (lf 1035927981128999046) (lf 114363102445710) (lf 1666395641519816786) (lf 136354072559706))) (node (node (lf 2885902347) (lf 133602810945683) (lf 12617996332616565440534) (lf 3211569)) (node (lf 86321931657363) (lf 12685107371) (lf 6510321741) (lf 3441003)) (node (lf 981886983751221386) (lf 15638143177) (lf 136905372803303) (lf 113260167282716)) (node (lf 15637749897) (lf 114912858316945) (lf 8121131061) (lf 15637749897))) (node (node (lf 112709673787531) (lf 12685090997) (lf 66526426882121) (lf 3408193)) (node (lf 100615582834835) (lf 103916399665309) (lf 6376087639) (lf 3506547)) (node (lf 2214830097) (lf 113263389532298) (lf 199018852991018) (lf 2031736)) (node (lf 11879686315) (lf 8855378520966094717072) (lf 1693419988130136120) (lf 11879686315))) (node (node (lf 13892706439) (lf 101167352135846) (lf 119311441666201) (lf 3457359)) (node (lf 101715631349911) (lf 1745097) (lf 123709622460577) (lf 3441021)) (node (lf 1482921) (lf 15906611405) (lf 1657386792527921232) (lf 136351925076026)) (node (lf 11812552870) (lf 120410953375891) (lf 7315628093) (lf 11812552870)))) (node (node (node (lf 13356032135) (lf 1466419) (lf 9003002018649834406036) (lf 3293467)) (node (lf 10134659219) (lf 136901614280857) (lf 14832853195) (lf 3539297)) (node (lf 10404224881745549475850) (lf 5436416071) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 3825606697) (lf 53331750412361) (lf 134706483716307) (lf 131956831289446))) (node (node (lf 11476770955) (lf 837769598330101906) (lf 118211661586583) (lf 3359031)) (node (lf 117108525670547) (lf 12550758555) (lf 123709890978005) (lf 3285391)) (node (lf 121506572181645) (lf 1663051) (lf 136904835915945) (lf 126454307012636)) (node (lf 3959775243) (lf 132506252353743) (lf 134706483601589) (lf 3959775243))) (node (node (lf 112710479126669) (lf 16443220149) (lf 66526963769417) (lf 3522881)) (node (lf 118209782161559) (lf 103916332482716) (lf 53332690018385) (lf 3252619)) (node (lf 6509830169) (lf 5436448843) (lf 893005) (lf 119858981978166)) (node (lf 12685025453) (lf 63228026200147) (lf 136904835801273) (lf 12685025453))) (node (node (lf 88520417992841) (lf 1515577) (lf 136903762026649) (lf 3359063)) (node (lf 119307817394325) (lf 56630687948871) (lf 123709555343520) (lf 3383707)) (node (lf 56628540153895) (lf 1695823) (lf 132507057856721) (lf 126457662455886)) (node (lf 11409866894) (lf 981902380739747986) (lf 208914457788476) (lf 11409866894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea3d5c3f50881 0xca41ca47ad8662 0x1bfc35247af8732 0x1e64294879c8f63) (w 0x1ed623187288f67 0x1bfc32a47b78a52 0x1e6c231872a8f73 0xedc1ca47bb8f4e)) (q (w 0x185432f47bd80e6 0x1e623dfc2f10cbf 0x1b923dac7a30f6a 0x1f0e32c87c18dce) (w 0x1b123e2c2f10baa 0xbea3e3c6e50dce 0x1b9c34c47c988ee 0x14a42e946998dca))) (q (q (w 0x185c37e86008f97 0x1f3e37f86e08f9b 0x1b9630886e50bad 0x1bf23e8c6ff0d29) (w 0x180434a87d38dfe 0x1b823ebc4ef0fab 0x1f2c28787d98f62 0x1bfc32547db8a52)) (q (w 0x1d4c1d8870e8c97 0x19ac34986288fbb 0x1aaa3efc2f302e6 0x1f8e28a87e18c26) (w 0x1f4c37047e58dd2 0x1f2c3f3c6010fa7 0x1fae37085d48fd3 0x15323e7c7cf0c7d)))) (q (q (q (w 0x541cb47ed8356 0x1fc61b487ac8fdf 0x1bfc36047f3872e 0xbea3fbc6fd0feb) (w 0x9e23fcc3b7077a 0xbea3fdc0d7047a 0x1c1c30047fd86a2 0x180430a87088fff)) (q (w 0x200e06e84469003 0x1d323f9c7f30731 0x18e2402c74f09a2 0x5cc11586230dda) (w 0x18e614382668457 0x201e19685190a95 0xbaa404c3510721 0x96c2e3480b8596))) (q (q (w 0x16341b985868b8f 0xca41988446901b 0x1a963fa86a4901f 0x1f1c2bc47f58aee) (w 0x20462ae85290bb2 0x161a11fc24f047d 0x102c3f848138a6e 0x20560c8851c8fe3)) (q (w 0x14dc40bc4790bd1 0x1bcc37a86969033 0x20761df84fe9037 0x1a6a40fc6170de1) (w 0x208e32e88218d3a 0x1b2433b482589da 0x20a61e584fe904f 0x190a33cc69d0cf1))))) (q (q (q (q (w 0x1bd432b46118c22 0x20ae17786438de6 0x22416c4d70e99 0x20c6092882f8252) (w 0x1a54345c6ff0d15 0x193637a864c9067 0x2241ac8310ed9 0x20d441bc123024e)) (q (w 0x20e634586f0906b 0xe4241dc3b905f5 0x130441d483d861e 0x1c0e38186009077) (w 0x1f22400c8010c8d 0x1c09947c988da 0xecc17d4133826a 0x1d2426d874a826b))) (q (q (w 0x18fe37f863e907f 0x1952420c7c30bad 0x1b9c341463f8c7e 0x19fe37f867e8d07) (w 0x1d9a421c19104f9 0x1d763b0875d08a6 0x1792422c6f50de5 0xa1c3ce484788f2)) (q (w 0x198c17948498ec2 0x5cc306862a9097 0x134e269874e8c1b 0x1112315c82305dd) (w 0x206c278484d87ee 0x19d637f86749037 0x1a04346c6f50d19 0x1d32427c4950d03)))) (q (q (q (w 0x32a428c75507c2 0x50612e841b0282 0x13f41c8836b05f5 0x4cc02748538766) (w 0x1d2a42ac36b0982 0x644291482d905a 0x21660c881fe90af 0xe5c1ca831b009a)) (q (w 0x1ee437e485b80ea 0xb543dcc60105de 0x17c42f7885090bb 0x162c0ee81f690a3) (w 0x144a42fc3bf0422 0x134c3a548618a52 0x218e282875489a7 0x7ea432c2530195))) (q (q (w 0x21a603a88678392 0x11b4435c3ef0889 0x161c199854a90db 0x1a74383486f8b16) (w 0xcc419b858c8e0f 0x21ce30986c690e3 0x21d639e84b30f1d 0x21de17b82f907b1)) (q (w 0x1b84359c6ff0d65 0x15dc3e385d890f3 0x21f6189839690f7 0xa9615381770549) (w 0xd62153c6e70da5 0xe5c1cc86d386d2 0xfc022808c90ff 0x1bfe37f86ce9103)))))) (q (q (q (q (q (w 0x190e2fe864305d9 0x220e0ad84b905aa 0x22162a986b30de1 0x1902443c6ff0d81) (w 0x1b3a444c6d10dea 0x16642fe881f903e 0xcf2445c225059e 0x14a443d488d836a)) (q (w 0x2114371487b8aba 0x180a447c5d50bf2 0x16bc3ab46038dda 0x224e37a86d09123) (w 0x9a244ac6ff0dc1 0x9a2444c5991112 0x1b8432085d70852 0x1b3c36886170c1e))) (q (q (w 0x9a43e785d68853 0x10a42cd842d0846 0x10b60be85148853 0x183e36886f50d4d) (w 0x1bda320c3290635 0x118c27846d18dca 0x1b0e42286c28dcb 0x166a3e7c2890851)) (q (w 0x19041ca48978b5e 0x75c0e546418732 0x7fc44dc1fd1133 0x21ee144887a913b) (w 0x227e14282870e5d 0xbea444c2251111 0x185432848a18776 0x19462d785fc8c2b)))) (q (q (q (w 0x228e25c82cf0bf9 0x10a2322c6130c89 0x1762214c2250b5e 0x184c32d48a58a52) (w 0x1d3c26a87488c27 0x184e30986c6914f 0x18fe176863f04d1 0x1ae2363c5270679)) (q (w 0x193e32786b98d92 0x22a60ec81df03f5 0x1aaa455c1a503f5 0x1bd435a46458c8a) (w 0xacc32785548d57 0x1ad620784008c9f 0x19ea456c615055d 0xbcc1f386630dda))) (q (q (w 0x19ee293850e87cf 0x13fc41dc4bf1075 0xefc27c48af89f6 0x22ce2ae85fe9163) (w 0x1114183846905f5 0xcac18c48b58892 0x111a45bc449088a 0x111a45cc46f060e)) (q (w 0x102c20684f90716 0x22ee45c88b505f6 0x1aa245ec55d0af5 0xc3c1cc46a98dce) (w 0x22fe26082fa8dcf 0x230600d801f0891 0x1114461c41305f5 0xe42462c371101e))))) (q (q (q (q (w 0x5e410e48c7860e 0x1fc63f884469193 0x16142c581b10a95 0x11a423782fa9197) (w 0x233e1888448919b 0x175a468c48105f5 0x87c13e48d3912a 0x235e0ba82a891ab)) (q (w 0x141430b86cf0b2d 0x1b3e20682fa8c2f 0x17842f4825b0b89 0x236e25f88be91b3) (w 0x17842f281b50a91 0x15f4352851291bb 0x221644285fe91bf 0x4d2470c6b90aad))) (q (q (w 0xefc1c841358772 0x4301866291c7 0x103427d460385e6 0xf2c17d4663888a) (w 0x13fc1b884fa91cb 0xbd417c848b11cf 0x13f419884fa91d3 0xa601482fa91d7)) (q (w 0x13aa476c32b062d 0x1a74365462b8c56 0x200e3e488028d97 0x23be2f081b50bc9) (w 0x175a478c22f04f1 0x16bc3e9c6010fa6 0x23d63ea84ea91e7 0x124c47bc68d0e01)))) (q (q (q (w 0x134425588f98c02 0xd041a3860291f7 0xd1e23884448683 0xbb247ec2d505d9) (w 0x59c1eb48419082 0xbe417b84f909f6 0x24061bb856c91ff 0xab62ac82ad0b39)) (q (w 0x107e21f843d083d 0xba481c55d0aa5 0x4e0d98013065e 0xbea482c5370b19) (w 0x1632483c48308fa 0x2342484c2010a4e 0xf1447248d188f6 0x16140f1890091cb))) (q (q (w 0x7140bd490b8b1a 0x64c0c48009121b 0x24461878448921f 0x7fa489c4ab092d) (w 0x10c1ca48ab9156 0x1b2c34d49158096 0x14ac1d685768d37 0x200640082688d97)) (q (w 0x1b24382c7050c01 0x1b261c486778cee 0x147248bc053009d 0x13ba48cc18d0a76) (w 0x1c1c342491b873e 0x1c0430047078c02 0x247e25c88f4923b 0x1c02490c4ab11e9))))))) (q (q (q (q (q (q (w 0x1bce30086f30dea 0x19b417946f58bf2 0x1c063fa850e8cdb 0x1bf637e87d109d1) (w 0x13fa342c69d0d09 0x185438447d182d2 0x1f2c3e385768feb 0x198432347c78a52)) (q (w 0x110400e84448c8f 0xe5400c83909247 0x249e14e85e4924b 0x233c18880150731) (w 0x24ae16782b09253 0x24b649183190881 0xc6a497c44b0881 0x17a2498c391124a))) (q (q (w 0x11c446e49338536 0x24de23884f8926b 0x13e249cc44b09f1 0x180249dc37706e6) (w 0x14a428747f78fee 0x24fe0d6827a927b 0x17a24a0c0ab04f1 0x250e29f851d034e)) (q (w 0xbca4a2c18d0a39 0x7c18b46678cce 0x14924a3c51b0a3a 0x1fb429249498626) (w 0x14dc2f047ed8a36 0x25360a784fe9297 0x17a44a7c1ab0a91 0x19ae33582f292a3)))) (q (q (q (w 0x18024a9c4711259 0x11fc2f246fd8dfa 0x1a3e34e868e92ab 0x1a7615887f50c01) (w 0xe0a3eac7d509d9 0x23dc24a46778cee 0x104c27f47f58c02 0xbfc1c148f789fa)) (q (w 0x2566187844092af 0x21924adc5370b09 0x36443648658146 0x244e268891290db) (w 0x215247fc4c911fd 0x134449048558996 0x214e17a88529243 0x2305c60b0001))) (q (q (w 0x181c00046058c0a 0x630480008c0f 0x5ca304c62302e5 0x189c0b946238c4a) (w 0x5ce31481728c4b 0xbca313c66505e5 0x1c2430042f38cd2 0x188633086208c03)) (q (w 0x18b2314c6ed0cdd 0x1bb4318462d8dda 0x181637786048c63 0x189a311c6ef0c45) (w 0x1b7c30346278dde 0x189636f86248c0f 0x2330c6df0ccd 0x1afc17940018d7e))))) (q (q (q (q (w 0x187e349861e85e7 0x182a332c6930cf9 0x1a4c335460b8d26 0x18f6329863c8ccf) (w 0x2152329c1ab100d 0xc42d466986f2 0x115c22786668cd7 0x19f617e83908cdf)) (q (w 0x15da349c34512ad 0x152c2c646bf8aba 0x1b7e2b681e302ea 0x46c49546ed9196) (w 0x1c26138823e8ddf 0x15e42fd82e30ba9 0x1f3443988450dc2 0xbb2171c705123a))) (q (q (w 0x1a3448e48078592 0x216e1a288f890ab 0x1f7a47cc3770b15 0x14bc3ef43238646) (w 0x1f3432a492b8a5a 0x25763fb857a92af 0x9ea4afc6130af5 0xd3c498496182fa)) (q (w 0x2596323826892c7 0xe444b3c04706b1 0x78c2b64969872e 0x18324b5c5850b1a) (w 0x20e424b496d85a6 0xb3c259811b0bfe 0x25be2dd894a9073 0x15da4b8c3ed12b1)))) (q (q (q (w 0x2ac1ff47f78fee 0xf1c0b384fc92e7 0x257c17749758996 0x25de4ab82f092bf) (w 0x149c17887c30bb1 0x25e62c585850402 0x25ee293817d0a45 0x242a4bec1bd0fbd)) (q (w 0x15744ae497f8a6e 0x26061a7839492bb 0x11224c1c3f90891 0x11ec4b74985862a) (w 0x124c34786ac930f 0x1ab61a282ff0a1e 0x162a4abc95705d9 0x262610085ff0ab6))) (q (q (w 0x17e24c5c6f30bf9 0x211424985970a9e 0xc18d8396931b 0x12524c7c359008e) (w 0x16562fe86ef0b2a 0x12cc16a882b0bf9 0x5c00446ef8b5e 0x26462d685969057)) (q (w 0x14143e588791205 0xfac49648798b5e 0x19de1a286769327 0x15962b285630fbd) (w 0x265614882cb1081 0x11124cbc537128d 0x16b42f2499987b6 0x1ee24cdc5fd04fe)))))) (q (q (q (q (q (w 0x46c2ca499d8596 0x184c2be45958966 0x64224499f85e2 0x268e29385849343) (w 0x1472005c00b0609 0x13a2182c52702fa 0xe8c37e49a59042 0x269e0af82ec8dfb)) (q (w 0x11024d4c55d0bf1 0x26ae24982fd07b6 0x111c22080ab0805 0x26be29c851a935b) (w 0xca42c249b18616 0x199435049b3865a 0xe0a1f4c50707d2 0x111a005c3850016))) (q (q (w 0xd841c1466581be 0xdb41ab49b586c6 0x26e60718984936f 0x153c4ddc2cb0bf5) (w 0x26fe17e8446937b 0xd861b383610aa5 0x13aa358c60d0d61 0x26a2411c2ed1046)) (q (w 0x940dc49a98b5e 0x270643281128373 0x270e292832d0a39 0x13f24e2c65505e1) (w 0xcdc4b549c791ca 0x824147880a9393 0x163e2ad858e9397 0x17f24e6c2ff085d)))) (q (q (q (w 0x82417549cf8b9e 0x16dc2da8565051e 0x15da4e8c5ff0bfa 0x11a427d49d38ac6) (w 0xca44d649d5938e 0xc2c4d649d785ee 0x149c2c749d985ee 0xbd429c896a8b1f)) (q (w 0x131c26282fa93b7 0x9ec127824293bb 0x9fc17849df84fa 0x278e13f85e293c3) (w 0xbea4f2c54105f5 0x146a4f3c47508d6 0xcac4a349e98a7a 0x11fc17d49eb8a36))) (q (q (w 0x106446c4487890e 0x27be29b894b13db 0x1eb620983710f59 0x27c617b854111b1) (w 0x9ea4f9c2cb05d9 0xb2c17749f58a32 0xbdc19988d893ef 0x182431881c093f3)) (q (w 0x1c0c15385968c63 0x9f24fec50513f7 0xa5c2f249ff8472 0x280e12f85c49403) (w 0x24da502c0250229 0x1712503c36906d6 0x18aa504c54902ee 0xf844e64a0b8596))))) (q (q (q (q (w 0x16f450047078e0e 0x280619889da939b 0x1afa506c0cd0891 0x15044b546bf8746) (w 0x19f619f867c941f 0x146a2cac2cf0b29 0xcac4984a11861e 0x14142874a138722)) (q (w 0x285e2e085e4942b 0x83610686230c6d 0x18de18887ef088d 0x18323f7c40f05f5) (w 0xc1c4d64a198412 0x1141ca4a1b85ee 0x287e0708910943b 0x13aa510c0bb0165))) (q (q (w 0x189c33846998d32 0x28661028a188ce3 0x5fe297817f0a21 0x143a132c2650ba9) (w 0x1b6c2dc452f85fa 0xdac46146db8cce 0x25ee4bd85d89447 0x1112512c32d0721)) (q (w 0x1612513c3f901c2 0x14dc41e8a2986da 0xed44504a2b876a 0x283e1dd8a0e9143) (w 0xeec4634a2d85f6 0x17bc054823e918f 0x8fe22285e50b56 0xe5a517c1ad0b19)))) (q (q (q (w 0x259e187883d12ce 0x12224bdc97b04d5 0x25a2518c2f505f2 0x1b7a519c2f5060e) (w 0x28a44b546df86da 0x1b7e36f88ca9453 0x25aa51ac33f0731 0xbd42f68969065a)) (q (w 0xdac3674a378776 0x1f9e3f385d88d9f 0xd3c287852712d5 0x28e61cb839505fa) (w 0x28ee224838f0949 0x18fa51ec3250a1d 0x6fc2ac4a3f844a 0x290e20584029483))) (q (q (w 0xc3c22380ab12b1 0x2bc0538910948b 0x146c19b87ec948f 0x1b5e34286d69493) (w 0xbc24f4c30913d1 0x195427785d90aea 0x1c0c3e688210f82 0xf8421845758ffe)) (q (w 0x29361f0842e9497 0x1102420c5af1081 0x10da527c30707f2 0xe42340c4930d02) (w 0x25a2528c309093e 0x18f43364a538656 0x19e435d4a558452 0x295e30a82b28d77)))))))) (q (q (q (q (q (q (q (w 0x161252cc64704d5 0x143a52dc2fb06ee 0x146a52ec2690c8a 0xecc4684a5f8a6e) (w 0x298e20c8a0294c3 0x178a532c4150b89 0x16d42b24a6784be 0x21242ea4a698b6e)) (q (w 0x6c055800894d7 0x29be188844694db 0x18ae16a84b90c55 0x27da538c2910ecd) (w 0xd62412c4ab104a 0x22f2539c399076e 0x1d41ca46138c26 0x118c148882294eb))) (q (q (w 0xa3416882ec9047 0xbb412685fc94ef 0x132417d4a7985a2 0x29f627c8a7b8996) (w 0x7f253fc36d0725 0x85c0fd4a8180de 0x2a1610881fa9507 0xe62543c5ed0a15)) (q (w 0x65c0ff4a8980ea 0xf844274a8b9156 0x104c45f484f949a 0x8de11b85aa917f) (w 0x7f2546c1cb03ed 0xb2c4204a8f842e 0x25ca549c2911523 0xf0427e49738816)))) (q (q (q (w 0x2f40918146952b 0x17643ec8512952f 0x524050814c8fb3 0x2a660d581968143) (w 0x19254dc18903ed 0x2a760a2814703ca 0xbea368c27f0da1 0x1d40044a9f8612)) (q (w 0x212423c87269543 0x5f40ff4aa3850a 0x2a9e0dd81fe954b 0x10c554c0770011) (w 0x134c523830f0732 0x5643984aab914e 0x1fb443c8750955b 0x110422589e70eae))) (q (q (w 0x1d4c453833f0716 0x1d5426982fb07d6 0x2abe40285ed0a16 0x224455587c70ea1) (w 0x1eb44f384a50eae 0xe6c40284d30896 0x4a444187308f8f 0x9fc25280a70012)) (q (w 0x23742f485ad0832 0x1c0429385290eae 0x256417e875110c6 0x24a43e38441088a) (w 0x17b43aa855d155e 0xf0c17d875307d6 0x134c1cd83b7077a 0x1f1e3a78805114e))))) (q (q (q (q (w 0x1294441c0a70011 0x1f6c26f8700955f 0x1d5c29485051122 0x2ac6039839489bf) (w 0xe5a559c7c7114e 0x2a9a55ac31100e2 0x1aac07085591532 0x28e423586a7088a)) (q (w 0x17b443186df12d6 0xc3c183875105f6 0xfdc1a7833f072e 0xd543e38ab50012) (w 0x134c40288a71566 0x22553c8a700e6 0x134c55bc0e101c6 0x2aee55a80089573))) (q (q (w 0x2a2a55ec2d50e61 0x14540be85f11136 0x1adc22286a91572 0x218c26f890308d6) (w 0xbec1fb85ed0eaa 0xc1c1c787510012 0x134c17e830f0622 0xd541a7833f0e9e)) (q (w 0x1d4c2ae88a7100a 0x1d52235cab3154e 0x1d5c43c84df8bda 0xfdc220844b13ce) (w 0xcfc3e384d31576 0x229c4028355069e 0x11ac55387531566 0x279c5438a489137)))) (q (q (q (w 0x134c55a8009148a 0x1d42543c805114e 0x2a9c2358a871136 0x1f1c559834f06aa) (w 0x1b7a235c805114e 0x24a455747c79392 0x226e40288a709a6 0x218c3a388911111)) (q (w 0xa242f685f10eaa 0x3344028ab90e8a 0x1c744f387570892 0x222626984410f92) (w 0xe643d680430949 0x2224494c3550722 0x134c2208805114e 0x24a43d6889a9113))) (q (q (w 0x1124444834f0722 0x201445384d30882 0x1a5c42288b29113 0xed427887531253) (w 0x206c4594a878736 0x156c1be481b8762 0x211409e85ff00a2 0x14634f86970c42)) (q (w 0x162c1be81e100c5 0x2d40ce862480c7 0x4ec28a850f0cc2 0xd3431087b10ce6) (w 0x6fc0de86fb0de2 0x156c442864f0bfe 0x14427883af00c6 0x1d4c1bf835d150e)))))) (q (q (q (q (q (w 0xb3c0ac84b91036 0x10b2028c70f0e62 0x1d14378827d0f62 0x279c448888b1146) (w 0x218c39884b900a2 0x2b409287470eaa 0x12942f885ed0232 0x11ac3a78805091a)) (q (w 0x229c188800905fa 0x134c444843d0896 0x1abc32f89f680a3 0x162c29382010a1e) (w 0xb3c40d87530b0a 0x17b443185f10e8e 0xbec398837702b2 0x129c462841313ba))) (q (q (w 0x2014225843d00a2 0xbf4235870f0e9e 0x229c2698889060e 0x149c13f8a5c80a3) (w 0x16b444885e10bca 0x17c43a382251116 0x17b4398875510c6 0x226c3a284a713ba)) (q (w 0x14422280cd1572 0x222418382fd100a 0xbb2028c4d3114e 0x16b444885e504fe) (w 0x1a9c32f88451146 0x1782031c2cf0d5e 0x1b9438e40b593da 0x242c06f88210736)))) (q (q (q (w 0x228c3a987450df2 0x1d5c44885291116 0x18c2878527016a 0x56425382fd087a) (w 0x229c18389dd0e62 0x1c3c3a7880509a6 0x4ee431875508d6 0x1d1c09d88c514e9)) (q (w 0x222402885ed0be2 0x4ee40284d3114e 0x145209ec5ad083d 0xbf421e8063154a) (w 0x1d1c2f6875509a6 0x1c3c0ac88050be2 0x228a031c74f08d6 0x1a5c4f388451122))) (q (q (w 0x111422584f1150e 0xb3c0ac84b900c6 0x1d5443187310736 0x245402480430e8e) (w 0x12942f885ed0252 0x229c26980510276 0x11ac387874f100a 0x4f445140519112)) (q (w 0x1a9c2228845013e 0x1d4c36f8a3913ce 0x12e416788850aba 0xe3c1c5833f0a1a) (w 0x18e183834f05f6 0x2a7209dc2250b31 0x18c39880bf02e2 0x128c24f874710c6))))) (q (q (q (q (w 0x2443685f10bda 0x1441a7835505f6 0x134c4448311060e 0x11ac3a78805114e) (w 0x236450488dc80a3 0x4f6443857680c7 0x1d5c44885290b2e 0x67603a8aa882b3)) (q (w 0x229c03184390fe6 0x5641f583f70a1a 0x11ac38783b10aba 0x1d5443187530e9e) (w 0xf6c269880507ea 0x27e41c841bf80a2 0x5640df830708ea 0x229c3a983b10aba))) (q (q (w 0xf6c235870f0e9e 0x134c1fa88630eaa 0x56602888050942 0xed41ca89251541) (w 0x12840ac88c705f6 0x1441f583f7114e 0x165a028c4d3100a 0x95412041598c1e)) (q (w 0xbec4d88a48837f 0xc3c1a7850b13ce 0xfd445380510ea2 0xd3640284d307d6) (w 0x10b62208a6d088d 0x1d14375828914b1 0x1c740668ab90ba6 0x1f2448887571122)))) (q (q (q (w 0x10b4225834d13ce 0x146c292852702fa 0x1d4418787550a16 0xd541a784d300a2) (w 0x20142f688a7100a 0x241fb84a4869b 0x201421680170f5a 0x134c1878399107a)) (q (w 0x1d441a68aab114e 0x142c292446b80a2 0x229c187846b09e3 0x201402887510bda) (w 0xd341cc807509a6 0x1443a884d3061e 0x191428a4051914e 0x160c0fd434d84d6))) (q (q (w 0x134e10089f688d7 0x165a307c6f11165 0x18fa310c7cb112a 0x111a312c2c9050a) (w 0x2a4004463f9486 0x193e36983968c8b 0x22da339c7f1072d 0x1f042ea469f87ee)) (q (w 0x82c30989f68d4f 0xd5e1ab84a48c27 0x2a2a357c19104f5 0xe5c1ca830f009a) (w 0x1b9655187608da7 0x11223b0c30f0a49 0x14142cb47f18c7e 0x201618380628b2f))))))) (q (q (q (q (q (q (w 0xf62181c6710605 0x224c2cd43d986e2 0x206e11282668ce3 0xc3c37386731221) (w 0x102c21c87f28ce7 0x221e1a88394910b 0x222619b832d088d 0x1492445c44b137d)) (q (w 0x175244ac0170032 0xe6c2bd489b8b5e 0x25ac19683969147 0x14dc28e43bb8776) (w 0x88416682ae914f 0x13fc2648134859b 0x13ec53084fc937f 0x89431249ed80a2))) (q (q (w 0x23560be88d48c4b 0x1782504c36b06b1 0xcb418d467b8cf6 0x29660f5817a9473) (w 0x13e252ec55d0bf5 0xc6a543c5e50832 0x14142cc4aa38656 0x144238883e954f)) (q (w 0x2aae1d3857c9553 0x1802557c4b909d5 0x18d2456c2cb115a 0x20aa305c1c10c16) (w 0x18d60fd81f70086 0x20ae16085ef0481 0x100a559c1c90011 0x14a43534ab5881a)))) (q (q (q (w 0xdcc2b646a78dee 0x2aee2c3858d1573 0x175a55fc2b703ed 0x270c18b46998d32) (w 0x6b40d381f69583 0x2b1617e85249587 0x43a563c40d07fd 0x111c1ff40238046)) (q (w 0x2b2e0c781fe9593 0x1c6a41cc3451071 0x1c9238dc74308c6 0x1632566c79708c6) (w 0x1a8c2834acf91ca 0xd141c146a38c1a 0x2b461fc88b68707 0x1cea569c18f04f9))) (q (q (w 0x1e0256ac4ab0972 0x17bc3f84ad78b5e 0x13ec47384ce8fe3 0xb04054882a95b3) (w 0x2b76282876295b7 0x19256fc2bf03fd 0xbdc267406586f2 0x2b5443a437985ea)) (q (w 0x23ae1bc88ea90eb 0x392570c51d0ea1 0x7f2571c4451246 0x2a02572c8950326) (w 0x724004817b030e 0x1ac0044ae78386 0x7ec575c06f15d3 0x142c28e4ae795ce))))) (q (q (q (q (w 0xf3417d4aed8bde 0x6c0fe4aef878e 0x2bce3228af1802a 0x85457ac21102f5) (w 0x179419b894e95ef 0xbdc4a8494f8bc6 0x25464a785c5082a 0x67c12583630645)) (q (w 0x17ec2fc857703aa 0xbe41ea41d58af2 0xf560f682768647 0x72a57cc3a309d9) (w 0x5d456181fd008a 0x15e257dc1ad034e 0x86c0bd4afd8a52 0x9c0874aff8432))) (q (q (w 0xbdc47289da9603 0x1ffc33c83849607 0x28ba582c4d9068a 0x239427c4a2f8a86) (w 0x2c261a2874c960f 0xbea585c345092d 0x106456c4b0d879e 0x15743804b0f89f6)) (q (w 0x5660ac850e9623 0x100c4d680050631 0x1fde2ae87f69627 0x177c0da83370a99) (w 0x2c5e255874c962b 0x4da58cc53f0a39 0xf045584b1b8096 0xb740bc82de963b)))) (q (q (q (w 0xc6c1b5896885bb 0x1f8c38242df9262 0xf8434047e38a0a 0xc00f842c8d03) (w 0x2c86199854c963f 0x1102591c1e710dd 0x11643934b25893a 0x11543ce472788a6)) (q (w 0x1c72393c7270e5e 0x2c4121472f88c6 0x7fa2d0c2550b42 0x11ac2a44b2784ea) (w 0xbe41eb446b8666 0x2cae27c8b2985ee 0x17ea596c25504ed 0xd4c2524b2f903e))) (q (q (w 0xcb44964b318982 0x1140fb4b338882 0x9dc0548242966b 0x114c3a54b3784f6) (w 0x1b4e03a86d29673 0x20a259acb3503f9 0x167259dc2f5120e 0x1b5e1f08a4b0dae)) (q (w 0x2cf60d881ab03f9 0x11ae51c846b072d 0x1eba1ddc2f50775 0x2aea59fc2f506b2) (w 0xcb42f44b418a86 0x5843a74b438882 0x233427f4b458e1e 0x2d260608116968f)))))) (q (q (q (q (q (w 0x25ca5a5c46f117d 0xb5c54b49738876 0x292e26b8a4a952f 0x1a4a569c0e315a5) (w 0xcc44eb469389b2 0x2d0e23a8b4293af 0x1c1a429c2f910a5 0xc369470789b2)) (q (w 0x18960a986248da7 0x2d02315c15b0c55 0xbd44b14b4182ea 0x2096268882492c7) (w 0x3aa26dc4db0d59 0x2932074c0e9000a 0x11d450d40eb89ae 0x1fc62f887f08d5b))) (q (q (w 0x1bf2526c4d515f1 0x136442d46fd89aa 0x208e0af882290b7 0x1a02427c4d7109d) (w 0x22ac235468189ae 0x268600a89a088d7 0x144257cc18f13bd 0x146454c4b4d8a0a)) (q (w 0xe9439b4b4f803e 0x7740e5470d8e1a 0x2d425a9c04d16a3 0x1d325a8c1f7166a) (w 0x28e41c84b558bda 0x2d6617a856c96af 0x14925adc5271575 0xc642234b5d871a)))) (q (q (q (w 0x6440c2886e96bf 0x2d8e00a827a96c3 0xc6a5accb590a95 0x12431a4b65967e) (w 0x14744e1854c96cf 0x10341eb84f896d3 0x1d525b5c2f705f2 0x1ac429a4b5596aa)) (q (w 0x1ac643a884e8a6b 0x142a427c22f04ed 0x14a43d44b6d8462 0x2b042924b6f8f42) (w 0x2dc62d7878a9583 0x16aa5b9c3450ab1 0x16b42d545bf8b7e 0xe4424f88b096eb))) (q (q (w 0x2de606f827896ef 0x2dee27c844505bd 0x5ea5bec19116d1 0x103c2e24b7f845a) (w 0x2e0e2d787a49703 0xe40e8c1d10c61 0x2e1e282893c970b 0x28925c4c41900c5)) (q (w 0x284a512c5490666 0x14a42ea4b8b89ee 0x24a64948a4c971b 0x22f2526c2d51165) (w 0x2e3e45986c38d86 0x6c0c58b7f04f1 0x2e4e50c866c9723 0x5405380430011))))) (q (q (q (q (w 0x2e5e15d827c972b 0x1114224832b1185 0x2e6e27c874e9733 0x17a25b1c01716c5) (w 0x17125cec3330662 0x9e25cfc23b045a 0x2e8611c82c1014e 0x136a5d1c0df0e39)) (q (w 0x2d6455d44db87c2 0x2e96070827896b3 0x19425d3c19104ed 0xefc2c646518de6) (w 0x2ea617f87488de7 0x178c532ca650bd1 0x2eb611282689757 0x5ea597cb2f0b31))) (q (q (w 0xe425d7c2970536 0x136a24dc4410936 0x14143c844db8a0a 0x1df41a2878e9763) (w 0x2ed61e482fa9767 0x1d225dbc11b0e61 0xf0c2c64bb989b2 0xca419887aa9777)) (q (w 0x2efe20a85c6977b 0x2f060cd824d02e5 0x2f0e06c80dd0011 0xc14f829701c9) (w 0x10542e14bc5800e 0x50c02f84cc882b 0xec52c4bc7828e 0xa1c4bb4a59808a)))) (q (q (q (w 0x235e0bc88d692ef 0x24a5e4c3a712b9 0x5220f4c1e903c6 0x12d43334bcb894e) (w 0x269e14889a68ccf 0x274a4b6c2d112d9 0x76c0e543a98752 0x274e50c86dc83b7)) (q (w 0x19b25e6c4b71255 0x16e25e7c4b7096a 0x17ea4e9c24d13a6 0x117c48d4bd192da) (w 0x199e25b86669237 0x1a8a5e9c591166d 0x2522351c5af0b6e 0x14c433649498326))) (q (q (w 0x2f5e006818297ab 0x2f6628e8b3d16d1 0x17ea5edc1230011 0xf9a2e6c5790b9a) (w 0x21f21f3c48f080e 0x1ac433407180e2 0x219e35c8554891f 0x7ea43ec4ab09d9)) (q (w 0x1dc44e4bdd80ea 0x1bc44e788f497bf 0x246c3068bcf0f9a 0x1f3434a8a7705da) (w 0x29b24e7c7cd0caa 0xd541ca4a6d86aa 0x8044ce4be180da 0x2f9629b85e297c7))))))))) (q (q (q (q (q (q (q (q (w 0x2c625f3c4850bc9 0x77455d4b198312 0xf442c54be99026 0x295e52b860097d7) (w 0x2bba5f6c3c109fd 0x241c27f84fb0992 0x82c5554bef92ea 0x2fce0be826c97e3)) (q (w 0x15462ff8551092d 0x258a5fac98711c9 0xec443e4bf78766 0x2fe657784fe90fb) (w 0x241a0fcc1bb03f1 0x17b44164bfb8766 0x2ffe00b8a9897fb 0x1822600c13509f1))) (q (q (w 0x150456746098c5a 0x271c23d84fa8c5b 0x105e20b814c9807 0x13ec27e847d15dd) (w 0x1ebc1ec8394980b 0x17ae2a385ea87b3 0x21c4603c37705f5 0x23444144c098b16)) (q (w 0x4d446884fe9053 0x2342605c4c90996 0x303627e84ff0996 0x119a604c4131811) (w 0x2792233c6270d12 0x189e2c5858d0ace 0x189c344c3c91619 0x303e02e8092961b)))) (q (q (q (w 0x1abc13b8b3515e5 0x9544a84af38322 0x14142ce4c11929e 0x2a3659a8a8c9827) (w 0x35c0044c15830a 0x25160da8944982f 0x14e629c83cf0b19 0x141448e86ab0ab1)) (q (w 0x94412b82769833 0x143c19085d29837 0x30760c28b368643 0x301260fc8d109f5) (w 0x2bbc6064c0582d2 0x1cce14387329843 0x308e16b82d902f5 0x1632612c3e10b35))) (q (q (w 0x81c1784c278a86 0x52a614c283040f 0xb5439b4c2b807e 0x79c0ef8812985b) (w 0x30c603b81fe985f 0x98219dc33b0059 0x14fc29140ff81fe 0x30d620c8b9e9867)) (q (w 0x12ac61bc3a50ef5 0x262a61cc4eb09de 0x86c2c6498b8956 0x7ea61dc3c30a86) (w 0x1c7a61ec1c3041e 0x1c72538c89f14e2 0x6140fe40cf819e 0xa1c3884c3f8426))))) (q (q (q (q (w 0x1344db4c418e32 0x310e2558714936f 0xa4a622c2d50ca1 0x46c39b42938c92) (w 0x63459b46498ef6 0x1d141438956966f 0x14dc2f449578eae 0x303e10c8c0e988f)) (q (w 0x2f3a624c39b012d 0xf0c6074c4b92da 0x313e02f8144989b 0x31461be80a11635) (w 0x131626280c30289 0x2de2502c2991409 0x1b6a629c2950462 0x14c04746db864a))) (q (q (w 0x315e5cf85e498ab 0x1a72628cc510291 0x186c08f4c59844a 0x16f42f2411f8c0e) (w 0x114c2ec4607853e 0xa7c0bd461b850e 0x31763d6814498b7 0x1672399c7330e85)) (q (w 0x5123a1c22507c2 0x2b120f2c2db03ca 0x75c0bd4ac582fa 0x318622987d298bf) (w 0x20e044808306f9 0x270606f89c116f1 0x1c72556caad0e1d 0x118c3c1415f82be)))) (q (q (q (w 0x118c3bb4c638e46 0x1c64231870a98cb 0x13ac2768c63074a 0x1c6663287208e17) (w 0x1cda631c4ab0e15 0x1d02632c72302aa 0x17f23a0c72b02aa 0x322633c78d16e2)) (q (w 0x31a60a181490836 0x30e2635c3a30fad 0x1c2c6318c43159a 0x2b361b5804e8e17) (w 0x318e139843f0a49 0x1332636ca49088d 0x1540484c6f86e2 0x31c609484a480ab))) (q (q (w 0x31b2639c8f30f49 0x29b441e4c6d861e 0x1fb4590895913b2 0x2da41878a111492) (w 0x29b60bb8b368fdb 0x26b2590cc730f4d 0x2cde1878959081e 0x1f9a639c30f088d)) (q (w 0xc3c3f94c758a52 0x31e612a824298ef 0x23b263dc53b1575 0x23c2476c01d087a) (w 0x169c22248f181ae 0x219263ec0df16f2 0x2de422281110822 0x2e0c553486581be)))))) (q (q (q (q (q (w 0x16bc52e4c7f8f4a 0x22f252ec79f0f42 0x157437a4c818762 0x32160d8851c9907) (w 0xd540044c87831a 0x1f5c25c870c9913 0xdcc0f44c8b91ea 0x1fa22b4c56b0ad2)) (q (w 0x1bf46324c8d8b5e 0xba37ec8f50e82 0x1d060468093066a 0x246a1c1c4d90705) (w 0x134443e44d589aa 0x246e2058b6a90fb 0x2fba316c2f70c59 0x13643644b6b82c6))) (q (q (w 0x136626c8b0a8d93 0x1b5a4fcc33113f1 0x86458644d789ae 0x1346268898a8daf) (w 0x1e7a191c2f70645 0x18fa4c5c7a718fe 0x5ea31fc9a10032 0x224c4c649a183ba)) (q (w 0x2ea43a8498d8d1a 0x46410f82c09617 0x13fc47b848a961b 0x2fbe20584a49753) (w 0x129c6024c6589f6 0x2bbc48384fe98ff 0x323e60284bf0982 0x11f627d847d138d)))) (q (q (q (w 0x292c648c2ff0f21 0x294c5d44c93886a 0x22474c8e909fe 0x14143104a538472) (w 0x1dac229876e8c43 0x1f9c4798b6e8ed7 0x29761678a5c992b 0x1d3a5accb5910dd)) (q (w 0x32545904aad955a 0x1dbc48f87349643 0x2c8e5918b58992b 0x2aec5ac81ab1519) (w 0x14440078302951b 0x22f43528514801f 0xe541cc839b05fa 0x16bc2828b2e8607))) (q (q (w 0x1dc452e873e8d4b 0x1c6e38d873c94bb 0x1fb260ec1771839 0x28443b08c6d0356) (w 0x2bbc46686628fdb 0x112c4cc43c7878e 0x130458182fa8cc7 0xfe450f4999897e)) (q (w 0x1cc40a8870e9423 0x114c3cd41518e3a 0x1dda3c4c7a70f12 0x235428a476b8ed6) (w 0x111c1ed82fd0b3a 0x5f45a64515888a 0x287e5db874c91ab 0x2cd2636c1c302f5))))) (q (q (q (q (w 0x8f45d24c97830a 0x1cb4294889a9933 0x118c3da87bb0dc2 0x21323dacb210f9a) (w 0x3234396484d81c2 0x1ca6148872b0e52 0x269a64dc5ed0ed9 0x1cae3b9872b0596)) (q (w 0x1ca626e87290f69 0x116c3dd855d03a9 0x1b0437885d10b9e 0x13743e687b50e52) (w 0x31d22e8c5ef03ab 0x12ac3c887250522 0x23d432a872b0bda 0x17440ea815f0f9a))) (q (q (w 0x267453b8a1883ab 0xea44e8866d09c6 0x1f3443986550de2 0x1eec3db87050596) (w 0x75422d845f0e32 0x1d520eac4dd0ba2 0x44a2e8c751191a 0x17443a947298172)) (q (w 0x1e845c98afc8ba3 0x172c2d7855d0752 0xb8a395c45f08b6 0x1e1c29482e38aba) (w 0xb8e5b782e28f6b 0xbc450c8bcf1351 0x166c10f8b7904fe 0x37c22283db05c6)))) (q (q (q (w 0x112c53b872b0f6a 0x1b0432a845f08a6 0x247444987cd0de2 0x320c2db872a85c7) (w 0xb8c27187cd0d82 0x11141ed89fc85c7 0x2e0c3d2878901be 0x174422582e30f3e)) (q (w 0x17bc171c1d509ba 0xbb416587748ba3 0x277a2e7c5cf0b5e 0x29a2395c27d0162) (w 0x1fa457e857d075a 0xa3c3e686c10a52 0x248464d478998ea 0x81453b87de8f6b))) (q (q (w 0x12dc25a83ad0412 0x23d43eb899d0caa 0x1e221d6c7b50f9a 0xeb43a88c7505d2) (w 0x24a1d6c5d105c6 0x1e260b1806b00a6 0x27821d6c3ad0ea5 0x5f4336827b1432)) (q (w 0x29dc29488610752 0xb2c25588b28753 0x1fda3dac7710f22 0x1ed429483a909ce) (w 0x195436086f10d52 0x117c22d87cd0e06 0x37c225844705fa 0x11141fa84530e96))))))) (q (q (q (q (q (q (w 0x112c229874b01be 0x7542e882e3075a 0x17fc2a7850e8753 0x134437886a90b96) (w 0x12ac47d87cd0e06 0x1e7c3b987930596 0xf6c1fa82fd0752 0x1d2c06f8445088e)) (q (w 0xb8c1d6844b08a6 0x4320eac1d50ba2 0x1d2a171c0b702c6 0xea62258453088a) (w 0x1cc21d6c1630285 0x153e5ed815b82b6 0x1d020eac1d50ead 0x198c24a416d82da))) (q (q (w 0x12563ff868f11ea 0x61412c81050551 0x3264513827d0166 0x416070823d07f2) (w 0x23d2154cbbf0b55 0x172e3a58453162e 0x100c17b840b16bd 0x118c5d185148ba3)) (q (w 0x23d435482a70896 0x1d443aa88630e06 0x17bc2e58b170a2b 0xf941b28a548b97) (w 0xb444c686f50b32 0xa9c48e8c6716e2 0x1e2c3e686f10e06 0x19e1da80668cc7)))) (q (q (q (w 0x2a0a3c9c04d1439 0x21d462247b580d6 0x198c3ea47b78e76 0x304a331c4ab0a0a) (w 0x198c3c547bb87c2 0x114c22d845f0f0e 0x174445b46639242 0x81e14782068ba3)) (q (w 0x24823c3c85b0e91 0xcfc53a478b88a6 0xea41ed88fb0f0e 0x118c3ea839b1746) (w 0x1e2c3a589210956 0x287610a8c9693fb 0xe4417a836d1195 0x1e2c3a54a5592d2))) (q (q (w 0x1dc43f187748f17 0x19544f94afd85fa 0x5f457e827f0f9a 0x111c058872b174a) (w 0x384490844b0752 0x27f42e5878b0012 0x1e2c08280088b97 0x7da082c9fd0b96)) (q (w 0x144a2e5c215030a 0xc7e49587df063e 0xc7c10187890e29 0x8041cd8b3502fa) (w 0xc7c3fd8008863f 0x269c13f828f0e4a 0x12dc25a8a7705da 0x267432a86a910ea))))) (q (q (q (q (w 0x1f3438188f50fae 0x1d2c22982cb09ba 0x1d3218fc76d0f22 0x273c56b4105820a) (w 0x174c2c785fa896b 0x1e262f881048b1f 0xb2c3b885970ee9 0x2f423c8c5cf0bfa)) (q (w 0xc942c28bcf0ab6 0x23cc2e9828f0a4e 0x1b841cd86f10b5e 0xe4425a47df8f9a) (w 0x163c0e68b510ca6 0xa3c546858b0b1a 0xb2c4ce82ed0402 0x1bc432a87df0eea))) (q (q (w 0x1b843eb839b11ea 0x6f430644b58f9a 0xc743ba8bcf0aae 0x1b7c14785f50b5e) (w 0x28a429387e70ba6 0xe6c53b84b5067e 0x1f5c32a86e10d56 0x12d63e6891d11ea)) (q (w 0x19041ca83eb1141 0x1fee05889408fbf 0x12d60ea87890969 0x7ec100899d0e8d) (w 0x1c624a0c047009a 0xf6c16583a901be 0x114c3a587910bfa 0x1d43ef45fd8b9e)))) (q (q (q (w 0x1dfc4de800a8e33 0x212c31485050ee2 0x19e43e686f113f6 0x156c437400b8ffe) (w 0xb2c4ce85fb0402 0xf6c38c800b0eea 0x129c27084b7094a 0x116c2e789410bfa)) (q (w 0x1bc432a8a1d08be 0x2438182a70f9a 0x114c3a5844b109a 0x7540828789096a) (w 0xcf2005c1050bda 0xe42014c5450052 0x190464541059142 0x49c3da8ad50a2a))) (q (q (w 0x2c02580430092 0x20d43db44b583aa 0xaac26e86630f2a 0x48c56a88f489c3) (w 0x12d600584b50012 0x1516229885d0e71 0x1c9439686ef0e35 0x8042a2844501be)) (q (w 0x1c02481270c6a 0x118c225800b09ba 0x220c2224545896a 0x2c131854509c2) (w 0x145225ac4b50896 0x1014004812715aa 0x17cc00584b5015e 0x4b40978008896b)))))) (q (q (q (q (q (w 0x322c1cd891489c3 0x12409487b50fae 0x8ac2d7858e8a2b 0x924100819f039e) (w 0x1a743dc8a5705da 0x1b84378839b0596 0x1f3464a87d70caa 0x2404c812509ba)) (q (w 0x138408c82630a2a 0x8044f08864833f 0x1cbc3da863502de 0x1d2c22587cd0caa) (w 0x4a402484dd08a6 0x112c229874b109a 0x114c3a5884d0012 0x75425a819f0896))) (q (q (w 0x30dc38a419f8016 0x12c0218640839f 0x9262f7819e8457 0x9240cf878b063d) (w 0x310c48a8c38863f 0x1f5c47a86950736 0x12ac24a44b58f9a 0x12544ce876c892b)) (q (w 0x80425a84631746 0x10c02487b503f6 0xc7c00581190012 0x2e92124c24903aa) (w 0x2bc51382a98552 0x2c18f8249015a 0x67a005c509033e 0x1d22005c00b0bda)))) (q (q (q (w 0x22444fd419f89b2 0x224416584d08493 0xc7e3a687550e8e 0x125626e8aff1689) (w 0x12d60ad81270a9d 0x2aea270c50516e5 0x22040e280270a96 0x57c0a78a1d0f6a)) (q (w 0x145626e8b45042e 0xf6c3aa88630491 0x35c3a882390166 0x56c0af8009016e) (w 0x2c28a831f0493 0x152c2c4431f83aa 0x51426682f506e2 0x2f1c16d805d03ce))) (q (q (w 0x9e41f98185052a 0x17bc11e80b304fa 0x2406b80b7063e 0x2d140ad82170a2a) (w 0x2c0a784dd02be 0x2d9c004431f83aa 0x244c1af892a8a2b 0x1a342db85b509d2)) (q (w 0x24743e987e70d2a 0x5ec0e684ab0f9a 0x61413f82950e9a 0x2bc1d4827d04f2) (w 0x85c28a80ad014e 0x4640af8b450ea2 0x75400584dd063e 0x24c0138bb4863f))))) (q (q (q (q (w 0x14c0358881098a 0x9221d4c2170f6a 0x2d140ad83a90bde 0x53c18f815f09ba) (w 0xe5a124c1d50016 0x2f32274c0730786 0xf7432885fb03a6 0x166c16588ad051a)) (q (w 0x1b844488c610ba6 0x1c0c15387cd0de2 0x163c1e188b687bb 0x22441ee82cb0e96) (w 0x35c10b80b3043e 0x1f3437886e1016e 0xea400487470eaa 0x13745a2815b029e))) (q (q (w 0x1d4412481d502be 0x1d22124c00b063e 0x10bc17e82ff09d2 0x9241ed83f70e96) (w 0xea400487030d06 0x2d140ad8751029e 0xc7c0ea815f09ba 0x213459c42498016)) (q (w 0xea400482490896 0x57c26e8b4502b6 0x2c18f81d5029e 0xfec11e80b28493) (w 0x2406b80b70492 0x57c0a781d50752 0xc7c0ad84dd168a 0xc7c0ad88310016)))) (q (q (q (w 0xf0c5f0400b8016 0xc7e00587568493 0x22721eec44b0889 0x17c44ef83fb802a) (w 0x63c00280030bda 0x1456457805089d3 0x1d322a2c34f11a1 0x109c0ac454f9772)) (q (w 0x63c5ef41598846 0x1457c44238006 0x7fc0d68c6c884f 0xb54420458983fa) (w 0x20b22c7c7550e62 0x1dc442459b89d2 0x38c18888cf088e 0xc46274854f0b36))) (q (q (w 0xe42274c0050c7d 0x11a421e859b826a 0x11c1cb45cf80a2 0xfb421f859a8bfb) (w 0xa444cf459b80a2 0x17f42cd46298a52 0x1441f68135087e 0x10f440488cc8b37)) (q (w 0x198e03a854e8c7f 0x133c20c8b270b55 0xc1c53e86630cd2 0x1e4c31f844109f2) (w 0x242cd85ef00a2 0x18fe2a7831101c2 0x24d22dfc2310b7d 0x61448646638b76)))))))) (q (q (q (q (q (q (q (w 0x18a41008b3503f6 0x80459a4669829e 0x5442d582750c52 0x19a427d84c90832) (w 0xe342df86630eae 0xecc09a88cd0882 0x18fc1cd83c10772 0x1d4c38e85090b36)) (q (w 0x37c3a8854f0012 0x20b4188805101c2 0xd4453a459b8bda 0x4d41f688b48b7f) (w 0x11a42e346298766 0x289c64c85ab08e2 0x171e028823d07f2 0x18fe1f685bf05f5))) (q (q (w 0x2431f85bf1169 0xc4431485090b8e 0x20b4028859b1172 0x166e2f6854f0bda) (w 0x1d542dfc8790ea5 0x10ac30b45c78ea2 0x5643e587db0dc2 0x14a43aa88631122)) (q (w 0xc4400441598eae 0xbf41ed892e8857 0x1f0449e85970ba6 0x1bc437b87b10dfe) (w 0x26a430bc5290a0a 0x19a61ed85968c7f 0x1882377c99300c5 0x112c23887570b5e)))) (q (q (q (w 0x16bc31f462180a2 0x17e440f85968c7f 0x1c662378a1a8e2b 0x1d2a38dc6690881) (w 0x166c3a8875302b2 0x9fc0be87d882b3 0x24056827904fa 0xbf421c84a50086)) (q (w 0xd3c1ca85cf0722 0x112c1888051119a 0x19f633e87da8e5b 0x11a409a85290e59) (w 0x11bc45f875700a2 0x1f942eb472d80a2 0x9e413e827f02fa 0x28ec0218009015a))) (q (q (w 0xe442e782fd0872 0x144466834f072a 0x22fc09a844b0622 0x1e9c5c187a50a0a) (w 0x14423784690e5a 0x297436882788e5b 0x10c0048125015a 0xe442e784391476)) (q (w 0x144466834f072a 0x16bc22585f10622 0x22fc09a859b0f42 0x11a4237872d0f46) (w 0x1b460ac859b00a2 0x237a396c20103f5 0x1d4c294872d154a 0xe34252842b0092))))) (q (q (q (q (w 0xfac22082fd0716 0x13e41cd8159109a 0x13e409a86d100a2 0xbea215c6d100a2) (w 0x12fc24e8441060e 0x1dd602887398982 0x1243968aa50605 0xfac22084a5071a)) (q (w 0x2409a850506aa 0x13e421587a70f52 0x166c18880510eea 0xc0e0ac86d1109a) (w 0x12452e872d0d85 0x1104252838d0252 0x13e41cd813507d6 0xd543cf85f100a2))) (q (q (w 0xc0c3d180090e72 0xc4402886d1109a 0x1cda181c1590b36 0x12943b48831059e) (w 0x21e41ed8381067e 0x141422586210fb6 0x1bfc38d43818b5e 0x15dc38086c105fa)) (q (w 0x17ec1c084f90736 0x18fc2ae8617094e 0x1d5c29485050b5e 0xc0c3a887530eaa) (w 0x166c188805102b2 0x184c38741598be2 0xe6c1e087470607 0x27b4468814f09f2)))) (q (q (q (w 0x17c4028875317ee 0x20bc0b5438182b2 0x110406f838b094a 0xf0409a83eb088a) (w 0x11c449b884d0a2a 0x56418880510702 0x23445ab88d88703 0x1102215c051026a)) (q (w 0x127c2158471100a 0xe0426084bf093a 0x5642cd831100a2 0x10ae24e8b328703) (w 0xbdc4fc88d909f2 0xe0441f8aa90dde 0x5662cd805102b2 0x11241c0c0e10011))) (q (q (w 0x153c41683111012 0xbf428287da8a2b 0x1b8437f86690a2a 0x233409a85af0ba6) (w 0x20b4028844b08d2 0x1d4429487550a9e 0x157409e85968a2b 0xe6c3a8852907b6)) (q (w 0x1443a9851509f2 0x166c0ac87550b5e 0x5642cd85f2827b 0xbf42828b108b2f) (w 0x13e41cd813d0882 0x1d5441680510a2a 0x1d443a985290b36 0x129c31f413d82b2)))))) (q (q (q (q (q (w 0x1d543a98751027a 0x4f60ac859b105a 0x71c02c8127009d 0x149c499817b02d6) (w 0x165c282855d0e02 0xbf41c5838d0012 0xe6c1e080e101be 0x24dc4f684450882)) (q (w 0x18c20c840f0b82 0x4f43ab8471126a 0x153c3a987550e32 0x1440ac882d0ea2) (w 0xf5a02cc59b0622 0x1f1c5c5413d93f2 0x1441df896311a2 0x272445f4159905a))) (q (q (w 0xefc4b1881d09fa 0x2dda28ac82d00a2 0x25ac28a8a3902b2 0xefc188882d12c6) (w 0x1bb20acc05900a2 0xc1c28ac8cb06ee 0x7c4546459794aa 0x10c00480ad04fa)) (q (w 0x232c21c85671476 0x130447183950b9e 0x11c423786ed0dbe 0x16402883bf0622) (w 0xbea2cdc5f102b2 0x130425f849f118e 0x164028859b1162 0x52c0b5459b82b2)))) (q (q (q (w 0xb6c064891500da 0x17bc11e82310012 0x32602884fd0622 0x16bc30bc8d3154d) (w 0xa4410f80c90eaa 0x7c45ac40c98e3a 0x173c064827d030a 0xddc1b6837b072a)) (q (w 0x23343ab88cb0ace 0x11c4239846908de 0x16402883bf0896 0x152064c75102b2) (w 0x24036817b0432 0x37c009829702d6 0x106422285e501c2 0x20744b484cf081a))) (q (q (w 0x242c2a08a7d0a86 0x1441df83111162 0x5ac14e89c08027 0xe542c58081005a) (w 0x4c17c8a071276 0x242c2a1854114fa 0xc440ac83bf0b2e 0x324458881d0b36)) (q (w 0x20fc009c05100b2 0x206070869e80ab 0x2a340f681f1009d 0xd4c598843b13be) (w 0x4a4148858e8193 0x112c3ab80590192 0xc440408009119a 0x144239871d029e))))) (q (q (q (q (w 0x154009854f0bda 0x232c2b3837b0be2 0x13e427e846f119a 0x153c0288059126e) (w 0x242a064c01300aa 0x1304466849d1666 0x14402c854f0192 0xc62064c0550026)) (q (w 0x23344c94159865a 0x154009854f11ca 0x16406483c50796 0x2a4c38e401380a2) (w 0x1663a3875500ab 0x1d5c0a7844b01f2 0x122c08487fa8193 0x129207cc40b0802))) (q (q (w 0x2df210cc355122a 0x142c06486af128a 0x20b400985f10bda 0x32602884fd09f2) (w 0x100405580b11085 0x1276009882d0bda 0x2405380ad1085 0x127410c84a5099f)) (q (w 0x23441a7847b0622 0x4c416805109f2 0xbea064c0c9107e 0x32426084bf14a2) (w 0x4c41f882d00a2 0x213c14a80588193 0x240c8885f02f6 0x142c07c89190432)))) (q (q (q (w 0x17c418885ed13b6 0x22c4225882d0026 0x32427e814f107e 0x205202cc75700a2) (w 0x16429b85ed0a16 0x26640648013105a 0x4c028882d0192 0x326522800880b3)) (q (w 0x142c0048ab71305 0x3e40c8876081f3 0x20f41878397008e 0x3e602c80130622) (w 0x1d5442082cb0e8d 0x1d5c14885ed0be2 0x1c7427e814f0896 0x16402884f908e6))) (q (q (w 0xbec1858b24893b 0x127426084bf119a 0x127602c801300a2 0xc2c29e87ab0169) (w 0x24dc26084bf05f6 0x4c028849d08e2 0x16607c854f00b2 0x2cd207cc1910025)) (q (w 0x2407c851d0b06 0xc441e288cd109a 0x153c009850b107e 0x17b402c8051077e) (w 0x16402883bf0a9e 0x1d4c1cd8302893b 0x53c2f88747093a 0x2cd22c7c54f00b2))))))) (q (q (q (q (q (q (w 0x2134004808b01f2 0x20fc028805909ee 0x3e62c783110a9e 0x10f440a8b150d5d) (w 0x3e427d84711492 0x127400980510a16 0x3e62a785ed107e 0xbec185833310ad)) (q (w 0x153c07c84c1097e 0x1640098051107e 0x25641f5813481f3 0x14428587ed08e2) (w 0x3e4009849d00b2 0x1fb463185e48667 0x2cdc223850b12b2 0x12741878333119a))) (q (q (w 0x16407c83b30026 0x12442c433380a2 0xe2c25284cf0026 0x2984524840b071a) (w 0x127441680130622 0x3e40288059026a 0x227402484a4899f 0x14941c6838b10b2)) (q (w 0x4c07c80590322 0x2df22c7c50b105a 0x2cf407380f717ce 0x64440a80750e56) (w 0x163c1f8840f0012 0x4d428584cf09f6 0x144199882d0be2 0x3e424e80590622)))) (q (q (q (w 0x20ec55a43118026 0x13cc0098a4512b2 0x20b2199c05900a2 0x16402883331076) (w 0x25c2188c31101f2 0xecc0098135119a 0xc44028805901f2 0x29b2009c31117fa)) (q (w 0x4c3a24059928a 0x11cc0a7805481f3 0x13e427e87570896 0x1d1c41f8051126e) (w 0x1c053835680ab 0xa1c40c87568623 0x39407b82cb147e 0x248c22280cd0622))) (q (q (w 0x53c27b8b0707d6 0xf1407c883f0026 0x2394466899300a2 0x1441e583c513aa) (w 0xda42524333907e 0x111457180a70622 0x15da188c83f0026 0x191c4398267060a)) (q (w 0xa2444b86d90daa 0x30141f58310860b 0x13dc309870f15de 0xe6c41f8051029e) (w 0x1d1c02a83330ea6 0xf9a188c7550be2 0x26a42bb809b0a62 0x191c4228873175a))))) (q (q (q (q (w 0x175c37586e30dd2 0xd742d78289060a 0x11cc46687570e3a 0xc4427d844b08e2) (w 0x89441f842100a2 0x1d4c2ae839b01f2 0x1d1c28580550666 0x24d204dc7550be2)) (q (w 0x1c3c3ab85ad079a 0xb2c30986a5165e 0x89441f8051029e 0x15741cd874701f2) (w 0xc163a885050ea6 0x11cc3ab887b0e39 0xc1427d844b08e2 0xccc3a9809b0ea2))) (q (q (w 0x17c43a380550736 0x3e43aa883f00a2 0x149c0be852080ab 0xc1614380f88137) (w 0x1c7a188c34f1199 0xcce2d78013132a 0x8943a8889f0c2d 0x1d5c0a785af0666)) (q (w 0x13f42f887470eaa 0x154188883d00a2 0x14423984710896 0x1d1414384288623) (w 0x189439843338026 0x8642528009024a 0x86649280130e8a 0x1a1c32382851759)))) (q (q (q (w 0xbf410c83db0866 0x1214067871d0722 0x1d5419987570a8a 0xc443a587470e8a) (w 0x17c402a801300a2 0x4d402842198896 0x1f3a188c05108d2 0x22443ab871d044a)) (q (w 0x298448387450eaa 0xecc188874b0e8e 0x15400980510432 0xc0c3a942198be2) (w 0xe6c1e0814f0e8e 0x86427c84fb1162 0x15602a80510be2 0x1d2c3a383330ea9))) (q (q (w 0xdb40f8858a8433 0x20f43b08c7712ce 0x17ec5c285528607 0x5fc2aa82250446) (w 0x232c2828aa70ab6 0x1bfc42283030ea2 0x1b8437187b10d66 0x11bc38e82890bae)) (q (w 0x22c4225847308d2 0x3e42a7882d00a2 0x1543aa87570b5e 0x19f42e342238a16) (w 0x14143a985af0a9e 0x1fb449c87550ea2 0x153c41680510446 0x88e28580550eae)))))) (q (q (q (q (q (w 0x1f042888265154d 0x1b0436287b10dfe 0x1d4429485050aee 0xefc3a987ed0aba) (w 0x14428582230736 0x16bc07c854f105a 0x88e02a87550eae 0x179400d80f701c9)) (q (w 0x2cdc5228761088e 0x11c42a78013061e 0x162200dc82d00a2 0x9fc1a685f302fa) (w 0xe3438085270bd2 0x22d422080cd05fa 0x2374282840f0b82 0x142c2ae801b0ea2))) (q (q (w 0xe6c4fc80f90eaa 0x11c409a87530766 0x22c42a78051105a 0x88c238893709f6) (w 0x1542a7882d00a2 0x1d2a02ac5ed0037 0xdb44bc40cf819e 0x2334225854f107a)) (q (w 0x1d5c239871d0512 0x15407c882d126e 0x88e02884fd029e 0xac42ff84910e99) (w 0x195c10f864b108a 0x16b417685ab0caa 0x10e42ad89950596 0x88c2848a551196)))) (q (q (q (w 0xa24237844b0a9e 0x24dc3ab84730e3a 0x13f40a780f9105a 0x6c2f7874700a2) (w 0x1f044bd422380aa 0x1af435b80cd0c8e 0x140c2d189031222 0x20f41878a49067e)) (q (w 0x76c1be42658896 0x5f43698b5103ee 0x4c1c882fd10c2 0xfe4506826a83b7) (w 0x7dc1c7800902fa 0x155c0dd81fb00ee 0x1acc0ed833f06a2 0x1b8410086470f62))) (q (q (w 0x1d4445288110dd6 0x88c3a9855d04ca 0x112c00d854f0bde 0x11cc38e8289119a) (w 0x20b402889370eae 0x3220edc05501f2 0x88e41e896706a2 0x76e02881db09f1)) (q (w 0x9a42ea821f16e9 0x1b1432387c1060a 0x1d5c29485770d9a 0x1d4428486630aba) (w 0x23341f680cd12b2 0xecc09a86290ea6 0x76c1cd83bf0772 0x20b407c854f00a2))))) (q (q (q (q (w 0x1d4200dc01b00aa 0x16b429e855d0e2a 0x17942f4875307b6 0xc143ab89f11686) (w 0x9fc3aa801b094e 0x9ac04d85d480ab 0x1bec37b86470f82 0x1d4c22389a9019a)) (q (w 0x129c0288b030616 0x26e2d780f90036 0x156c2c5820105e1 0x1b8c32f88450bf2) (w 0x242c29385d50dd6 0x26a20edc01b094e 0x1d440ed87530d4e 0xbec25385af0136))) (q (q (w 0x233427f814f097e 0x26e028801b0982 0x1d5c46c853d0855 0x15428587550136) (w 0x130446684bf05f6 0x126a02ac01b00a2 0x6a04dc2fb060e 0x26a0edc0511696)) (q (w 0x1540ed84bf0982 0x1562f680510036 0xbec19484f31649 0x14400d84bf0982) (w 0x17c410c405580aa 0x127c512409b80aa 0x236429e89f10a8e 0xbec04d875711a2)))) (q (q (w 0x20fc00d84bf0982 0x1562f6805500a2 0x165c41e836b12cd 0x20b400d8051077e) (w 0x1d4204dc0550a9e 0x26c3a987ed0c7e 0x1d543ab84a70a16 0x15400d882d0a9e)) (w 0x3b7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,74961887142613322434355294),(7,59485062437019035034756677438475403335),(9,1499231),(13,1802335),(17,65289410570967669760229511),(20,4888595568657767060404891605606545),(40,1835103),(42,1794143),(44,8929264587446643253417),(49,75264561576132710451806408),(50,995390085313699978),(51,72845492303143909704466573),(56,1040445877024596103),(64,69521315270132644193656966),(65,71334740848004539675189385),(77,16644972639),(80,8117414157133615882380),(90,1121529363693281496),(100,8523368657784717525126),(103,117657945169943),(116,117659959230615),(117,12618090910408166268998),(124,778294),(127,604180330333784201347477020825),(130,1085484072322023622),(143,2139948428184489377798),(153,119859250954395),(154,123709286916303),(157,13651113095330338922551),(158,75264561576121164908560528),(160,121508719665298),(168,85772108693537),(172,1049465170840576134),(173,10469777441),(175,10201341985),(182,4543695556892443121413238981492870),(185,222104838832168),(191,13208413748962376736809),(206,13892731023),(207,1558358726942613530),(220,70124486732194071539032209),(223,1103514961828012178),(231,8043708236831950323793),(232,2250764014361141116938),(234,9150666050926625431646),(237,16644980831),(242,544750745893543643508466991252),(244,8744693534779314937998),(252,96768164479019),(259,1441218403963764753),(262,4132304886632550826000),(273,69823509836056703176138886),(277,8486466158036507517062),(283,9003105606938620502163),(287,616567893005251421379734683830),(292,1085487920612253835),(329,118479157797546218477649944),(338,136351858475160),(339,3449203),(340,5030639288877022623496438497558675),(342,916185041101049062167285293083),(358,1414162722278776874),(366,12685099164),(367,569519219266552935536223912070),(369,55616380669045303061651592),(377,220457719136328),(386,8120950841),(399,9150620989088540139614),(400,931039112868096016611281748041),(401,1008923428546789520),(413,1049431081818857606),(416,27506161805062804009533446),(419,1121520016703504534),(432,199018182058061),(444,121510666248348),(448,968374535333167238),(449,1504252308690165830),(468,596753293527842446849910907019),(470,56825306493165181198278796),(477,132505044328590),(483,8302003221998886633617),(490,828762948696940715),(492,72543814313632103021019278),(494,118211594076249),(500,34458149440711615975153682),(509,837760800290586759),(522,136355885498585),(523,66498926925102680015872140),(527,73752592532275843088703636),(529,113811937222791),(531,1089973376687194247),(534,972895730300936330),(563,36271058496239748084465688),(565,70428415458710186940809350),(574,1085491220019675289),(579,136903761952921),(583,102816149545099),(586,1085466478121852961),(602,842258351462817825),(610,66196547657538609962229900),(616,63778184716348),(617,175933739196448),(618,12987052816778052313120),(619,34760233285634986286137366),(620,1558296054712623130),(621,34760454700609265621196879),(623,1794162),(624,13355960679953819361322),(628,8929206034601757237383),(632,133056410730662),(650,9150670554528803848392),(663,1612398074985767010),(666,36271648864101102147436584),(668,1085494517279621265),(674,9187491979034602627275),(679,14631419999),(680,940939005408687941401866231834),(690,4169455099202062680104),(692,1080994213435416718),(698,36574175444404037701009440),(714,940939013525358918276846411805),(720,134704335896755),(735,8854982154164328136778),(741,132503433461929),(742,940945655496914586780666634288),(744,599232500292500697545736077446),(757,9187577545777181294761),(766,936862535571259531),(768,3539038),(769,3099395317538511470598),(770,216055242899462),(771,1121529912375025817),(772,162181455118376),(773,2140020494574620327942),(774,224853617901608),(775,226506979377212),(776,3449143),(777,508950742317662225),(778,3547451),(781,13872496536165609562167),(783,3318043),(785,216057524879400),(787,9187564032779745624237),(788,8966131047950527881366),(789,436900846807416861),(790,1121528813467541680),(792,2140056523923073073162),(794,96768433021074),(795,972895730972352647),(796,1396182408629731366),(798,3350835),(800,8486466158039661658246),(801,522468138336845856),(802,98416425255046),(803,3547447),(804,8043708243427744768027),(805,3383611),(806,3416379),(807,8043712772873949134986),(808,544998783139414076),(809,136355079839911),(815,3547457),(816,218258695880776),(818,972895730301067417),(819,222657614946376),(821,7896143326083057901707),(822,224306009833544),(823,1824024375511933004),(824,1878064824006098994),(825,1040449725315334286),(826,3383631),(827,423388398121246790),(828,3514703),(829,108208048433055081740124230),(831,3383639),(832,34760011924705551143452694),(833,3449175),(834,3514711),(836,132505379938449),(837,3383643),(838,3416411),(839,3514715),(841,12322888962033217830991),(844,299616551934922590019721297952),(845,3023201),(846,423371354281492506),(849,4464639043075850993704),(852,3449191),(853,3416427),(854,9187568539678377894089),(855,127005942538390),(856,4543799540227452726747481758023706),(858,1103514963975757970),(860,3481963),(861,2974031),(863,1657386792259428431),(867,7969930299079226622057),(868,409871001766641678),(869,13577312604388663763017),(871,121510196502728),(873,968388282986971275),(875,1121528812594897041),(877,297140974715045566830726447156),(879,9150670554527931392200),(882,8265118744350733107257),(883,1040449725315760270),(886,9150670554527931400392),(889,1085495068646301872),(890,63778922938460),(894,594273484292761436827440349272),(897,3440734),(898,3473502),(899,4243215057748501389391),(900,837771247530205330),(901,7140022264638931450027755482890272),(902,7600761199081552486428),(915,1117015863091470423),(916,65288783476244755810246792),(917,8929174493463661822102),(919,83571004678233),(921,1116992773615460380),(928,435805674616520401644369838214),(929,111829881506892948957519927),(942,9150593984536427307062),(944,1040455773166624934),(949,9150593984536695742522),(963,113255872421970),(969,114363102224523),(982,14832836817),(983,113813011112078),(985,9150621011627119288416),(988,51681073430560),(989,13651108585133172252722),(990,113813212446865),(991,238048025903136),(992,3449209),(993,3088705),(994,4464634540572849602592),(996,119311441690777),(998,3383390),(1000,1013428677374058641),(1001,544999332895195192),(1002,436900847076114464),(1003,436900846807679008),(1006,131951059804241),(1008,3481959),(1009,517970588305244198),(1011,544992735825428536),(1012,4464634545523806421080),(1013,1855549574715605048),(1014,74962330121229603585056975),(1015,134704336044232),(1016,968382784086392978),(1017,977397681265098894),(1018,423388948615282714),(1019,62129387061328),(1020,116562259992721),(1021,116010826260627),(1022,954876934080757899),(1023,3506270),(1024,423369154989801494),(1025,968386083359498375),(1027,1441184320109936669),(1029,175925820325936),(1030,132506722082992),(1031,118211527385238),(1033,1121528814205984944),(1034,127558852821175),(1035,1121523864993988761),(1037,11437499272096421175334),(1038,1085491219751624864),(1040,3514721),(1041,4464548966684787441689),(1042,3579078221850168655904),(1043,3481935),(1044,9187564039926302974112),(1045,56826413423925238221193362),(1046,14631485535),(1048,120407060603014),(1049,2892123),(1050,707150362641645626),(1051,102814874558598),(1052,3984920108319317123101),(1054,1040449725382910154),(1057,127005875388566),(1058,3416445),(1059,1121530462063755417),(1060,1117015865104793657),(1063,828762948898177171),(1064,12550070355),(1065,1013423729370775712),(1066,2842718),(1067,127558852591799),(1068,127005875323022),(1069,50583642456143),(1070,51680267993117),(1071,1085491219147366566),(1072,13208413754460270542886),(1073,16241188963),(1075,233653469462570),(1076,113812004274315),(1077,972895731307430035),(1078,118211795427475),(1079,9150670557827942449320),(1080,132505715417264),(1081,3481969),(1082,123159933321309),(1083,1080987070167130256),(1086,12987016787981838319633),(1087,981898531508961418),(1088,6494024117452704669832),(1091,936862535705018507),(1092,128107534688406),(1093,118207567044679),(1094,65289669010057027776749704),(1095,4464634542775094444088),(1096,16643956851),(1097,3416435),(1098,127008760782983),(1099,1666398390298755122),(1100,102266461053066),(1101,1693419988063158328),(1102,102265722617994),(1104,132505379938511),(1105,1657439569421631536),(1106,13872496541113814548536),(1107,1121528813870399654),(1108,12684992654),(1109,11409891470),(1110,51681006338090),(1112,1085491220020134095),(1113,208914793332796),(1115,8486470663288824971398),(1116,1013428127551529110),(1117,8302003220902328230038),(1118,202317723467824),(1120,118211594215559),(1121,121510599164104),(1122,995413729243439254),(1123,1085485721589465289),(1124,1080963428250878096),(1125,9150670557827942711496),(1126,123709622509772),(1128,136904298930380),(1130,1612380483537928295),(1131,136351858401432),(1132,1121529363693240532),(1133,123709890977992),(1134,9187577558973267247304),(1136,233653469265962),(1137,1085491219147604166),(1138,132506252378321),(1139,123709555318944),(1140,614086269606646240061766762648),(1141,1013429776415981724),(1142,119310837670039),(1143,136905573990569),(1144,828762948898070675),(1145,544998783139381304),(1146,436900847076180000),(1147,123709354016928),(1148,1085489020191482032),(1149,53332421525578),(1150,175925618802717),(1151,8855450584058294812829),(1152,15906611372),(1153,199019188731978),(1154,1121528813870252208),(1155,123709622419609),(1156,132505110650929),(1157,132506722214096),(1159,1040430481446068370),(1160,1040449725517127830),(1162,114363102093451),(1163,61057026490673648194666635),(1164,1085494518957400233),(1165,8855450582408893153424),(1166,3407966),(1167,436900846807285789),(1168,53332421574688),(1170,114363102478471),(1171,1121530462130856089),(1172,4169401060405050572832),(1174,8486475169637500305608),(1176,8486466158589753508040),(1178,75264635363109005894017224),(1179,1121520017039089872),(1180,123709823778905),(1183,824256049930616982),(1185,1121523315976634537),(1187,8560329705974331457736),(1188,127008761307271),(1189,1121530463808970968),(1190,123709555343393),(1191,9187577558973266985127),(1192,75264561576132708304060583),(1193,75264118786712700272099528),(1194,1121530461929537689),(1195,1116992769454735392),(1196,1040450275608510671),(1197,1121528814205984976),(1198,62128715857968),(1199,4169450593402606714912),(1200,101167351906343),(1201,8486488679886492393677),(1202,1950089428668399638),(1204,981899081869263046),(1205,132506722107596),(1206,27448025128),(1207,9187573055923462799573),(1209,119861331779735),(1210,123708816728209),(1211,544987235649716256),(1212,72846488431799447536992288),(1214,25390246441298028774383656),(1215,1121528813870358736),(1216,986402681496641678),(1218,1040449725516660871),(1219,9187573055923462873301),(1220,14020610977884839313457),(1221,111834788989416825252872242),(1222,126034796857415832447967314),(1223,569518312424587249826945130696),(1224,1666466560019808338),(1227,75264524642109967228846280),(1229,14020647011079904788537),(1230,51681006321696),(1232,130304208887976),(1233,132506990542953),(1234,15827743316089871466576),(1236,1711434386572714076),(1237,856719797112265680849350508615),(1238,8929206035155875692742),(1239,1085494518957547718),(1240,1085494518957662409),(1241,132506990485703),(1242,12322848430735546228806),(1243,130305953980587),(1244,1040449725516931207),(1245,208914994790459),(1247,8302030247448095752349),(1249,127008761258150),(1250,226503153811488),(1251,1085491220020101280),(1253,1441218408795824169),(1254,1121529912375042229),(1256,114859759324594629203525692),(1257,36272091640024608841080881),(1259,1089990971021205705),(1260,8929264583050610270409),(1262,121510733349021),(1263,8929061901822569136274),(1265,136905574121529),(1266,1121528814004502732),(1267,136903762043084),(1268,1121523315976560841),(1269,8560329705974532849870),(1271,9187568552323835470040),(1272,1121529364297220297),(1273,175925820325920),(1274,8597223179276330131606),(1275,175925820260384),(1276,136905439715529),(1277,522480785271013458),(1279,842273746773524627),(1280,132506655072457),(1281,134706416484541),(1282,65288746528717261354746001),(1284,121510666264714),(1285,29319919527920163071852576),(1287,1121528812259606729),(1288,8966158069548157690003),(1289,8486479672687237652682),(1290,1612351895497400390),(1291,1121515068766748853),(1292,224857711607857),(1293,8929206035155875651785),(1294,132503433453707),(1295,119857236893723),(1296,64383048328715367900954771),(1297,121510599155912),(1299,1094493471136735379),(1300,132506722107595),(1301,9187564043225576104141),(1302,1121528812595175628),(1303,1121528812326559913),(1304,1117015867454570701),(1305,981902930227093705),(1306,113812742193227),(1307,133606837706953),(1308,1049465171377447046),(1310,13208332681419164295238),(1312,1630356946144419851),(1313,1089990971155439762),(1315,1040449725315375251),(1316,9150666051479267909830),(1317,12618090910408166268950),(1318,208914793332765),(1319,8966090515553747280019),(1321,842273747645841542),(1322,74962293182698311858643142),(1323,423371354281426970),(1324,71333560143779537324466315),(1325,8892375600151817486536),(1327,1121528813870399686),(1329,134706416558269),(1330,9187582063672540201140),(1331,1121523863249158325),(1332,4464639049123836264488),(1333,931005871208383140415272714336),(1335,972895730904776839),(1336,136351656902713),(1337,65894168840374084862853258),(1339,175929981050912),(1340,1711543786435682336),(1341,123709890822301),(1342,1013428677374443677),(1343,8744693553474032943246),(1344,96768164503687),(1345,132502560841870),(1346,132502762373262),(1347,9187491977385066758328),(1348,113813011087499),(1349,1035927981263011974),(1350,9150670554526454775980),(1351,132502292406414),(1352,4464630028177330602016),(1354,1013430876330262673),(1355,8117409665079062012051),(1356,1049465169229701254),(1357,127005405561001),(1358,544755278406032920444406988938),(1359,1040448076048335047),(1360,113809252540550),(1361,1035947225669755014),(1363,1666395641519857714),(1365,13577312602188029493265),(1366,123155772473377),(1367,12986944728738331623453),(1368,114363102478481),(1369,102815814008966),(1371,118209782145162),(1372,15906513068),(1373,132506721845420),(1374,1278013),(1375,103916399624358),(1376,8523413693231168536710),(1377,12416532649),(1378,127008760193063),(1379,995415378779332754),(1380,65894427117316265315844242),(1381,100616723611783),(1382,66800715464475091397607563),(1383,1085495068646342832),(1384,73450730012249808406995078),(1385,118209782366343),(1388,8302016736649549185180),(1389,56826413423925238221193367),(1390,1035927977571672118),(1391,102815478538382),(1392,127558516785254),(1394,127008761053319),(1395,842272098177138833),(1396,80274080784518),(1397,9799082127),(1398,127558852501670),(1399,123709286916241),(1400,11812397191),(1401,127005942538416),(1402,132503232192680),(1403,16174710961),(1405,12483764393),(1407,132503232192657),(1408,65289410570967669760229521),(1409,132506655137993),(1410,50033148420110),(1411,1085491220020134100),(1412,14630379595),(1413,126457662332999),(1414,846779545691775003),(1415,9039918025895102906524),(1417,4908912642396202648349303235002568),(1419,14630527069),(1420,136904701657257),(1421,981896331680506002),(1422,123708951314577),(1423,118761685573767),(1424,614091408353108351236677763128),(1425,9150670554526656102568),(1428,1080981022584717456),(1429,72543851202621599353782416),(1430,1103483076057931942),(1433,8597218685024632193230),(1434,11812520075),(1436,117655865139289),(1437,1085491218744606873),(1438,15637749902),(1439,981898531710288010),(1440,136905372336297),(1442,15033565217),(1443,1013428127618662560),(1444,65288783476248604570755208),(1446,1612351895497400358),(1447,128106460790951),(1448,130304611582118),(1449,130305752514731),(1450,933978),(1452,9150670554525783654568),(1453,132502963716201),(1454,8523413690482456576143),(1456,9150670557824788332711),(1457,101167351849095),(1458,569518312424582741825109966982),(1459,96767426314379),(1460,9150666051479267508390),(1461,123705595469969),(1462,124806852157619),(1468,968375087236792473),(1469,38219868960784299843084204439432773766),(1470,9150666051479267631272),(1471,842273747646120104),(1472,134706416476340),(1475,13208413755560453529670),(1476,616568195199875894981376540872),(1477,69521536640073127620591777),(1478,13872496542763753201720),(1479,508957340796944432),(1480,6899911046515666509959),(1482,10403111055),(1483,842273747109200022),(1484,995413729243398294),(1485,120960776274016),(1486,136903225057464),(1487,1103498469489172659),(1488,6936818046012461760659),(1489,118209782145048),(1490,968375087236792467),(1491,127005942538418),(1492,74961702814824861019668632),(1493,1121529363692978356),(1494,11437499272096421175318),(1495,136901614297260),(1496,1035947768780972122),(1497,1008926177123631179),(1499,85768014356507),(1501,1085495067438088337),(1502,1094495120404390089),(1504,1819518574713471015),(1505,118207768879242),(1506,1121498024188764299),(1507,4543799557155107736773363735101585),(1508,508958440241365009),(1509,6936696433977169379421),(1511,224306882388040),(1513,6863017558368784269427),(1514,15053088161831360036940),(1515,1324114368224616471),(1516,9150666051479267491982),(1518,113811266027659),(1521,97313087774752),(1522,1121530463808970936),(1523,1121530462734844057),(1524,9187564043776405405867),(1525,1085497267669303441),(1526,1013428677307007121),(1527,8117553800061904306330),(1528,1657386792259280913),(1529,1396207697397170198),(1530,9187573055923462873297),(1531,8486515704233438339277),(1532,1013428677642551441),(1533,1013429227197423769),(1535,1049465169229701263),(1536,1013430876934668495),(1537,1121528813467697312),(1538,123709823328401),(1539,130306960687304),(1540,1085489020795486384),(1541,9187491980133442781341),(1542,1121520016233332893),(1543,72845455256526777952116878),(1544,75264561576132708304052391),(1546,837770147817423017),(1547,824242854582894726),(1548,517970588305276970),(1549,103916131229862),(1550,1089973376754573481),(1551,1121520017038999712),(1552,9187491975182486315153),(1553,103916399558813),(1554,13651113095329869389874),(1555,1121528812326486185),(1556,1441182120080048145),(1557,66497856824778177679360139),(1558,113260167282749),(1559,1121528813870096557),(1560,113810863341703),(1561,1121523314097201318),(1562,1103503417291497651),(1565,1121528812259319953),(1566,102815948218510),(1567,100616656527502),(1568,1116992772810154000),(1571,1121528813870317752),(1572,6493974569610130817105),(1573,436900295977967656),(1574,72845418363038630533013646),(1575,66498483964537087903039633),(1576,39216688545572550453213186462837874828),(1577,1094492919233421465),(1578,62870046285209169762017416),(1579,75263602219316446341030067),(1580,4243174508307478405146),(1581,1121498023584923801),(1582,65591937173778705698422924),(1583,98967926169768),(1586,68010194907120753219731610),(1588,465519862336850895076083253388),(1589,4169401061505166336032),(1591,1008927827197329617),(1592,8117553796212875042955),(1593,1040450275608486038),(1594,4464621029226762141752),(1596,1103514962096447634),(1597,1085494515601866921),(1598,8966090515552203628697),(1599,123705326968925),(1600,1657386791789264913),(1601,63779258482780),(1602,1040455770616176806),(1603,1040455771018895529),(1604,986402131471908998),(1607,1013430323420274833),(1608,8486484108109022879815),(1609,6937153602757642903437406078885910),(1612,1094492919300546707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21143a382cb1165 0x1d4445286e30bde 0x288c38e883d0512 0x153c253844b08e6) (w 0x20b40ed875701f2 0x14400d809b0ea6 0x19142d5421980aa 0x1b4c00483f916f6)) (q (w 0x223c2d685090026 0x88c3a88529060a 0x1574416854f03b6 0x1d5c028809b0ea6) (w 0x18dc00d84a700aa 0x154416854f0432 0x1542a7882d1466 0x1b3418289648137))) (q (q (w 0x14a42d58577043e 0x25642ae87510a12 0x1d4c1f68419019a 0x13cc1df81350c52) (w 0x6c028809b0736 0x76c3ab80f90a9e 0x1ca204dc055105a 0xb40b580d9053e)) (q (w 0x242c5817b042e 0x4c42f86d31202 0x18dc53e801b09fe 0x14404d84710a9e) (w 0x2a642a18055105a 0x18dc111801b016a 0x153c04d805108e2 0x3e60098055105a)))) (q (q (q (w 0x3e40edcb8911b9 0x11c431b82230036 0x20b42a7809b00a2 0x106411f40f980aa) (w 0x11c400d801307da 0x15441680510136 0x111406c816a8433 0x1ef403a800907f2)) (q (w 0x86417d836b072a 0x18dc111850901f2 0x11c453e84ff0a9e 0x14400d882d0136) (w 0x5941bc40f980aa 0x86431b80e48433 0x3e450d8a4f1172 0x153c00d801309fe))) (q (q (w 0x20b4028809b08e2 0x256446e401380aa 0xee409a840d0832 0x26c2388013077e) (w 0x6c02a882d0a9e 0xe9c309401380a2 0x1461058b8e8037 0x27aa02ac30d0885)) (q (w 0x6945a0409b8a6e 0x86623984fa81f3 0x14dc2e082a30bd1 0x16aa111c94b1286) (w 0x2a2a11fc40d0832 0xca422042658392 0x14616a80508513 0xc0e0f081d7009d))))) (q (q (q (q (w 0xbb2182c85509b1 0xc46159864b0caa 0xcce165801312ad 0xd3600c8015088d) (w 0x1cc43a9855d1071 0xd5e009874d0e92 0x111c2d3865304f9 0x2edc1824379888a)) (q (w 0x129c009874d0e92 0x1d22182c5ef0e8e 0xe3e009874d0cee 0x3940018b1f07f5) (w 0xcb4444844107f2 0x13d40b2890b14f6 0x13fa1d9c5ef060a 0xc1426483b311ca))) (q (q (w 0x1d4c00d870e8767 0xf2e0b3801b8e92 0xece1d9814f060a 0xf6c1f3c7870e99) (w 0x29ec19483f18882 0xc1425383b309fe 0xfc21d9c5ef0e8e 0x13d44858a7b065a)) (q (w 0x132447284ff094e 0xfc40a783ca87e3 0x57438e43cb860a 0x1c3c06f801b07f7) (w 0x132453d8aef101e 0xfc41d983cb09fe 0x6e2f78747060a 0x31ba1d9c2cb1045)))) (q (q (q (w 0x262440543238646 0xf2e16586550de2 0x19d434589ab0705 0xde21f8c013068a) (w 0xde606f8c7d053a 0x13341bb8be30b15 0xccc4bf8b33081a 0x4c5a283231216)) (q (w 0x1d5c1d9871c8667 0xde41d9c0130e9e 0x10ae10886268853 0x2734599817b081a) (w 0xccc214897f0a86 0x6c191890b094e 0x110417e838e8647 0xe6c1b884cd081a))) (q (q (w 0x1f3414383ca8667 0xe3e00987450eae 0xf2e1bb82170b15 0x25fc599840d099a) (w 0xc8c253890b071e 0xcce00d83330036 0x2ccc0bd840d0dad 0xecc4bf8543139a)) (q (w 0x6c4858379094e 0xeca1bcc3330646 0x111449680df1296 0xf3c266840d0832) (w 0x129c199837906e2 0x183a191c3230036 0xe8c3a9433387e2 0x1d4c1d1833286f3)))))) (q (q (q (q (q (w 0x1d3c3a4874d0596 0x1d1c00d8323094e 0x21142a8401b8bde 0x27cc32a86570d16) (w 0x29ec14886490622 0x11bc16587830e46 0x1df43bd847108e6 0x2672188c013094e)) (q (w 0x197c26943238026 0x1d345db84d90d22 0x13cc2378c0914f6 0x6c188874f094e) (w 0x11bc53d83568623 0xc443a7801b0667 0x136400988548623 0x29ec10b815086af))) (q (q (w 0x13cc239846f1812 0xdc410b8c0882a3 0x104c0a884cd168a 0x544199874e82a3) (w 0x1be20a8c01b0622 0x4c5054311934a 0x1254629838e8667 0x804199815f08f2)) (q (w 0xdc42538c090896 0x6c20984dd099a 0x4c47a433382a2 0xe8c18888b2871f) (w 0x1d2400982cb0ea6 0x6c22584a70666 0x6e2f7874702a2 0xc8a0a8c5bd1295)))) (q (q (q (w 0xdc447c43118402 0xece05487088667 0x1f321f8c29d16f1 0x15743a944298026) (w 0x110e00987d48867 0x1f42234c3451205 0xc344014491879a 0x56e0ad874e892b)) (q (w 0x43a24dc2170a71 0x1d2224ec0b701b2 0x29c4178437986f2 0x1c740a98730897f) (w 0x1461d38050899f 0x2a021d3c17518f5 0x11cc27f44d38326 0x13de0c48c3289bb))) (q (q (w 0x14e618a81930a49 0x151e20684131259 0x1c3a2a7c41911b9 0x1fd20abc73102ae) (w 0x25cc13c45898026 0x13fc1e881568b1f 0x151c5894597829e 0x1a622cdc01b125a)) (q (w 0x2b4c1c045a38026 0x4c217438184fa 0x13be00984ee885f 0x125a275c01309d5) (w 0x4c24944978026 0x13b600984ec8927 0x10da21ac0130869 0x4c21844378026))))) (q (q (q (q (w 0x126600984988863 0xe1a1c2c0130709 0x4c1c443878026 0x169e009885c8713) (w 0x20022e3c01311e5 0x4c3e945cf8026 0x180600986008c1f 0x247230bc0130e05)) (q (w 0x4c3ff46218026 0x18a600987048c4b 0x26d22cac0130b29 0x4c3eb463f8026) (w 0x192600988ac8c8b 0x1fda315c0130c55 0x4c3f1464b8026 0x195e00989fa8ca7))) (q (q (w 0x1bd2331c0130fd1 0x4c32846698026 0x19d6009869c8ca3 0x2f2233bc01312ed) (w 0x4c2a8467d8026 0x1a2e009895c8aa3 0x3062348c0130f71 0x4c52b46998026)) (q (w 0x1a7e0098c588d3b 0x31d2352c0131641 0x4c64146a78026 0x1ade0098c928d67) (w 0x1c2a35ec013155d 0x4c3f346c38026 0x1b36009891e8d8b 0x2632368c0130df9)))) (q (q (q (w 0x4c00546d38026 0x75600981d48017 0x15d236ac01318d5 0x4c18f45758026) (w 0x2f9429b8a648027 0x6c60d88b34863f 0x263a374c0151595 0xefc2c5893106da)) (q (w 0x1bbe46d859a8dd7 0x1d1237ac6850869 0x151450940cf819e 0x16aa37cc471077e) (w 0xc504458f8b1e 0x65a37ec2df1262 0x13e237fc1fb002e 0x1e40fe470191b6))) (q (q (w 0x7ea381c197166a 0x13a2382c1f717fe 0x70c0f544e9802a 0x311c12d8b8083d7) (w 0x14c0a247099296 0x1174230866c8e17 0x118612d82a288bb 0x3e629b80f915d9)) (q (w 0x1c5613f820115e5 0x179238cc2ef05da 0x2b0238dc297165a 0x83c269871f8a16) (w 0x75c374871e8e53 0x75e0c886af15e6 0x13fa374c06d072d 0x8bc5d2471f9812))))))) (q (q (q (q (q (q (w 0x1cb6070886a845f 0x1fba39cc0e314dd 0x1dd62f485e50a82 0x12a61ce84a909d9) (w 0x7ae16c805d03d5 0x30723c3c0850439 0x2cb45f24789835a 0x1c073478b852e)) (q (w 0x27430147918006 0xa640dc4795880e 0x24120c6c18d0a76 0x14d20dcc95b03c6) (w 0x105413042998346 0x14d63d68116882b 0x43c3cfc7ad012d 0x197c37889d08f43))) (q (q (w 0x1e8e16586010852 0x18823d2c06d18a9 0x1c5b347a9908a 0x51408180968f57) (w 0x197c30047b180be 0x1ede6188aa08f6b 0x13a3dcc1f310fd 0x1492033c39500ce)) (q (w 0x7c43f45258322 0x16261f085888f8f 0x14ba3e5c3e10931 0x7640bd47cd8fc2) (w 0x1f3e2f2825711de 0x7da3e9c2a118b5 0x28bc2f446ff8dfe 0x1f5e59985e08fab)))) (q (q (q (w 0x27123eccb1307f9 0xf8421b47db8852 0x1dbc403873c8fbf 0x1f8e3da82ec8e7b) (w 0x75a3f2c2a70c2d 0x146a3f3c6af01be 0x1b023f4c9470652 0x17ea3f7c57d0852)) (q (w 0xd141c247f58f52 0x19c633886208fef 0x2523ffc3c30b15 0x18a2400c06f0042) (w 0x29ec23e480391c2 0x12ac275447d9676 0x202603e8c5c900b 0x25a408c53b0b19))) (q (q (w 0x51240cc05f0792 0x106c065481f816e 0x208e12b8a668197 0x11862f084610bd1) (w 0x1fd2416c6b90c51 0x321454d482f8aba 0x1f8431448398312 0xe5c1a78a9e9077)) (q (w 0x9021a7c7f9072a 0x120c24840b18162 0x20fe1d184ee8923 0x3202420c1931861) (w 0xe3428f484b8416 0xe5228fc1fd0b1a 0x11f2426ca2903e2 0x10a43f5447d82ca))))) (q (q (q (q (w 0x1c140ba8aba8fd7 0x19e431248558dfe 0x217e5a086fe90bb 0x161410085270f89) (w 0xd1440147c58b16 0x219625584429007 0xf84435c3450931 0x1d243a6875510f3)) (q (w 0x220e3d485fe90f7 0x19b2442c36b0721 0x1a4a226c44d08a2 0x12e4221469390ba) (w 0x1bd637a86248973 0x82c191488985fe 0x227e1658882911f 0x288a452c5af0cd1))) (q (q (w 0xcae1ca83970656 0x22b649b84710ddd 0xaa159c5510565 0x69c03f8011020e) (w 0x17a419e8523072e 0x120429e830909fe 0xae1ed86568023 0x2cd203fc89510b1)) (q (w 0x1ac10e4107835a 0xc260e48b3503fe 0xf04039832b17d9 0x156219ec3c109fa) (w 0x3ac3a64559905a 0x20b6143877681d7 0x2a6a3f2c7e50b31 0x10242dc48af842a)))) (q (q (q (w 0x1bc4165889f0bf6 0x58c58045b98852 0xf4e47f83d2916b 0x43408883391185) (w 0x22fe09181428673 0x39a461c7ad1811 0x2eaa467c47117ce 0x9c4116823b0362)) (q (w 0x14438741b184ea 0x31a443a87310e92 0x1d4c3f381710be2 0x2bcc18f830903be) (w 0x1ac03a803b0086 0xbdc19b8c5680a3 0x8b411d8bab0a92 0x7da19bc2710613))) (q (q (w 0x14419b87e795ea 0x8b411c823b0362 0x1460e4827504e2 0xcde11685cb0fcd) (w 0x179461a8b2b173d 0x5ec18481d708e2 0x9c419b822d0476 0x1440d882750392)) (q (w 0x7fa028c06b00ea 0x2aac38741b18576 0x1eec3bc41d78ea6 0x8ee3bd87810efe) (w 0x1e620afc15f0e9d 0x1afc3a943098a0a 0x9d40d846bf8e92 0x9c61388b630ef3)))))) (q (q (q (q (q (w 0x29ec4ba8167183d 0x1d4c21985788f03 0x9c61388a528fcf 0x39e4f3848701cd) (w 0x14613880510ef1 0x1794138c40f0805 0x233c2f247799486 0x234e58b874e919f)) (q (w 0x56c5a281270e15 0x2345a248df829e 0x142c3b048e1829e 0x1d4443187e491e7) (w 0x1b043f347e58eaa 0x1f0430b48f58852 0x23fe2d78c2491f3 0xa8a486c1671841))) (q (q (w 0x16ec4b78be508fe 0xa8e0ba81790dae 0xa62489cbf50371 0x16f45f2491d864a) (w 0x163c4e6491f852e 0x248e14b82310b7a 0x17a22c7c5db0b1d 0x2164115492b91a2)) (q (w 0x10f4551422b8092 0x24ce60a817a925f 0xda61cc8369072d 0x9ea49dc1190289) (w 0x21c4583493d80a2 0x24f413b487185f6 0x62e0c5829b127b 0x424a0c0db182d)))) (q (q (q (w 0xa5447840118772 0x206002808091e3 0x12520c6c21b0319 0x5a419e449585ea) (w 0x41e0d381069287 0x8aa2a3c2f70a8d 0xbdc014422b8086 0x1ec60b187b08053)) (q (w 0xea21e9c2f707a5 0x177c2c743a982c6 0x24be00e892e8b1f 0xc7a005c5c90015) (w 0xc115431f82f2 0xa61e780288457 0xea21e7c2f907a5 0x172435243a98252))) (q (q (w 0x1a9617e843687a7 0x204c48282a31571 0x1d3c22985a28547 0x251614387448b47) (w 0x1e122cfc59f0881 0x1e163fb83871922 0x1d4c3a88b0b10c1 0x1d5a3fbc74b0eae)) (q (w 0x2f2a47fc74d11fe 0x255e24c84930232 0x1dd23c2c85d0f09 0x5324aec00701ce) (w 0xf609b8133007a 0x1d1a099c1e5028d 0x17a20f2c74d104a 0x69449f48258a32))))) (q (q (q (q (w 0x24fe0218136834b 0x1e6002800700f1 0x56a4b2c8d30885 0x29aa4b3c14f0292) (w 0x1e6e3cd879d0f66 0x1d623d9c9450ead 0x2e343ab482d905a 0x2edc34e49718ea2)) (q (w 0x25de14389f292e7 0xe162a986bb0709 0x1aee3a9820b0e1d 0x36417141e583ca) (w 0x260e3e4849c92f7 0x2ca4c6c9650e9d 0xb5439a498f81b2 0xf40a347358596))) (q (q (w 0x1ede3db81fe807b 0x11be465846f09f1 0x264e20987ad14b5 0x309a2a7c4130a9d) (w 0xe7c5e74995842a 0x1d5a275c4eb09de 0x2de4277c71d0522 0x17f4463499984fe)) (q (w 0x5ea2fec3071142 0x267e107899d8426 0x28644d2cbd50d89 0x22cc17584b709c6) (w 0x16dc2da88450caa 0x1d4c41786210852 0x6d43ab8abb134f 0x26ae0ba827f0542)))) (q (q (q (w 0x20443ab87b3134d 0x2024444875109ee 0x2504476874b0896 0xb8c4bd8117019a) (w 0x1c3a780251356 0x53c0ad80b70246 0x7ea171c0730e92 0xb0c57382e3056e)) (q (w 0xde43454809933e 0xb8c173858b0ea6 0x1ac00480730e9e 0x50c480807d00de) (w 0x12d400480b7028e 0x1d3c0ba806f00d6 0x51a03ec14f02b6 0x48c05b81a70a6a))) (q (q (w 0x9404a8ae703fa 0x56c404807d133e 0x45a03ec14f133e 0x12141508ad90836) (w 0x129c46d86510eae 0x943aa8c050922 0x2dac39882d50bde 0x171a03ec14f00fa)) (q (w 0x13fc3ab844b0522 0x51a171caef121a 0x1d5417184c9017e 0x53c26781230bde) (w 0x224401542e78e3a 0x218c45b8abb12a2 0x7ec2f780730eaa 0x69c15b899f0ea2)))))))) (q (q (q (q (q (q (q (w 0x6240d5818705b2 0x33406782d71846 0xa1430b861104d6 0x308c0be81850e8a) (w 0xb5c4cf8abf0e3a 0xf343c0402b899e 0x1a9c3ab4187981a 0xa4422583d28357)) (q (w 0x13243ab83d109f6 0x57c171818711ee 0x1c740a785ef0eaa 0x24173815e87a7) (w 0xac1e984d3091e 0x57c01582e687a7 0xb04129814285cf 0x12d609381c900a6))) (q (q (w 0x14e40c381ab0ea1 0xa142e780cf01e2 0x8b411a87450a16 0x85c3a9871d043e) (w 0x267c25a800902be 0xb9c0a7802b07a6 0x23dc22583ce81e3 0xb8c148860f163a)) (q (w 0x1d54448875706b2 0x4ac2f7818712ea 0x149c570412b8582 0x21cc2aa857910c6) (w 0x142c31086290d56 0x6ec0f684330bde 0x57c25a80f10256 0x80410b899f0ea6)))) (q (q (q (w 0xac38e814f07a6 0x1ea4459402b899e 0x2fac2ad888281e3 0xb5425980f10ea6) (w 0x56c39885f10e9a 0xac0bb807c8257 0x6ae25980f080fb 0x1d4c0d58c8f0e99)) (q (w 0x56c095821705aa 0x4ae0a7802b0e62 0x1a2c45984e50e9d 0x1ecc17482e5090a) (w 0x2d2408680cd04d2 0x185c01088450c22 0x93c3a280090c42 0x53c10f822d0466))) (q (q (w 0x2dc45f41ab8182 0x5ec573805d046b 0x1d4a171cc23133e 0xf9c44887ff0d66) (w 0x1d2c1308851053e 0x2f1c480886d0832 0x1d540918a970466 0x17c45b588d30bde)) (q (w 0x51a173c0c102f2 0x7ec08782bf0f5a 0x1bc010880115e2 0x12d406082e70012) (w 0xf4e2d686b285cf 0x22943ab829f04c2 0x85c3a984330356 0xb8c06084b505ce))))) (q (q (q (q (w 0x17c45b5875511a6 0x308c0a7802b0bde 0xf3a015c07d0256 0x23341e08aef07a2) (w 0x22c203ec975168e 0xe4413b836b0bbe 0x143c28882fd02fa 0x149c28286290fc2)) (q (w 0x1bf41f8816a8257 0x13e453e88e715fe 0x1d542f6858f1246 0x4ae28487510256) (w 0x29f439885970b4d 0x4ae100812b11a2 0x238c0d5c7cd0c51 0x1892171c4f906d6))) (q (q (w 0xe4652582e78d0a 0x121423880cf0e96 0x17c43a682e30896 0x1d4411285050e8e) (w 0x176c2d542e38e8a 0x24c42188a2907b6 0x121423880cf0e96 0xaca1e7c5090896)) (q (w 0x1cc45db82b3859e 0x12d627c8a7d094e 0x33c10f828504d1 0x121423883cf0e3a) (w 0x1a343428611096a 0x1d1c3a686f10c9a 0x10a431086250c2e 0x1d143aa85ef0bda)))) (q (q (q (w 0x1d3443184d6879f 0x11c437c80cf0e96 0x16443a8844b090a 0x53c10085a689af) (w 0x29f447383330e62 0x268a272c2f509f2 0x135c49882e306da 0xf3c17a84e508e2)) (q (w 0x28dc1e742e385ea 0x6ac4b443cf8eaa 0x236c293875110c6 0xf3c2c889f1016a) (w 0x6ae17188d109f2 0x28a43dd821f0255 0x24dc5c5874b0dd6 0x18844498a7b14fa))) (q (q (w 0x4ae3a681ab0ea2 0x12cc16a89890b4d 0x1884422812b0e62 0x1c02095c74d029e) (w 0x11c437e42e38df2 0x4ac1e7c81d09fa 0x2bdc2c5412b85c6 0x1d5417185091246)) (q (w 0x179226bc1ab0256 0x8fc20c8b990766 0x11c42b38627081a 0x2d04375817b126e) (w 0x248c3a384d70622 0x53c09587550bde 0x6ac28482e3079e 0x6ae17a8a0e8257)))))) (q (q (q (q (q (w 0x7c43c580cf0869 0x27dc32a867f15ee 0x2bb211fc74b0402 0x14dc11f874703e2) (w 0x112c242814f05fa 0x24dc27e88e3072a 0x6e44808a291162 0x4ac482853712b6)) (q (w 0xc8c3a3412b8356 0x26c0a7850b0bde 0x240427c893709fa 0x24144ad81b90402) (w 0x258428941ab8256 0x8042c685270bbe 0x10bc42887470646 0x1f8434280cd019e))) (q (q (w 0x2c2c31486251112 0x112c242874b029e 0x1d2427c893709fa 0x2edc26c423f8ea2) (w 0x17bc31287470d1e 0x149c3a684db0eaa 0x264c26584c10e96 0x1d24468848108e2)) (q (w 0x1d1a1d9c4a70ea2 0x218c3a685ef096a 0x149c2a0850f11b6 0x1bc43a58b0b0ea2) (w 0x1a3430086150852 0xecc31487e10c42 0x22b409581ab047e 0x6ac11f890b0a82)))) (q (q (q (w 0x6c2f9412b8256 0x32642ee85aa8357 0x14241548a27047a 0x289c11e83f91422) (w 0xaa635d8690847f 0xece29b899313dd 0x37c14e89f5088d 0x12d616a8650879f)) (q (w 0x25cc378868d0aa1 0xb3c5db84290c42 0x1d3425385ef0e8e 0x135e53d873111b6) (w 0x136621486f11499 0x1d4c53d8731094e 0x129c328875489b7 0x136c26b83b30eae))) (q (q (w 0x136e53d873105aa 0x29ec39884a70969 0x2f9a25ac7550eae 0x284c3a444e5853a) (w 0x1eb4511874b0e0e 0x236c3a6844b08e2 0x12d43aa84db0ea2 0x14d607887528a27)) (q (w 0x1d2c2c48b0d0f75 0x15542d681bb126a 0xb0c21988630d66 0x224c2ca87470a6a) (w 0x1a3c37886150d56 0x189421486010c42 0x236c3a684a70ea6 0x1d443aa8a7b0e62))))) (q (q (q (q (w 0x1bba29ac4b509b6 0xf9a2a8c471103a 0x154440e874b07c2 0x1d5446d874d094e) (w 0x14d428984b509b6 0x169c3788988896b 0x53c27a82d50852 0x1cc42538535096a)) (q (w 0x13d409544b594f6 0xefc34987488a27 0x15443a5812b0736 0x1d4446d874d0a26) (w 0x236c182412b89b6 0x232a182c4b514f6 0xc141df88f7180e 0x1452182c12b09b6))) (q (q (w 0xc1427a812b09b6 0xc1626b84b48257 0x43a26bc2ff170d 0x1c9226dc11504b2) (w 0x11c1be44f5850a 0x1d5458587de8a27 0x116438e45158e9a 0x11c06445358eae)) (q (w 0x32631b883d072e 0x6a007c00f0a1d 0x1456845518bda 0x1c3425681ce8b1f) (w 0x27c20e7c38f0c8a 0xd942a945958b22 0x66c288435f86be 0xdcc482419b8346)))) (q (q (q (w 0x271c5a241a39026 0x14143b84365829e 0x176e22986448a23 0x236a1c4c6790711) (w 0x6dc19d45dd8922 0xcee293852e836f 0x25c2297c2d50e7d 0x1eec3a645ed9122)) (q (w 0x6c413e46118ea2 0x1dc0c7887f003a 0x2dfa0d8c5f10006 0x189e13d827d036a) (w 0x50a31bc5ef0a15 0x2272042c08b010a 0x1dc001818f0362 0xdc41b5892480ef))) (q (q (w 0x1ace4508a548363 0x996001807504c9 0x63c0e1821103ed 0x53c1e384fe8dfb) (w 0x56c267847302ae 0x56c4a18156878f 0x1e4c0274701899e 0x1b448a835100ae)) (q (w 0x110c2b9889e80af 0x5dc46445738646 0x14740da8b688e1b 0x1cfe39a87e2836b) (w 0x15c617585710bf5 0x13ea3c0c0db084d 0x1d4a3d4c4fd17f6 0x184c3a947cd8c96))))))) (q (q (q (q (q (q (w 0xca42cf89b08c27 0x25bc4a5896b05f6 0x167e29b81a313ce 0x13fa3efc36905f5) (w 0xfe411b480188e2 0x150e2a187d4846f 0x1f7a144c2891259 0x20cc24947d5861e)) (q (w 0x745cb89de8fbf 0x142c2788ac1000a 0x1d5444886d289e3 0x1ee2369c5ef10a2) (w 0x1df23dcc761061e 0x1b742dc477d86ae 0x192450c85930b73 0x1ae42ae82cd0aaa))) (q (q (w 0x20bc30086150c52 0x28642dc46dd8596 0x164c36d85788b73 0xb342aa86490dba) (w 0x185431486b910e6 0xb2c41784090c02 0xb362ae889f06c6 0xd8c166832512f9)) (q (w 0x202c34585790506 0x180432f862910e6 0x227c165882f0812 0x59c03e42cd8aba) (w 0xc9622986bc80fb 0x300c260882911b5 0x1af638f84fc8983 0x147a231c4630ae9)))) (q (q (q (w 0x147e29d8189042a 0x98236dc1ed1575 0xcac27f46dd853e 0x202612788428e3f) (w 0x20461cc804d10fd 0xc6c320804d167d 0x20bc12687e29053 0x2f3c419ca1912da)) (q (w 0x14dc5f44851864e 0x25b414387e290c7 0x227e0c889fe9107 0x22fe0c781910015) (w 0x16340fe8b4f072d 0x14dc1c6851a9193 0xb2c38c48ed920a 0x23de14287e28e33))) (q (q (w 0x14dc48286f30fd1 0x2406b88d68de7 0x8c457b48d78396 0x1c82486cba715e6) (w 0x140c52449438646 0x2586167865092b7 0x1d524b5c5af105d 0xfb414445ef8bde)) (q (w 0x25ce45884f9160e 0x3222fec2f70bf9 0x21741c140c9861e 0x21765de88da8707) (w 0x25d6165899b13e5 0x1414234497d894e 0x217642e801a88d3 0x2eea09ec3710279))))) (q (q (q (q (w 0x11843934989842e 0x89432447278896 0x266e322874e9327 0xf8439284590f2d) (w 0x303222cc435086e 0x1112264c4c911ca 0xefc1ca45a18b42 0xbdc19686b28e4b)) (q (w 0x191c300454b8a96 0x30c2359c17d04da 0x17d432b47c78f8e 0x18a435c855310b6) (w 0x28f41c145f5868a 0x182c31983010cc2 0x1aa41a285590382 0x163c3aa41c18c2e))) (q (q (w 0x50c0328a968603 0x5e409182d7017a 0x1f6a032c14f02ae 0x163e3d985598d76) (w 0x323a20ac1090829 0x18ce2678157029e 0x5460dc815102f5 0x1cc43a98c7f09b1)) (q (w 0x13660ad8157099e 0xe842be82e90d89 0x19861828c048743 0x10a436085310741) (w 0xa3c2b285cc8743 0x19b450c82eb051a 0x159659d86608a63 0x30142cb83cb120d)))) (q (q (q (w 0x56c26c83d1099e 0x8c44cf43cb82ae 0x1d1a26ccba715e6 0x57430945979016) (w 0x57638e870f0e8e 0x195a1fdc3fb0e1d 0x19a2483c3e10b5e 0x245a2b1c4b10ac6)) (q (w 0x2774638491780d6 0x1cbc3ab49a386aa 0xfd61fa87548e5f 0x1d52121c5910485) (w 0x16f43aa42318462 0x16ae2d587548b7b 0x17122e1c5910b85 0x164428545c58b22))) (q (q (w 0x16a62d487548a17 0x9022d2c5a50ea9 0x164420142418b22 0xfb61f687548807) (w 0xff21f9c3f30ea9 0x164420043fd8b22 0x10162c884048803 0x17ca1fcc3f90ea9)) (q (w 0x164412245f38b22 0x16ee2dd8754848b 0x1ad211ec23d0ea9 0x164446c46b58b22) (w 0x269e2c889ac91b3 0x1d524b7c96f0ea9 0x16444f74987930e 0x26b62c889d89357)))))) (q (q (q (q (q (w 0x275a4d8c59113f1 0x164435649b58b22 0x26f651b87548d5b 0x18a4e0c59113bd) (w 0x164450140638b22 0x2d62c880b4938b 0x25424e4c59114c5 0x164460849518b22)) (q (w 0x273e6298754939b 0x262a3f6c5910fd9 0x164460e498b8b22 0x13a62c884e893a3) (w 0x1742395c5910e55 0x164402c45d18b22 0x6e00d875480b3 0x1c220edc59103b5))) (q (q (w 0x164418f47098b22 0x1e262c88788863f 0x1ca23ecc5910fb1 0x16440df47298b22) (w 0x27562c88b80837f 0x1d5243dc59110f5 0xa8c3aa491f923e 0x275e2c88baa8547)) (q (w 0x8ea3bcc5910ef1 0x244c3aa423b8b22 0x27662c88a429227 0x23ca3f2c5910fc9) (w 0x164413848f38b22 0x248e491875484e3 0x1d524edca110ea9 0x164425a45518aa2)))) (q (q (q (w 0x8fe11f8754896b 0xeca28ac5910a29 0x8dc3aa43b38b22 0x109e2c88426846f) (w 0x1d523c0c5910f01 0x164463c49df97ea 0x2c62c880b093c3 0x13c22cfc59f0ea9)) (q (w 0x24343aa44f18b22 0x25ce4b98754921b 0x4f242ec85d0ea9 0x164420a413d8b22) (w 0x5460a88754882b 0x1d522c8c6070ea9 0x177460244d989b2 0xf3e1e788168bbb))) (q (q (w 0xfc406f84790b41 0x100a2d0c29d108e 0x12cc1ab46079236 0x1d565ad85d486af) (w 0xaca48dc44b0bcd 0x13b208dc11b0966 0x12461542b38736 0x1d6e401875a93d7)) (q (w 0x219a278c19109e1 0x1dfc433c6290a0a 0x200c5d8855493db 0x1e5a4f7c6290d72) (w 0x27ba4f8c78f08a6 0x17ea4f7c1bb0ab6 0x144432482cb0b26 0x18a437886b90aaa))))) (q (q (q (q (w 0x156c4f785f10852 0x156c0dd89ed0376 0x27b63ec892c8b27 0x15b425282f90801) (w 0x12400381dd1202 0x26ee2d789ba93df 0x27d621486f10ab6 0x26842c0871b16f9)) (q (w 0x1640fe89c1087a 0x142c0c888150a4a 0x13c2022c045000e 0x52a278c1910702) (w 0x7b443149f9817a 0x264c3b349fb914e 0xb2c3fa47778eee 0x1b6c28e47f5905a))) (q (q (w 0x16bc3fa87ea8db7 0x27ec36d85270eee 0x17cc2b589ef008a 0x142c4db81bb0ab6) (w 0x1472022c1dd0b26 0x52a3bbcb510b02 0x200c3b647eb818e 0x72402247698ed2)) (q (w 0x5ac4e38bb2808b 0x1762361c0910d86 0x7cc3ab8ac107ba 0x2441b286c287bb) (w 0x984052809f07ba 0x17c4152802f14e2 0xadc4fc8ae50576 0x2244334402f857e)))) (q (q (q (w 0x10544e3409190ea 0xbc05c809109f2 0x20843e086b90aae 0x156c31286170c52) (w 0xdcc17a85f10376 0x13c44fd82f90b86 0x244fc85270576 0x14ec4d0858115ca)) (q (w 0x15ac2c9850b0db6 0xadc480856d06f6 0x77402281cb057e 0x1164018796805f) (w 0x24625988030e6d 0x1bec32f83cb05d9 0x27ac39a80910bfe 0x268412b890104b2))) (q (q (w 0x17bc0ee81cb15f6 0x2462ad81bb005e 0x1cec1678a1f0d39 0x9644f580910eda) (w 0x6ec57d89a104ae 0x137c0ee81cb1202 0xf52048c02f0bde 0x24344d08b590462)) (q (w 0x15ac2f781cb143a 0x80454640a583ba 0xb3e3b6880b054b 0x112c06684470e95) (w 0x1a842ec826b0cde 0x141c293817d169e 0xb3c28686db0eee 0x191c35c85550a06))))))))) (q (q (q (q (q (q (q (q (w 0x180431486550dc2 0x6ec2ad875f0852 0x7742b6835d0ad6 0x24405285ef09be) (w 0x2b242d542cf805e 0x99c135821f019a 0x191c2d6844b0eb6 0x137c30085d50bb2)) (q (w 0x5f45a78517000e 0x156c2938581166a 0x17bc0e5856b0376 0x2940ee856d05f2) (w 0x1b84167802f0122 0xb3e40587688123 0x19540488abb0402 0x17bc26f81bb0ab6))) (q (q (w 0x10a401781dd0ad6 0x197c15282ce8123 0x6ec2ad80910c02 0x17bc26f81dd0ad6) (w 0xa1c3ad4091805e 0x9fc05281bb0ab6 0x1d7a152c02f0122 0x9fc05282a5050e)) (q (w 0x24601784df0122 0x156c04880450f05 0x11601784df0376 0x247c048c5091245) (w 0x9fc3da82ce814b 0x16f44318be50402 0x15b41b989951342 0x137c0ee856b008a)))) (q (q (q (w 0x156c0dd802f0bde 0x16044f182ce854b 0x18045a8865f0402 0x6ec2ad82a5032e) (w 0x2942de81cb0006 0xdcc2f789951342 0x7742b580450ada 0x1d42017c02f09be)) (q (w 0xbf431487e1142a 0xe540f78abb0a4e 0xed43c981cb0bde 0x15b417c836d020a) (w 0x2e6a022c02f03ba 0x1a5c2e983250896 0x1d2c25986d30dc6 0x1d342f788910e62))) (q (q (w 0x1d5c4d089f900ca 0x1143dc89fb074e 0xadc55d850b0a4e 0x2415f85f10bde) (w 0x24940e5807303de 0xdb41bd8793072a 0x774480856d076a 0x194c3b8402f805e)) (q (w 0x774017856a808b 0x28409b8148805f 0x72e2948b4c8143 0x7762bd891d0af1) (w 0x1b32152c2250b9d 0x1214067415582aa 0xc9653885c6859f 0xbaa1b2c103011d))))) (q (q (q (q (w 0x77c16d42eb8f6a 0xdee16587e286e7 0x15b21d3c9bf09f5 0x2eec3ff8b4f14fe) (w 0xf5603981fd0786 0x27b21eec9b3134d 0x26cc4d74415936a 0x141e40d874689e3)) (q (w 0x1bfa28bc1c517b9 0x1cf229dc1750386 0x1f0c17645579092 0x208427645798baa) (w 0x15ee3ce82f10cba 0x9a61348bd704cd 0x5ea2c9c27f13e5 0x102c1fe45d9967a))) (q (q (w 0x1a5e20683fc8cd3 0x122624481a305f5 0x311c4a5825b02f5 0xbb234ec2150422) (w 0x26c2ca46a1850e 0x1574433409b932e 0x38e07184268d87 0x109e5a2806d0011)) (q (w 0x22366c0ab0339 0x1aec34546d380ee 0xe5c1cd83bf0ea6 0x17bc2f884048dc7) (w 0x10dc17e86e2880b 0xf6c3a586170d06 0xf043e846e3819a 0x1a0c218844b0dc6)))) (q (q (q (w 0x3341ed874b0c2e 0x1de42dd83fe8dc7 0x1b41c983550bca 0x179c29387cc8727) (w 0xe6c1e187f9081e 0x10dc22582fd0726 0xf6c30b86830862 0x257443b43938e96)) (q (w 0x2284309443185f2 0x2d14387839b0862 0x1a0c21b82fd072e 0xa741c986cd0c2e) (w 0x3343a7800b0eae 0x1d1c06d874b07b6 0xe4e0558941080a 0xe4e1c986cd0dc5))) (q (q (w 0xe4c202c7910da5 0x2ac20243938156 0xe6434186a4880b 0x67442c804d0c2e) (w 0x1d2c1c984051282 0x13606683db0156 0x10a432a86f112e9 0x24dc25384ff029e)) (q (w 0x13e425387a28727 0x10163a986a708ca 0x10c62fe812b160d 0xe4c3ab84ef0809) (w 0x2e8c06f85ef0e8e 0x10c409a80c90ea2 0x10ec05587390012 0xd5454440c9809a)))))) (q (q (q (q (q (w 0x2421f80c9134e 0x2ac026843b0e72 0x9fc46784ee8193 0xf041fd86bb0fb6) (w 0x103c20688b109f2 0x10ec39c80df0192 0x23ca064c0ab009a 0xe4e46e85e504e6)) (q (w 0xe4c3ab84ef08c5 0x57c3a78ba30ea6 0xbdc1f6840f01be 0xe4e026843b0192) (w 0x1cc425687df09d9 0x104025839b028a 0x5c41cc8397067e 0x2421f83db0d9a))) (q (q (w 0x1d3c055843b0e72 0x104406f80c902be 0x1341f5874d081a 0x10141e186e8880b) (w 0x10ec39c8009087e 0xe4e1c980ab009a 0x4162fe87fd0209 0x572202c7f90dd1)) (q (w 0x100c2f784050fba 0x37c064874f06aa 0x1ce40048393020a 0x13421f80ab0876) (w 0x10ec39c80091512 0x136026843f0156 0x53c5a2813509fd 0x53c0a281568193)))) (q (q (q (w 0x57627f815e820b 0xee021803b0209 0x416020804b0289 0x1645be439382ca) (w 0x10160b1870a80b3 0x5400e84a10731 0x10c602680ab01da 0x7400183590731)) (q (w 0xbe402680ed002a 0x10c6055843107fe 0xe6405580150011 0x10fc5448431087e) (w 0x21fa21bc4a10862 0x10fc0558009002a 0x7fa00ac431086e 0x28d424944639022))) (q (q (w 0x1d3c21f83db162e 0x10dc312868f0e9a 0x10de00a80750862 0x4160a7810502b5) (w 0xec0ab83930731 0x3dc423858e8077 0x1044207803b09f6 0xf0409a83bf0d9e)) (q (w 0x1d454483970772 0x10dc00a800301ca 0x134218843b087e 0x100426f40158156) (w 0x1a6c43e403b87fe 0x89444b404d917a 0x1361d8804c8157 0xe4e21e846d0fe5))))) (q (q (q (q (w 0x6a1ccc5090b55 0x2b340a443b18806 0x159c5ac43b980b6 0x3040a143ff90de) (w 0x7ae10781ea8803 0x1f8c348840913a5 0xbba208c82f01e2 0xac5a242ef8d76)) (q (w 0xa5c5c8893c8863 0x10e4551443782f2 0x256400a8c728873 0x28ac21ec9e70877) (w 0x27740928146887f 0x12b610a81fc88cb 0x20f22d5c44b12e9 0x5ea2f3c43b0f5a))) (q (q (w 0x12b20c5c4370316 0x1a242c544378312 0x17f614a817a895b 0xfe422483070601) (w 0x1a0e03e83fa8c27 0x1a960af869b899e 0x7921f7c3ef1441 0x1aec0eb41e58fba)) (q (w 0x54e0a9880683af 0x1d943d389770ee5 0xc8629683208d9b 0x1264019863f0c05) (w 0x113c1a086c90926 0x2f4a019c3e108ae 0x193c3734341909e 0xf3e14e83ce8927)))) (q (q (q (w 0x14b621d84790fd9 0x59424e81b30221 0xeb20d9c0b708e6 0x120c53d460380be) (w 0x5960b283a70f52 0xb417a8335168d 0x2a720d9c49d0366 0xbf442940bf817e)) (q (w 0xec61d88ac6893b 0x192264c4c91805 0x27644884065800e 0x160c1ca463f8876) (w 0x64403a8815166a 0x193e1aa84df0a16 0xc21080750c81 0x8043d546cf86aa))) (q (q (w 0x129c25286d38d22 0x1cd41f5874f0886 0x22841f589a3155a 0x92439283950736) (w 0x193c367874b118e 0x193e2f8807506aa 0x1b3e38087350da5 0xaa2369c7890439)) (q (w 0x1b8e39a87010c9e 0x1ba61aa80030c81 0x153c385c1d50e9d 0xd5437483eb094a) (w 0x39c38d454f85f6 0x2df40e2817b1382 0x1ebc2a788590322 0x1b8c3de8c3f163a))))))) (q (q (q (q (q (q (w 0xc36780750a16 0x193c26f8355000e 0x3004031870a81cf 0x644374843907d6) (w 0x268c4ee80150e56 0xc03a8a890f5e 0x39c32784df06aa 0x12454540e78be2)) (q (w 0x1d41aa86e70006 0x19442bd454f81ce 0x106c05a826104fe 0xb7425387ad0832) (w 0x5ec4d184a50e6a 0x8542c18b4507d6 0xe6c3d782491142 0x137c0038245072a))) (q (q (w 0x153c54581c504ca 0xc1aa86e701ce 0x1a42122c20100ea 0x106e38082dd8e6a) (w 0x8041aa87af13ba 0x15ee073826500ea 0x18c06488bd0d99 0x12941f584390ff2)) (q (w 0x10a432f86c10af6 0x2a2400182450c02 0x137c1ca839b0f5e 0x153c07386e704ca) (w 0x326100807506aa 0x236c09a83eb0949 0xd5403a83950f5e 0x53c2218556848b)))) (q (q (q (w 0x268c252808d094e 0xe6c3d783eb10ee 0x25440d4803f072a 0x197c0cb8177034e) (w 0x2cd45a78abb0c02 0xc54581c51512 0x153c26f82450192 0x1d41aa86e704ca)) (q (w 0x82c620443981ce 0x180432f869105da 0x197c02286cd0596 0x10e43fc8b450c02) (w 0x69c0bb8abb12a2 0x2cd40be8197169e 0x2a2c0e282450192 0xbf4001854f09be))) (q (q (w 0x1b9c13283951512 0x116073807506aa 0x80409781290835 0x319409a40c98f56) (w 0x3241ca87af11b6 0x12920cbc07506aa 0x1c43b83d90076 0x1141aa8075072a)) (q (w 0x2d3c55d403b8192 0x225c3ab41a7966a 0x10bc3ae876b044a 0x82e3a586870db2) (w 0x1efc13f811314e1 0x5420587090416 0x19c4d180c707b6 0x69c10085830db6))))) (q (q (q (q (w 0x39c54482fd02f6 0x228426f850b0be2 0x190421b802d072a 0x2d1400187af008a) (w 0xd5406482490e4a 0x84428b406780ea 0x22ac3c3406780ce 0x13e03a8303009e)) (q (w 0xb720d3c7ad17dd 0x136c12c8143099e 0x3b40d387cf0bca 0x1fe404580890b82) (w 0x2f6429f85d9043a 0x13c01f81ed0a3a 0xe5400382010606 0x1142f880030c82))) (q (q (w 0xd5426f850b01ce 0x13e03380750192 0x53c3a084c502b5 0x33c39386f48417) (w 0x1d2c4ee80c7080a 0x44c0438110818f 0x9fc076816d018a 0x82c06387350fc6)) (q (w 0x1ebc58e87f9034e 0x2d3c2f8839505fa 0x243c0c48a8901ce 0x1143208007166a) (w 0x13c0fd803f0006 0xfe03a83550192 0x53c35a85e10b1d 0x4d40cb84a5034e)))) (q (q (q (w 0x2d3c01f803b11b6 0x137c033804f166a 0x1ebc1ca80450192 0xd5400380751512) (w 0x12e4398403b81ce 0x149c46a403f8e9e 0x2182022c5e90682 0x26e2027c6a71116)) (q (w 0x1e2a033c5090b52 0x20ec5a640878322 0x32638f84fc818f 0x39e0c88073151d) (w 0x1d2a0b6c6bb0b2d 0x1bc54741978a2a 0x82e1a48a40834f 0x91615780370561))) (q (q (w 0x9264cf80c10759 0x1892158c6690165 0xa6216ec2ff0712 0x279c4a54299864e) (w 0xc7c55d43278346 0x279c623431f8a6e 0x96c19343498346 0x2024357425b8692)) (q (w 0xd5625588a48693 0x136a1c4c20f1689 0x1b421d6c0dd0042 0x89433843d990ea) (w 0x19cc1c9843a8817 0x11dc06e80228727 0x106e18582fa8047 0x352217c66702e5)))))) (q (q (q (q (q (w 0x23206ac0010c32 0x23a04ac09506ea 0x223221bc05f00de 0x17417d817b061a) (w 0xd34047430d80be 0x2d1221cc14f0042 0x5740a7843909fe 0x53c0ae4439829e)) (q (w 0x29ec09f802282bb 0x30c18640238a02 0x841d68115021e 0x57406e8023168a) (w 0x56a011c14f0872 0x8e0a7802309fe 0x56c5a28021086d 0x8c0a784730f92))) (q (q (w 0x29ec27d40238d4a 0xfec5a2815708e6 0x4fe0118335029e 0x5760af807d099d) (w 0x1d4a010c13f0042 0x6b462f413f8bda 0x152186c1fd03fe 0x13ec2618a7b0762)) (q (w 0x8c00280c3026a 0x1a6c23980dd021e 0x13ea02ac021029e 0x136c08780550196) (w 0x53c34d80dd08e6 0x5ea02ac021000a 0x4540d680cb8712 0x125417d8095075a)))) (q (q (q (w 0x37408780c3069a 0x2d140ad815f0042 0x2672087c055029e 0x57c0a7810d0182) (w 0x5ea09acb4502b6 0x77c09a8257035a 0x840a78019012a 0x57c08787c901ba)) (q (w 0x112200cc055168a 0x4d602a815f01ba 0x14a435382e90fdd 0x1d5c225839b066b) (w 0x11b4344875308f2 0x1545a2815f021e 0x2c241c243ad8046 0x5c2a685210a06))) (q (q (w 0xb6c04a817500d2 0x514060855d06e6 0x841cd814f026e 0xdd423c833102b6) (w 0x1a243a987f90e92 0x1d440018b4508da 0x1401187ad075a 0x57c08787c90032)) (q (w 0x256c32b401780aa 0x1d4400b84df0b5e 0x6409a83db075a 0x11b434484790eae) (w 0x8c5a2815f021e 0x662f7801780aa 0x643a889d91309 0x1400b85f1066a))))) (q (q (q (q (w 0x1d5c22580dd0736 0x11b4344875308f2 0x1545a2815f021e 0x1a3c4ab40178046) (w 0x11241ed83450c4a 0x1d3419a8751062a 0x112c06e839b0be2 0x1a243a984790eae)) (q (w 0x2d1423687f90e92 0x1f241ba814f002e 0x57c087815b0046 0x102c416401980aa) (w 0x4d40ca83db0e8a 0x1d4429383150a46 0x171c2d783350ba6 0x28426f84290dc2))) (q (q (w 0xdd43a980170032 0x11b43e487570d12 0x43c22587ad08f2 0x1540af815b168a) (w 0x53c00180230736 0x524161896a802f 0x56c0a780530252 0x4942524019968a)) (q (w 0x3124325402187ee 0x236442385270202 0x1d4c00c875708f2 0xdcc16d81e7095a) (w 0x13140a480c1138a 0x240298129080a 0x5c0a784df0042 0x865a2815b02be)))) (q (q (q (w 0xe1c2be82fd0d8d 0x23c04b80690402 0xabc16182488047 0x185448b81bb1102) (w 0x1d1c0a782250c02 0x56c00b800900a6 0x1565a2815f004e 0x203c04ac06b011d)) (q (w 0x53c02a874501be 0x57c4ee802700a6 0x8401d8551168a 0x56c00b80090252) (w 0x27743e488b480ab 0x131c02a80d9016e 0x2d140ad815f0042 0x52406083728043))) (q (q (w 0x1d4a02ac053080a 0xe6c34482010d16 0xbec013808f011a 0x14c0238353098a) (w 0x2d140ad815f029e 0x27740138982808f 0x94409940dd898e 0xfdc4c780dd028e)) (q (w 0x53c0238009016e 0x2d140ad815f002e 0x5c0ad80211062 0x130c0a782188043) (w 0x18cc01086830042 0x26d453d40218042 0x23341d384fb0036 0x37650f869e808f)))))))) (q (q (q (q (q (q (q (w 0xa92080c07d0795 0x1d5a087c69f05ca 0x6c09e831d0f46 0x239c27d83d7094e) (w 0x11cc010814f0e8e 0xfec0ab847d0ea6 0x207c20141018202 0x4a617c837106ea)) (q (w 0x4a609480af0805 0x843a6839b0705 0x14c2099c2fd0e92 0x16d432a86c10de2) (w 0x183c21483a10b6e 0x11e43ab844b050e 0x2cd209ac2cb02be 0x241a48191133e))) (q (q (w 0x1d145a2801707f2 0x1d4c19a8751026a 0x57c23c87570896 0xe6c0a784490252) (w 0x11b45a2868902b6 0x4a60af87c906ba 0x24fc175820111c1 0xf40a282870586)) (q (w 0x37c06c80f50e8a 0x840a7812901fa 0x4cc3a4874702b6 0xdd43d684790eae) (w 0x3d6080815f0f92 0x43a094c3ed0881 0x1104066840d1276 0x30c094814f088e)))) (q (q (q (w 0xbac10081f4826f 0x514161893f0092 0x1ac046413d807a 0x4f406080f3133e) (w 0x56c029815f029e 0xa1c135817d168a 0x191c3a280cd0eae 0x2f145a4413d8c02)) (q (w 0x21aa0bac99f0112 0x23407981450232 0x57c0a7806b02ea 0x2d140ad80530e92) (w 0x1d34312868f027a 0x5c004815f0cca 0x11041d883db088e 0x84099810101ea))) (q (q (w 0x5c0048053026e 0x1d143a38b4502b6 0x57c09980f50cca 0x364223408d8202) (w 0x57c09980f5011a 0x117c3d1408d8202 0x1ecc29486c509c6 0x1d443a9875703aa)) (q (w 0x13442d688dc81eb 0x10ec3a680f50596 0x4062dd839881eb 0xef43e480f50e9d) (w 0x2d143a383b70786 0x3d6046802102be 0xf041fd816502ad 0x1102046c08d01ea))))) (q (q (q (q (w 0x5645c8307002a 0x53c1fd84dd1689 0x4ce046894c81eb 0x4de13f8b791091) (w 0x1cc4658b531505 0x7fc3c98898827b 0x23407a807303fa 0x4f43a9886102fa)) (q (w 0x1cc1ca839705fa 0x23407a86170d52 0x111209ec7510eae 0x260c004417587f2) (w 0x4f417a80270f4a 0x5c0a7813302b6 0x8da09ec08d01ea 0x2840bd825f0b7e))) (q (q (w 0xcfc01282170712 0x23c049832b0a12 0x15c00480730f7a 0x112c0108017029e) (w 0xbec02f87570ea2 0x23407a847708da 0x57409e847302b6 0x1372050c08d01ea)) (q (w 0x3d6352808d029e 0x4f646582f707b9 0x14c09b84e70045 0x260c5a480090486) (w 0x5c0a782f5004e 0x9fc5a2815b011a 0xf6c05587448047 0x8c18c892d0cca)))) (q (q (q (w 0x4f43a98663171a 0x1b04352808d002e 0x224c31286790dc2 0x26ec2ad85af0c42) (w 0x1d243a884290de2 0x1d1c01087570142 0x232c3a9402381ea 0x8c22584770cc6)) (q (w 0x2342d789bb0ab6 0x1bc43ab87470d4a 0xc02011c7510852 0x80417540ab81b2) (w 0x46400587b10f66 0x255c24c874f0586 0x5c0a787c9068a 0x14c3ab86250d1e))) (q (q (w 0x24fc02a40f5968a 0xcbc09bc097011e 0x3d409ec4470632 0x2340a788b707b6) (w 0x1d24010874d0036 0x1a94055800900a6 0x8c1e580170142 0x267c04b40f5968a)) (q (w 0x14c060815d81e6 0x1d341ed886a832b 0x24b20eac6250d1e 0x23c01381d501fa) (w 0x6540a28119127e 0x1d24004805301ea 0x23400b814f168a 0x2ac010801b0796)))))) (q (q (q (q (q (w 0x2ae05086a50046 0x6c05584730a01 0x53c05086a50046 0x1d4a011c08d0042) (w 0x5ec62688dd07a6 0x1b43d28025004e 0x2d140ad815f029e 0x3640ba406d894e)) (q (w 0x6c2c8806d0012 0x20040af8479002e 0x1b5c62d40a1829e 0x36405b886d0222) (w 0xa7c42340ab88f2 0x1b402b8a2d0b82 0x76c61d80ab0012 0x2d140ad80170d5a))) (q (q (w 0x53c400815f08f2 0xa943a2406d8142 0x17a406680df04fe 0x269c4c181590ba2) (w 0x166c2a382f5004e 0x56c00b80a100da 0x20040af8479168a 0x2ccc40b406d829e)) (q (w 0x1d14152827f0ef2 0x5c2e880cd01be 0x22d43ec40a188f2 0x36405b886d116e) (w 0x2d140ad80170142 0x313a050c15f08f2 0x21b422282fb015e 0x19ea055c0d9016e)))) (q (q (q (w 0x1114223827105fa 0xf412f837281eb 0x3d407d80f3108e 0x24c28286170d52) (w 0x2421380530f4a 0x5c05086ad0156 0x11e43a88b4502b6 0x20043a3806d02be)) (q (w 0x840468023029e 0x30c04182fa8143 0x5ec0a68b1b03c6 0x94013837300aa) (w 0x109c02987a50126 0x56c0af814f0012 0x184c0554055968a 0x24fc049408381b2))) (q (q (w 0x14c01e840506e6 0x4f40a781948157 0x2402a80530156 0x1b405085910106) (w 0x2d140ad8021002e 0x20040af84790e8e 0x8e011814f011a 0x216a02ac053026d)) (q (w 0x1d3406c844507b6 0x183a036c7490042 0x20e3ab844b04fe 0x4d43a982171185) (w 0x179c3a486af0e8a 0x1d5c2d780830143 0x179c00d806d08f2 0xbec3a3835d06d6))))) (q (q (q (q (w 0x21b406c802114f6 0x22d2036c4a70046 0x101c1f4408388ee 0x1aac24b84990aa6) (w 0x156c31286210d1e 0x14341ad834506fa 0x1d3408c8099000e 0x1a7c3a240f58e92)) (q (w 0xb0c3a380f51086 0x53408c80ad148e 0xbec036805f028a 0x840a784210106) (w 0x8c43680d9011a 0x11cc0d9406d816e 0x5c0a7806d168a 0x1b606c83c701b2))) (q (q (w 0x1d4c16584a701e1 0xb2c32887570766 0x6c4d684a70e8e 0x20e01180210876) (w 0x53422280c30805 0x1a7c08782c3019a 0x3cc22240f5829e 0x1014061840300aa)) (q (w 0xf3c3a280f50232 0x1d1c0468021029e 0x5c036800900a6 0x4cc0418b4502b6) (w 0x3406a40558046 0x3d431c8bad023a 0x10843a28225050e 0x14c018874701de)))) (q (q (q (w 0x56c00b806d0012 0x18043238083168a 0x35609980210e9a 0x44401e82570155) (w 0x37c22284030186 0x56c0468021029e 0x1b40998009168a 0x1d5a055c083002e)) (q (w 0x156055805501aa 0x15a2055c41f0251 0x2ac17d837d042e 0x5ec12f82570222) (w 0x24c012802703be 0x41401e893f011e 0x84046814f028a 0x5c036800900a6))) (q (q (w 0x20c0998b4502b6 0x53c0ae403d80aa 0x1b40048053011a 0xf40608b45002e) (w 0x45202ac13302b6 0x25e0128097035a 0xdcc0f385130125 0xc2c17d809702f6)) (q (w 0x2340a78055088e 0x1b400480530046 0x3040418b45002e 0x4cc0ad803d0186) (w 0xbec0f18c5080ab 0x24c012802702f6 0x1544b3893f011e 0x20c01e80c10186))))))) (q (q (q (q (w 0x56c5a2800900a6 0x8400b814f0266 0xd92013c06d011a 0x53c4b3814d127e) (w 0x28201ecb4502b6 0xd745a280fd0216 0x11dc511846d05f6 0x53c01e809508e6)) (q (w 0x843a38023011a 0x5c036800900a6 0x9c2398b4502b6 0x5c0368ae8807b) (w 0x1560138473168a 0x4141be82170ad5 0x2d140ad80530036 0x14c082837c8107))) (q (q (w 0x28204acb4502b6 0x20c4fa80951446 0x3f4081810b03be 0x1543ea808f0126) (w 0x1d5c029835d007a 0x2d143a3800905f6 0x11b423b847902b6 0x53c036802708e6)) (q (w 0x8c0468021002e 0x8e2f780218d4a 0x9e06082d70285 0x1d2403483450d91) (w 0x231402b83b905fa 0x1d3420184cd0fe2 0x30c41585f101be 0x49c0e381490286)))) (q (w 0x17416c82350012 0x8400b814f02f2 0x8c5a2815b02be 0x28140d2879e807b) (w 0x9c0a4882b01be 0x156012814f0042 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1035928528602734689),(7,7261360160768925175141195976376392),(8,1121523315909451977),(9,1117019163707097185),(10,1013428677844263113),(11,14429511713),(12,554663636600229138920576524321),(13,995415378846400626),(16,14429929505),(17,14429339681),(19,56523960509000859153277068),(20,72845750544066088493457553),(21,12550545441),(23,1941675),(25,471006293541859169428238257925715126272006),(29,14698537099),(30,123159732133921),(31,123155771949088),(34,7261719197535719407898357727649895),(35,68010121102127860983005341),(38,4169401059853214154769),(39,886430053425704782943010357286),(40,1121499123834839191),(42,292674075858336127911598538641100590120993),(44,74962256293718160636829811),(49,75264487744112722489966707),(50,842272645986779169),(51,8375790184001348624498),(56,1040445877024596103),(59,13893034119),(60,113259563843727),(62,123709487816849),(63,1040455771018838151),(64,8486488680436113793171),(66,63173310847859545213141137),(67,1121528813870047413),(72,9187514496480701751410),(75,534852967349624396450421153932),(77,75264524642109967228846195),(82,9187564036076602826866),(88,950359589014364275),(90,1121523865396904051),(95,4462657536921223530864991035064458),(99,63228898762790),(100,1013424279260496014),(101,1008905284457136161),(103,117659959230487),(110,8043483040905179914295),(113,968376186748067955),(115,1085494517682331793),(116,117659959230615),(117,12618554794363924963398),(120,7584055356),(124,1121528813870080169),(127,604180330333784201347477020825),(128,9187514493733734596722),(131,12416524427),(141,14021083914119762370589),(143,2139948428184489377798),(149,132506252452040),(157,13651113095330338922551),(159,13873068568094002012216),(160,121508719665298),(168,75264524642104469267742834),(169,1441184320109912089),(170,53332219764761),(171,10470162465),(173,15033663521),(175,15033630753),(178,123708950945945),(182,1441283834637320248),(185,222104838832168),(191,13208413748962376736809),(195,1121520013012082833),(197,1121499123834781831),(198,8892371075658583056529),(202,515031419168469552435939123339),(203,103371644061227081167429654),(205,1612345298024603689),(206,13892731023),(207,1558358726942613530),(209,1121528813870227632),(211,132502292406407),(213,995415378846400698),(216,121509928083591),(218,9150666051479267647654),(219,128102769434758),(220,1121528813870252205),(223,1103481976277581939),(224,17115798347202427234417049082624360458),(229,13208413755560453529638),(231,65894057930196371574030368),(232,2250764014361141116938),(235,1657456613932204111),(237,75264487744115471537471603),(238,7464223873909382567510261274902572),(242,8855419042363597398048),(244,8744693534779314937998),(245,1062952328007753873),(252,96768164479019),(259,1441218403963764753),(261,1630356946479964171),(262,4132304886632550826000),(273,616566985868164852638689968280),(277,963884131992952971),(279,968375087236817043),(280,100617462112370),(285,916145150349553544317935140914),(286,100617327632498),(287,968387731620257906),(288,819754100241612915),(290,1414163272303001611),(301,9187564043225575891120),(306,1035941726299537547),(308,93702598165047054264844328),(312,1103501769634365555),(324,8486475169637500330190),(329,118479157797546218477649944),(332,36271648864110448331882540),(337,75264524642085775422398578),(339,3449203),(340,131951059501088),(342,916185041101049062167285293083),(344,4422102624257213091369524367876211),(345,1585381974309830688),(358,4427727516887469686832),(359,9187491977934889467927),(366,463918595677175822),(367,569519219266552935536223912070),(369,616566985831266862540575596744),(371,343),(373,4026990640),(375,1441283831818059808),(377,220457719136328),(385,7453281838030795161739),(386,15101305032),(388,1035951067315855456),(390,101716906524814),(392,11878752288),(399,9187564043223495475315),(400,113652235457531251960594505),(401,3959816224),(402,9150404799263123857496),(403,9187577559523090161840),(409,132505983885488),(411,8892172917275649982630),(412,66800678634040638034854036),(413,1612416773058781282),(414,123708950970513),(416,6863017558367844589683),(419,1121520016703504534),(420,127005875413142),(422,118761685377159),(423,8523382166934332252302),(426,544998784078979163),(427,50033080901658),(431,199018181959757),(432,199018182058061),(436,113813212414094),(444,131955220553809),(445,3959881760),(448,968374537145335946),(452,123157181997089),(455,53332488683552),(456,517963990832963606),(457,1040449725315358862),(467,1013428677307007133),(468,8892317018168329642123),(473,9187564043225978699891),(477,132505044328590),(485,1277985),(490,8892262988718240268433),(492,594278926746589194618074308696),(499,119860592607314),(503,64987621918987124745617555),(504,1121514516997619865),(505,117112149532786),(506,120410953375858),(509,10201727009),(510,981902380739747955),(511,9150670554527729844392),(512,56826191963904516446953612),(520,540494635031035936),(522,569518312498405754068289568883),(523,66498926925102680015872140),(525,1040449725651321031),(529,113811937222791),(532,413),(533,1121528812595183789),(534,972895730300936330),(535,3579087224650907090984),(536,15033917473),(537,1966189),(538,1540279456911376406),(541,127008090284239),(542,1121523315238363340),(543,1121528813870309583),(550,1837521980254511180),(556,846825948315481241548315213846),(558,1837521980254421017),(560,9187523502580377649304),(561,981898531509158030),(562,66196068168295132548989075),(563,36271058496239748084465688),(564,13355960685452182904911),(565,70428415458710186940809350),(567,614091105974079552172769075408),(574,132506251927705),(579,136903761952921),(580,596756922666754781139208569008),(583,102816149545099),(584,123708548259985),(585,69823509831548704830636170),(588,1558295504352788506),(589,132506654941329),(590,1013423729370464327),(596,12986944727088460570656),(602,123709890822259),(607,11807033199947459985440),(608,1121528813467689120),(612,1121528813467205789),(615,10470228001),(617,127005405356167),(618,12987052816778052313120),(619,108203325485551235315195983),(620,1040432681274450034),(621,7969808679346279465096),(623,1794162),(624,13355960679953819361322),(626,1121530462734835865),(628,981902925864427635),(629,15054128484548048707616),(630,1585320401323032608),(631,16644243513),(632,1085497268072366281),(634,981868287690743863),(635,136904701427881),(643,11437819058456290058278),(645,1859699),(648,1035930176594927674),(651,113811266052235),(655,1085494518957596841),(658,127008761233591),(662,72544072590571531473723507),(663,126454307012669),(664,63145794518835847095676071233095958580),(666,136349643120727),(668,127008761372807),(669,1035930730847666349),(673,1121528812863619241),(674,9187491979034602627275),(677,74962293196215708481609896),(684,131951059468320),(689,63779258458189),(690,1085491215993086097),(696,114859759302076631938990136),(697,508960090381312032),(698,4464621025927824343072),(700,4464634540573118103584),(708,517964540790104090),(711,1117024661198209056),(713,175934276067360),(714,1121528812863561843),(715,175934343151664),(719,9187564043225575850098),(720,1121514517198987417),(721,67704310532953211643822112),(722,15235178610),(723,3221487645),(725,114859759901043836433424416),(732,36271980955053816499568689),(733,136905641074802),(734,136905640812658),(737,136355885252723),(738,134704402956403),(739,66528171720760),(741,132503433461929),(742,940945655496914586780666634288),(743,30790016974870),(744,569518312461471699435135221875),(749,544988887064903712),(750,123709756219537),(757,9187577545777181294761),(758,13873068562588726337592),(759,1532018),(761,14631256179),(762,517967839324946511),(766,833266547921584281),(768,432),(769,61964384938171274156474513),(770,216055242899462),(771,594279228978066643760893263987),(772,162181455118376),(773,2140020494574620327942),(774,224853617901608),(775,66528238829624),(776,13651626562313849069618),(778,3547451),(779,420),(781,13872496536165609562167),(783,3318043),(784,416),(785,216057524879400),(786,428),(787,8597025012095827361942),(788,424),(789,53332219920413),(790,1121528813467541680),(792,2140056523923073073162),(794,96768433021074),(795,1859771),(796,1396182408629731366),(798,3350835),(799,69823509831548701609443443),(800,8486466158039661658246),(801,522468138336845856),(802,53332220182560),(803,3547447),(804,3959832618),(806,3416379),(808,66528171753532),(809,63228831383590),(811,63779392733266),(815,3547457),(816,123708481151121),(820,981904030141407347),(821,7896143326083057901707),(822,224306009833544),(823,1824024375511933004),(825,1040449725315334286),(826,32989308665882),(827,66524144861216),(830,62127708962833),(831,3383639),(832,34760011924705551143452694),(834,3514711),(838,3416411),(839,3514715),(840,4026925088),(841,463920795237351503),(843,995415378779332723),(844,63228831416362),(846,1121528813870317745),(847,517946946456313882),(848,1441218405239021600),(849,4464639043075850993704),(850,14429650977),(851,544997684231733304),(852,3449191),(853,3416427),(854,9187460451637516640371),(855,127005942538390),(856,4543799540227452726747481758023706),(857,91812912316438),(859,846820508149126327687409426454),(860,3481963),(861,16107307057),(862,1085491219214500000),(863,1657456618092953697),(865,63229502742570),(866,66527433523256),(869,13577312604388663763017),(873,72542412189929220567335027),(874,508960090113040416),(875,1121528812594897041),(878,75264635128894884081246356),(879,9150670554527931392200),(882,8265118744350733107257),(885,596756620472197869228625821872),(886,9150670554527931400392),(887,69521536658088626178605256),(889,75264524642109967967109296),(890,48384350666774),(892,75264524637605818181296335),(894,1085470326815826055),(895,1035927981665894568),(896,13892812833),(897,69520835506151446361014406),(898,1049465169229775018),(899,4243215057748501389391),(900,9187564043225643245683),(901,1117024664420090039),(902,131953543487632),(906,127005874397233),(908,1441278886632972320),(914,1085491219147604110),(916,69823362217045024662757491),(917,7785363769252576936051),(918,972895731307700371),(919,136349643186265),(921,1116992773615460380),(922,12483526717),(927,102265050824736),(929,111829881506892948957519927),(938,113647919167146770964578360),(944,1040455773166624934),(954,9187564034978970435768),(956,9187460449436949430387),(958,8265069139327850340378),(960,837770146273615987),(962,8486484176278274039822),(968,117657945956491),(969,114363102224523),(970,28110587807869520008265734),(973,931005871798895180185370263648),(976,4482848325663525781442146834940040),(977,544997683493404731),(985,16644489273),(986,321),(987,113810863341714),(989,13651108585133172252722),(992,3449209),(993,3088705),(994,72846488431799449416040480),(995,8043712754728249147527),(996,119311441690777),(997,12765664862997775466522),(998,16106979408),(1001,136901614207129),(1003,75264635318065312367788238),(1005,3758489632),(1006,131951059804241),(1008,3481959),(1009,4026990624),(1010,126451622764594),(1011,202326246490160),(1012,8560329705974331482318),(1013,66498779238556251163148428),(1014,74962256293718162583183475),(1016,968382784086392978),(1017,977397681265098894),(1019,108208011521560239842902054),(1020,116562259992721),(1021,116010826260627),(1025,59379735453738),(1026,1585320401255989280),(1030,132506722082992),(1032,981898531509198990),(1033,1121528814205984944),(1034,127558852821175),(1035,1121523864993988761),(1036,72845344589573134576918664),(1037,11437499272096421175334),(1038,1085491219751624864),(1040,3514721),(1041,136904768463029),(1042,9187518998981891260583),(1043,3481935),(1044,569518312424582741827056156806),(1045,56826413423925238221193362),(1047,7785553980),(1049,1842034373290164256),(1050,707150362641645626),(1051,102814874558598),(1052,127008761004201),(1055,12987016787981637378080),(1056,127007485935751),(1057,127005875388566),(1058,3416445),(1059,1121530462063755417),(1061,202317723607057),(1062,8892375593004656107687),(1064,279806186760348060139592679456),(1066,1085493966248738986),(1067,127558852591799),(1068,127005875323022),(1069,50583642456143),(1070,8302030246898474532978),(1071,9187564042673605443754),(1072,13208413754460270542886),(1073,1121528813869990059),(1074,53332421509152),(1075,63229167198250),(1076,113812004274315),(1080,8892344074404670046384),(1081,3481969),(1082,123159933321309),(1084,12765664862997775507482),(1085,12766128796983192379418),(1086,12987016787981838319633),(1087,981898531508961418),(1089,1842038771739328544),(1090,995409880751382726),(1091,936862535705018507),(1092,463919145969901590),(1095,62126366654481),(1096,16643956851),(1097,3416435),(1098,127008760782983),(1099,1666398390298755122),(1101,1693419988063158328),(1102,102265722617994),(1103,1040434330541932691),(1104,132505379938511),(1105,1657439569421631536),(1106,66528171884636),(1107,1121528813870399654),(1108,12684992654),(1109,11409891470),(1110,75264118786712700137881800),(1111,132506654687401),(1112,1085491220020134095),(1113,208914793332796),(1114,65289410557456870878118033),(1115,8486470663288824971398),(1117,8302003220902328230038),(1119,100616522113121),(1120,118211594215559),(1124,8892267506062165672078),(1128,136904298930380),(1129,15034171485),(1131,614074481362280256629311094918),(1134,9187577558973267247304),(1135,8265132239754171080737),(1137,1085491219147604166),(1138,132506252378321),(1139,123709555318944),(1140,614086269606646240061766762648),(1141,1013429776415981724),(1142,75264524642109966758838415),(1143,136905573990569),(1144,100617461899411),(1146,16106979376),(1147,32989040082969),(1148,377),(1149,53332421525578),(1150,175925618802717),(1151,13651707627107141738546),(1153,199019188731978),(1154,1121528813870252208),(1155,544998783407841367),(1156,132505110650929),(1157,132506722214096),(1158,1085494516138827890),(1160,1040449725517127830),(1161,9187564043226246914162),(1162,114363102093451),(1163,7453250304037310570635),(1164,1085494518957400233),(1165,1121530463204606041),(1167,9187564043223428407410),(1168,53332421574688),(1169,9187496482082192269426),(1170,114363102478471),(1171,1121530462130856089),(1172,4169401060405050572832),(1173,1121523865665241272),(1174,8486475169637500305608),(1175,126458401448087),(1176,8486466158589753508040),(1177,837770148085891244),(1178,75264635363109005894017224),(1179,1121520017039089872),(1180,123709823778905),(1182,1121499123901980838),(1184,100615582834826),(1185,837753096796110872),(1186,12214804537),(1187,8560329705974331457736),(1188,127008761307271),(1189,1121530463808970968),(1191,9187577558973266985127),(1193,75264118786712700272099528),(1194,1121530461929537689),(1199,4169450593402606714912),(1200,544998783004925981),(1201,8486488679886492393677),(1202,1008926169808633888),(1204,981899081869263046),(1205,66528171925564),(1206,27448025128),(1207,9187564043225643262066),(1208,13873068562588793446456),(1209,72846267147486191104483442),(1212,72846488431799447536992288),(1213,64986551913254707258335368),(1214,114859759901114763456241696),(1215,1121528813870358736),(1216,986402681496641678),(1217,64987289796530653948436616),(1219,9187564043226247241842),(1220,132506722099345),(1221,111834788980404120722473010),(1222,123159932698656),(1224,1666466560019808338),(1226,136905372598441),(1227,75264524642109967228846280),(1228,1117010917370249273),(1229,123151208546336),(1231,12081045649),(1234,123314898221713155573776440),(1235,8043753311868605218931),(1236,1711434386572714076),(1237,9187564043225978830963),(1238,8523377665534265466995),(1240,136903225057395),(1242,981902930294153331),(1246,132505044328562),(1248,6863013045421294633075),(1249,127008761258150),(1252,134705007009907),(1253,1441218408795824169),(1254,75264487744095128089059443),(1255,968374537346556018),(1256,837770698042974323),(1258,134704335847539),(1259,1121523862913581171),(1260,981904029939548275),(1261,8523364149785433104498),(1262,121510733349021),(1263,9187564043226247209074),(1264,1103484175300837491),(1266,1121528814004502732),(1267,136903762043084),(1268,1121523315976560841),(1270,569518312498405754068088193139),(1272,9150593986729276547159),(1273,175925820325920),(1275,175925820260384),(1276,66497856869814173953056908),(1277,1121528813870399659),(1280,132506655072457),(1282,65288746528717261354746001),(1289,8486479672687237652682),(1290,1612351895497400390),(1291,1121515068766748853),(1292,224857711607857),(1294,132503433453707),(1297,121510599155912),(1300,132506722107595),(1302,1121528812595175628),(1304,1117015867454570701),(1308,1049465171377447046),(1315,1040449725315375251),(1321,842273747645841542),(1322,74962293182698311858643142),(1324,71333560143779537324466315),(1327,1121528813870399686),(1332,4464639049123836264488),(1336,136351656902713),(1337,65894168840374084862853258),(1339,175929981050912),(1340,1711543786435682336),(1341,123709890822301),(1342,1013428677374443677),(1346,132502762373262),(1347,9187491977385066758328),(1348,113813011087499),(1349,1035927981263011974),(1352,4464630028177330602016),(1354,1013430876330262673),(1357,127005405561001),(1360,113809252540550),(1363,1666395641519857714),(1368,114363102478481),(1369,102815814008966),(1371,118209782145162),(1373,132506721845420),(1374,1278013),(1376,8523413693231168536710),(1377,12416532649),(1378,127008760193063),(1383,1085495068646342832),(1385,118209782366343),(1389,56826413423925238221193367),(1390,1035927977571672118),(1391,102815478538382),(1397,9799082127),(1398,127558852501670),(1399,123709286916241),(1401,127005942538416),(1402,132503232192680),(1403,16174710961),(1409,132506655137993),(1410,50033148420110),(1411,1085491220020134100),(1412,14630379595),(1413,126457662332999),(1415,9039918025895102906524),(1419,14630527069),(1420,136904701657257),(1425,9150670554526656102568),(1428,1080981022584717456),(1434,11812520075),(1436,117655865139289),(1440,136905372336297),(1442,15033565217),(1446,1612351895497400358),(1448,130304611582118),(1450,933978),(1454,8523413690482456576143),(1456,9150670557824788332711),(1458,569518312424582741825109966982),(1460,9150666051479267508390),(1461,123705595469969),(1462,124806852157619),(1468,968375087236792473),(1470,9150666051479267631272),(1471,842273747646120104),(1482,10403111055),(1486,136903225057464),(1488,6936818046012461760659),(1489,118209782145048),(1491,127005942538418),(1492,74961702814824861019668632),(1495,136901614297260),(1504,1819518574713471015),(1505,118207768879242),(1507,4543799557155107736773363735101585),(1511,224306882388040),(1522,1121530463808970936),(1523,1121530462734844057),(1526,1013428677307007121),(1528,1657386792259280913),(1529,1396207697397170198),(1531,8486515704233438339277),(1532,1013428677642551441),(1536,1013430876934668495),(1537,1121528813467697312),(1538,123709823328401),(1541,9187491980133442781341),(1542,1121520016233332893),(1543,72845455256526777952116878),(1549,103916131229862),(1553,103916399558813),(1556,1441182120080048145),(1558,113260167282749),(1559,1121528813870096557),(1566,102815948218510),(1567,100616656527502),(1571,1121528813870317752),(1573,436900295977967656),(1583,98967926169768),(1588,465519862336850895076083253388),(1599,123705326968925),(1603,1040455771018895529),(1604,986402131471908998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4a02bc21b1031 0x1f243ab805712d6 0x94011814f08f2 0x2d140af803d02f6) (w 0x1d5a036c15b0586 0x1d4c011896b11de 0x5ec0af802500ae 0x53c0ad8b45007a)) (q (w 0x20e06f8a0480af 0x8c17c85c500ad 0x171406188de80af 0x2360ad815f1392) (w 0x940a78107022d 0x25a047cb4502be 0x30c17d8329032a 0xb0c0368057011e))) (q (q (w 0x1c01e817b00aa 0x56c0938027168a 0x2560a7802102be 0x1d344d684ab0f35) (w 0x17242d780190ca2 0x17aa00cc7530046 0x1b8400c87570542 0xbec04a80290852)) (q (w 0x23404780c30282 0xb0c036808300ae 0x1c0118b4500aa 0x56c093802702f6) (w 0xf40a7802102be 0x1e8200cc0210392 0x5ec012897b035a 0x36405b8027028a)))) (q (q (q (w 0x53c00c80090246 0x56c0af8021002e 0xfba00cc03d168a 0x9417d817b0466) (w 0x48c06c80b7116a 0x17c00487c91306 0x2d1401e801900a6 0x5c0a7815f02b6)) (q (w 0x15c42ea40178042 0x8e2f880468033 0x5942398bed02ad 0x9600b814f0d4a) (w 0x21740ab84910969 0x1a9423984ff09f6 0x8c0128017029e 0x1a9423984ff11ce))) (q (q (w 0x5e00b8021029e 0xc038831314e5 0x1cec315878e8043 0x9616588f68047) (w 0x1d443a487070e99 0x80448240298e96 0x104c20b403d8736 0x17436b8c2f12de)) (q (w 0xe4435b877a808f 0x15e29b898880ab 0x1d5c3d985750ea5 0x1c6108853a80db) (w 0x14143a683e10be9 0xc3435740838e96 0x23e1658410811b 0x176a04ac2cb01e1))))) (q (q (q (q (w 0x234c04a40978fba 0x2864698572812b 0x2ae46b823d1085 0x1d9205bc29d15e5) (w 0xb32060c759011e 0x1aec19140c38b72 0x366304826881ab 0x2360c883490119)) (q (w 0x1cfa077c29102a5 0x1e44e040f384fe 0x1ca42fe40f5811a 0x85c0c8818d15e6) (w 0x7dc055800881f7 0x6444868b3509a6 0x22144b440ab842e 0x1d4408885881fb))) (q (q (w 0xc3c4ed84230012 0xdb422589788207 0x3f447189691162 0x1f0c2e940fd877e) (w 0x1614100852713ee 0x174a082c5af0b16 0x197c3e089f71212 0x156c2fd86fb0dee)) (q (w 0x4162d782cb020a 0xf52083c33f1561 0xf0c0398217181e 0x43e28580588217) (w 0x112c229843b0e95 0x197c38c41118aea 0x1c07241158c02 0x8433983930926)))) (q (q (q (w 0x306c200402180e6 0x267c02480530f22 0x7f444e8859011a 0x2d14024c0730322) (w 0x3d208ec017029e 0x12dc27640f58322 0x11742754129873a 0x4ce094828b0c1a)) (q (w 0x4d634887150fc5 0x1354336845b09d5 0xd0400441378252 0x4740ad413d8322) (w 0xfd455b8910823b 0xa1c3ab41418076 0x59454a83fa828b 0x108c0054149829e))) (q (q (w 0x5f413f804e829b 0x22dc2e8872b0ff6 0x15842aa404f81c6 0x1b2c5e740e3837a) (w 0x566282832082a7 0x1c92082c9390209 0x5761df83bb0dbe 0x620bac3630aed)) (q (w 0x54200cc28d0b6e 0x142c40a41518a86 0x69610482f0832b 0x6920d6c8650ed9) (w 0xa5c11741a58506 0x265436b817a8367 0x71e017858a837b 0xc9c4f389d50889)))))) (q (q (q (q (q (w 0x14dc0ca41d58346 0x80413f831e83c7 0x11d42ca41e793e6 0x86614d89d083eb) (w 0x10a432a81e70645 0x188c22e829283cf 0x23741ed89908437 0x20cc0a9422f925a)) (q (w 0x8d610b82a282a7 0x111422383eb0835 0x90e1b7814a846f 0x2322124c5bb12a9) (w 0x1d4a128c3c300e6 0x9a63a6870f10fa 0x2a9a145c37912c9 0xa4e3bf87830b5e))) (q (q (w 0x2d52150c39b020d 0x224409d42a58236 0x4ee3a387510a0a 0x300c26088eb0609) (w 0x150448542af8992 0xefc37c82e309f2 0xb9600b874a85b7 0x6453481750a61)) (q (w 0x1b8410487a312e2 0x115c43988450caa 0x188421482eb089e 0x1d4429486a70c52) (w 0x11f41fd41758596 0x80435e83cb07a2 0xbae165814f05d6 0x76a17ac167030d)))) (q (q (q (w 0x302c0a443019362 0xa2c3a74307829e 0x12ac2d589208617 0xc4e21486f10caa) (w 0x121c12489e50bd1 0x94610b8250862b 0x34c09080010c39 0x173c33a824501a2)) (q (w 0x1b2000c6010c2a 0x1b63ab874f08a6 0xb1c162819901b1 0x191c3f187db1036) (w 0x91206cc2250c02 0x18bc3028623058e 0x14cc2d885070306 0x193432380d301a2))) (q (q (w 0x18042e786c50c1e 0x225a068c2250c42 0x173c0688893084a 0x98c4a282e50c42) (w 0x2ea2068c747044a 0x53c1fd83d10936 0x7943a74183802e 0x112c34e89048333)) (q (w 0x1db40d689210736 0x7961838700835b 0x16cc07186cb085d 0x14143f284330ae6) (w 0x19540d287510e9e 0x188435584290d82 0x9163a38753044a 0x2150c2a11205))))) (q (q (q (q (w 0x1d4c16582cd05d2 0x16643a185af0b66 0x89430b82a70a0a 0x1d1c0ad813905ca) (w 0xa62122c2450ea2 0xb440e84299840a 0xa04102863083a3 0xe40e887e30d22)) (q (w 0x1dcc0d286c31206 0x10a432a87710a22 0x1c7201cc6210d56 0x14143a842c5804a) (w 0xb4616582ee858f 0x10a432a82c50bba 0x1c5a162c039048a 0x1ab449a42ef911e))) (q (q (w 0x16643dd85ad0e96 0x14142cc88910e9a 0x89430b82a70ea2 0xc1e01c8245058a) (w 0x1d2a18ec4710fad 0x185c15382250c22 0x16b418e8890864f 0xc9c2ce859907b6)) (q (w 0x91430b82a7058e 0xe41628307044a 0xb160f2813a8073 0xb1e30b82a70275) (w 0xd0c0c0852b0f29 0x194c287869f1166 0x2c2c10582cb1206 0x1bc4282859d0e92)))) (q (q (q (w 0x188435586a90852 0x185c153822505ca 0x91416287510ea6 0xe43a38617054e) (w 0x14340a280d88073 0x1d4c06887568303 0x1afc14c883e81a3 0x1d3c3a987490646)) (q (w 0x1b0434a80390a1a 0x91614082870852 0x17ec1a785ad12a9 0x15740398573162e) (w 0x1d3c38e87530596 0x1bc432a824505a2 0x364142827f0852 0xe43a381810a1a))) (q (q (w 0x2dac2ee80dc8303 0x604168871d0596 0x14343a380d9050a 0x36621486550072) (w 0xb2c3a9896b0ead 0x123404a40dd8e8e 0x16cc16682e90002 0x56c09c82e5105e)) (q (w 0x17243a982250596 0x37606c874701ba 0x36401c850d01a1 0x11ec57783fa8073) (w 0x129c27d84fd090a 0xe43a982cb1166 0x3640a7874701ba 0x10f201cc4290de2))))))) (q (q (q (q (q (q (w 0x2c22068c30f06d2 0x5144f940d989be 0x1d1c06ec4290caa 0x1d1c26f80948303) (w 0x1d4a04ac7530072 0x17240474245811e 0xe43a381810ea6 0xd8433789a4811f)) (q (w 0x28640b984090d46 0x22cc2868205105e 0x165c4e582cb0032 0x1ecc3ab875302ea) (w 0x2114355874704c6 0x10a437086550c42 0x173a00cc08f05ca 0x93411084fb059e))) (q (q (w 0x17fc41780c3094e 0x17243a982cb0aba 0x98c31088450032 0x53c04a87470072) (w 0x1f6a00cc08f002e 0x162a01cc645007a 0x219c2ad85f70566 0x8045a086ff0376)) (q (w 0x1a5432a82ed0fb6 0x6ec42f403d8852 0x98c19186490402 0x641638747044a) (w 0x2f0430f8120811f 0xb2c00086530d3e 0x1d241f1820b05fe 0x42c07185990b3a)))) (q (q (q (w 0x2d1428287bb0272 0x64131875102b6 0xa9c04782e5029e 0x89431086ab0c2e) (w 0xabc09d40018e8e 0x185c15380010032 0x1bfa000c08f029e 0x2d52047c995038e)) (q (w 0x3743a780958626 0x2c1a061c7470002 0x121418a82490666 0x27cc38e820104fe) (w 0x30c06e80250646 0x1d1c21486550002 0x258c51640258032 0x17c2b640c39142))) (q (q (w 0x162c03481e90126 0x1a4c1a2839b05ba 0x85c3a484df0e9a 0xf2c5a287510216) (w 0x6413182e5029e 0xbaa000c0250002 0x1d1c00c82630f66 0xf2c2648001004a)) (q (w 0x640008025029e 0xf4410b86bc8003 0x8340e68aba804b 0x149c0d085d70b6e) (w 0x15bc0b0861b08a6 0x80417284290dc2 0x24e23e815680bf 0x17c3a780250306))))) (q (q (q (q (w 0x98c3d987570b2e 0x6421486550002 0x2d1202fc181029e 0xe2c3f440dd846a) (w 0x24140d18237094a 0x33438489ab106a 0x9ac22587350402 0x146c01c87e30fb6)) (q (w 0x5f430086470a6e 0x400c850b114e 0x312a085c48d00be 0xe3c3488713075e) (w 0x112c10082170c8a 0x9fc1418c47063e 0x64c3b781ad0216 0x17c00c850b114e))) (q (q (w 0x400c81e70002 0x15c5a2410b80be 0x142c08580170136 0x15e00c805f0002) (w 0x17e42288c291895 0x16b43a587130ab6 0x252c2cf82a31026 0x1f8c3ed844b0402)) (q (w 0x400c82630072 0x10a4378865500be 0x205c57b84888073 0x1c8450085bb0b7a) (w 0x9fc1428c4717ca 0x17c29b876f0072 0xe602b80190002 0xc440d1410b86f6)))) (q (q (q (w 0x2f9450085bb05f6 0xe4085827f188e 0x15c000801900be 0x4131805701ba) (w 0x75201cc05f0032 0x11c412d822301ee 0x14dc379831f159e 0x1214142894280af)) (q (w 0x80434e80dd8fb6 0x142c1d98c0300ae 0xe4581805f04c6 0x54207bc0190002) (w 0x2aec472820101ba 0x14dc07b8913130e 0xe400c800100be 0x25fc1d989de81bb))) (q (q (w 0x2c0c06e814f1806 0x64000805f0072 0x14dc42689048003 0x11c434e80568033) (w 0x142c1d9809b1806 0x2843a740399606 0x1d3a02bc7530e8e 0x43a28757029a)) (q (w 0x142c02c874480bf 0x25a02cc05f0002 0x50444e874b00e6 0x43a281910076) (w 0x1f7413f84d8812f 0x40c3a585db0222 0x1d4c3ab874f012e 0x402f80590e8a)))))) (q (q (q (q (q (w 0x15cc0cd815280b3 0x1f2a04bc55d0646 0xa9c312868f055a 0xf8431086ab0c2e) (w 0x28613f85588137 0x7ec1ca82011145 0x6ec19f871300e6 0x157436189031096)) (q (w 0x1dcc3b8876f0a22 0x188435584290d82 0x141404b837a81bb 0x3743a987510e9e) (w 0x10a430b86c10d52 0x3062e480c0812f 0x15a06ec5171265 0x1d1202bc09709be))) (q (q (w 0x11fc08b40978002 0xa7406280890116 0x1e4462f86d30ff2 0x22740fe81c50f26) (w 0x1d8410c808d10b2 0xdea044c1910a16 0x1d43a3813d04fe 0x15c04b80770112)) (q (w 0x164060808b80b2 0x169458c40c18002 0xa745d3823102f6 0x216444e81c50f22) (w 0x64426f8103011a 0x16404580570182 0x15c039819880af 0x1d1202bc08b09be)))) (q (q (q (w 0x32a02cc0010e16 0x6ec64481fb11e2 0xcfc04d86990e9a 0x1d4403985050c82) (w 0x1dc00b8b4502be 0x20a443f408b85ca 0x5ec1c4851703f6 0x30fc04584df1246)) (q (w 0x1642848b4500e6 0x1d1403b8747002e 0x1d1204dc00100ae 0x26c060c001023a) (w 0x1cb4031405780ae 0x118a04dc4710d5a 0x1cc2062c89d0076 0x156416484ef02ca))) (q (q (w 0xbf406280730552 0x1aa45a6850f02fa 0x1d4c30b85290a0a 0x15c3ab87470ea2) (w 0x3841fb8346818b 0x9bc13980b28197 0x152446e892b083a 0x127c27c8c011362)) (q (w 0x2fdc2a284a30942 0x227400480cb0c82 0x86421185f30076 0x164c02240e180ae) (w 0x197c354874705de 0x2fdc300861711a2 0x17cc3a9819d0196 0x15c06280e100e6))))) (q (q (q (q (w 0x31fc1544045812e 0xdec16580f109de 0x31602b87470ea6 0x22065cb6510fd) (w 0x9143a340e1847e 0x31407bc5c901e3 0x1aec3f34045808a 0xcf4085c7530a52)) (q (w 0x1d5c3a884290d82 0x15c022814f03ca 0x29f40b584fe808b 0xe3409e829d0bbe) (w 0x149440a807300ea 0x25c211850b0112 0x11402b80c50022 0x4606285c901e2))) (q (q (w 0x10cc16586bb0b99 0x1b04378804902da 0x10a43a983cb0cbe 0x1d1c0f287570c02) (w 0x1d1400b814f00ae 0x4602280010022 0x7d44f38a1705f5 0x279c39682fa808b)) (q (w 0x2ec089404983ea 0x35c4eb85c5036e 0xa74243892711e2 0x1944253810480af) (w 0x17c3a383bf0596 0xfa044c0110eae 0xf0c02b8171017e 0x127c25183970736)))) (q (q (q (w 0x28b402486410636 0x17cc01d80090776 0x25c21180110112 0xfc1da8980807f) (w 0x2fa01fc0110be6 0x2ee17b812513ba 0x1c74398845502a9 0x5c43a580bb0e9e)) (q (w 0xec51680570092 0x10ac0d9817a80af 0x15c17c83b50186 0x108c01f8073033a) (w 0x4404485f30432 0x2242f982db012e 0x8fc375403f8022 0x8040ce89bd09be))) (q (q (w 0xb2c02f869102ba 0x25c008803f0e8e 0x5ec10880dc80af 0x32a044c011143a) (w 0xfcc08040bb81c2 0x10ac4ca817a817f 0x29411e80bf1142 0x2ec0ce80bf89be)) (q (w 0x1dc26f80a50112 0x25c008803f00ae 0x129c45888d2807f 0xb2c54886430896) (w 0xb2c13f857880af 0x108c01d8891027a 0x25c28588150a4e 0xee3a38757007e)))))))) (q (q (q (q (q (q (q (w 0x4f413f889100ad 0xfc04b84230022 0xee01d87470eae 0x15e59a85830cd5) (w 0x20543b089c30076 0xfc0c880110a16 0x142c453403b812e 0xfc0c880110076)) (q (w 0xbf407e403b812e 0x14d440284350e9e 0x8f442180cd1282 0x1d5c486827f0012) (w 0xa543c840bb8e9a 0x2ec03a8089011a 0x195432e867f1042 0x243413f874713e6))) (q (q (w 0x137c081874b0846 0xfc04b80110076 0xc341c681b88177 0x14dc0438baf10ae) (w 0x64401d890d0176 0xee0088097007e 0x13f41fd84830255 0x17c1df8025103a)) (q (w 0xfe01d814f0022 0x30402fc12b09f9 0x270c02b889d071a 0x6442858525102a) (w 0x5c0a78011007e 0x15e000803b0e8a 0x8643a381e50115 0x401d874500ae)))) (q (q (q (w 0x1d14008805703c6 0x2c0c02f40578002 0xfc0a780c1077e 0x2201fc0110076) (w 0x2240f280c1017e 0xfc03b84df014a 0x4401d874500ae 0x28a41ca40118002)) (q (w 0x1be42ca82e28077 0x54182403f877e 0x1f3200ac471126e 0x8241d186d510a2) (w 0xb2c494895f0ea6 0x1d241d187470866 0x15e00887530e9e 0x1d2c0be80811381))) (q (q (w 0x14a43a484d7018e 0x1f843a987510eae 0x17e00880970c52 0xbfc019822711fd) (w 0x1d2c3fb8029001a 0x17c3a6804f032e 0x209c31088930d1a 0x189434286290fc2)) (q (w 0x1d443a48757012e 0x363a980110e8e 0x1d2c5d18291027d 0x1d4c3a4875709ae) (w 0x1f843a884290dc2 0x3400880970c52 0xce0088748801b 0x8bc1e6897d126d))))) (q (q (q (q (w 0x180432f84710a0a 0x185c15384290de2 0x180432f874705a2 0x1d4400680570022) (w 0x17e079827a809f 0x222422585930bd1 0x5f4293805f019a 0xcc17f86530a1e)) (q (w 0x18a43f082f50a0a 0x35404b86010cbe 0x34027874b0e8e 0x137c006c75100ae) (w 0x1cc4077871c8067 0x4400d807d180a 0x6e300865f0e8e 0x1d5c27785350d4d))) (q (q (w 0x17e2488660809f 0x6c3a5804f809e 0x14a44398bf10e1e 0x1d5c3a487530c52) (w 0xcc006801100ae 0x363a8800d01ee 0x43a281150e8d 0x13c172400d801a)) (q (w 0x6e02c800d0ea2 0x10a400d86c103ad 0x1d4429480110e92 0x3642a9401b8eae) (w 0x13640da84330a06 0x1d143a48191021e 0x4431486b90002 0x19f4387401b8036)))) (q (q (q (w 0x443a4801b0d76 0x246c444401b8ea6 0xd0429380cd13c2 0x5f4287827b04ee) (w 0x57c14e86530a0a 0x18a43f0874905fe 0x6c00882e50ea2 0xce000800d0e8a)) (q (w 0x13e06d818f04f5 0x8c4324899f03f1 0x253c0358277043e 0x24165882f0b5a) (w 0x57c14e804f0e8e 0x15e00680010e8a 0x15c06b823d04f1 0x1d140af829d0066))) (q (q (w 0xce00d8001001a 0x1394602841917f1 0x15e0c384cf090a 0x1d1400d814f0066) (w 0xbea019c001001a 0xa745948b9d11ce 0x55c1fd8c0d090a 0x6c0a78011168a)) (q (w 0x166000800d0e8a 0xe241098b6d02f5 0x2dc5d3804f1582 0xcc00b80110322) (w 0x57c14e80590ea6 0x6c000800d0e8a 0x6c0a7805900ae 0x36000800d0e8a)))))) (q (q (q (q (q (w 0x6e00588bf034d 0x1d3c00087450eae 0x50a019c00d08fa 0x2bac02e80ad0146) (w 0xa540bd81d90702 0x7dc07d81fd166a 0x4445f821715e6 0x43a2818d0eae)) (q (w 0xcc23e874f001a 0x1d1401980ab001a 0x32019c00d0002 0x6c3a74057804a) (w 0x1d143ab800d00ae 0x1cbc54840578002 0x1d5c01280ab0e9e 0x43a284ef0e8e))) (q (q (w 0xce0198057001a 0x1d143ab801b0019 0xcc0b3874f0002 0x1d5c54880aa80af) (w 0x13bc3a380010e8a 0x1d3c3978057001a 0xce019816302ce 0x1e044e7834d0619)) (q (w 0x176c225874b009e 0x1d3c45f800b1336 0xe943ab80010e8a 0x1d24006847d0e9e) (w 0x15e019870f0022 0x195402b84ef13e5 0x14e202bc7470852 0x1e459a800900ce)))) (q (q (q (w 0x23442180f515ee 0x3400880df0692 0x16600087450322 0xe9402c85db0e95) (w 0x1d243ab847d0e9e 0x34019870f0022 0x27cc3a3403380ae 0xce01984ef0f6a)) (q (w 0x1d3c02bc1690ac9 0x564336401b8036 0x22444b084bd0976 0x1f0431487e10ea2) (w 0x1c3c101860d0c2e 0x43a284ef0036 0xa3c1468691001a 0x1d5c3a382c90fc6))) (q (q (w 0x19343468845054a 0x4d202cc7470c42 0x1cc402c87470592 0xce00087450066) (w 0x6c02cc0931689 0x43a28757001a 0x941fd401b8066 0x1760a7800d02be)) (q (w 0x3400880fb0155 0x3402e801b00b2 0xcc00b80010e8a 0x38c0cd81328037) (w 0x1a5432a850513e6 0x25431487e10852 0x1d243a386210d56 0x168438e87510022))))) (q (q (q (q (w 0xce00d80010e8a 0x254c13f83c50ee9 0x340fa89f3115a 0xcc3a784710e8e) (w 0x6c00884290caa 0x137c0d5897280b3 0x164238800d0022 0xce00d80330e9e)) (q (w 0x5f42938b510b0d 0x80428286530a1e 0x18a43f087470646 0x1d443a38095001a) (w 0x6c019874b1616 0x203449540598022 0x19c2938a1480cf 0xc8c4f9820104fe))) (q (q (w 0x1d2c58587510e8e 0x18a43f084290caa 0x1643a780110066 0x1c3a03ec01b001a) (w 0xc8c03d873105ea 0x1d34349811b05ba 0x1d1c03e84df1612 0x1bc43a587510e92)) (q (w 0x1a3430086150852 0x6c00880330c42 0x25a019c0590e9e 0x3402cc537032a) (w 0x7da03dc0330036 0x247c0c88af710c6 0x4019874500f6 0x9ea019c01b001a)))) (q (q (q (w 0x194c1d4817d1282 0xabc0ad8b450106 0x53c006805d053a 0x6c0008745002e) (w 0xb9458587510e92 0x6a008c0110066 0x46006801100b2 0x53c00682af1689)) (q (w 0x137c04881bc80b3 0x11c0c6817a80bb 0x9241e4805d123e 0x13240af829d062a) (w 0x1d1402c80110796 0x400d8033029e 0x1a1402a4001801a 0xaac000400d8c4a))) (q (q (w 0x6e2f880008023 0x2019c22d0001 0xb5c00040478466 0x16615e800080ab) (w 0x202ec12f0001 0xae4000407b825a 0x206093800080fb 0x2043c2bf0001)) (q (w 0xb0400040898246 0x23600882288117 0x2048c5ef0001 0x70c0004095856e) (w 0x2960e48000812f 0x2055c2bb0001 0xad400040ad8472 0x2ee16c8000816f))))))) (q (q (q (q (q (q (w 0x182a05fc8690001 0x2b7c00040c18022 0x3163f880008187 0x2063cadb0001) (w 0x2dfc00040d595da 0x36e008863081b3 0x206ecba10001 0x30f400040e18c6e)) (q (w 0x3be008811e81c7 0x2078c8370001 0x3e400040f39846 0x3de49e800081eb) (w 0x2028c0510001 0x123c00040f9866e 0xae015800081f7 0x2080c6270001))) (q (q (w 0x1bf4000410384ca 0x43e44f8000820b 0x2088c0110381 0x2acc000406580ca) (w 0x1c603880008227 0x208ac1eb0001 0x294c00041178862 0x4760c580008237)) (q (w 0x2013c0270001 0x440e840019056 0x47e455817a8023 0x3da037c06f0ab1) (w 0x2302090c29b030a 0x7f400f842d13b2 0x1d92002c00509d2 0x1d8a00fc96b0d42)))) (q (q (q (w 0x1d12091c1cb0c72 0x41c2a941258cee 0x10cc13485050736 0x10a434a8751131a) (w 0x24400d86290d72 0x1d3c08b801b0516 0x2aec293889a820f 0x1b8414386770402)) (q (w 0x41c3ab80710852 0x29dc103860c824f 0x117c22d866d0cbe 0x21941d586010ac2) (w 0x1d7c38883551242 0x41c12881270ece 0x119a093c0910036 0xd74095c3e107be))) (q (q (w 0x4b619f835911f6 0x1cc416180890115 0x169c34881ef008e 0x80449283950012) (w 0x2654047812d02f6 0xe3c1d7839b050a 0x2c5c387898d007a 0x944081874d0ea2)) (q (w 0x1c409385c90036 0x25b410d4071820e 0x23c100869105a6 0xeac0cd8a790736) (w 0xf449084ab10ca 0x1d8c3af8add0e22 0x197c37887e100e2 0x94430084290c52))))) (q (q (q (q (w 0x41c09385c90036 0x9445a2874f0122 0x5fc4414071820e 0x1d5c3a48505026e) (w 0x10a434a87450ea2 0x24403886290fc2 0xa14095408f8e9e 0xf9c1c78129073e)) (q (w 0x2c5c3a4898d007a 0x17243a287510e9a 0x1d3c04884290d2a 0x1c4083801b011e) (w 0x1dc009403d822e 0x12c42af88a48027 0xf94046863b05e6 0x195c2cc832107be))) (q (q (w 0x197c13185af14ee 0x1f8421486e10c02 0x1e6430b82a70c52 0xb92038c3090f1e) (w 0x1e741848071120e 0xf400d80130f1e 0x1d2426b87568027 0x1d4c14582e50ea2)) (q (w 0x362038c6290fc2 0xc5698005042a 0x2ce40144003820a 0x22001c00b0006) (w 0xc3ab400b8112 0x4c01e801b00e2 0x208a001c0910e9e 0x294115808b08d6)))) (q (q (q (w 0x38c0bd80cb01b2 0x4e03b812100e6 0x13b2014c07301c5 0x14141348b170542) (w 0x18a434a86b90ea2 0x2d12038c7530852 0x10aa047c0170026 0x221a071c2f9076a)) (q (w 0x5ec14b8045076a 0x44c03a8121150a 0x5ec14b80f6808b 0x416090809703e6) (w 0xee01d833b072d 0x11603b80450011 0x6cc02480e302f5 0xea022c121008a))) (q (q (w 0x114038403b8a0a 0x113431e808c808b 0x1d2c1c78a790f76 0x1d40048099162e) (w 0x21941cd835f0076 0x1dc13185050e9a 0x1bc4300865f00e2 0x18a435c87e10852)) (q (w 0x1d440228617054e 0x6c01e8003011e 0x47408940038e9e 0xf7c088403b812e) (w 0x216c0e9809d006e 0x13842548553033e 0x1d242828b09162e 0x10a434a87510e9a)))))) (q (q (q (q (q (w 0x18a435c86250d1e 0x45c3a780030036 0x251409f40038122 0x1d4c3618750807b) (w 0x1162024c1bb008b 0x71a038c74b019e 0x1241df815d03de 0xfbc2e1408d8006)) (q (w 0x9fc161804704c2 0x1a440bd8bc30172 0x80410a84bf05e2 0x10a432a80a5012e) (w 0x160528004811f 0x1d443a484e10e99 0x2e62d38732813b 0x23431486b90139))) (q (q (w 0x2e2046c01b0376 0x80425f82f102ca 0x262c091817d03ee 0x7c161808b043e) (w 0x10a432a87570006 0x18a43f086010c8e 0x2e60468617054e 0x19dc3b184690ebd)) (q (w 0x48c0be81f70402 0x22c10f898b0526 0xa9c05c801f0586 0x195432387e10d72) (w 0x10a430086290c2e 0x7e04687570036 0x112c50984730649 0x152c4858a291162)))) (q (q (q (w 0x80409240b9877e 0x1d5c00f885501c7 0x4943ab401f811a 0x1d342198802811b) (w 0x7c04841078e92 0x1d9208ec087003f 0x1d5a091c76712d6 0x1f1c545403d807a)) (q (w 0x12bc00741258206 0x26a42b18321120e 0x1d4c3a685050a52 0x1bc43f087511122) (w 0xdfc21486290dc2 0x85405c400f8eae 0xc3ab800f10aa 0x1112007c01b023a))) (q (q (w 0x1b8401e40b98c0e 0xe6c582403d8852 0x44401a808308de 0xf7c1f2855b03a6) (w 0x12642a984a706ce 0x2c2404e819f0a0a 0xf43a887490e9a 0x1894314868f0d72)) (q (w 0x464001801b001e 0x6a40fb400f803e 0x3c048401f835e 0x251447e8730801f) (w 0x13cc47440358eae 0x53c0a483a702ca 0x24c1fd4111802e 0xf4012c14f004a))))) (q (q (q (q (w 0x42a007c003001e 0xf63a887570056 0x1d22007c00f0121 0xaa2041c7510106) (w 0xd2c4814093957a 0xaa428281a50022 0x1d143a680450ea6 0x12409280730ea2)) (q (w 0x180432f86210d56 0x103c49a40118036 0x11c44da8289082a 0x2d419689a6808b) (w 0x114456893705ee 0x44022c08308e2 0x4600d800f0006 0x5600183bf0029))) (q (q (w 0xd6205ac011001e 0x22c416f89310362 0x1d32085c3bf0b2a 0x112c24280cf0722) (w 0x3c081801b0216 0x2d43a580110006 0x1c140028702816b 0x103c2f088ef0b06)) (q (w 0x22b44a989ed07a2 0x4404184710b2a 0x2d4001800f0036 0xc0427f40058122) (w 0x14012814f09f6 0x1bd2008c003001e 0x2344067800d093a 0x4400d844b090a)))) (q (q (q (w 0xb940a78003001e 0x160488005002e 0x3661688f70e45 0x21e439d84f511f9) (w 0x197c312868f001a 0x46c13b400d8c02 0x8040bd80bf030a 0x2ec3f1869104fe)) (q (w 0x3e03b82c300aa 0x1c72008c0490121 0x2fc10082f10522 0x443ab808b0236) (w 0x1dc001800f02ca 0x3e00286010cbe 0x9fc1488b790e39 0x12604582c30fc6))) (q (q (w 0x47c18183511175 0x1edc05f807504ea 0x12401980ad0236 0x1d5c00280770006) (w 0x2406b84ee816b 0x9fc1008279017e 0x22c16187e30d22 0x36c34c410380ee)) (q (w 0xcfc125852f051e 0x190434882f1039a 0x2fc03a8201023e 0x40c019811b0062) (w 0x3c0088757016a 0x24403b86010cbe 0x26c065400f800a 0xc0528113020a))))))))) (q (q (q (q (q (q (q (w 0xc6002809100ee 0x1104139838d0619 0x24dc2f485c1068e 0x76c2a4806304e2) (w 0x11c404d86ad126a 0xaa2031c1210122 0xc4045809b8586 0x6c00180630026)) (q (w 0x273205ac005001e 0x2d405687b704de 0x14048800f0062 0x444380400f8036) (w 0x6c00781e50063 0x7cc0ae400f8006 0x29408d80030702 0x163205ac00500ee))) (q (q (w 0x2d40658a3903de 0x29540028077014a 0x9f205ac003077e 0x57445881f1125e) (w 0x163410880d91216 0x295405a85cb0a96 0xc1df80050036 0x7c42ef80f6816b)) (q (w 0x120450986eb1452 0xefc03b80cb0216 0x140488003007e 0x1d41dd866a807f) (w 0xefc05a8015007e 0x3e0028003001e 0x1c7402780df0ba1 0x1742027c27f0522)))) (q (q (q (w 0x8040fb818f04ea 0x124056804f0fb6 0x1260488757002e 0x13e109820f01b1) (w 0x3ec0fb818f0235 0x124041404f809e 0x3c00d80110122 0x6c0224011800a)) (q (w 0xc0088091008b 0x6c04e4011801e 0x24431486b90376 0x8045914049801e) (w 0x229204ec2c30d22 0x1bb417b8871094e 0x1a411d87850736 0xffc0fd85d10ab6))) (q (q (w 0x2bdc0c7827516c2 0x87c01980ad01f2 0x172c00d809d0116 0x185c15380490eae) (w 0x440488025001e 0x2392024c0050006 0x27c2c582610b82 0xa5c07b827903da)) (q (w 0x5ec01780ab012a 0x48400180970076 0x3cc0b5403b800a 0x1bbc4568c0307a2) (w 0x3c23881f507e2 0x1400181210122 0x44024803b0116 0x6c048800f0106))))) (q (q (q (q (w 0x234454382fa801f 0x2452c85670afe 0x9bc31681fb00ce 0x2bdc06c80b7031e) (w 0x3c01980ad01f2 0x4402481210076 0x21c007c0050006 0x7ec03982a88023)) (q (w 0x30a01dc6910402 0x14ba024c27d172a 0x20454482fd10c2 0x1dc3a980090096) (w 0x12e0be8757000a 0x12c06e827f0bd9 0x3c01d82c30092 0x1f8421486e10ea6))) (q (q (w 0xee00880050c52 0x5c115800b0e01 0x1400780770076 0x37c27787da8017) (w 0x1431a85d10402 0x22da01dc011001e 0x3c01d80a7015e 0x1240c780830077)) (q (w 0x1400d800b001e 0x2e21486c1007a 0x2c10f88910fc9 0x266407e400b8122) (w 0x194c3a582fd0076 0x1d343ab8505120e 0x6c0be818f0ea2 0x94048800f0092)))) (q (q (q (w 0xee00180050016 0xcc0568af70c69 0x14008800b0076 0x28406e400b801e) (w 0x1f4009822b0012 0xc03b801b00c6 0x14008800b001e 0x46001800b008a)) (q (w 0x5c0f2801b0105 0x24400580030022 0x5448a803e8023 0x2c0078003077e) (w 0x9cc06240138022 0x254c18c80af0ef2 0x1240c7808303ea 0x4c02c801b0122))) (q (q (w 0xc007800b0022 0x1b43a54003800a 0xc08b850b0fda 0x1c4562826a800b) (w 0x1d140b280cf14e2 0x1a1432f8647006a 0xc3f686250c02 0x2e002801b0a16)) (q (w 0x14005801b0061 0x41a005c091000b 0x460dd800f8036 0x5143f1400b8016) (w 0x4c07983ca8027 0x24416188390246 0xc005808b01c2 0x5608683fa8027)))))) (q (q (q (q (q (w 0xc600480e3017d 0x11c0bd80290b1d 0x21043ab88390062 0x142c00580130006) (w 0x1d143d982668063 0x87c0018b6902fa 0x1804323850b0026 0x7fc10980788067)) (q (w 0x5dc0c48a9b0482 0x4c00180310066 0x2a400a40318016 0x7c12082130146) (w 0xcc0bb8a9b1586 0x4c0018031029e 0x2042005c0910016 0x4e187876103e6))) (q (q (w 0x560fe85191021 0x162c00a81f316b9 0x8a00fc0971576 0x136c067403193e2) (w 0x21d40188681019a 0xc63a58a3102de 0x2c1c245810901fd 0x170c4fc80310192)) (q (w 0xd641b782f906d6 0xbf42c18395067e 0x7bc0f6881101aa 0x4c016801f0402) (w 0x6c017809509e2 0x147c0bd8251014a 0x142c4a48113012e 0x44c02380030016)))) (q (q (q (w 0xc28f817b1292 0xb628580970016 0x10a404786e10ea9 0xc29c8113012e) (w 0x2c14385af0a16 0x226a018c7450eae 0x1d5c3a2828711f2 0x13c401889470a4e)) (q (w 0x142c0058003005e 0x9408b402d805a 0xb6005802d0063 0x224439884b30c85) (w 0x3cc019c7b30e9a 0x22bc045801b0586 0xd601680030016 0x804133817d03ed))) (q (q (w 0xa1c30086770c8e 0xd410f87450eae 0xb54019402d805a 0xc401640338e62) (w 0x1622005c0910016 0x2a016c74d0966 0x234c2d14031810e 0xd63ab85af0f66)) (q (w 0xd5c29c80f10e61 0x1d343a4887b0e96 0x6c00286250d1e 0x2c08c80030a16) (w 0x1ec02e8008800b 0xca01dc0031082 0xec001884101e2 0x171a019c00b0062))))) (q (q (q (q (w 0x29c222844b050e 0x3201dc635015e 0xec3a5803500ae 0x1d5c04480790e8a) (w 0x2c08c81fb0c6a 0x6c01980050062 0x34100808c801b 0xce0128b44801b)) (q (w 0x56c10b80890c69 0x3400280250066 0x1604880310016 0x2df40da8c8715e5) (w 0xc00280e10322 0x116444d878c8017 0x195432c867f0f82 0xcc00f820105e2))) (q (q (w 0x9fc073801b005e 0xe040668ac101ae 0xbf400e8009174e 0x149406c85270202) (w 0x29428589190a3a 0x140058191012e 0x16043e2400d8006 0x38428e88910b06)) (q (w 0x85c5d3803304fe 0x340fb80f90eae 0xc002800b0322 0xb9c07540058122) (w 0x1d2c2f4800b8896 0x3a41588460801b 0xbf400687d304b2 0x11c052801510fe)))) (q (q (q (w 0x4c04b8b1902f6 0x142c00180050036 0x2cc2e083fc801b 0x23d2009c04704c2) (w 0x1cc28e85270d76 0xc285800d03e6 0x1d2a006c1130022 0x180c386400b8016)) (q (w 0x98407485c105f6 0x4e05e80470026 0xe5434b824306b1 0x1c3407480850166) (w 0x11c05e80130fa6 0x1cc2009c0950036 0x29400980158b4e 0x25c58c817b0226))) (q (q (w 0x142c0f689c30402 0x340f7800501a2 0x3a006c0110006 0x142c0dd80031292) (w 0x2f1c2e086dc801f 0x2d1405e805508ca 0x7944f4815b02be 0x53c0238003000a)) (q (w 0x3401580648023 0x2c640bd800f0226 0x25c00180050a16 0x3e016874a801b) (w 0x392006c0870019 0x22a2009c63f0a5a 0x20e4000817b1542 0x76001800d01c2))))))) (q (q (q (q (q (q (w 0x1fcc0208a230fd5 0x178c2f285191512 0x3cc04581bf049e 0x7fc07089e91072) (w 0x2fc100801500ea 0xc002801d0012 0x2c44884015801a 0x5ec05d808b018e)) (q (w 0x1c3a00ec30f09ee 0x1aec3a7874d009a 0x7da00fc0290ea6 0x33c0a581e10d66) (w 0x7c0b2874514f6 0x3cc045821f0146 0x142c41c89e902f6 0x340018005003a))) (q (q (w 0x24a00ec0150036 0x142c41c817b0052 0x760068003003a 0xc18780210551) (w 0x1fcc039809a803f 0x3a423f800b05fa 0x179400f86690166 0xb0c12e825704be)) (q (w 0x5400e80470116 0x2e00d800d000a 0x5c2000c0f30001 0x50c0a58377022a) (w 0x11e44f3847100c2 0x5605d8005088a 0x9b401b80d301dd 0x191c3a2810710f6)))) (q (q (q (w 0x5f431286010d1e 0x28c00a874b1582 0x22c063821f0162 0x404c817b0176) (w 0xc09c850b1072 0x6005801b001a 0x5600d800b0615 0x22a4348806b0d75)) (q (w 0x7616182e10012 0xbb4216827f1049 0x1c0bd81df03ee 0x142c41c82c3003a) (w 0x11c4300865f0006 0x2c41a34007800a 0x54003808b018e 0x1e000800d000a))) (q (q (w 0x24c47b805f0e39 0x1d1404582c30616 0x34005801b0002 0x21ec01b80c08003) (w 0x9b404c80d3020e 0x734000821f0482 0x1d2c560817d02f6 0x1804003868f0c8e)) (q (w 0x142c41c87450c4a 0x2c00d800d0006 0x7dc48b821c8003 0x3140a585191446) (w 0x211c4f380e500b6 0x17942f1853d0012 0xc2a003c003000a 0x5f413680cf090a))))) (q (q (q (q (w 0x180432380071582 0x95412785e50e8a 0x22c10f804704a6 0x6c001800500aa) (w 0x4070817902ee 0x1b92003c00b001a 0x112c423847107b2 0x81401b80da802b)) (q (w 0x1d2c3a9810710f6 0x1a441768283002a 0xb0c12b825f0bca 0x18943478745048e) (w 0x2fca00ac6010cbe 0x11c45f38ac1019e 0x95412785e50616 0x191c00a808b043e))) (q (q (w 0x1c07087450c02 0x1400d800b0002 0x3c4000c00d0006 0x2e5238012800f) (w 0x1c005800f0e61 0x464001850b0036 0x12cc0cf40078002 0x1894347874d0e62)) (q (w 0x6c003811901e2 0x38444a40018002 0x47a003c19303fe 0x2d12005c02900e6) (w 0x2e002800b03ca 0x10cc35d828103b9 0x87c13387530056 0x5f43a280f30116)))) (q (q (q (w 0x10a436086010c8e 0x2b040bd83cb039a 0x143428588390016 0x1c00080170b92) (w 0x3e0018005001a 0x2c312868f10f5 0xb9400781190036 0xc00680070002)) (q (w 0x2d1402980268017 0x794380800902be 0x3e002814f0022 0x33c08b84cb0671) (w 0x93c13680ed028e 0x22c10f804704a6 0x5f43a2814f00aa 0x142c00b800f1582))) (q (q (w 0x180432383cb0006 0x3400380010016 0x2c3c5f3400f8006 0x56c267829f090a) (w 0x2c007801b01e2 0x340038001029e 0x60488003000a 0x75406380a70c69)) (q (w 0x2a144d888ed132e 0x5ec0dc8c2f0422 0x24428589fb01ea 0x93c5f240078006) (w 0x1ac4011400b84aa 0x10fc00c83bf0e96 0x21d40e7877c801b 0x3401c8023168a)))))) (q (q (q (q (w 0x2c045811901e2 0x80434e82170896 0x1c0bc88231576 0x3544fd82fd0326) (w 0x14dc285801b14be 0xc00280010122 0xc5c05c81708003 0x2dc3db81e118d2)) (q (w 0x43c13e8101009e 0x270c292807f053a 0x142c40a801b0bbe 0xc34082809103ee) (w 0x140c880f7052e 0x22a003c0010006 0x484003805101e6 0x3dc14b830d020a))) (q (q (w 0x400180050322 0x196c43987e6800f 0x149c00384cf05e2 0x9fc048850b102a) (w 0x4140fb8201053a 0x1407b8297061a 0x1e00080030322 0xfea004c06f0011)) (q (w 0x224004815f05ea 0x1c021829d04fe 0x1407b8297061a 0x2600180010322) (w 0x2e54087801b0261 0xc3400380430012 0x64400280f7052e 0x7dc57a80030002)))) (q (w 0x3dc14b830d020a 0x1400081910242 0x6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h117 h119 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1182,(R Z2114 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z387,(R u32 Z1395 32),Z2266,Z3718⟩,⟨Z605,Z1765,(R Z2487 u128 128),Z3882⟩,⟨Z937,Z1969,Z2898,Z4111⟩⟩,⟨⟨Z172,Z1236,Z2170,Z3458⟩,⟨(R u65 Z437 65),Z1440,(R u125 Z2319 125),Z3773⟩,⟨(R Z640 u15 15),(R u34 Z1801 34),(R Z2644 u123 123),Z3924⟩,⟨(R u18 Z983 18),Z2017,Z2948,Z4155⟩⟩,⟨⟨(R u65 Z227 65),(R Z1285 u81 81),(R (R Z2217 u111 111) u123 123),Z3574⟩,⟨Z497,(R Z1494 u95 95),Z2357,Z3826⟩,⟨Z716,Z1854,Z2690,Z3957⟩,⟨(R (R Z1044 u17 17) u23 23),Z2046,Z3007,(R (R Z1044 u17 17) u23 23)⟩⟩,⟨⟨Z293,Z1337,Z2241,Z3620⟩,⟨Z554,(R (R Z1552 u96 96) u126 126),Z2446,Z3858⟩,⟨(R u32 Z797 32),(R u34 Z1910 34),(R u62 (R u53 Z2762 53) 62),Z4041⟩,⟨(R u82 Z1114 82),Z2076,(R (R Z3118 u123 123) u128 128),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1200 32),(R u34 Z2134 34),Z3323⟩,⟨Z398,Z1404,Z2270,Z3726⟩,⟨Z610,Z1778,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3886⟩,⟨(R u87 Z950 87),(R Z1984 u55 55),(R Z2908 u119 119),Z4120⟩⟩,⟨⟨Z186,(R Z1256 u17 17),Z2177,Z3495⟩,⟨(R u65 Z446 65),(R Z1446 u96 96),Z2331,Z3787⟩,⟨Z653,(R u98 Z1826 98),Z2652,Z3934⟩,⟨(R u82 Z999 82),Z2025,Z2958,Z4165⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3582⟩,⟨(R Z509 u66 66),(R u32 Z1503 32),Z2368,Z3830⟩,⟨Z721,(R u53 Z1868 53),(R Z2696 u114 114),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u87 Z1063 87),Z2053,Z3071,(R u87 Z1063 87)⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),Z2250,Z3637⟩,⟨(R Z561 u79 79),(R u32 Z1623 32),(R Z2456 u64 64),Z3862⟩,⟨Z821,(R u98 Z1932 98),(R (R (R Z2800 u114 114) u117 117) u126 126),Z4053⟩,⟨(R u82 Z1121 82),(R Z2088 u33 33),(R (R Z3122 u123 123) u128 128),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u87 Z1212 87),(R u98 Z2152 98),Z3333⟩,⟨Z402,(R u32 Z1413 32),Z2280,Z3741⟩,⟨Z614,Z1790,(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨(R u87 Z961 87),(R (R Z2005 u111 111) u119 119),Z2912,Z4127⟩⟩,⟨⟨Z194,Z1265,(R Z2193 u59 59),Z3517⟩,⟨(R u65 Z452 65),(R (R Z1470 u31 31) u61 61),(R u62 Z2337 62),Z3800⟩,⟨(R Z666 u79 79),(R u98 Z1836 98),Z2664,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z1009 82),Z2031,Z2969,(R u82 Z1009 82)⟩⟩,⟨⟨Z247,(R u82 Z1319 82),Z2228,Z3596⟩,⟨Z528,(R u62 (R u32 Z1513 32) 62),(R u63 Z2385 63),Z3835⟩,⟨Z788,Z1882,(R u53 Z2710 53),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u18 Z1081 18),Z2057,Z3091,(R u18 Z1081 18)⟩⟩,⟨⟨Z333,Z1370,Z2255,Z3644⟩,⟨Z572,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2461 u64 64),Z3873⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1942 98),Z2872,Z4059⟩,⟨(R u87 Z1161 87),Z2097,(R u127 (R u125 Z3166 125) 127),(R u87 Z1161 87)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1224,(R u98 Z2160 98),Z3427⟩,⟨Z406,Z1428,(R Z2302 u61 61),Z3760⟩,⟨Z618,(R Z1795 u97 97),Z2630,Z3916⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z4135⟩⟩,⟨⟨(R u1 Z213 1),Z1273,Z2198,Z3553⟩,⟨Z488,(R u125 Z1483 125),(R u62 Z2345 62),Z3806⟩,⟨Z671,(R u98 Z1840 98),Z2679,Z3950⟩,⟨Z1021,Z2042,(R Z2989 u50 50),Z1021⟩⟩,⟨⟨Z281,(R u82 Z1328 82),Z2233,Z3616⟩,⟨Z542,Z1534,(R u63 Z2396 63),Z3841⟩,⟨Z792,(R (R Z1903 u97 97) u117 117),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4034⟩,⟨(R u82 Z1107 82),Z2063,(R (R Z3096 u59 59) u64 64),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1390 u95 95) u123 123),Z2259,Z3686⟩,⟨Z598,(R u98 Z1739 98),(R (R Z2482 u111 111) u128 128),Z3878⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),(R (R Z2881 u55 55) u64 64),Z4103⟩,⟨(R (R u87 Z1178 87) u119 119),Z2106,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R (R u87 Z1178 87) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1196 32),(R Z2115 u97 97),Z3317⟩,⟨Z391,(R u32 Z1399 32),Z2267,Z3719⟩,⟨Z606,(R Z1768 u33 33),Z2488,Z3883⟩,⟨(R (R Z940 u17 17) u23 23),(R Z1979 u55 55),Z2904,Z4112⟩⟩,⟨⟨Z176,Z1239,Z2171,Z3488⟩,⟨(R u65 Z440 65),(R Z1441 u96 96),(R u125 Z2322 125),Z3774⟩,⟨Z650,(R u34 Z1810 34),(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨(R u18 Z985 18),Z2019,(R u125 Z2955 125),Z4156⟩⟩,⟨⟨(R u65 Z231 65),(R Z1286 u81 81),(R Z2218 u111 111),Z3575⟩,⟨Z498,Z1500,Z2359,Z3827⟩,⟨Z718,(R u53 Z1855 53),Z2691,Z3959⟩,⟨(R u87 Z1051 87),Z2047,(R (R Z3012 u114 114) u126 126),(R u87 Z1051 87)⟩⟩,⟨⟨(R Z294 u66 66),Z1341,Z2242,Z3632⟩,⟨Z558,(R u32 Z1617 32),Z2448,Z3859⟩,⟨Z814,(R u34 Z1916 34),(R u62 Z2767 62),Z4044⟩,⟨(R u82 Z1115 82),Z2080,(R (R Z3119 u123 123) u128 128),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1202 32),(R u98 Z2145 98),Z3325⟩,⟨Z399,(R u32 Z1406 32),Z2273,Z3733⟩,⟨Z611,Z1780,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3895⟩,⟨Z951,Z1985,(R (R Z2909 u119 119) u128 128),Z4121⟩⟩,⟨⟨(R Z188 u66 66),(R Z1259 u17 17),Z2181,Z3496⟩,⟨(R u65 Z447 65),Z1447,(R u62 Z2332 62),Z3789⟩,⟨Z654,(R u98 Z1827 98),Z2653,Z3936⟩,⟨(R u82 Z1000 82),Z2026,(R Z2962 u123 123),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),Z2223,Z3589⟩,⟨(R Z510 u66 66),(R u62 (R u32 Z1504 32) 62),Z2370,Z3831⟩,⟨Z722,(R u53 Z1872 53),(R Z2697 u114 114),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2054,Z3085,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1366 u31 31) u59 59),Z2252,Z3639⟩,⟨(R Z563 u79 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2458 u64 64),Z3864⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1936 98),(R (R (R Z2801 u114 114) u117 117) u126 126),Z4054⟩,⟨Z1126,Z2091,(R Z3123 u128 128),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u87 Z1214 87),(R u98 Z2154 98),Z3335⟩,⟨Z403,Z1418,(R Z2297 u61 61),Z3756⟩,⟨Z615,Z1791,(R (R Z2619 u55 55) u59 59),Z3902⟩,⟨(R u87 Z962 87),(R Z2007 u119 119),Z2921,Z4129⟩⟩,⟨⟨(R u1 Z205 1),Z1267,(R Z2194 u59 59),Z3521⟩,⟨Z455,(R (R Z1471 u31 31) u61 61),(R u62 Z2339 62),Z3801⟩,⟨(R Z667 u79 79),(R u98 Z1837 98),Z2665,Z3944⟩,⟨(R u82 Z1010 82),Z2039,(R u62 Z2972 62),(R u82 Z1010 82)⟩⟩,⟨⟨Z275,(R u82 Z1322 82),Z2229,Z3613⟩,⟨Z532,(R u62 (R u32 Z1515 32) 62),(R u63 Z2388 63),Z3837⟩,⟨(R u32 Z789 32),Z1887,(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u18 Z1083 18),Z2058,(R (R Z3092 u59 59) u64 64),(R u18 Z1083 18)⟩⟩,⟨⟨(R u87 Z336 87),Z1375,Z2256,Z3665⟩,⟨Z593,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2472,Z3874⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1943 98),Z2875,Z4061⟩,⟨(R u87 Z1167 87),Z2100,(R (R u125 (R Z3175 u117 117) 125) u126 126),(R u87 Z1167 87)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1227,(R u98 Z2161 98),Z3445⟩,⟨(R u1 Z421 1),Z1429,Z2307,Z3762⟩,⟨Z628,(R Z1796 u97 97),(R (R Z2641 u119 119) u123 123),Z3918⟩,⟨(R u18 Z972 18),Z2011,(R (R Z2935 u59 59) u61 61),Z4137⟩⟩,⟨⟨(R u65 Z221 65),Z1274,Z2200,Z3559⟩,⟨Z489,(R u125 Z1491 125),(R u62 Z2348 62),Z3808⟩,⟨Z694,(R u98 Z1841 98),Z2680,Z3951⟩,⟨Z1023,Z2043,Z2994,Z1023⟩⟩,⟨⟨Z282,(R u82 Z1329 82),Z2235,Z3617⟩,⟨Z546,(R (R Z1548 u96 96) u126 126),(R u63 Z2399 63),Z3848⟩,⟨(R u32 Z793 32),(R (R Z1904 u97 97) u117 117),Z2753,Z4038⟩,⟨(R u82 Z1108 82),Z2064,Z3111,(R u82 Z1108 82)⟩⟩,⟨⟨Z363,(R (R Z1392 u95 95) u123 123),Z2261,Z3697⟩,⟨Z599,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2484 u111 111) u128 128),Z3879⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1950 98),(R (R Z2883 u55 55) u64 64),Z4104⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2109,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1197 32),(R Z2116 u97 97),Z3319⟩,⟨Z395,(R u32 Z1400 32),Z2268,Z3722⟩,⟨Z607,(R Z1770 u33 33),(R u53 Z2499 53),Z3884⟩,⟨(R u87 Z948 87),(R Z1982 u55 55),(R (R Z2906 u119 119) u128 128),Z4114⟩⟩,⟨⟨Z184,Z1248,Z2174,Z3489⟩,⟨(R u65 Z441 65),(R Z1443 u96 96),(R Z2324 u111 111),Z3784⟩,⟨Z651,(R u34 Z1811 34),(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨(R u82 Z997 82),Z2020,(R u125 Z2956 125),Z4162⟩⟩,⟨⟨(R u65 Z232 65),(R Z1287 u81 81),(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨Z501,(R u32 Z1501 32),Z2362,Z3828⟩,⟨Z719,(R u53 Z1866 53),Z2692,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u87 Z1052 87),Z2051,(R (R Z3016 u114 114) u126 126),(R u87 Z1052 87)⟩⟩,⟨⟨(R Z296 u66 66),Z1343,Z2243,Z3633⟩,⟨(R Z559 u79 79),(R u32 Z1618 32),Z2450,Z3860⟩,⟨Z816,(R u34 Z1917 34),(R u62 Z2768 62),Z4046⟩,⟨(R u82 Z1119 82),Z2083,(R (R Z3120 u123 123) u128 128),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1205 u23 23),(R u98 Z2148 98),Z3328⟩,⟨Z400,(R u32 Z1407 32),Z2276,Z3735⟩,⟨Z612,Z1781,Z2594,Z3896⟩,⟨Z952,Z1991,(R (R Z2910 u119 119) u128 128),Z4122⟩⟩,⟨⟨(R Z190 u66 66),Z1262,Z2183,Z3498⟩,⟨(R u65 Z449 65),Z1464,Z2333,Z3791⟩,⟨Z663,(R u98 Z1828 98),Z2655,Z3937⟩,⟨(R u82 Z1007 82),Z2028,Z2965,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),Z2224,Z3591⟩,⟨Z512,(R u62 Z1507 62),(R Z2376 u126 126),Z3832⟩,⟨Z723,(R Z1874 u33 33),(R Z2699 u114 114),(R (R Z3971 u15 15) u79 79)⟩,⟨Z1076,Z2055,Z3086,Z1076⟩⟩,⟨⟨Z330,(R (R Z1367 u31 31) u59 59),Z2253,Z3641⟩,⟨(R Z564 u79 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2459 u64 64),Z3866⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1937 98),(R (R (R Z2804 u114 114) u117 117) u126 126),Z4055⟩,⟨(R u87 Z1156 87),Z2093,(R u127 (R u125 Z3162 125) 127),(R u87 Z1156 87)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u87 Z1215 87),(R u98 Z2157 98),Z3339⟩,⟨Z404,Z1423,(R Z2299 u61 61),Z3758⟩,⟨Z616,Z1792,(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨Z963,(R (R Z2008 u111 111) u119 119),Z2922,Z4130⟩⟩,⟨⟨(R u1 Z206 1),Z1268,(R Z2195 u59 59),Z3524⟩,⟨Z478,(R u125 Z1480 125),(R u62 Z2341 62),Z3803⟩,⟨(R Z668 u79 79),(R u98 Z1838 98),(R Z2671 u50 50),Z3945⟩,⟨(R u82 Z1011 82),Z2040,(R u62 Z2977 62),(R u82 Z1011 82)⟩⟩,⟨⟨Z276,(R u82 Z1323 82),Z2230,Z3614⟩,⟨(R Z534 u15 15),(R u62 (R u32 Z1516 32) 62),(R u63 Z2390 63),Z3839⟩,⟨Z790,Z1893,(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u18 Z1087 18),Z2059,(R (R Z3093 u59 59) u64 64),(R u18 Z1087 18)⟩⟩,⟨⟨(R u87 Z342 87),Z1381,Z2257,Z3680⟩,⟨Z595,(R u98 Z1735 98),Z2476,Z3875⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z2878,Z4062⟩,⟨(R (R u87 Z1176 87) u95 95),Z2102,(R u62 Z3194 62),(R (R u87 Z1176 87) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1234 u96 96),(R u98 Z2163 98),Z3446⟩,⟨(R u1 Z424 1),Z1430,(R u125 Z2308 125),Z3763⟩,⟨Z637,Z1799,(R (R Z2642 u119 119) u123 123),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u18 Z974 18),Z2013,(R (R Z2938 u59 59) u61 61),Z4139⟩⟩,⟨⟨(R u65 Z225 65),Z1277,Z2205,Z3561⟩,⟨Z491,(R u125 Z1492 125),(R u62 Z2349 62),Z3809⟩,⟨Z695,Z1850,Z2681,Z3952⟩,⟨(R u53 Z1032 53),Z2044,Z2995,(R u53 Z1032 53)⟩⟩,⟨⟨Z287,(R u82 Z1331 82),Z2236,Z3618⟩,⟨Z547,(R (R Z1549 u96 96) u126 126),Z2435,Z3849⟩,⟨(R u32 Z794 32),Z1905,(R u62 (R u53 Z2755 53) 62),Z4039⟩,⟨(R u82 Z1109 82),Z2067,Z3113,(R u82 Z1109 82)⟩⟩,⟨⟨Z383,(R (R Z1393 u95 95) u123 123),Z2262,Z3704⟩,⟨Z600,Z1746,(R (R Z2485 u111 111) u128 128),Z3880⟩,⟨Z917,Z1955,(R (R Z2884 u55 55) u64 64),Z4105⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z2111 u97 97),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1199 32),(R u34 Z2122 34),Z3321⟩,⟨Z397,(R u32 Z1401 32),Z2269,Z3724⟩,⟨Z608,Z1777,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3885⟩,⟨(R u87 Z949 87),(R Z1983 u55 55),(R (R Z2907 u119 119) u128 128),Z4118⟩⟩,⟨⟨Z185,Z1254,Z2175,Z3491⟩,⟨(R u65 Z443 65),(R Z1445 u96 96),Z2329,Z3786⟩,⟨Z652,(R u34 Z1813 34),Z2647,Z3931⟩,⟨(R u82 Z998 82),Z2021,(R u125 Z2957 125),Z4163⟩⟩,⟨⟨(R u65 Z233 65),Z1288,(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨Z504,(R u32 Z1502 32),Z2364,Z3829⟩,⟨Z720,Z1867,Z2693,(R (R Z3965 u15 15) u79 79)⟩,⟨Z1057,Z2052,(R (R Z3017 u114 114) u126 126),Z1057⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1363 u31 31) u59 59),Z2247,Z3635⟩,⟨(R Z560 u79 79),(R u32 Z1620 32),Z2453,Z3861⟩,⟨Z818,(R u34 Z1922 34),Z2795,Z4048⟩,⟨(R u82 Z1120 82),(R Z2086 u33 33),(R Z3121 u123 123),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u87 Z1211 87),(R u98 Z2151 98),Z3331⟩,⟨Z401,(R u32 Z1412 32),Z2277,Z3739⟩,⟨Z613,Z1789,(R (R Z2615 u55 55) u59 59),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u87 Z960 87),Z1997,(R Z2911 u128 128),Z4124⟩⟩,⟨⟨(R Z191 u66 66),Z1264,(R Z2191 u59 59),Z3500⟩,⟨(R u65 Z450 65),(R (R Z1469 u31 31) u61 61),(R u62 Z2335 62),Z3792⟩,⟨Z664,(R u98 Z1829 98),Z2656,Z3938⟩,⟨(R u82 Z1008 82),Z2029,(R u62 Z2966 62),(R u82 Z1008 82)⟩⟩,⟨⟨Z244,(R u82 Z1316 82),Z2226,Z3594⟩,⟨Z522,(R u62 Z1510 62),(R Z2380 u126 126),Z3833⟩,⟨Z777,Z1880,(R u53 Z2706 53),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u18 Z1077 18),Z2056,Z3087,(R u18 Z1077 18)⟩⟩,⟨⟨(R u87 Z332 87),Z1369,Z2254,Z3642⟩,⟨Z565,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2460 u64 64),Z3868⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1938 98),Z2859,Z4056⟩,⟨(R u87 Z1158 87),Z2094,(R u127 (R u125 Z3163 125) 127),(R u87 Z1158 87)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u87 Z1218 87),(R u98 Z2158 98),Z3341⟩,⟨Z405,Z1424,(R Z2300 u61 61),Z3759⟩,⟨Z617,(R Z1794 u97 97),Z2624,Z3912⟩,⟨(R Z967 u81 81),(R (R Z2009 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z4131⟩⟩,⟨⟨(R u1 Z211 1),Z1271,(R Z2196 u59 59),Z3546⟩,⟨Z486,(R u125 Z1482 125),(R u62 Z2343 62),Z3805⟩,⟨(R Z670 u79 79),(R u98 Z1839 98),Z2678,Z3949⟩,⟨(R u82 Z1012 82),Z2041,(R u62 Z2978 62),(R u82 Z1012 82)⟩⟩,⟨⟨Z277,(R u82 Z1325 82),Z2231,Z3615⟩,⟨Z541,Z1532,(R u63 Z2394 63),Z3840⟩,⟨(R u32 Z791 32),(R (R Z1901 u97 97) u117 117),(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u82 Z1103 82),Z2060,(R (R Z3094 u59 59) u64 64),(R u82 Z1103 82)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z1389 u95 95) u123 123),Z2258,Z3684⟩,⟨Z597,(R u98 Z1736 98),Z2479,Z3876⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R (R Z2880 u55 55) u64 64),Z4063⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2103,(R u62 Z3197 62),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1235,Z2166,Z3447⟩,⟨(R u65 Z434 65),Z1436,(R u125 Z2310 125),Z3764⟩,⟨(R Z639 u15 15),(R u34 Z1800 34),(R Z2643 u119 119),Z3923⟩,⟨(R u18 Z981 18),Z2016,Z2946,Z4154⟩⟩,⟨⟨(R u65 Z226 65),(R Z1282 u81 81),Z2211,Z3572⟩,⟨Z492,(R u125 Z1493 125),Z2356,Z3823⟩,⟨Z715,Z1852,Z2682,Z3955⟩,⟨(R u53 Z1043 53),Z2045,Z3001,(R u53 Z1043 53)⟩⟩,⟨⟨Z288,(R u82 Z1332 82),Z2240,Z3619⟩,⟨Z548,(R (R Z1550 u96 96) u126 126),Z2440,Z3854⟩,⟨(R u32 Z796 32),(R u34 Z1906 34),(R u62 (R u53 Z2761 53) 62),Z4040⟩,⟨(R u82 Z1113 82),Z2070,Z3117,(R u82 Z1113 82)⟩⟩,⟨⟨Z384,Z1394,Z2265,Z3716⟩,⟨Z604,Z1763,(R (R Z2486 u111 111) u128 128),Z3881⟩,⟨Z926,Z1958,Z2897,Z4108⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2112 u97 97),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
