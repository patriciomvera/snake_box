import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2561603 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 26391433527334) (lf 133605361377491) (lf 66528238829624)) (node (lf 1204243) (lf 16443220149) (lf 977398781112287384) (lf 3342667)) (node (lf 102814874558603) (lf 8389107757) (lf 57181517430822) (lf 2064508)) (node (lf 127005875364007) (lf 58829979607051) (lf 1974507) (lf 127005875364007))) (node (node (lf 13355835527) (lf 97318524526737) (lf 7852499029) (lf 68726725247036)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 120960977551514) (lf 3277173)) (node (lf 103914386186381) (lf 3825606689) (lf 66528037642281) (lf 138550948364346)) (node (lf 11879653513) (lf 7315628109) (lf 16175177937) (lf 11879653513))) (node (node (lf 5033287691) (lf 11289668611578937106450) (lf 48384350765078) (lf 3285391)) (node (lf 118207768879239) (lf 136901614297257) (lf 139103053766861) (lf 85772107743256)) (node (lf 1318945) (lf 5839052807) (lf 58830516477995) (lf 133056342933606)) (node (lf 10994736881380184383498) (lf 5369315342) (lf 134156727763122) (lf 10994736881380184383498))) (node (node (lf 95118293082253) (lf 1482805) (lf 66526426882121) (lf 3162411)) (node (lf 119307280490633) (lf 103916399583387) (lf 6174670880) (lf 119857237147676)) (node (lf 12081004712) (lf 14027399367) (lf 68726792478797) (lf 12081004712)) (node (lf 7315365933) (lf 50033618231379) (lf 139104664576213) (lf 7315365933)))) (node (node (node (lf 9799024774) (lf 11745452199) (lf 1089990970954121427) (lf 136905574121688)) (node (lf 3422773267) (lf 31339772796951) (lf 51133398212635) (lf 3244381)) (node (lf 120409073868939) (lf 139100906021045) (lf 128108608413863) (lf 126456051843126)) (node (lf 1384489) (lf 129206375243915) (lf 1925295) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 14295916693) (lf 139104127525053)) (node (lf 117108525703317) (lf 3825655849) (lf 6241869901) (lf 3187075)) (node (lf 103914654638221) (lf 3758489632) (lf 136905372803303) (lf 131955757547606)) (node (lf 15637749897) (lf 13758980237) (lf 64329148555347) (lf 15637749897))) (node (node (lf 11476770955) (lf 100617462112403) (lf 119311441649815) (lf 3211543)) (node (lf 819738705199775878) (lf 833265998702641304) (lf 139103053652125) (lf 117657945423896)) (node (lf 270365) (lf 127008023060679) (lf 58830449360938) (lf 133056611369066)) (node (lf 102816082649227) (lf 663629) (lf 68727597867123) (lf 102816082649227))) (node (node (lf 3154239499) (lf 4094107701) (lf 8120901705) (lf 3277107)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 194620672491619) (lf 136349911810076)) (node (lf 56628540153895) (lf 14564335817) (lf 13429788191944845393964) (lf 56628540153895)) (node (lf 12685025453) (lf 63228026216531) (lf 139104664330421) (lf 12685025453)))) (node (node (node (lf 4764852231) (lf 3288719405) (lf 1089990970954113170) (lf 136904768684216)) (node (lf 12013707411) (lf 30239925518358) (lf 50583642390554) (lf 3342691)) (node (lf 981886983818403978) (lf 139100905971869) (lf 1044962122311188646) (lf 138550679928886)) (node (lf 3825606697) (lf 128657491845258) (lf 62129722695761) (lf 3825606697))) (node (node (lf 92919001391241) (lf 32439284441139) (lf 16443482325) (lf 139104060407996)) (node (lf 30238247673875) (lf 3825639449) (lf 8389369941) (lf 1179664)) (node (lf 121508719730837) (lf 1745097) (lf 136905372803241) (lf 126458467762266)) (node (lf 58827026571307) (lf 15906611405) (lf 63779392733234) (lf 58827026571307))) (node (node (lf 13624270987) (lf 133602810945683) (lf 972895731106496662) (lf 3178789)) (node (lf 84122774184073) (lf 33539064487979) (lf 1135028616763637916) (lf 131951596797976)) (node (lf 270353) (lf 126457260597382) (lf 130307900137643) (lf 136355548954736)) (node (lf 1053944578930204810) (lf 663569) (lf 68727597867093) (lf 1053944578930204810))) (node (node (lf 95667109314694) (lf 12416622771) (lf 136903762043093) (lf 3350935)) (node (lf 1269787) (lf 4094124085) (lf 15705358563) (lf 1523770)) (node (lf 10846928735012546469894) (lf 15638012041) (lf 139104127639757) (lf 10846928735012546469894)) (node (lf 15906349229) (lf 12470404365078758055954) (lf 1135043461982617780) (lf 15906349229)))) (node (node (node (lf 9597689991) (lf 7583703085) (lf 7852433491) (lf 68727329235005)) (node (lf 14161207443) (lf 101167352135846) (lf 121510733373595) (lf 3178861)) (node (lf 3394471143134332141580) (lf 1135011022027194524) (lf 62129454243881) (lf 128655343566906)) (node (lf 12416524455) (lf 7315497035) (lf 62129655578704) (lf 12416524455))) (node (node (lf 900812294652502150) (lf 32439284424723) (lf 1761367) (lf 3187075)) (node (lf 10256777027746147745798) (lf 8120639513) (lf 8389369885) (lf 128652524994576)) (node (lf 8117414157133615939732) (lf 5839069255) (lf 1117020816129196200) (lf 136354072559706)) (node (lf 58827026554891) (lf 5436432399) (lf 134706483585203) (lf 58827026554891))) (node (node (lf 7453250302387237781643) (lf 133603213598867) (lf 5973401685) (lf 3309861)) (node (lf 119307817394327) (lf 32989308600346) (lf 6241787937) (lf 1277980)) (node (lf 160532187676712) (lf 7047028807) (lf 1941613) (lf 138555109113976)) (node (lf 7315234859) (lf 132505178579089) (lf 13724936103172250435636) (lf 7315234859))) (node (node (lf 7674638247921714299016) (lf 12685090997) (lf 136903762043033) (lf 3293509)) (node (lf 10404224881745549475850) (lf 68723570860085) (lf 57731273482311) (lf 1917034)) (node (lf 100616656707719) (lf 7181279307) (lf 139104127393965) (lf 100616656707719)) (node (lf 26941189349415) (lf 133605092925651) (lf 66528305946681) (lf 26941189349415))))) (node (node (node (node (lf 1138823) (lf 26391433527310) (lf 120410953375891) (lf 66527433523256)) (node (lf 1812127763) (lf 16443154581) (lf 1117012018828214424) (lf 3162451)) (node (lf 120407060603019) (lf 8389107741) (lf 56631426072614) (lf 136351119769646)) (node (lf 127005875298439) (lf 12175328519691929477130) (lf 1974503) (lf 127005875298439))) (node (node (lf 11208417415) (lf 97318524493969) (lf 14564368595) (lf 139104664527069)) (node (lf 86321931657363) (lf 1515577) (lf 120410617757850) (lf 3309941)) (node (lf 121506572230797) (lf 4026990640) (lf 13282160193960348811304) (lf 119861129461846)) (node (lf 15637815465) (lf 14027432139) (lf 132507057856689) (lf 15637815465))) (node (node (lf 2885902347) (lf 11289920813158069854226) (lf 48384350666774) (lf 3293443)) (node (lf 118209782161559) (lf 136901614297241) (lf 121510733389981) (lf 1245208)) (node (lf 2214830105) (lf 6912794631) (lf 59380809351242) (lf 136354877866086)) (node (lf 102816082665643) (lf 5369282574) (lf 1099011914909499570) (lf 102816082665643))) (node (node (lf 112710479126669) (lf 3825639475) (lf 66526426882073) (lf 3244331)) (node (lf 119309428007049) (lf 102816351084699) (lf 5906235424) (lf 126454307012636)) (node (lf 1368103) (lf 14564270279) (lf 68726792478765) (lf 1368103)) (node (lf 11879686315) (lf 63227757764691) (lf 139104664576181) (lf 11879686315)))) (node (node (node (lf 1105927) (lf 11745452175) (lf 981902380739747986) (lf 136905574121656)) (node (lf 5570256915) (lf 30790016974886) (lf 50033349713947) (lf 3318163)) (node (lf 837755303000948874) (lf 103916399599773) (lf 15504007367) (lf 128655075131446)) (node (lf 3288670247) (lf 129207314768011) (lf 1892527) (lf 3288670247))) (node (node (lf 84122371432583) (lf 797232803100295312) (lf 14832836821) (lf 139104597410012)) (node (lf 954862087250813074) (lf 3825655833) (lf 8389369947) (lf 3219847)) (node (lf 121508719763613) (lf 630857) (lf 136904835915977) (lf 133055269191766)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 64329148555315) (lf 8560118009301034123400))) (node (node (lf 13624254603) (lf 133602945179827) (lf 118211661586583) (lf 3277079)) (node (lf 963853893275631750) (lf 1116994424628740264) (lf 1135028616763703500) (lf 119856968712216)) (node (lf 2214797329) (lf 118210990497927) (lf 15906726091) (lf 136355146301546)) (node (lf 129205167055019) (lf 663625) (lf 66528306159701) (lf 129205167055019))) (node (node (lf 3154239495) (lf 3825639445) (lf 5973286937) (lf 3309875)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 194621209362531) (lf 138548935098396)) (node (lf 30239724199943) (lf 15638077641) (lf 13429788193594314162220) (lf 30239724199943)) (node (lf 11879686285) (lf 50033618214931) (lf 1135043461982863540) (lf 11879686285)))) (node (node (node (lf 2617434119) (lf 3288719401) (lf 1744981) (lf 2072701)) (node (lf 14161191059) (lf 101717107957911) (lf 50033282596890) (lf 3211625)) (node (lf 981886983751221386) (lf 139100905906333) (lf 1908841) (lf 117660227125306)) (node (lf 7046832169) (lf 1679437) (lf 62129722695729) (lf 7046832169))) (node (node (lf 110511187435657) (lf 63225610018867) (lf 14832803989) (lf 1139544861982818492)) (node (lf 47832446984211) (lf 8120639541) (lf 6241820701) (lf 100065222246416)) (node (lf 121508719730829) (lf 1745101) (lf 132506789159081) (lf 128657491050586)) (node (lf 58827831877675) (lf 14832738445) (lf 63779392602162) (lf 58827831877675))) (node (node (lf 11476885643) (lf 102816619585683) (lf 118761685827734) (lf 3195173)) (node (lf 101715094462613) (lf 33539064422427) (lf 1135028616360984732) (lf 133051108442136)) (node (lf 88521223381137) (lf 1646665) (lf 15772442795) (lf 138554572243056)) (node (lf 1417261) (lf 7583965261) (lf 68727597867061) (lf 1417261))) (node (node (lf 114910844559497) (lf 12685058227) (lf 119311441764505) (lf 3178821)) (node (lf 50031738724379) (lf 4094124077) (lf 16242229475) (lf 1753174)) (node (lf 10847144912192706764806) (lf 8560262142083443769480) (lf 139104127639725) (lf 10847144912192706764806)) (node (lf 15906218125) (lf 12470512451469814947858) (lf 2039929) (lf 15906218125)))) (node (node (node (lf 11208302727) (lf 3288670225) (lf 6241853525) (lf 68727262249052)) (node (lf 12013756563) (lf 101167352135830) (lf 120410684874907) (lf 3244397)) (node (lf 103914654638235) (lf 4094107697) (lf 66527500755017) (lf 131953878499386)) (node (lf 11342766217) (lf 6241787981) (lf 62129655578672) (lf 11342766217))) (node (node (lf 1138699) (lf 63225878470707) (lf 48934106587159) (lf 3195139)) (node (lf 100615582834835) (lf 101717107974297) (lf 105181121517887267174711324) (lf 131951059927056)) (node (lf 8117414157133615939724) (lf 6912811079) (lf 1117024664621220008) (lf 138553095848026)) (node (lf 58827831861259) (lf 5436399631) (lf 133605898215603) (lf 58827831861259))) (node (node (lf 86321394720907) (lf 837769598330101906) (lf 5973401673) (lf 3326245)) (node (lf 101715094462601) (lf 32438948806682) (lf 5973352481) (lf 100066027552796)) (node (lf 1417385) (lf 5973352521) (lf 68727060930667) (lf 1417385)) (node (lf 4094042157) (lf 132505178546321) (lf 139104933028083) (lf 4094042157))) (node (node (lf 7674638256168252850316) (lf 12416622741) (lf 136903762026649) (lf 3342661)) (node (lf 10404368996933625331722) (lf 4094074909) (lf 57731273482279) (lf 1966192)) (node (lf 127005875314855) (lf 7181393995) (lf 1135039063399416012) (lf 127005875314855)) (node (lf 26941189349391) (lf 118211795902611) (lf 66527500640313) (lf 26941189349391))))) (node (node (node (node (lf 1204359) (lf 26391433494542) (lf 133605092909203) (lf 136905641238745)) (node (lf 3422740499) (lf 1499191) (lf 1794139) (lf 3293523)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 15638257891) (lf 102266795671606)) (node (lf 1035923583082487942) (lf 129207314784459) (lf 1974447) (lf 1035923583082487942))) (node (node (lf 13355901063) (lf 132503030849681) (lf 14832804051) (lf 139104664527037)) (node (lf 117108257235091) (lf 3825655861) (lf 1810525) (lf 3342709)) (node (lf 121508719730843) (lf 4026990624) (lf 13282196222757367775272) (lf 126458199326806)) (node (lf 12416524425) (lf 14832738507) (lf 1085497268139327664) (lf 12416524425))) (node (node (lf 5033385995) (lf 11289920815357093109778) (lf 47834259308566) (lf 3326211)) (node (lf 118209782145171) (lf 136901614280857) (lf 139103053766813) (lf 100065759117336)) (node (lf 2214830105) (lf 56630687883271) (lf 59380809351210) (lf 138553901154406)) (node (lf 102815948431499) (lf 4966629390) (lf 133605831098546) (lf 102815948431499))) (node (node (lf 1171471) (lf 4094074931) (lf 8120901717) (lf 3309867)) (node (lf 6789122479188201341064) (lf 103366643826858) (lf 1859683) (lf 128653330300956)) (node (lf 30239724216359) (lf 15638012103) (lf 68727060930637) (lf 30239724216359)) (node (lf 12684992683) (lf 63228026200147) (lf 139104933028053) (lf 12684992683)))) (node (node (node (lf 1543626759) (lf 792729753094504590) (lf 1089988771796639890) (lf 136905573990584)) (node (lf 5570453523) (lf 30790016974870) (lf 50583642456138) (lf 3162467)) (node (lf 981870491076804746) (lf 139100906021037) (lf 15504007335) (lf 131953610063926)) (node (lf 3825541159) (lf 128657491853515) (lf 131957100691630) (lf 3825541159))) (node (node (lf 92919001325703) (lf 1080961229026328744) (lf 16443449557) (lf 139104597409980)) (node (lf 954862087519248530) (lf 8120639543) (lf 6241869853) (lf 83572547584016)) (node (lf 103914386137229) (lf 178126521466952) (lf 136904835915945) (lf 136353804124246)) (node (lf 1400875) (lf 15906513101) (lf 63228563054643) (lf 1400875))) (node (node (lf 10403045515) (lf 102816485367955) (lf 118761685926086) (lf 3244315)) (node (lf 963870385950048390) (lf 1116994424494424216) (lf 995415378645057692) (lf 126454038577176)) (node (lf 2214797329) (lf 127008023044231) (lf 15906726059) (lf 138554169589866)) (node (lf 129205167022219) (lf 7583965257) (lf 66528306159669) (lf 129205167022219))) (node (node (lf 96216999387275) (lf 7852204085) (lf 8120901657) (lf 3326259)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 194621209395299) (lf 1425454)) (node (lf 56628540203047) (lf 15638143177) (lf 139104396091627) (lf 56628540203047)) (node (lf 15906250925) (lf 63227757748243) (lf 1117027414004367540) (lf 15906250925)))) (node (node (node (lf 4764917767) (lf 3288719377) (lf 5973385299) (lf 68727329366109)) (node (lf 10403111059) (lf 100617327796375) (lf 121510733439179) (lf 3309929)) (node (lf 1286173) (lf 851282596235411612) (lf 66528037642343) (lf 119859250413626)) (node (lf 7046897705) (lf 5436448843) (lf 62129722499121) (lf 7046897705))) (node (node (lf 110512261177481) (lf 63225878454323) (lf 16443416725) (lf 1139544861982818492)) (node (lf 47832446984199) (lf 3825541145) (lf 8389369933) (lf 102264245534736)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 136904835670185) (lf 131956025983066)) (node (lf 32438747488267) (lf 8707854109071898132620) (lf 63228495937586) (lf 32438747488267))) (node (node (lf 13624369291) (lf 133603213631667) (lf 118211594469526) (lf 3227941)) (node (lf 119307280507029) (lf 32989308665898) (lf 6241853521) (lf 136349643374616)) (node (lf 10805805208) (lf 5436416071) (lf 15772246187) (lf 136355683172466)) (node (lf 3288703019) (lf 7583965257) (lf 13724918087124272185396) (lf 3288703019))) (node (node (lf 6493974569610265067656) (lf 12148170901) (lf 136903762043081) (lf 3195205)) (node (lf 50031738707987) (lf 4094124061) (lf 16242262243) (lf 1785946)) (node (lf 100617059377319) (lf 1663051) (lf 139104396091597) (lf 100617059377319)) (node (lf 8707709976289488486540) (lf 12470512453668838203410) (lf 66528306077785) (lf 8707709976289488486540)))) (node (node (node (lf 10134610055) (lf 7583703081) (lf 7852466261) (lf 68727262249020)) (node (lf 14161240211) (lf 828762948696850582) (lf 120960977617098) (lf 3342701)) (node (lf 121506840682651) (lf 4094107681) (lf 66527500754985) (lf 133053390143546)) (node (lf 15637749927) (lf 7315529805) (lf 62129655382064) (lf 15637749927))) (node (node (lf 1812062219) (lf 63225610002451) (lf 48934106488855) (lf 3227907)) (node (lf 118207768879251) (lf 136901614297269) (lf 139103053766869) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 1925227) (lf 128658296356966)) (node (lf 10994520702001000833034) (lf 5033746447) (lf 134156727894226) (lf 10994520702001000833034))) (node (node (lf 112709673787531) (lf 1089971177462849682) (lf 8120901719) (lf 3162407)) (node (lf 119307280507017) (lf 103916399648939) (lf 6174736464) (lf 102265050841116)) (node (lf 1482921) (lf 7047094345) (lf 62129722712141) (lf 1482921)) (node (lf 3288702989) (lf 131955422757064) (lf 136905641320661) (lf 3288702989))) (node (node (lf 7674638256168252850312) (lf 16443187381) (lf 136903761928345) (lf 3162439)) (node (lf 102814874558611) (lf 8389107765) (lf 57181517660230) (lf 1982578)) (node (lf 127004935774343) (lf 6107521035) (lf 1135039063399415980) (lf 127004935774343)) (node (lf 26941189316623) (lf 133605361361107) (lf 66528238960728) (lf 26941189316623))))) (node (node (node (node (lf 1204363) (lf 25841342136334) (lf 133605361344659) (lf 136905641238713)) (node (lf 5570224147) (lf 31339772796967) (lf 51133398278219) (lf 3211609)) (node (lf 120409073868947) (lf 103916399665309) (lf 128108608643271) (lf 119858981978166)) (node (lf 1035927981128999046) (lf 120410282221707) (lf 1925351) (lf 1035927981128999046))) (node (node (lf 13356032135) (lf 132503030833297) (lf 16443416787) (lf 139104664395965)) (node (lf 99516339658901) (lf 66524279136309) (lf 6241869909) (lf 3252619)) (node (lf 121506840682645) (lf 4026925088) (lf 13282196226605859799080) (lf 128657222615126)) (node (lf 15637881001) (lf 15906480331) (lf 1990771) (lf 15637881001))) (node (node (lf 10403029131) (lf 102816619602099) (lf 119311441748119) (lf 3350935)) (node (lf 118209782145159) (lf 136901614182553) (lf 139103053717661) (lf 102264782405656)) (node (lf 2214830097) (lf 12027736550504451858438) (lf 59380809154602) (lf 131957099724906)) (node (lf 129205167038635) (lf 1712209) (lf 2007157) (lf 129205167038635))) (node (node (lf 3154255887) (lf 7852171315) (lf 5973385241) (lf 3162419)) (node (lf 7969714099905612644488) (lf 103366643826842) (lf 63229100089443) (lf 131951865233436)) (node (lf 56628003282983) (lf 13490512009) (lf 68727060930605) (lf 56628003282983)) (node (lf 15906218155) (lf 63227623530515) (lf 139104933028021) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 1450033) (lf 1089990970819895442) (lf 1121530463204868280)) (node (lf 10403094675) (lf 30790016876566) (lf 50583642456090) (lf 3309923)) (node (lf 981886983818403986) (lf 139100906021021) (lf 127008828350631) (lf 136351656640566)) (node (lf 7046766631) (lf 128656552321162) (lf 1974385) (lf 7046766631))) (node (node (lf 110511187370119) (lf 1466419) (lf 14564368533) (lf 139104597278908)) (node (lf 1237015) (lf 66524279136297) (lf 68725718605909) (lf 85771570872336)) (node (lf 121506572181645) (lf 1679561) (lf 136905372803273) (lf 138552827412566)) (node (lf 32438747504683) (lf 14027432077) (lf 63779392733266) (lf 32438747504683))) (node (node (lf 11476787339) (lf 133603213615283) (lf 118761685926038) (lf 3277083)) (node (lf 1253401) (lf 1531963) (lf 1135028616763703452) (lf 128653061865496)) (node (lf 270361) (lf 117661167575174) (lf 130307900334251) (lf 133057014022256)) (node (lf 1053937981860438154) (lf 925777) (lf 68727329415221) (lf 1053937981860438154))) (node (node (lf 96216999387271) (lf 7852236853) (lf 103972048106303450790821912) (lf 3277117)) (node (lf 7969822190145161560200) (lf 1548349) (lf 133606435250403) (lf 1490998)) (node (lf 56628003266567) (lf 14564270217) (lf 132507057873101) (lf 56628003266567)) (node (lf 12684992653) (lf 63228026183699) (lf 1135041812513849524) (lf 12684992653)))) (node (node (node (lf 4765048839) (lf 7583703087) (lf 6241820755) (lf 68727329366077)) (node (lf 12013723795) (lf 828762948696850582) (lf 121510733439131) (lf 3342697)) (node (lf 3394471143134332141588) (lf 1135011022429913260) (lf 62129454243913) (lf 126456320278586)) (node (lf 11879653543) (lf 6241755211) (lf 62129454063665) (lf 11879653543))) (node (node (lf 110512261243017) (lf 63225475784723) (lf 9003002018649834406036) (lf 3162371)) (node (lf 10256632912558071889926) (lf 8120639529) (lf 6241755165) (lf 126453501706256)) (node (lf 8117288054694580748428) (lf 1630279) (lf 1080992019110232232) (lf 133055537627226)) (node (lf 58827831894059) (lf 5436432455) (lf 134706483716307) (lf 58827831894059))) (node (node (lf 13624500363) (lf 133602945163411) (lf 1777753) (lf 3260709)) (node (lf 101715631349911) (lf 32989308665882) (lf 6241853473) (lf 138548666662936)) (node (lf 10805805200) (lf 5973286983) (lf 1062978719843958954) (lf 138554706460786)) (node (lf 4094009387) (lf 7583965201) (lf 13724936101522781667380) (lf 4094009387))) (node (node (lf 7674566190327676371080) (lf 16443154611) (lf 119311441666201) (lf 3227973)) (node (lf 50031738707979) (lf 8389107771) (lf 1892455) (lf 1884262)) (node (lf 96218610196615) (lf 6107537483) (lf 139104396091565) (lf 96218610196615)) (node (lf 1433647) (lf 120410953392339) (lf 66528306077753) (lf 1433647)))) (node (node (node (lf 11208351879) (lf 7583703057) (lf 5973385237) (lf 68727262117948)) (node (lf 14161436819) (lf 101167352037526) (lf 120960977617050) (lf 3285391)) (node (lf 103914386186389) (lf 4094042145) (lf 66528037642313) (lf 136351925076026)) (node (lf 12416589993) (lf 5436448781) (lf 62129386946608) (lf 12416589993))) (node (node (lf 2885804043) (lf 63225878437907) (lf 48384350765126) (lf 3260675)) (node (lf 100615582834823) (lf 101717107875993) (lf 121510733455517) (lf 136349106503696)) (node (lf 8117414157133615890572) (lf 6912925767) (lf 59930565173323) (lf 131956831289446)) (node (lf 10994736874783114616842) (lf 5369315398) (lf 134156727894194) (lf 10994736874783114616842))) (node (node (lf 95118293049483) (lf 1089973376486105234) (lf 5973401625) (lf 3211559)) (node (lf 119307817394325) (lf 103916399648923) (lf 6174736416) (lf 117658213859356)) (node (lf 1482925) (lf 7047159881) (lf 62129722712109) (lf 1482925)) (node (lf 7315267629) (lf 1728595) (lf 136905641320629) (lf 7315267629))) (node (node (lf 7674638256168252833928) (lf 12685058197) (lf 1117012018962530504) (lf 3162443)) (node (lf 120407060603027) (lf 4094009373) (lf 57181517660198) (lf 2031736)) (node (lf 100617059360903) (lf 7181262859) (lf 1080994218401956012) (lf 100617059360903)) (node (lf 25841409253391) (lf 120410819158163) (lf 66528238960696) (lf 25841409253391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefa3adc4010899 0xda419a475d879e 0x1d8619b84fc8ebf 0x14543b1c46d0d99) (w 0x1d4423686d08ecb 0x1da604a82e68ecf 0xb9a3b1c7630e85 0x11dc19a476b81e2)) (q (w 0x1dbe28a85fc8edb 0x1dc637d83d70d61 0x56433c868b0cb1 0xa6a3bac32d0ee7) (w 0xa8c14d47778332 0x1dee200849c8ef3 0x167a3bec3a30ebd 0xed419a477f8a2a))) (q (q (w 0x2ec12b829a8f03 0x1e16353869a8f07 0x1e1e0ac85690caa 0xcb42b487850ced) (w 0x1e160b682008ad3 0xca23c4c25505c9 0x304229478b842e 0x1e3e0db82028f1b)) (q (w 0xca427185fb0b3d 0x1e4e12c80088f23 0x1944333c6a90ccd 0xa2a3cac1590486) (w 0xbdc1914797855a 0x1e6e13e85f08f33 0x1e761b0836908a5 0x96a3b5c2ef0ed5)))) (q (q (q (w 0x79c316479f84e2 0x11e430847a183ca 0x1e9618782e68f47 0x3fc3d3c1030011) (w 0x3f408080088f53 0x1eac3d487148f57 0x1db6239876c8f5b 0x43e0888007021d)) (q (w 0xcd2088c1810541 0x6740b047af8982 0x1ece161829a8f63 0x195c12286410cd1) (w 0x19a6339832c8c83 0x191e0ac86470cb5 0x9ae196826b0ee5 0x1ec232dc5db0c19))) (q (q (w 0x1dce30686110bbe 0x1ec6173805305c9 0x113a3dac1c90011 0x176c2df47b78806) (w 0x1eee2ed86088f73 0x2b23dec3e90de9 0x4c613f84330262 0x9fe3a083e90e61)) (q (w 0x1efe17b82f50dd5 0x14023e0c303064d 0x139c37c47c38a2a 0x2b23e3c6fd0f8b) (w 0x130c09b47c984ea 0x11cc1fd844e8f97 0x2ec129829a8f9b 0x1f4610a83288f9f))))) (q (q (q (q (w 0x1f4e024804f00e9 0x127c25183a5071d 0x8ae0cf822a8fab 0xb9a3ebc1a706e5) (w 0x5823ecc27104f2 0x1aa431b47db83c6 0x56400086510fbb 0x1f860d881b90fbf)) (q (w 0x81a3f1c5c90dfd 0xab43a547e5836e 0x1f8e3f187008fcf 0x18de31c86370001) (w 0x1b5231cc5c90b65 0x1c0a3f4c2ab055a 0x187a3f5c71f036e 0x5b428147ed8b92))) (q (q (w 0x1fc615683288fdf 0x18aa3f9c5150c05 0xbbc31747f58b8e 0x15b431547f78b8e) (w 0x1ebe25e87ae8ff3 0x10b42f647fb893a 0x16bc2ac87f48ffb 0x200624b82e88fff)) (q (w 0x18c431582810bd9 0x201611d82d69007 0x1032403c1b70a8d 0x139c2a44809884e) (w 0x20362ac86309017 0x18c2407c16d0515 0x1aa434148118862 0x13f2409c6730d07)))) (q (q (q (w 0x1aa433f48158a26 0x205e2ad86208cff 0x1154227836306a1 0x206e20084a29033) (w 0xc6240ec55b0b39 0x1ddc0c2481f82b6 0x208621583348eef 0x127a411c02708a5)) (q (w 0x8bc1504825874a 0xb360ad82cc904f 0x20a62ab858709e5 0x1824308827d0bdd) (w 0x1ffe3ff85429057 0x14da416c2710591 0x20be304860d034e 0xa82418c1990309))) (q (q (w 0x1f7433948338eee 0x13c2339c32d0002 0x1f7a3eec58b0b12 0x17c241ac2310472) (w 0x20e631388378502 0xa8241dc36b0669 0x954176483d84aa 0x2106216862a907f)) (q (w 0xcd2421c5350c11 0xd8c1a74035806a 0x133c19984d0869f 0xf5e1eb84e2899f) (w 0x1e32268c401089d 0x10c42de478d8eda 0x14d423a8608908b 0x18240d3860c908f)))))) (q (q (q (q (q (w 0x19063208158834f 0x212606280c70011 0x1712412c8250945 0x92414d484b84aa) (w 0x213e2e48600909b 0x19ca428c4ab0919 0xe3a1bbc37706fa 0xdf624f849d00aa)) (q (w 0x17b2429c3030649 0x10da42ac2770b72 0x150a21bc44b0892 0xf8433948578ab6) (w 0xa04172485987d6 0x6401c485b84ee 0x16fa00cc07f00f6 0xf3c2cc403984aa))) (q (q (w 0x217e02d805890bb 0x138a430c1cd107d 0x129426f48638796 0x219e0cb818490cb) (w 0x20ca434c4b909bd 0xafc14f486b812a 0x12ac26f486d82f2 0x19ee33d832c90df)) (q (w 0x1e4a438c02b01c9 0xd442264873839a 0x1134012844e90eb 0x21e60a784de90ef) (w 0x167243ac87710e9 0x8c0c2487b879e 0x21fe14c829b10fb 0xa6414d815d10f9)))) (q (q (q (w 0x220628a84fc90fb 0x220e2ef824b0b7d 0xb9a33bc6770659 0xb7412d48858502) (w 0x22262948608910f 0x1142445c5db0c55 0xac03b4451866e 0x6760ce8536911b)) (q (w 0xcb2447c5c70c3d 0x13942de46798cf2 0x171413b85f09123 0x77c2b448938b7a) (w 0xfac1f083768ad3 0x204e409832c86ef 0x183244ac47110e9 0x424251489788f6))) (q (q (w 0x226e19f875c9133 0x10fa44ec0970011 0x20c4150489f867e 0x228e15583289143) (w 0x20e2048c0910f91 0x2f43e647c98862 0x20e605f886c8f9b 0x2321c6430001)) (q (w 0x18ec00046458c8a 0x18f631e80008c77 0x562000c63f0001 0x194c0ac463f8ca2) (w 0x194e32a81588ca3 0x56232ac65702b1 0x19d419641598cb2 0x195e354868c865b))))) (q (q (q (q (w 0x197232cc6a90cf9 0x1aa4330465d8d52 0x18ee355863a8cc3 0xcb2328c6ab0ca1) (w 0x1a9c31e432d8d56 0x194e35386528c7b 0x233ac6a70ced 0x1a7c32a40018d3e)) (q (w 0x19de34586848cab 0x19e2321c68b0c85 0x19c433646798d16 0x191633886448cdb) (w 0x1e7a338c42710a9 0xc6c2ff467d8526 0x612342c59b0c3a 0xdec249468b8036))) (q (q (w 0x1a7e17a83248d1b 0x1a9e205809f0b7d 0x1dd2354c35b0ee9 0x73a355c51b0a3a) (w 0x264419485580a6 0x14c086486d800a 0xb9c0f281ce821b 0x1c04e82ed114b)) (q (w 0x187c3b5848e914f 0x19ae321866a8ed7 0x1712422c4251089 0x15fa454c5bf084e) (w 0x191a455c62f03e2 0xf7c44848ad8602 0x22be04c840a9123 0x1a423d8c7b1039d)))) (q (q (q (w 0xf7c2e046458c8a 0x22ce0d987749163 0x229612a88a5107d 0x123245ac40508a9) (w 0x14fc30d48b786f6 0x18ba45cc48d0b5e 0x171c2d748bb861e 0x1a5633c8694917b)) (q (w 0x22fe32886930a45 0x22460c3e9113d 0x15943ba48c3812a 0x156c2cc45678ace) (w 0x22ae455862a918b 0x179431548c78bca 0x232e17b83269193 0xb9a436c09f10d9))) (q (q (w 0x1152466c0f1045e 0x52426f48cf8042 0x234e40983f291a3 0x13721a3c011068d) (w 0x65429148d5879e 0x131c264833491af 0x236e323869c91b3 0x582420c42b1081)) (q (w 0xc9246ec229044e 0x6442ff48df829e 0x186a470c5210b3e 0xf7c22648e38ab6) (w 0x113404c840e91cb 0xe4c33c48e788a6 0xfcc33b868e91d3 0xd1c1df43f389d6))))))) (q (q (q (q (q (q (w 0x341e243478782 0x175a1a0c3410886 0x16f2475c60304da 0x17f2476c5e107f2) (w 0x30c22948eb91d6 0x23c62f185be91df 0xefa479c17b053d 0xdf247ac39b072e)) (q (w 0x21c1fa48f78b02 0xe3a1fac43f0886 0x235c30048f9874e 0xc440b048d78bfa) (w 0x19d434484ba91f7 0x16bc04683f08977 0x100c3d343f18b62 0x1152344c49d0942))) (q (q (w 0x1041c147a78182 0x1da47ec3c3077e 0x100c00443a98752 0x167c1d0856891ff) (w 0x114a480c5150b32 0xe5c2a14903866e 0x191c34b43a18742 0x241e1a4844c920b)) (q (w 0x238a484c8451125 0xe2c250490b8b92 0x244075490d8212 0xbb418681ce921f) (w 0x17c43cd887c9223 0x244e08282e690fb 0xbb4174827304b9 0x245e117828c922b)))) (q (q (q (w 0x73448cc10105d1 0x30405e80089237 0x247e05180a0923b 0x2486250809d0819) (w 0x248e10e82b70f31 0x187a492c4f11125 0x27c45349278bf2 0xadc10e8322914f)) (q (w 0x187c2e985d10ace 0x15942cc49298c42 0xcc41a488e69257 0x24be1ef85b2925b) (w 0x15d44014931845e 0xe3e1c784a09267 0xdf42068007013a 0x24de12a8298926b))) (q (q (w 0x1fde30087f70649 0x12fc19a49398572 0x198c0df493b8986 0xf3c27041bf8ca6) (w 0x23f433f86688ca7 0x24f634a85248cff 0x18aa49fc3210515 0xdd43ff49418aea)) (q (w 0x1ffe24f84a107be 0xa8414f827104bd 0x251615183289287 0x11c623a84710669) (w 0x11d6258845909b9 0x11ee23e847b0669 0x1d7a4a3c4311055 0x20aa3afc42b0756))))) (q (q (q (q (w 0x582415c3310a5e 0x12724a4c1e9033e 0xbdc19249219242 0x114c284829e9297) (w 0x253607f849e8a13 0x253e2f382bd0c15 0x25462b9830d0c61 0x254e2f383090c5d)) (q (w 0xb94174809b04b9 0x255e27385ae92ab 0x17ba4acc2530541 0xb040b0495b8502) (w 0x14b4160861092bb 0x258601880ec92bf 0x5824b1c3750aad 0xb924b2c3110626))) (q (q (w 0x17124b3c255038e 0x89c2d24969880e 0x25b60f8862e92d7 0x25be1d883a70939) (w 0x11c24b8c4c11115 0xb9a4b9c40112de 0xf3c462497584aa 0x177c12785c092ef)) (q (w 0x11c44b9897092f3 0x25ce117828a92e3 0x13324bdc06100e9 0x176c445862d061e) (w 0x25fe2bb862c92fb 0x260619a85751115 0x21fa353c6a70b79 0x68c29b498384aa)))) (q (q (q (w 0x261e0c58774930b 0x26260a980610269 0xcd2463c8c70669 0x1382464c7af1192) (w 0x24ec250498b878e 0x173c11985b0931b 0x26463388632931f 0x1332052c0a50141)) (q (w 0x87432349938662 0x5a427f49958432 0x98c3ca41698a3a 0x19e435185d48a3b) (w 0x26661d28820932f 0x265a4cdc3df10a1 0x113a4cec26f083a 0x16f24cfc405018a))) (q (q (w 0x267430d49a18bba 0xccc23f499d8c42 0x9cc12d447f865e 0x269633c86a29347) (w 0x15224d3c35d09f9 0x101c4a641bb8376 0x26a6211840e929b 0x1842499c3331265)) (q (w 0x138a4d5c52d058e 0xb0430549ad878e 0xacc32349af8a5a 0x26ce199857e9363) (w 0x138c30185970651 0x26d61f484408b2f 0xb9a4dbc3e9087d 0x19b433d49b98f26)))))) (q (q (q (q (q (w 0x26f613389bb8482 0x18224dfc5e70c19 0x18b24e0c62b0ebe 0x10b42f745e38bc6) (w 0x13fa4e2c60b1387 0x14ea4e3c16309ca 0x159a4e4c36d0346 0x123a4e5c5d30ba2)) (q (w 0x19840e049cd81e6 0xc3c36d49cf8c7e 0x1b6e25584ad0e22 0x9aa4e8c1c905d1) (w 0x6440ee839f083e 0xc9a08bc119022e 0xae4387411985ea 0x9ae236870e83bb))) (q (q (w 0x137a1cfc1cd05d9 0x2243ca441f88da 0xacc17e832493a7 0x844109863e93ab) (w 0xbc4158832493af 0x844109815893b3 0xba413982ec93b7 0x277e08282e893bb)) (q (w 0x278621684230b79 0x18ba4f1c4230815 0x108c45749e584e6 0x23ae4d288ea915f) (w 0x269618780fd0271 0x279e09d808f027d 0x1fc0d483710031 0x93c2ef85be8033)))) (q (q (q (w 0x2246448885686e3 0x27a6174809b05c9 0x127a4f5c1470db1 0x10ac24f49ed8f5e) (w 0x251c30449ef866a 0x27c614a82ec928f 0x96a4f9c9a908a5 0x27d62e285bd04ee)) (q (w 0x17124fbc4031031 0x9dc2e249f98802 0x1f7a4fdc4010b7a 0x96c2e249fd83ae) (w 0x24524fdc40113f6 0xd8c4f749ff8392 0x27be22a844f104a 0xa6a500c181053d))) (q (q (w 0x6140ae819904be 0x59c3ef4a039286 0xec42664a0582de 0x18fa503c62f0c5a) (w 0x8ec1454a098cc2 0x283610b88a29417 0x283e1b6836508a5 0x250a4adc62712b5)) (q (w 0x240a508ca03003e 0x17242ff490388ae 0x18e611786389427 0xb9a50ac4c50941) (w 0x109425049119222 0x103250bc899081a 0xbe416a4a19884a 0x58c4134a1b8462))))) (q (q (q (q (w 0x28762738732904f 0x16c250fc4e70e6d 0x176c01c4a2189ce 0x9cc44385569447) (w 0x15c4315862d074a 0x125416e8556910f 0x2002512c62b0c5a 0xb7c25048018c52)) (q (w 0x152c2a688010c5e 0x1a9c305879f144a 0x221c19a847106da 0x176c2df85bd013e) (w 0xc34316454d93c2 0x1e7c13881610ae6 0x27c2a6860d034e 0x15362ed85bf0b7a))) (q (q (w 0xf0a400c0670d61 0x203c3764887867e 0x1bd42558700901f 0x289e1e783c0944b) (w 0x28a638088530db1 0xb52515c1490db1 0x190c3324a2d85ee 0x103a517c1bd0ccb)) (q (w 0x17b2518c497084a 0x28ce318862d0862 0x28d60bf80bf0541 0x28de2df88a90f35) (w 0x255251cc27905c9 0x10942054a3b861a 0x204640885ec947b 0x73c1d885850afd)))) (q (q (q (w 0x1e863d0862f0c5a 0x79c2bf8585039d 0x1e8419984310c62 0x1e864b6862a83cf) (w 0x13d24b6c671092e 0x28e251fc5110b0e 0x6641064a3984e2 0x20442f54a41833e)) (q (w 0x12ac25686ea8bd7 0x20463ee85be8dd7 0x290e374846d0d81 0x1b2e39c846d0d95) (w 0x1a46323869109d5 0x2062522c37b077d 0x5fc1504a47880a 0x1b8425c873a9493))) (q (q (w 0x1aac3a246eb8dd6 0x1d22525c5c90b9a 0x160c2784a4d8b92 0x176c3164a4f8b02) (w 0x15fe1d8857e94a3 0x22c2529c30905c9 0x156c37c48b18b8e 0x18b42bf862e94ab)) (q (w 0x295e03680088aff 0x1bc1064a5980de 0x2976111817714b7 0x23641d587af0999) (w 0xdb40ce4a5f8862 0x1842530c60b0c1a 0x17bc2168331033a 0xe6c354419d94c2)))))))) (q (q (q (q (q (q (q (w 0x16640ed819104d2 0x1aa62cd861d0c36 0x39a531c5150b35 0xc3c4ef4a658066) (w 0x18b452f863093bf 0x299e1bd83c094bf 0x160437686f91002 0x29a61ed83c70b0a)) (q (w 0x1ac436c814709c1 0x129453486f5098a 0xf6c1e385770c62 0x200410a878e94d3) (w 0x16142c086ed0df2 0x1ac4534830d0de2 0x160437c4a6987b6 0x1bc410181b714d7))) (q (q (w 0x1ac410a8801061a 0x29b62bb8a6914be 0x29b4537c5850dd9 0x52425684e094db) (w 0x42e02a810a94e3 0x12f4315842711ed 0xf6419a8a710dea 0x297c18986d914da)) (q (w 0x12f62bb83c714d2 0x23de2d285830a71 0x297e2f383090c59 0x150c0ed8395130d) (w 0xca419284e109fe 0x1b0c0a484df08d6 0x18343e382a3058a 0x144c37c826106e2)))) (q (q (q (w 0x222437b84f10c12 0x121426684130856 0x1f624c3c115094a 0x16143058a3910aa) (w 0x1bd44c386d890ab 0x215429787af11b2 0x15644a983b10bce 0x169242aca5f0ada)) (q (w 0x53c4c54987833e 0xb1c0cf86c30b4a 0x14c40d386110c46 0x21e43614a5f894a) (w 0x115c25282c714d3 0x5441e884e294db 0x188c2d288dd0d62 0x115c3af8a6d0c16))) (q (q (w 0x1b0a52fc53114be 0xa8c16382ef11be 0x29b6298860b0c5e 0xc9c10789ad0b49) (w 0xbbc18786d90292 0x230437a49ad8c62 0x160c37b893514e7 0x11c437986fd08ae)) (q (w 0x297c2b689358aea 0x176c2f28457135a 0x26b62988a5f14da 0xcfc1ef844d0de5) (w 0x5b428185af066e 0x160c37686f70f8e 0xb0437786fd0b0a 0x69c30885c70bb6))))) (q (q (q (q (w 0x14c44d68a6d8b02 0x29b242ac85502c2 0x179c30449ad8a62 0x236434f86d894db) (w 0xb14361814f0c5e 0x14bc2f382a304f2 0x5842f38a6d0c1a 0x26b642a86f1135a)) (q (w 0x6cc15a833d0ee9 0xe6c2a2832509fa 0x1b640a184e309be 0x278417783110f8e) (w 0x1bcc36184130c5e 0x15d4238847b066a 0x144c22b862b0ab2 0x1be4278852f04c2))) (q (q (w 0x14a437b86050ff2 0x278646886d88ff3 0x5843fc84a511b2 0x215437885310a5e) (w 0x182a3fcc9ad08ae 0x115c43c4a6d84f2 0x182c16286c3094a 0x297c0b04a758bce)) (q (w 0x297e3fc89ad14ea 0x1b0c30582a311bd 0x18ac177857508f6 0x24d42d24a758c5e) (w 0x200410149358b02 0x6dc49a820f11ba 0x160437c85850dda 0x29d42ed85e50de2)))) (q (q (q (w 0x1bcc4908a72926b 0x5342714a758dfa 0x1ac453a84790d86 0x222c3be833507b2) (w 0x160c2d088410dee 0x215449a83c706d2 0x297c3fc89ad08ae 0x179c536862e9083)) (q (w 0x1fe63fc8a5f1082 0x1bda420c37b0de9 0xdec24848558f8e 0x26b61ed8334926b) (w 0xd4252fc105093d 0x29b620788e7000a 0x2253ac1b70a89 0x1540894a778716))) (q (q (w 0x29ee30886fe94f3 0x18d646c83130c69 0x140a451c14f1145 0x117c36a4a7d89ce) (w 0x11b436446d588ba 0x2a0623686c294ff 0x1b5636a8a7f0e59 0x29fe226836510e9)) (q (w 0xa7c14c809704bd 0x2a1606186f29507 0x2a1e01680c101d9 0x2a2622b86110da9) (w 0xb9c17481c91139 0xce619c893c913b 0x3ba0a8c1510d61 0x11ec162893d814e)))))) (q (q (q (q (q (w 0x22be22388ae9517 0x28c24adc43112b5 0x31c5244a31813a 0xce619f83389493) (w 0x27fa525c5cb1495 0x19c1e149ff800e 0x16fa546c33f07a2 0x233a2f8c8a90be2)) (q (w 0x5fc4a148cf803a 0x2a460f08774951f 0x1402549c4e709fd 0xf7c40c4a95867e) (w 0x97c0028184952f 0x2a6e19f87449533 0x171254ec35108a5 0x14543ac4a9f813a))) (q (q (w 0x197c0b84aa18e8a 0x1496482852482e3 0x1d52286c50d0b7d 0x1d2a32fc7410a2a) (w 0x18ba3aac73d0a2a 0x17243974315862a 0xdec2a44aa38e56 0x2a9e0ba8296954b)) (q (w 0x1b0a554c0c30535 0x95451b4aab950a 0x2ab62bb8630946f 0x24dc2f8817b09e1) (w 0x17ac4bf4aaf84aa 0x125422645eb8aee 0x260c0cb89369563 0x2ace12381609307)))) (q (q (q (w 0x1d3a55ac4270bdd 0x19ba55bc7530b92 0x14542ff466f8caa 0x2aee20085bc9573) (w 0x128255ec40110ed 0xc0c40b4abf820a 0x1f401881609583 0x18ec32480b69587)) (q (w 0x2acc18582e88c77 0x8c14d464985da 0xa6a562c255126e 0x8e01181791566) (w 0x22563c9950cf5 0xd8c4104ac980de 0x582565c44f08aa 0x26cc2f64acd861a))) (q (q (w 0x9f44d9c57f1466 0x1794215860c959f 0x215642a85b095a3 0x2b4e00f801d053d) (w 0x17be12a82470bdd 0x28ca56ac0c30d85 0x5c256bc9b303da 0x31414d41718ca2)) (q (w 0x123c458861e95b3 0x2b6e2c386f89163 0x257256ec23b0519 0xc24173495d857a) (w 0x2216442803895bf 0x2b8602980571035 0x27a2164c2c90c19 0x6640b049e98386))))) (q (q (q (q (w 0x926124829895c7 0x149a572c5db0c15 0x107c36946958d2a 0x51c0a286ac95cf) (w 0x51e07986d8828b 0x1ab6387816d0e85 0x1d6a387c40113dd 0x1d6a4f7c36506da)) (q (w 0x27f2574c36106d2 0x27f61028201007e 0xc9a575c24f11e1 0x8e41484aed842e) (w 0xb1415e80c895df 0x1a92578c0070006 0x99c12185d50cda 0x1c2c0b6873c8487))) (q (q (w 0x8b2336c2050f1e 0x6841164af3833e 0x17020d0c07b00ee 0x57c1664af584aa) (w 0x7cc0f6807a859b 0x2be6252813a95ef 0x237a57dc4b10cf1 0xbf445648df8572)) (q (w 0x166c1e98a90915b 0x24ae1e9892a9523 0x70257ec9950d49 0x88c0b04aff807e) (w 0x12c433d42238442 0x2bf42ea4b01896a 0x2bfc1024b0384da 0x11a44314aff8402)))) (q (q (q (w 0x2bee25a8afa960b 0x2c1e0c180bf053d 0x1a42584c5a71505 0x19ea348c5c90ba6) (w 0x3c0b94b0b8a3e 0x5820b9c2010406 0x3f40044b0d82ea 0x166c2fb861c961f)) (q (w 0x2c4e02d81349623 0x5ce31f865d02e5 0x137a32ec2b70acd 0x2c143238b01124e) (w 0x182a493c9d5064a 0xf3c2714b158a52 0x2c662ad8544962f 0x2c6e2e288a90815))) (q (q (w 0x2b1a58ec1630419 0x119433d4b1f87a6 0x2c8e25689cc9643 0x24ba2ecc4190bb1) (w 0x176c317492f8b8e 0x2c9e10b88ca964b 0x13fc28183590a4d 0xabc0b2828a9653)) (q (w 0x2cb623484dc9657 0x16d2597c1b705a9 0x13a42ecc5b10bb2 0x18fc32386570d4a) (w 0x2cc60d7820089d3 0x18ba12dc09f04b5 0x8444934b338bc2 0x2cde57d89da966b))))))) (q (q (q (q (q (q (w 0x11be196868708dd 0x1e5450282130401 0x1e561ec89ac8d0f 0xb6416a80890a39) (w 0xcec1e583be8a3b 0xe0e340867b0706 0x6724d6c06100f5 0x18b20ceca6104ee)) (q (w 0x16d213ec27d04f2 0x1b5458b4b3989ce 0x2cf605d80089677 0x261259fc3cf0f21) (w 0x261632d8ae506da 0x2b94592836d11b1 0xdb43064b418cb6 0x253e4a785e70a6e))) (q (q (w 0x57c2f382730afd 0x23c612588f08bcf 0x17fc301841d0bad 0x236e46d856a9687) (w 0x18425a2c3990ad5 0x2d1e161852b08fa 0x2d2632386971651 0x2d2e13982790531)) (q (w 0x24825a6c37b100d 0x24f25a7c5e50a96 0x19c1014b518576 0x8543f84b53842a) (w 0x2d5e43786f496ab 0x192248cc1c91231 0x86c1944b598202 0x19bc182421b8552)))) (q (q (q (w 0x19be255861e860b 0x3aa5adc33f0fdd 0x27143084b5d8062 0x2d7e21885ee938b) (w 0x182c215836d0901 0x14d419a44818c1a 0x1fa40ee86c496c3 0x1fa62ed86a683bb)) (q (w 0x2d8e2ed81a702c1 0x236419a85750c61 0xc34184816096cb 0x2da60b6820496cf) (w 0x1aee35d856d0d71 0x2dae0b6833f14f9 0x2ab23d8c7b105c9 0xab43594b6d861a))) (q (q (w 0xc9c19282150d7e 0x2dbe15683248d67 0x154602b855111f1 0x2247cc21710f5) (w 0x85c2cf4b718046 0x23c21a80ac96e7 0x12dc259867a96eb 0x12de17d86468967)) (q (w 0x2dde3778b6f0dfd 0x1244246808b0c6d 0x22e03580690772 0xb5a1dcc2a30c21) (w 0xc4c5564b79845e 0x2dee1aa83f4955b 0x26c625989b10649 0xca40b182a3053d))))) (q (q (q (q (w 0x2d3435d4b7d840a 0x14a430846bb8ab2 0x26b611389ac8a53 0x12a427083950921) (w 0x2e060e2864896ff 0x4ea5c1c1c505d1 0x2acc56f4b8580c2 0x22b45804b8782c2)) (q (w 0x2e2e17781f49713 0x2e125c6c063026d 0x14bc3084b858626 0x279c53c4b8f866a) (w 0x2a409b4a79876a 0x29c0724b91897e 0x2e560cd829e9727 0x1e8a3f5c7eb0e95))) (q (q (w 0xafc4b04b978a62 0x15cc1898a5092c3 0xaec1258aa89733 0x265e1ae89969737) (w 0x23ca5cec2170fe1 0xdbc46c48f3857e 0x1da5cfc0e901ca 0x17bc3064ba180b6)) (q (w 0x29e653c813a9747 0x3e631e864d01f1 0x2231ec0bf1679 0x1bda326c4f10306) (w 0x2e9e1458ba582da 0x3e2596c3cb1659 0x177c3064ba98106 0x5b454a45df858a)))) (q (q (q (w 0x203640685469757 0x2eb6156845d0c05 0x5825d7c8150c21 0x182a5d8c30b060e) (w 0x1e525d9c2c70a5a 0x2a40744bb59722 0x4660a48118976f 0x218a5dcc1b71549)) (q (w 0xfa42da486388b6 0x66c3454bbb8476 0x1d3425587328d17 0xc5c0f78136977b) (w 0x2f0645486fc977f 0x1e7a5e1c05b0011 0x1e7e2de85bf013e 0x1d25e2cb4d0df1))) (q (q (w 0x17606e847b00ba 0x19ca5cacb9501d9 0x21c31d4bc787c6 0x124a31dc443087e) (w 0x5b454943818702 0x2f2e460873c9793 0x1ad25e6c45d0c01 0x1d2a5e7c717151a)) (q (w 0x2f4639e87471572 0x243e061890f1551 0x1b424f5c9eb0d61 0x53c3614bd3829e) (w 0x2f5619f873e829f 0x26fa5ebc46d0e3d 0x53435749bf857a 0x1d620a2c1450d82)))))) (q (q (q (q (q (w 0x1b1a0a6c6d708da 0x117c39746af97ae 0xf3c3b34bd78dae 0x2a0a5ecc4df09c2) (w 0x2a8c30f4b4b9696 0x2292396c72f0e5a 0x7441e48a58aa6 0x143e287845497b7)) (q (w 0x1d3a5eec3d10d79 0x1d325efc753109e 0x280a5f0c721036e 0x2f8e4368943004e) (w 0x120a5efcbdf0ea1 0xd8e227845506c6 0x97a5f2c5db14c1 0x18542cc4be784ee))) (q (q (w 0x14543b788d50c2b 0x11241a74be9879e 0x2ec426434f804a 0x213601381848893) (w 0x2a0e43f8a991505 0x2a6635a8b2f0d71 0x1e8a526c55b1499 0x8025f5c0c30a12)) (q (w 0x139c3ff4bed940a 0x2fbe25c890a8fff 0x2fc6368845f0e51 0x1c4a5f9c8170e69) (w 0x117c36f4bcf979e 0xeb457b46c18d82 0x1dba2bdc57d0af6 0x19c35f4af78b92)))) (q (q (q (w 0xa0e1418b7480cf 0x22123b4c0970ed1 0x57c2f54885848e 0x2abe0ae8aae8bd7) (w 0xe3a02ec0d900b9 0x1f5420684250666 0x233c01089f281b3 0x27ce2e58774871f)) (q (w 0x17f20f1c1e3039d 0x144c2d244f989f2 0xf8c11a86aa96eb 0x16bc2d885610ac6) (w 0xf8e2e484e714ea 0x42a5fac33f0ded 0x171424f849d04ae 0x180c4278aa097ef))) (q (q (w 0x1b8c079873097f3 0x2ff6129800897f7 0x197a389c45d0e25 0x2f7e5ef860317f2) (w 0x2fe639088690db9 0x8025ffc45d0e5d 0x241c19a44fb89f6 0x10044848bf6920f)) (q (w 0xf5e1eb86b09213 0x1ca63a8845d0e51 0x1f0a5fbc7130e3d 0x140a600c33702c6) (w 0xf7c19b85b5104e 0x194a413c44f08a6 0x94c56c4c03895a 0x301e2738826980b))))) (q (q (q (q (w 0x1d9c36985151425 0x2f7c2368763029a 0x170421683629813 0x10144cf8257018a) (w 0x10b606287b686c7 0x137a3dbc3cf110d 0x66c0c24c0b8dd6 0x1f40948078830b)) (q (w 0x66e10b82008253 0x1b5c3668af70da5 0x2f7e5ef82b90da2 0x82442d4c0d8daa) (w 0x204451b85f1126e 0x17c2104c2550fba 0x95443084f1110a 0x9543bb883c9023))) (q (q (w 0x212c452883e8eef 0x32c003886d012a 0x221660682090eee 0x1c6c36882f711bd) (w 0x221459d88a58ea6 0x3144194885829e 0x9a432e4a3784a6 0x17245768c090d0a)) (q (w 0x5343b387650da6 0x2f7c236846508d2 0x156c354465d8dda 0x11940a687670d9e) (w 0x2f7c2fd85f908da 0x53c32e46a99812 0x1c0232ec6a90b12 0x24408810916ae)))) (q (q (q (w 0x53c1b18a810d53 0x229232ec8850cba 0x221632e814f162e 0x135c46589d51329) (w 0xbdc49589290cf6 0x1abc0a687670eca 0x1974442846508d2 0x1f3c41889588cbb)) (q (w 0x2bdc38047658176 0x1d9e37d86f70dfa 0x2bec45689db064d 0x20ca418c4df1602) (w 0x2216061844f1262 0x22963768217167d 0x15943f688ad0cf5 0x167432f8aa10a42))) (q (q (w 0x135c26d82170b3e 0x1bb42348465114a 0x1d3c4428728914b 0x115c32e88a5156e) (w 0x2b1c53148858ece 0x1724526892b0e82 0x229623484650bea 0x1454342c55b0d09)) (q (w 0x1d22494c7250e4e 0x242a32fc65f0d0a 0xca45e889951602 0x16cc1178aa90546) (w 0x30c22783df0cbe 0x115c4ea88a51252 0x301a32fc46908ba 0x2ffc3a686858186))))))))) (q (q (q (q (q (q (q (q (w 0x162432f87450eae 0x174c452465f88ae 0x2f4413485668e93 0x238c30d88e10c3e) (w 0x1c0423484650e92 0x197c2c484db09ae 0x1d1c1ef89568cbf 0x1ca42c480c3089e)) (q (w 0x197c39f8ab70e9e 0x19743b38457110a 0x1b6408088108cbf 0x1aa23a4c1490012) (w 0x1d943a48a8508ba 0x197432f82090eee 0xacc54887908d53 0x1e2c57685fb056e))) (q (q (w 0x1d3e10b846908ca 0x2bc06184430de5 0xc9417b871c8ecf 0x250a442c5f90b92) (w 0x272a452c2a1013e 0x1dbc531859f07aa 0x1fcc15b87010a2a 0x2c5c37b87f30642)) (q (w 0x1dfc37b48e18df6 0x1d3c10b84db1253 0x25123a7c8e10dda 0x58c33d829f132a) (w 0x275428a87c31256 0xbdc25588169263 0x251638b87310e7a 0x24c426d88c50df1)))) (q (q (q (w 0x11a423289450a2a 0x30c22b8453066e 0x2912498c45d0de6 0x24c43a6873b079e) (w 0x114c19b874f0b12 0x1bcc061844f0802 0x197c470845708ba 0x1dd23a7c65d0d52)) (q (w 0x1e640ef839902ce 0x17e42e986210a02 0x1bb4428866f0bea 0xbdc39f846908ca) (w 0x13f2498c4ab0e36 0x19bc2fa86210a7e 0x24c42c4874710a2 0x1c6c39a82f70956))) (q (q (w 0xcdc3a787530e7e 0x113c22983df0802 0x115c22e86f30186 0x1974354865f11c2) (w 0x2c6c31384a08cbb 0xbb427880570072 0x2e1a32fc86105ce 0x24da354c2e9061a)) (q (w 0x1340b081751482 0x1e241768309061a 0x197a3a7c2550392 0xafc5ae465f84aa) (w 0x1aa40e28b8691c3 0x197e003865e8d53 0x1bf437989b50de9 0x25165fe82e69263))))) (q (q (q (q (w 0x1ebc15f8037121d 0x23840ab40378d52 0x1b620abc2bf172a 0x169c50148e18202) (w 0x290646c8b8492b3 0x1bb410b83cf1251 0x28c0a980e4949b 0x2e1447d8138950b)) (q (w 0x2a46018803311b2 0x13542cc853f1201 0x119428a8493091e 0x113c3794aa188d2) (w 0x2bde22b845d158f 0x2cee04a809d162e 0x2cfe433818500f1 0x1bea5abc4410de5))) (q (q (w 0x1b43584a4d949a 0x1b7a5aec295041a 0xa7a36fc7231806 0x2d7419282a3161a) (w 0x724193820f043e 0xbb41778309061a 0x298a586c1c905d2 0x2654323832703c2)) (q (w 0xadc15984210cf6 0x2d0a5aec7f30ede 0xc94194826f15fa 0xa7c2d382a30bfe) (w 0x14543e181631286 0x2b5422983370dee 0x115c22e846d0de6 0x184c57ec007162e)))) (q (q (q (w 0x2c36526865d161a 0x137c1e983d516b9 0x287c3994b5d89c6 0x58c5508589107a) (w 0xf7c19b87c31102 0x2aac36f844f08a6 0x2d7422b845d08da 0x1b8c60187308dbf)) (q (w 0x184c08081090dbe 0x19743098afd01e2 0x2a9a36fcb0d149a 0xc3419281610546) (w 0x251459e8adf05de 0x1b2600486c904a6 0xc941518c050011 0x11b4364894505de))) (q (q (w 0x26c2364cb5d08ba 0x138c26f821907aa 0xafc55447c3864e 0x1f0c22e87630e4a) (w 0xc340b086e30312 0x251456f82ef061e 0x1b26364800904a6 0x2bdc2298c011149)) (q (w 0x1bcc00480c5133e 0x1f0e5ae845708ba 0x1ada4d8c1530269 0x1b8c10f82ef1312) (w 0x2c8c194832502c2 0x2b6439882a30576 0x24c04f840302ea 0x267c57b88a507be)))))) (q (q (q (q (q (w 0x11743b186f30186 0x2438b8b1708ae 0x293432e86c90f86 0x94c17640938dbe) (w 0x2cec00441cb8396 0x22049c6df0126 0x1ade515830f1232 0x9d40a08b131455)) (q (w 0x24c2364c25f04e6 0x131424f46df88ba 0x110436f83df0f87 0x544364829b015e) (w 0x24c6379845d1456 0x139426e83a11201 0x106447585bd07a6 0x1d9c220833d07be))) (q (q (w 0x171c22e8515015e 0x278c5db433d8b4e 0x2a523b3c5bd0d4e 0x24c419e829f02c6) (w 0xa8c28a814f0c26 0x1bcc22e876f0fe6 0x140448187f29263 0x250c14d81630546)) (q (w 0x582481c5150d92 0xcdc22984771482 0x5040b181750a02 0x53c0618a2b02a2) (w 0x1ec3ce83509287 0x136c229859f041e 0xa7c15187f308ae 0x30c4818b9b1286)))) (q (q (q (w 0x53c35b85151262 0x544515805b00da 0x1ade00486f70282 0x2a12481c30f1289) (w 0x11743f982a31522 0xa7a498c0a30de6 0x53c05d84491286 0x2bdc4cf88a48893)) (q (w 0xaec3f9894308ae 0x145449884490546 0x53c05d8a2b02a2 0x28ac48186f70282) (w 0x293432e86b7000e 0x40451544498126 0x2bc19e86de8d6f 0x11743b7814f0c26))) (q (q (w 0x2e7c09f433d8de6 0xa6c12f827304ea 0x28ac0a780070282 0xa7c4e387668dbf) (w 0xa8c2e3833d0dbe 0x1bcc22e87f30ede 0x28ac0a780070282 0xb5c378433d8a2a)) (q (w 0xa8c554822f063a 0x2c7428046df829e 0x114c2cf8337041e 0x1b7c3f9845709b6) (w 0x53c28a833d0186 0x1adc51581030dee 0x3c4023804d00a6 0x136e5878a2a867b))))) (q (q (q (q (w 0x2bdc37b87790fe5 0x2404d8095013a 0x293432e8449067a 0xbcc35540938126) (w 0xae446f89d90c06 0x1bfc04986fa867b 0x112612b89688127 0x4f232ec65f1021)) (q (w 0x17b402486b7886a 0x1bf422e88c08dbf 0x1d9e37b86f50de6 0x108c54e465d8cba) (w 0x1f1a452c40f0662 0x1b0c06188270b02 0x24c26f845708da 0x1b7a498c6fd0dee))) (q (q (w 0x1aa4174862f02ba 0x12b451286d9061e 0x197437a8931094a 0x30c46f86c28dbf) (w 0xb9c0e482ef0eee 0x197436f825505da 0xfbc1ce89ba8cbb 0xbf445c861b0b62)) (q (w 0x1cac3968bff1546 0x1e601880788dbf 0x1c9439384e70dbd 0x138422e846508d2) (w 0x1caa396c6eb09be 0x1bac39684df08ba 0xa1400482531222 0x28dc00448b9859e)))) (q (q (q (w 0xd542e689ba9287 0x10fc04085af0b6a 0x1d1400484e707d2 0x12a45de872f0eae) (w 0x137c271886f094e 0x139c36f84e092d3 0x1c9439587270956 0x1174232846917fe)) (q (w 0x22e4481828512d2 0x160432e8943059e 0x72c00446df8126 0xca40ed83249173) (w 0x180425487571496 0x25a626f886f0c06 0x1b7e04985850dbd 0x7942c28581039d))) (q (q (w 0x1b7c12a82e705da 0x20c232ec65d0126 0x27542fe82b70a36 0x1bd228dc5c9109e) (w 0x230437b465d8cba 0x1b7e379845d0dfa 0x236c0f0848905b1 0xadc2738a750a92)) (q (w 0x25a45de87450566 0x21bc3908be10eae 0x1bc24b4c4df0952 0x30c19ec6c3067a) (w 0x262626f84a9094e 0x20624cfcad51405 0x160404948a5914a 0x271e46086fc9377))))))) (q (q (q (q (q (q (w 0x129c061833d0ded 0xcf645284df0952 0x22924f1c6df000e 0x1c4f1846d15aa) (w 0x1c0236fc65d0dbe 0xd0442c49e390de 0x110c2208355090e 0x1aec31848598de6)) (q (w 0x2cbc3c782ef042a 0x218c35588ea8d77 0x21bc59782f305e2 0x117426f84a9094e) (w 0x2c6c11786f10df2 0x1bcc27885a7000e 0x3d433948eb8dda 0xb6c431837b0682))) (q (q (w 0x1cf40db8b1b045e 0xec00388eb0e2e 0x137c25484a709e2 0x23ae37686f308ba) (w 0xb6c17784891019 0x122625281b7165e 0xc9419382b313b5 0x18bc33c82ef101b)) (q (w 0x20cc40c8671160a 0x21bc37687211312 0x137c25484a7094a 0x122624486f8943f) (w 0x1c044c48833045e 0x1bb443784df143e 0x135452249898cba 0x290638c8a1f916e)))) (q (q (q (w 0x1be40db8a2d0e01 0x293645b86f89497 0xcdc5208a4b0912 0x20cc22983df045e) (w 0x115c2368ad515ee 0x197437686df11d6 0x12244c486f68913 0x122632e86df11d6)) (q (w 0x115c2298337143d 0x24c2c284888dbf 0xd544de44899376 0xfa44db85b50b5e) (w 0x2626436881891d7 0x23ac37989bd818a 0x137c27184a70952 0x1c642738081050a))) (q (q (w 0x2b5441348eb8e2e 0x23ac22b846d17ee 0x1c5c38c84e70012 0x271c37948278e3a) (w 0x18dc07b838091d7 0x26dc00a83550cd2 0x9fc39e8081136a 0x1bcc47580090e82)) (q (w 0x129c2718489104e 0x3de32e84df0952 0x122407b89bd0011 0x114c5f18af681ef) (w 0x117423686f315aa 0x3de32e80f708ae 0x2412b886d0b89 0x160424480f709e2))))) (q (q (q (q (w 0x161404940f78126 0x203207bc0f704ff 0x104c17788630cf2 0x15142ac88030c62) (w 0x12941cd81b709ce 0x160426f84e30e66 0x1c54398851b0e76 0x1bcc537845d0e6e)) (q (w 0xaec14d43818126 0x1fb42348b368913 0xbdc28d88cb13aa 0x1d0606188a48cbb) (w 0x2dea07bc0f70de9 0x84c4ed88310cee 0x137c46584b113aa 0x13ea406c45d09c6))) (q (q (w 0x2f342fe8a750636 0x18bc31885c70ab2 0xc6e0db845d05de 0xacc15b821113a5) (w 0xc941938b2f05b2 0x160439981b70636 0x137c252880d0e76 0x29bc22e85a70e2a)) (q (w 0xc6e39882850de6 0x276c2fc8afb0c3d 0xbdc46589d5064a 0x1c50b44fb88d2) (w 0x27444a2482780ae 0x22e41c58a169063 0x146c39741cb8396 0x218e22087250e56)))) (q (q (q (w 0x22e619382131669 0x1cbc475ca9b087d 0x15c17482ef1172 0x12841ef88a70012) (w 0x1bb426f84a5093e 0xba24dec0f704fe 0x1bb2413c945104e 0xf7c47549c79172)) (q (w 0x1cbc26f84a5093e 0x72c41382ef138e 0x1d320e5c0f7137a 0x22e43a287571672) (w 0xba417682ef045e 0x127c25083df00ae 0x250c37684df094a 0x24c2c281cb01ee))) (q (q (w 0xc9a0e5c0930b02 0x2754177861f166e 0x11745ff88271546 0x1294498472f88d2) (w 0x1cbc17480570942 0x53245cc0f70396 0x1d143ab874d0d0a 0xc9c1088213124e)) (q (w 0x1cbc4a188b905de 0x72c22b80f70dda 0x24c2c080930b0a 0x139c3238382829b) (w 0x8bc37b86fd0b6a 0x121401d805705da 0x72e1ef840d0826 0x1e635e80790da5)))))) (q (q (q (q (q (w 0xd4c03c89f30b65 0x8540e583f7066a 0x8bc193820f0422 0x12c17482ed05de) (w 0x24354805100ae 0x229c15982b70572 0x128449987f707be 0x12941cd83c7093e)) (q (w 0x53437684df09c6 0x24c2c0809301ee 0x139c2c087268397 0xacc4eb868307e2) (w 0xbbc19383250bf2 0x121441387250e56 0x55a1c1c46508ba 0x16d427386cf0186))) (q (q (w 0x17ac11780911566 0x2aa4367409185ce 0x16bc2d984e7045e 0xbbc19282a30bf2) (w 0x243a048c4570122 0x1aa43d782bf0066 0x13142528ae717ba 0x24401b876282af)) (q (w 0x129426284e102ae 0x128c25083df084a 0xde2c0846d08ae 0x16cc40185a100f1) (w 0x127c1ef83f70d52 0x29fc1e385a480f3 0x129424a862909c2 0x83c10a85f900f2)))) (q (q (q (w 0xbbc1178327064a 0x15c02582e905da 0xe0c4a1803700a2 0x72c22b846d0dda) (w 0x1614049814d01ee 0x2bc50140378126 0x1e61ef86ed10c6 0x237c30086190e01)) (q (w 0x1b4a048c4df0572 0x1b1c36b86cd0cba 0x1e450180c30122 0x1e601b86ed000e) (w 0x2465f0880b0e99 0x275459b414d8a36 0x55e38b87451196 0x53438e880d0ead))) (q (q (w 0x1bcc21f835502ae 0x1e447f84e309be 0x127c25083df06ea 0x1bb424284df094a) (w 0x55a03cc0f7006e 0x10fc1aa814d867e 0x138c252849f07be 0x72e37686f309be)) (q (w 0x127c250840314ed 0xdc03c81cb10ca 0x255c38c407981ee 0x187c17b87170e3a) (w 0x17d43b041cb910a 0x139c06185af08a6 0x1d143ab874d0dae 0x12841ef84a50396))))) (q (q (q (q (w 0x1c621c1c4570946 0xfc62d784e70cba 0x55a209c4fb0e39 0x22140e5841307e2) (w 0x2443ab415788d2 0xbdc35740918e8a 0x2bdc25280c30fda 0x104c0ab83df093e)) (q (w 0x11b41c183750122 0x1e42c0845d0de6 0x24c07b80370dda 0x1b3a03cc0930b0a) (w 0x24636686d30ffe 0x72e05780c316ad 0x27921c1c86d1405 0x72c1c143f184ee))) (q (q (w 0x1fdc1ef82b90122 0x3dc26f84a5093e 0xdc04980790b02 0x115c216899e80f3) (w 0x11b456a8af68123 0x1bca0e5c45d0de6 0x1e422e846d0122 0x24c2c280f7006e)) (q (w 0x1e64088008806f 0x10fc1aa814d0de5 0x1bcc22e84df09c6 0x100403c827f0dda) (w 0xdc24f83df080e 0x2b54227407981ee 0x117423686f30802 0xdc048c4df08ae)))) (q (q (q (w 0x1e603c84a501ee 0x16044888ae10cbd 0x2a620a6c255107e 0x18bc10282ef042a) (w 0x2cfc11786711002 0x1bb414f829b02c6 0x12c3fb82a3093e 0x110405784a100a2)) (q (w 0xf7c0a684010de6 0x16041e38009093e 0x1004379845d09c6 0xdc03c849f080e) (w 0x24203cc09301ee 0x3dc01b8079094a 0xdca01bc0930b0a 0x137a01ac533006a))) (q (q (w 0x1e608086eb0396 0x24600480fd1815 0x1eac391872d0e55 0xa144a1809108ba) (w 0x1042048c2cf006e 0x40403c86eb1262 0x1e601b8091000e 0x1cc439b851b0e75)) (q (w 0x2b541c1409192d2 0x117423681cb0de6 0x163c03c86ed0122 0x1e604985850126) (w 0x41c048c1090011 0x2f8443486e481ef 0x2fe43df82d9036e 0x3c4081814d94de)))))))) (q (q (q (q (q (q (q (w 0x2407f814c84ff 0x53607b80f104fe 0x1c845f087bf05b1 0x2bdc1ef8a6f02ae) (w 0x117423680f11556 0x1bcc21680090206 0x3dc0a6845708ba 0x26ec01b809300f2)) (q (w 0x1bd425686d880f3 0x2aac452414d89be 0x24080814c82af 0x1de43fb4383806e) (w 0x26c04a84df094a 0xe0e03c80370706 0x11b422e81570de5 0x2b1a208c38302af))) (q (q (w 0xdc2088095013a 0x3dc1c1845d08ae 0x1a345e540f7806e 0xe041c1c6fd07d2) (w 0x3dc01b80f10de6 0x1bd407b833c8703 0x20ca0abc1570702 0xe0c37a433d8b0a)) (q (w 0x25404e8af701e2 0xe06379803702ae 0x2741c080951031 0x24c2c0803702ae) (w 0x11041ef837c82af 0x2bc2c28a028703 0x137c25289330702 0x1bcc03c81570126)))) (q (q (q (w 0x24cc1be438181ee 0xe0404e84df094a 0x1e40ab8093006e 0xe0e49c8aaa8703) (w 0x10462c284391406 0x1294208809b10d5 0x161407b803709be 0x1e604980790702)) (q (w 0x10b42c28aab1405 0x115c22e846d0de6 0x55c07b809300f2 0x260a03cc0930b02) (w 0x14cc01a85a50456 0x22da01ac3b5066a 0x1b2c52186cf095a 0xd41e384e308da))) (q (q (w 0x58406188af0896 0x1d3c1868625067a 0x1e2442d87c90be2 0x15402380530202) (w 0xf7c04e840b0012 0x95442580391152 0x13c403c80370126 0x2f3c35d86f8806b)) (q (w 0x163c14f8b3f1002 0x2bc3fb82a30dda 0x11c026822f10b2 0x1c040048b1b0076) (w 0x3c45bf886f09e2 0x137c25284e3078e 0x3de379845d0636 0x170c2e387791799))))) (q (q (q (q (w 0x3dc04d8095013a 0x24c2c286f309e2 0x3de01a8079006e 0x1b0c3b6818501dd) (w 0x15d408f811b053e 0x18ac31782a30572 0x20cc40c86710fee 0x137c252810f0706)) (q (w 0x10e437a89e30126 0xd607b8037006a 0x2b541ef86df0df1 0x11b437a80f70396) (w 0xd60498585006a 0xda07bc09b153d 0x22048c0350122 0xc5208fc45d04fe))) (q (q (w 0x2bc19e867112da 0x40c24e83df0882 0x137c252800900aa 0xd408f88f108ba) (w 0x13c403c8093006e 0x290a048c0910de6 0x83c26f86af0232 0x27bc57485a50186)) (q (w 0x13043d786231596 0x40c24e8909094a 0x2aec425800900aa 0x3dc04980910802) (w 0xdc03c84f1006a 0x24d437c40359376 0x1e63a0814e806f 0x1f1c37c8bb90de1)))) (q (q (q (w 0x1e451b85810dea 0x24c37686f70ece 0x40426d4079806a 0x1e943a440919456) (w 0x28ac0a782550eca 0xbcc1788bec8233 0xb6c59780f5063e 0x1be458d81b7045e)) (q (w 0x1bc42c086f509e2 0x123a08fc03b0dee 0x1a1a0abc4ab152e 0xbdc0db8b2f0ac6) (w 0x188407a85d314d6 0x1c0417b81570cde 0x1bd401d85a7144a 0xefc2e384f882af))) (q (q (w 0x129426b84d90c56 0x2d3445b85490ab2 0x6dc40c83df06f6 0x55c2c086f50df2) (w 0x2408f80c30de2 0x1bdc0a78093050a 0x227a0abc035023f 0x1014115c6f308ba)) (q (w 0x2ec05180a107be 0x1bdc08c815704ae 0xd4376814f1456 0x24408f411980f2) (w 0x614072411f806a 0x25404788a1053a 0x53c376811f0136 0xd40a080790232)))))) (q (q (q (q (q (w 0x23e1c3898c80f3 0x58204ac4770eda 0x91c04a89611702 0x1c0204ac0c31066) (w 0xc3c25281198fda 0x10344138a5f05de 0x16c5c880950dfa 0x5040a781510012)) (q (w 0x30c41940959456 0xc842d48600823f 0x340b782050a06 0xcfc221843f0c76) (w 0x1bca0abc03b08ba 0x1b2437e8157023e 0x5441428009012a 0x1bb437b814f019e))) (q (q (w 0x53a04ac03500f2 0xf8c535411f8eca 0x1bb43f187010bfa 0x1be20abc45d0de2) (w 0x1bf426285810ffe 0x55c4fb86f2830b 0x2ec08f86fd030a 0x28ac0a78093012a)) (q (w 0x25601a80790dee 0x128c262838b1249 0x1004115411f893e 0x16c5c8811f07be) (w 0x28ac0a8814f0282 0x2ec48f411f8dee 0x47c004840704ae 0x1e4515814f012a)))) (q (q (q (w 0x1e451587a9006a 0x139c5524035806a 0x24c2c2803480f3 0x2561f68bc6806b) (w 0xbb208fc005071d 0x10142e241578392 0x42450b418584ae 0xe1c24e422b800e)) (q (w 0x9fe21480e684af 0xc5619983a71241 0xc6e1c381090941 0x22d219ec36506a1) (w 0xd9627a80091092 0x1bb212bc25706f9 0x5b43cb43818fba 0x69c41685be8707))) (q (q (w 0x9ec056438f8c1a 0x1cea056c0e701da 0x1cca1d3c74d126a 0xe9e1d3848f17e6) (w 0xf8e010801d08a5 0xf7c1f6ca4d0de9 0x10463298734880f 0x151c49a82d3102d)) (q (w 0x205c37d42d38ab6 0x22c2209c6f905ee 0xcc4265442d96f2 0xf442704441865e) (w 0x125620388748897 0x5b4103449d8b06 0x2cb42b088d2895b 0x1104252849c89b7))))) (q (q (q (q (w 0x136c310449d8b02 0x10b433780f50ba2 0x10b637c85a707da 0x1bec37c837b05a5) (w 0x241a169c49d094a 0x2cb44e544db87be 0x188430f86fb1246 0x127425286ff05ee)) (q (w 0xb4e2c382d289f3 0x110441782f7111d 0x13e424e84a505a6 0x182428385bc85a7) (w 0x13e652a86fa893b 0x1bd224ec49d0899 0xf8c44642d385a6 0xb4e169870089f7))) (q (q (w 0x10b637f82f70859 0x12942c385830825 0x10e421686f48827 0x1bdc5f486fa885b) (w 0x10b422b86ff0b02 0x104e20982d3094a 0x1294209847914d1 0x2d32169c2d308ae)) (q (w 0x23545e944138ab6 0x1c02283c4df085b 0x51c01b42d385a6 0x1e3228dc6f5028f) (w 0xcbc24a45338696 0x160c27888ed099a 0x10422b0c2d3094a 0x12942b08a2b028e)))) (q (q (q (w 0x27d404b85c4828f 0x72c37f4411889e 0x13c41f683df0822 0xb3c25284df0b06) (w 0x113c06184108397 0x13c41f6856187be 0xb3c252814f0b06 0x13c420841cb8396)) (q (w 0xf7c22789070186 0x12941678bd907da 0x104616984c70992 0x129448383df1499) (w 0x53a2d0c4c70992 0x13c416783ed0ac2 0xb4c25284110b42 0x51e37a81cb028e))) (q (q (w 0x72e05180bd01cd 0x1bea208c32f1325 0x13842c08561879e 0x51c2d4c4a50b43) (w 0x17d62b084e08b87 0x119442e85690b3d 0x2cb41e788d50a2a 0x273437486e70dc6)) (q (w 0x15a40a486e08ad3 0xf7c21284cd0726 0x16042c3841110ea 0x170c29e8613094a) (w 0xc8a2b4c2d3028e 0xf8c52b461f842e 0x171c316813300ea 0xc8410b85ff0dda))))))) (q (q (q (q (q (q (w 0x21742cf8559041e 0x1bfc37d85610a2a 0x53c0e586f702a2 0x5440a780330282) (w 0x15a42c088d90b0e 0x4ce16981470b86 0x19f20a3c4a50a35 0x13c453f85bf080a)) (q (w 0x51c46c852b141e 0x176c304865b059e 0x20ba0a3c2d30266 0x161c2ed84110b02) (w 0xb145cc81608ad3 0x51c2b485a1029e 0x176c0d3865b094a 0x2782099c2d30266))) (q (q (w 0x1294099814788ae 0x12943b68a688ad3 0x4cc16984c908ae 0x52437341338ad2) (w 0x10b2169c4df11aa 0x10b622b84df0eda 0xca2283c4570a0d 0x95443e456983ba)) (q (w 0x101c44945a18072 0x1b0c0a186d88b7f 0x170e18187008287 0x238c45b85c71121) (w 0x4cc378463b86f6 0x20f441187768cbb 0x1be431d86fa8cbf 0x19c648c89b88c77)))) (q (q (q (w 0x73a228c3df08a1 0x20f233ec05b00c2 0x2c3a341c183018e 0x1a163c4897500a6) (w 0x160c27888450b7d 0x115c24a45bf894a 0x1104252868789be 0x11e424a468d8b06)) (q (w 0x1104252868d029e 0x19c224ac5830b7e 0xa622dfc919161e 0x19c612a895d02f6) (w 0x141a346c6830d09 0x16e4417450788f2 0x18ec38045b990ea 0x125637a84a5092a))) (q (q (w 0x160424a463b8b12 0x109421588748d5f 0x1b1413588788d77 0x17c20eec1dd174e) (w 0xb9c17683070aa6 0xa2c0098ba884d7 0x154c44946bd851a 0x49424782e507be)) (q (w 0x1b16252826b01e2 0x3aa35ec1150d79 0x1af41518a87024e 0x21cc0b0891d005a) (w 0x155c02281cd038e 0xf7c2dd848d091e 0x93c11784a510ea 0x49e40786f6805b))))) (q (q (q (q (w 0x49c15688d50ea1 0x8bc0ee802d08ae 0x1bbc36284a50dda 0x132c1d883a50d76) (w 0x197426781330d76 0x1abc24a85870882 0x4943c4402d8c76 0x1aec2d0826b0aa6)) (q (w 0x12542c38441099e 0x10c457a412784aa 0x49c0164133884a 0x1c02016c65d0c76) (w 0x16e41ef85c70ed6 0x1c32093c875105e 0x49a0eec73f02da 0xb42c084a50a0e))) (q (q (w 0x125422085870cba 0x25e40d382c8805b 0x1bd2093c4250862 0x14545b9402d805a) (w 0x17140578916849f 0x129445b83df1596 0x160c51585f484d7 0x28ac34342c9894a)) (q (w 0xb2616484a50822 0x110623484650ee9 0x1bb437d8b9d0dfd 0x1bbc16485810b12) (w 0xb4e22b82d28593 0x2392164ca2b0591 0x1cd43a388b7085a 0x194c3a8442d8ca6)))) (q (q (q (w 0x12942c1842c892b 0xb2446c83490992 0x9ac37a442d805a 0x132415684cb8df2) (w 0x1692283c4f1005a 0x16f453f862311ba 0xf7c1e384570d7e 0x22dc27084df0896)) (q (w 0x129428387390e96 0x10b42788aeb0592 0x1d1a225c65d005a 0xab4329873504d6) (w 0x112c24a84f1094a 0xb416484c9094a 0x9ae2d486ef085a 0x53c1f6847709b5))) (q (q (w 0x236426384c9094a 0x9ae01682c904d6 0x132413584f10995 0xb2437f86ef055a) (w 0x93c37d426b805a 0x1bb42c386f70ac2 0x1bfc13585810b12 0x9ae42086f8849f)) (q (w 0x162c27884070b79 0xb412785db094a 0x49e21581268593 0x2b920a2c14509bd) (w 0x101e0b08531130e 0x2bcc0d2807f0289 0x14b40d38ae508ae 0x2d9c2c681550bb6)))))) (q (q (q (q (q (w 0xc341d583b3080e 0x281c26686290612 0x176c32e84a5024e 0x49e164802d049e) (w 0x1aec0a2cacd140d 0xb412785db0cba 0x10940a242c98822 0x69c16282c9093a)) (q (w 0x197409384790cb6 0x49e016824f0bb6 0xc340b08147034d 0x104435d8a070612) (w 0x161c2ed865d094a 0x49e016824f024e 0x35c00481010269 0x964507853301a6))) (q (q (w 0x13c40f987b9071e 0x14ac2978b410afe 0x176c18784710c12 0x153c51c816081a7) (w 0x211c069854d0ae6 0x23642ed84c91682 0x1324263897d061e 0xb432e824f024e)) (q (w 0x25d4086878881a7 0x293c0c280390f92 0x25d4029878881af 0x1fc3b884e0821b) (w 0x69415f8a2b02aa 0x14340b08937033e 0x4343138309061a 0xb425286830012)))) (q (q (q (w 0x13341d983ab04aa 0x34c32e80d70266 0x1f240868008824f 0x13c42c680391492) (w 0x197406b8255024e 0x142c40c40d781a6 0x101405d818506ca 0x35c002800706c6)) (q (w 0x14cc16640d781a6 0x29245628335039e 0xc3c3428789021a 0x95409980d70992) (w 0x35e069802d0cba 0x120c32f80c70125 0x5161868966824f 0x2e6c55482bf02c1))) (q (q (w 0x10442c38589024e 0x16040a2813304aa 0x34c32e80d7005a 0x4ce1eb86fa824f) (w 0x7c22b807502a2 0x20f432f8af30036 0x47409180c7158a 0x162434689750d0a)) (q (w 0x5142c08127061e 0xb406980d70cba 0xc34338816081af 0x1a0c004810d0612) (w 0x4762ed8af5080a 0x257432d88af0535 0x2bd408e84f1028a 0x19742ed8a2304aa))))) (q (q (q (q (w 0xb601680d301ae 0xb443a86bb14d9 0x35e13c8b6281a7 0x47a08ec1631651) (w 0x70c0fa411f803a 0x49e02d81368247 0x516233846b0cf5 0x48a0a3c58b0dd9)) (q (w 0x832091c30b00c2 0x5560e4810913e2 0x19220c2c4a5102d 0x144c441a7820a) (w 0x93e0ca852483e7 0xa94162c2f10645 0x6bc0da864302b2 0x814101816502d6))) (q (q (w 0xb3622e84dc8593 0xd8e09b875f01dd 0xd96073875f00fd 0x1fa1c7c3ad1051) (w 0xece031813701c2 0x10bc13a80df0155 0xb9c024813d0276 0x126080800705d2)) (q (w 0x61213ac1b705b5 0x5fc5fe418585de 0x123a16dc29f0536 0xfa424943d787d2) (w 0x7a40f7807e880f 0x112e3fc86fe885b 0x1c6a233c30d05d1 0x1414278446b8476)))) (q (q (q (w 0x125653f86088907 0x29b4204449d9112 0x1c12265c5e50813 0x136e336871716d2) (w 0x1f2282c3e90889 0x39a283c06f0056 0xf6403f401d803a 0x1614038450b80c6)) (q (w 0x6ac031883a8a1b 0x115c26f41ab80ea 0x5740af822c8a4b 0x153e2ad861c845b) (w 0x196a2a9c2ef064d 0x27c12e457388f6 0x16860428640813f 0x18b2132c2650c81))) (q (q (w 0x22fa2d4c30910b6 0xa1c59445b98326 0x2c544e185288c13 0xa601580288a53) (w 0x1692314c37b0a8d 0x274205463b8f2a 0x19ea205c425092e 0x138a24bc45908b6)) (w 0x12e4270465d88be 0x19b619f84428cbf 0x186a338c2f70c41 0x6838b92)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,70427603630808318149271692),(14,65287897906425678936473735),(17,6899911046515666509959),(20,59847953079089831810809991),(22,133605495619799),(26,1117019163707097209),(27,128649035210778),(28,1099011914909311159),(36,8117544776917985763467),(46,616559730283776518244101374091),(51,1116971880478531599),(60,517972787932651562),(69,14351981270544964509711),(71,8080597252170094690443),(72,102814740168737),(73,1117024664419754118),(74,34759827421229969580310534),(79,1089987120515678387),(82,64383048328715367900954771),(86,534854175943384603354314457224),(105,8486497689285307326664),(107,76473745663667472048791724),(108,73148646149317537614151818),(123,133605830647955),(124,2139948428184489377798),(133,914332989407846546),(134,1094478076094898315),(135,119859250954395),(136,1040432131183337622),(139,15287927286549306779912201321480167450),(140,1134973634269118524),(142,108809485518330779562426408),(143,1089990971020664967),(145,71333523232276441975726225),(147,66496823744058005491163275),(148,62871116281940435107168392),(152,121508719665298),(153,131951059730464),(161,10470228001),(162,224306345377817),(163,1892398),(166,119857237131296),(167,1245217),(168,1179681),(170,542274261241364605049249054859),(171,842270998598467723),(172,222104838832168),(180,544992186337779753),(184,16322417233370934451429382),(185,252556090431459955862663413800),(194,995399429887238251),(205,62125561430054),(206,623997044361407791257462661287),(208,594274089419844137426158207116),(211,8080516178031825715357),(213,288594176962744870993098009337463972151432),(221,481939041164943371),(223,32038452888361113923944458),(229,65289927079803932852248712),(238,8855473083357954695207),(241,1053939631262097546),(243,9335106460720444039306),(249,8486470648443270512787),(260,9298276039460415529135),(269,30239321489425),(273,98967926202513),(277,8929210537655118815371),(278,131953543487662),(289,36272091640008663909163026),(292,828762948898177171),(295,36271648864101102483046444),(299,1053963273782313099),(301,950361788171845811),(306,34456636623030742931537938),(309,15705260107),(314,481917599077490714),(318,139104060121269),(319,65289853522512868277403784),(321,134700644655253),(354,32439351550000),(356,2176963525068665798670),(358,66526628208720),(361,131955959234652),(365,6899911046515867697290),(386,37478951172067865624117276),(394,8929291605748087439565),(397,990912328303599755),(406,216059672625224),(412,36271648796553706417479720),(414,128108541304966),(416,48384350699527),(419,12027736550504988753992),(423,14564253847),(433,4239479217460481894408915371786376),(434,4482848325663525781442146834940040),(440,1121529913046163637),(443,3357699280217485934598),(446,1053963273782313164),(448,1859630),(449,544992183452057647),(455,8929282592500579123370),(463,1058448728715903115),(464,58830449516621),(467,623994323983066598097516199962),(468,62871706699349633019265160),(473,36558171682014199202284711022618157201),(476,136904768684089),(491,517964540790104090),(497,118761685377159),(502,128657490935890),(504,139102986346675),(505,34458149440711615975153682),(506,102158438020457321854566470),(515,517963990765748250),(516,73148498570862451714842824),(517,121510397894811),(520,121510666248348),(521,4612194984015260246063),(527,66526627758105),(534,7674696810111240904840),(539,73752592532275843088703636),(544,4464512927989479342120),(548,1094498968963309715),(549,139104395559032),(552,972895727079022663),(563,1139513521673158810),(565,8855274888140710928435),(567,36271058496239748084465688),(568,136903762043084),(570,68725315903568),(573,136903761952921),(575,136354006221005),(576,9187577548526832779416),(577,15705383139),(580,824258249557745814),(586,9187577553474769576146),(587,224306345467980),(590,9187577559522083528914),(598,463901001343385614),(601,224306613780509),(603,1842005785652297757),(605,37480131907821365445066780),(606,139104395862189),(613,5132066197919072448111042272846024),(615,138553297944732),(616,1094495120471548054),(621,70730646787499302584705038),(628,2515315931222764106895402796941352),(636,131957099831405),(637,534855084408654759800486330503),(642,517963990765715478),(643,62870636662092568835793031),(644,70428452361209932601024662),(645,72845344589573134576918664),(646,132500748845190),(647,8523418197380820164758),(653,1053962170041860155),(654,282268465021333457680875208744),(658,14563377184),(660,76171514204273961841655988),(665,968386083560824967),(678,9335174031210683580598),(679,563013732679901244),(680,15906463915),(681,12683968544),(688,1966161),(691,37783101318056363772248104),(692,1116992773346951200),(697,9335174031208602861721),(701,76171182140358783877128334),(703,9335151511563211866284),(715,544997683224838176),(720,34456525915544702910005271),(724,1139540460647653546),(732,33853797224871843798065196),(735,8965964399368870273158),(737,16911933469),(748,112434676557185976996626482),(751,1121529912375025817),(753,1139544312226742453),(755,9335174029561348661427),(757,9335169527061702738093),(759,9298262511619103187123),(760,9298276039463032750258),(762,16106881056),(772,7301964596777753263759890567290920),(778,4612213001713177305168),(783,62126433959983),(788,59380809293866),(794,9335151509361906786461),(795,213856219643910),(796,806213060897169490),(797,8892393620597640659089),(798,100615582834826),(799,213308745809960),(800,34456525915544702910005266),(801,222652312666118),(802,195164521971718),(803,224853617901608),(804,6899906535768945041562),(806,8634098644228005576842),(808,216057524879400),(809,7584055328),(810,220455571390504),(811,3187043),(812,3187015),(813,1139547611231617208),(814,47834124779545),(815,68724845707293),(816,3186987),(818,164378196393990),(819,3186995),(820,213310893555784),(821,168776242905094),(822,56630755123222),(823,68727262109756),(824,68726725247035),(825,3099395317538511470598),(826,218258695880776),(827,3318099),(828,222656742391880),(829,224306009833544),(830,8633859946850014077069),(831,32039855012067295114100806),(833,563016481593196636),(834,8965964399369407144070),(836,8117553798961654112390),(837,126455515504777),(840,37783396502000237560561704),(842,36271907132035531643879464),(847,32439351377949),(851,9003105606939157643476),(852,9334894775043940892811),(853,36573880323514957748928556),(854,9150620988537844391975),(857,9150404794860983148576),(859,74054823978158554413744268),(861,1035949424760234184),(864,963856092365529116),(874,136353804386393),(877,6973711533054328791094),(885,138553096110173),(903,1094495120403939478),(905,963872582959571002),(916,1117024663345430617),(935,9335146978823103701131),(938,9150639029324163661929),(941,1094495120471548102),(942,7583907910),(943,14832836817),(945,1117019161626460249),(948,103366643605651),(950,119311441690777),(951,544999334170386520),(952,16107307089),(953,9187573042176412975271),(957,1094495670428688586),(958,119311240405195),(959,544997684231667760),(960,71334740879533037279838348),(961,1094475876802961555),(962,463901001410535466),(963,37480722275684918531293224),(964,1094478076094898346),(965,62126165450784),(967,481917598943272974),(968,544997682687901728),(969,1094477525801844870),(970,132505379938449),(971,66524144877606),(972,68723436617776),(973,1135043461982617785),(974,118211527385238),(975,9003105606937009922230),(976,139104597278893),(977,1121523864993988761),(979,968389381894381703),(980,120407060603014),(981,102814874558598),(982,707150362641645626),(983,139103053766856),(984,8633923006042299809964),(985,1121496924475826326),(986,842269349062525062),(987,62129319895054),(988,1139547611231699122),(989,1139547611231748312),(990,119854485659731),(991,138548934582331),(992,68722698223645),(993,1139531116342124698),(994,128650578813027),(995,133056611278947),(996,136355885326525),(997,66196252509633430609363084),(998,118211795427475),(999,842274297670213779),(1000,30789479956497),(1001,6494024117452704669832),(1002,1053962723422060682),(1003,65289669010057027776749704),(1004,102816753819802),(1005,98967926169768),(1006,1859759),(1007,1918659564040838266886),(1008,32340684347767820887670790),(1009,138555109056627),(1010,481917598876090382),(1011,1117021357562339383),(1012,76473745663672971553325268),(1013,9150639005139001606187),(1014,563016481593065532),(1015,463924642386993199),(1016,66524144861216),(1017,544997684231733304),(1018,139104060407925),(1019,9335043359741414146080),(1020,139104932995244),(1021,1139531116342493384),(1022,1117027414004408500),(1024,9664061455),(1025,9335169527061367455956),(1026,517946946456313882),(1027,486447588594638895),(1028,1103514963975757970),(1029,517972787932512298),(1033,186372858675272),(1034,128100017651782),(1035,563012083009683516),(1036,1035946125889290374),(1037,1094495120404332698),(1038,563012083009585200),(1039,1135011022027169948),(1040,121510599164104),(1042,120410617782426),(1043,599229175598801197092744413318),(1044,1090000867967975594),(1045,9298280542513911234761),(1047,9187577558973267247304),(1048,6936818045462168944774),(1050,17833685210871661313736710),(1051,1135043461982617789),(1052,100616656593031),(1054,1094477526070509718),(1055,1094477526070542490),(1056,14630608971),(1057,1121530462131003561),(1058,133605831188693),(1061,1094498968359362743),(1062,1035937327380496551),(1063,563016481593032760),(1064,68725584314442),(1065,68723235094557),(1066,8929278100439850442802),(1067,563012083009732682),(1069,134702725243050),(1070,7584186472),(1071,61057026490673648194666635),(1072,8966176068551893532811),(1074,14831779872),(1075,1035925232752582790),(1076,68725382578205),(1079,68725584363552),(1080,55616491349509745386070151),(1082,1035946675981140168),(1083,118761685926023),(1084,6174736409),(1085,7584186416),(1087,8486331036855090659496),(1088,544997684231815238),(1089,1121529913046130869),(1091,56630687957006),(1093,1139547611231781084),(1098,9187514494833447813320),(1099,1121530461929537689),(1100,986403780672577675),(1101,62129319895114),(1102,6936818041062713122950),(1103,56630755123282),(1105,3691380761),(1106,73148498570861897797746822),(1107,1053958323832209555),(1109,9335151511563212128460),(1110,224858516987944),(1113,264944558653512676857186967592),(1115,58830046847058),(1117,1139544860908806301),(1118,134697892724818),(1120,517970588104065111),(1121,85222285721734),(1122,563012083009781840),(1123,76473745650166570851860680),(1124,9335174027361318961352),(1125,68723436552224),(1126,103366642786331),(1127,118211594018951),(1128,6174736413),(1130,7584055384),(1131,108807788399861599707005000),(1132,139103053611165),(1133,37480832969660159670714408),(1134,132503232192657),(1136,102814740209692),(1139,8929206035155875692742),(1140,222664862629960),(1143,972895730301067417),(1145,1040432130579177622),(1146,6241755206),(1147,74962293209714411527602344),(1148,7584186415),(1149,1139514621117661341),(1150,12175328519692197920838),(1152,2515318406498379772374779905572936),(1153,76471457997153916479946886),(1154,198465338834984),(1157,4612231017211802509404),(1158,1058466873409495179),(1161,986391685037965469),(1162,8929066404872709161106),(1164,846779546028187787),(1165,1058449279075721355),(1166,118207768879242),(1168,8929215044004330766538),(1172,1035894442332651568),(1173,68727060889677),(1174,8929264583050610270409),(1175,134704335314994),(1177,9335169527061703000269),(1178,58830046847002),(1179,1094477526137757862),(1181,121510733349021),(1182,65288783476248604570755208),(1183,247725470584717345),(1184,1139544862318362829),(1186,6936818045460759527558),(1187,9298280542513307295960),(1188,103916265439409),(1189,68723436617760),(1190,1094495670428213395),(1191,626472924366146514227314466984),(1192,1139539913106481325),(1193,1139547609687875765),(1194,8929070911221921120426),(1196,569508639874179046496250413171),(1197,134706416558269),(1199,1121523315305275561),(1200,65288746528717261354746001),(1201,1062978719843696715),(1202,139100905865373),(1205,8892393620597372199057),(1207,130306826453197),(1208,9335174031209609765079),(1209,98410049232934),(1210,1094478076094898330),(1211,68727060914280),(1213,53199119357155448965939336),(1215,1139544862318100653),(1216,76473745663681218024734920),(1218,76473745663680668939780273),(1221,14026506272),(1222,986399382491603098),(1223,563013181917028405),(1224,76473708738656327737770163),(1226,224857711607857),(1227,297140974715045566830726447156),(1228,121510599155912),(1229,116006866083914),(1230,309521281802277595749064212552),(1232,1121529913046376658),(1233,851282596369686674),(1234,76472675500278829288685715),(1235,463924643125338182),(1236,1089990971155439762),(1237,1121523315305160857),(1238,72845455256526777952116878),(1239,1121530463137489065),(1240,56825306493165181198278796),(1241,626472622208523650349258932396),(1242,517963990832963606),(1243,517963990832963654),(1247,1139547609419407541),(1248,9335174031760506552529),(1250,9298280542513306992820),(1252,1117024664621359281),(1253,37783396502006285545832488),(1255,32038674276311596202786826),(1258,68727597342752),(1259,213308745850927),(1260,32439150051353),(1261,222104838873135),(1262,102816485294234),(1263,1139531114798727325),(1267,8117414157133615882380),(1268,846779546028318867),(1269,10470162465),(1270,1139531116342476954),(1271,1094502817254269129),(1273,299616854830379204539733868584),(1274,8966135548799832473746),(1276,1094498968963571890),(1277,73450582456316567458594962),(1278,151044402599570505968350543878),(1279,8929066404873044705419),(1280,1040432681274695830),(1282,31131758528153741401669642),(1283,9335151499467107565724),(1284,164380478373928),(1285,517946396499173414),(1286,508936997617008665),(1288,599232499111764944048062873743),(1289,563016481593163832),(1290,1139531115805253786),(1292,1089992620221554834),(1293,562982392705753130),(1294,8634058074443668545626),(1296,522480785875066930),(1297,9335174031210079281335),(1298,16913219677),(1299,7583907854),(1300,138548934541344),(1301,1277985),(1302,68723436568618),(1303,17531121683048928624328710),(1304,133055739748507),(1305,9335169527061367193780),(1306,824256600088977543),(1307,69521167570066619963170950),(1309,76473487157030168680571050),(1310,995415378779332754),(1311,1089998668676251814),(1314,58829979648070),(1315,8966153565944704819334),(1316,968374537145409671),(1319,1974499),(1320,1139547611231781052),(1321,1139513522210095274),(1324,96217066512527),(1325,6494042137350181625991),(1326,788223404620783751),(1327,990912328639144093),(1328,9187577558973266985127),(1329,544997684567400496),(1330,65289410570967669760229521),(1331,58829979648014),(1335,1974318),(1336,6107562013),(1337,981847947598299223),(1338,486447590205251631),(1340,39216688545572550453213186462837874828),(1341,127557845844088),(1342,517972787932479526),(1343,1049465171511795922),(1344,10201538649),(1345,599232499111769452597506064552),(1346,55616380669045303061651592),(1348,1044952773643403353),(1349,75263159357832243644145800),(1350,56630687686673),(1351,73146875099735434166681735),(1353,517972787999858726),(1362,58830449500202),(1364,968375087236792473),(1366,1139543211641249949),(1367,623996742166819330510323900585),(1368,8154447287659701821638),(1369,842273747646120104),(1370,1135041812513841332),(1371,9298249016208954138736),(1372,544999334170386488),(1373,1099011914909573335),(1374,1094495120471548039),(1375,990912328102273181),(1376,563012083009683485),(1377,515037464498629473723766415502),(1378,1094477526137757831),(1380,788210208870621322),(1381,995413729243398294),(1383,5132063722038993922395282962063532),(1384,1139547609755197624),(1385,101167351849095),(1386,118209782145048),(1387,626472622208523650349258932401),(1389,1892458),(1390,517946396499173398),(1392,1094495120404078731),(1393,101716906573991),(1394,1139547611231748280),(1396,1094495120404390089),(1397,1139544311555645621),(1398,62126433886240),(1399,265742617134940179),(1400,1121498024188764299),(1404,6936696433977169379421),(1405,222659493994568),(1407,90068884532268669761585190),(1408,224308761436232),(1409,36272091640024608841080881),(1410,8120770592),(1411,1040432681274515591),(1412,6863017558368784269427),(1413,15053088161831360036940),(1416,37783396483989134968823856),(1419,7584022560),(1420,563012083009732650),(1421,8966135553199758000274),(1423,4169342507562110976049),(1424,1837535174393954376),(1426,1139547611231649980),(1427,563012079788089376),(1428,108807751488354105707266086),(1429,544965794837422121),(1431,481918149437308975),(1432,265738769448411174),(1433,1139544311153205436),(1440,9335174031207529119901),(1441,112434676561689027270869044),(1442,13429788193594314154028),(1443,1121523314298642585),(1444,297139463151911136130586968102),(1445,8929075414271926919334),(1446,486447589735489583),(1447,5132066197919072479645585781776598),(1448,65288746582760457151651976),(1449,3154460689),(1450,544965794635972625),(1452,6899906535768945041547),(1453,463924643527843887),(1455,9298262516566905512115),(1456,1121524414548639913),(1457,9335174031209408135340),(1458,9335137985368885264541),(1460,463901001410535438),(1461,4243233078744013266991),(1462,1139543211641364653),(1463,66524480462880),(1464,56524071293056340049674378),(1465,62129386946607),(1466,1085497266528452713),(1467,136351656149024),(1470,6752183897313234911246),(1473,846779545893945483),(1474,76472675437228434505547921),(1476,563001085544341544),(1477,8707655931444491026493),(1478,66498483964537087903039633),(1479,9187564034979037544632),(1480,66196547657538609962229900),(1481,55617266144289887205113992),(1483,9187564034427402395801),(1484,9335174031210683146397),(1485,1094492919233421465),(1486,544997681010171936),(1488,62870046285209169762017416),(1489,623997043402050974995499638963),(1490,126447528566823),(1491,1035858704312188975),(1493,468430991934283823),(1494,66527433515063),(1495,9187451427388851503174),(1496,103916399558813),(1497,1121530463137374361),(1498,4888602995389537308849468972605580),(1501,4243192539750297198647),(1502,1135035763588415581),(1503,5111711970866114490478215791067284),(1504,124259109585010),(1505,707145415577936006),(1506,1053901692539985967),(1508,4243233079294842822703),(1510,66528238821432),(1514,1080990361923018823),(1515,1135024764043100249),(1516,1117024659184517152),(1517,8965959893569615552647),(1522,76473745663680668939780263),(1523,1103514962096447634),(1525,75264155639668449299849369),(1527,4612231017211802509341),(1528,1080981568514555993),(1530,15435751495),(1533,8486484144393913065499),(1534,842273747645841542),(1535,1135024762164027481),(1537,62128514138141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561603,get4 s2561603 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561603 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5be276816f0a05 0x2eba343c20f0651 0xcfc273866d08ae 0x1abe156871e8d1b) (w 0x1b6235ec7f10dfd 0x6b451645c38b86 0x187421085d48d8b 0xea22eac2f70ce2)) (q (w 0x229c3ea43a98746 0x3aa363c007020e 0x54c532402f805e 0x3a41b7882081d7) (w 0x3f409a436f81ca 0x144c27c885c8d93 0x271429886fb0b12 0x95412382930e02))) (q (q (w 0xcc41b68ba28d97 0x91c12a89c50a6e 0x162c2c282930a6f 0xf3c40e46cb8d96) (w 0x1b3e42a86fc8d9b 0x1bcc37b868d0df1 0x2d7c240468d8dfa 0x1bec4bb87008da7)) (q (w 0x108c30646d78df2 0x21a2211cab5081a 0x1bcc38086d908be 0x108c52f814f0d86) (w 0x1b4c12a8253048e 0xa4c5fe80bf018e 0x160c2c0868c8847 0x1b7e0fb858c8da7)))) (q (q (q (w 0x1284404854b0c55 0x1554251454b893e 0x1204313840d05d2 0x20a22a5c54b15a2) (w 0x126624086230932 0x12643188b4f0c5d 0x12662a582df05c6 0xb7c46383150c61)) (q (w 0x144429580d90f5e 0x1b4c24c86df09ea 0x2bc12982550846 0x31c05f8293052a) (w 0x207218acbfd004a 0x162c3464423842e 0x31c24cc0af04aa 0x2ff418a86ed0b12))) (q (q (w 0x144c5b943158526 0x15842718a8917e2 0x1bca27ac68d0b02 0x160c2b086c30cba) (w 0x31c05f814f09ea 0x954057829317fa 0x2f5c4628bbc89eb 0x83c10682dd0c62)) (q (w 0x144c2cc859f0ab2 0x194c58b84a51512 0x16242c286fb079e 0xa540a784f50dda) (w 0x31c05f829315a6 0x141218ac31517fa 0xe8c1c744f5867e 0xcec4748158871f))))) (q (q (q (q (w 0xf7c0b3844d08e2 0x1a341a884190b9e 0x16c42da84fd09fe 0x161437685810f8e) (w 0x14c437b816103a6 0x14a438085130a5e 0x2bc123822f138a 0x1bf414983150006)) (q (w 0x20a442a416784aa 0x160c31680550b8e 0x15dc18681c50d52 0x1bf40b387f902b6) (w 0x59e18a8255045e 0x1416238847b0195 0x17ba294ca210dc9 0x210a298cb5f0d6e))) (q (q (w 0x1aa43d78627088e 0x14436584a11132 0xc5408480031062 0x14144ad831a8a97) (w 0x5840d186110c16 0x20c42a5815503d2 0x91c12982550212 0x55614983150006)) (q (w 0x68c3088457162d 0x1bec0f481610a97 0x834123829302ce 0x155614a83150392) (w 0x28c420882d310e9 0x14dc0f68631094a 0x227448c854b02c2 0x91c2c5820d0aaa)))) (q (q (q (w 0x1bec1498003052a 0x9540aa83150392 0x300c37a42d382ce 0x1b2c418830f0db2) (w 0xc5400182d3009a 0x53c0aa81670df6 0x94c18a80030196 0x556213840e8197)) (q (w 0x1262065c0cb0dd9 0x162406580c30526 0x1ef42d940cb8dda 0x4d406a860d0b8e) (w 0x1bcc02d86fd104e 0x28ac0a880c30202 0x9541178141029e 0xb4e14983150006))) (q (q (w 0x122213c95f0b19 0x1aa421385050992 0x126001891b0202 0x28fc2c681cd1051) (w 0xe941d88a070c0a 0x1632213c3330982 0x18c43028571147e 0x14141a784270c5e)) (q (w 0x257c367434f8006 0x954117857902c2 0xa4c30685c7048e 0xcd429586ce884f) (w 0x17942e3822f084e 0x1241a786110c1a 0xc540b380cb03ee 0xa4c12a8253052a)))))) (q (q (q (q (q (w 0x15c45b08160884f 0x1844318842712a2 0x1241a7860d0bca 0x59c06581f7048e) (w 0x9541298295062a 0xb4c2fa40498526 0x1260b38049094a 0x183214ac4471131)) (q (w 0xb4c2528b5f0a4a 0x2aa1a7c0490526 0x4ec30680df085e 0x91c1298531027a) (w 0x7dc296858c8157 0xa4c4e281670196 0x37e12a8049048e 0xba408486eb0be9))) (q (q (w 0x17c055413d838a 0x37c0b0813d0202 0x59c18a8247069e 0x17e02482d30526) (w 0x20a42ac885d0df5 0x17c0e682e900aa 0x95402489c50a26 0x59c1498315048e)) (q (w 0x133c14a822a8093 0x163429686a916b2 0x14141d283b11052 0xc4ad860d0c16) (w 0x18343548ab480bf 0x127c2c6850512be 0x2ae001831b121a 0x37e4d481550c19)))) (q (q (q (w 0x59c30885130dad 0x207c29b413d8526 0x59c024813d0b0e 0x20a209ec293048e) (w 0x163419a81558712 0x1794312895f0a6a 0xc5412a813d0d52 0xb7406581f702ce)) (q (w 0x1844306804905be 0x28ac0a6413d8526 0x17c055813d08ae 0x7dc02482df05ba) (w 0xa4c18a81670196 0x4f612a8253048e 0xf720a6ca250be9 0x16c03f858d071e))) (q (q (w 0x68c0a6814102a2 0x271429a852d0352 0x2ac09e830f0c92 0xb7416f805f048e) (w 0x59c06581f70092 0x9541298293062a 0x54408081268093 0x54202fc1411456)) (q (w 0x1382055c14100ea 0x92c24440cb944a 0xb040bd8936827b 0x6643ec816082cf) (w 0x6a607881368333 0x20f2115c049053d 0x2f6a013c027004a 0x20743804253803e))))) (q (q (q (q (w 0x20fc0f281988527 0xa563b480088333 0xa6c150819912e9 0x57c51d419984aa) (w 0xc5622e84de85a7 0x1ae2115c22b0531 0x85c10a87470c76 0xcc41fb89ec8637)) (q (w 0x5e415f8296869f 0xb041154297817e 0x143c278417982f2 0x28aa213c9f90802) (w 0xc3c489442f8f86 0x12262ed85bc888f 0x24ca24cc005146d 0x43414a44cf8982))) (q (q (w 0x14161978532852b 0xeca287c3310d75 0x83c18d43b382a6 0x132e30284ca8637) (w 0x253a01ac5f30069 0x3140f9452d857a 0x132e2ed84ca83e7 0x55a298c4791579)) (q (w 0xab437741578212 0x14d610885b88a67 0x2be229bc1770011 0x1236249848d01e2) (w 0x1b020bac1750dd9 0x152e2718bd70cbe 0x10fa1c6c3a30719 0x107c37f43a397ea)))) (q (q (q (w 0x43c023813e883f 0x2efc09c40478226 0x10fe18785be821f 0x17122aac17902c1) (w 0x1e0212cc40504b2 0x13408945bd86e6 0x16fe0288390809b 0x17be0a0813b1455)) (q (w 0x1c122fac5330dfd 0xab43a8460b8d5e 0x2ae437f46258e1a 0x1d8c58b46278dee) (w 0x18a437c463b8e7e 0x7c444546298dea 0x87c3584649964a 0x2f4542421f8df6))) (q (q (w 0x1abe3b681ca8d1b 0x1c82050c0bd0141 0x1ade3df86dd0606 0x128a023c0470271) (w 0x1bb235cc4a11432 0x230c24f46bb8b12 0x100443b838b089e 0xe5c33f46c18ef6)) (q (w 0xf2c580467f877e 0x6fa365c4df09c6 0xb5c16a804303aa 0x1b0c15c86fe8da7) (w 0x1b861518aa90dbf 0x1e2208bc35b022d 0x1bca0e7c10d039e 0x1c7622b845d157a))))))) (q (q (q (q (q (q (w 0x1bd437983e907d9 0x129426284c90eda 0x10fc4d280e70dfa 0x162400280a30ed2) (w 0xb1c313443f861e 0x79c0d585c70546 0x5dc28386fb0afe 0x16142c5806f14ba)) (q (w 0x24642c4843f0012 0xc41118a2b061e 0x5de0a0815b029e 0x135c4ca8b0b0c05) (w 0x174440b8323096a 0x1bec37c854f0ba6 0xb1c37f85850b12 0x1bda0f3c7010546))) (q (q (w 0x1bcc22b866d0b16 0x2a1434680ef015e 0x28ac051803103ce 0xda4077443f8282) (w 0x1d41d783dd025a 0x161421f8a5900fa 0xc40bb82ef03ce 0x4b60a082231456)) (q (w 0x1bc048820b05d1 0x79c18f881c8417 0x28c29b41e78e02 0xda40f380ef0356) (w 0x161437d83dd0662 0x1d41e383af00b6 0x162437c820b00fa 0xc40bb8a2b025a)))) (q (q (q (w 0x53c0ae81410446 0x207426c8816825b 0x2bc1468321063a 0x1bbc004802b01ca) (w 0x8bc123824d04e2 0x18a2072c0a70282 0xb9417381ad020a 0x1c0437d84f901ca)) (q (w 0x2ec448c85890df2 0x16140a78a2b025a 0x1614564857a81cb 0x70c03081f513d2) (w 0x2464072822302c2 0x4b45d885890282 0x28c36440e59456 0x6b4420854882ef))) (q (q (w 0x9dc42d87c7088e 0x162c2bf8aeb0dee 0x162437c815f0fba 0x25ea0d5cbb10b0a) (w 0x7d603781e78056 0x88c0b089e90012 0x2ec407289190356 0x5040a7812d1456)) (q (w 0x4b610f832681cb 0x6ae06182c30a11 0x82e37e84f10fd1 0x2202138ca510df9) (w 0x39a13bc33f09ce 0xb6213dc0ed04f6 0x1441da43dd836e 0x142610b859c887f))))) (q (q (q (q (w 0x1ccc39182770e61 0x23342d945378e72 0x2c1a2cec3e907ae 0x206c01646278586) (w 0x1b260028a468c53 0x18fa390c5a71055 0xa9415489d71662 0x6d403484ac8e47)) (q (w 0x1c9e0598aee8e4b 0xe561ca839d0a85 0x6360ca818d09fd 0x35e59280d70cb5) (w 0x113a277c4ef01ed 0x2cca27fc3f908e6 0xa1c3cc472b898e 0xbdc0db8b2f0402))) (q (q (w 0x1cbe3cf860c8e5b 0x1cd638c84e70e2d 0x2d6a39bc1b70f09 0xcfc1e284ad0a82) (w 0x1cee20088ce8a83 0x19ca06bc64901ad 0xf9455280430686 0xf141ca835507de)) (q (w 0x299c45b84e7126a 0x15cc240439586f6 0x12ac16643e58bb6 0x19ce22e84e28903) (w 0x1a0a3a0c4b91581 0x85c49446838956 0x2a3a3a4c6fb0dfe 0x83c5c54757800a)))) (q (q (q (w 0x2e4a3b0c329064a 0x2640cc42bb8576 0x9544258b1b013a 0x1d8e42684528133) (w 0x1d961d583b10b49 0x19c23b3c06f0dd9 0x1da646584e10b2a 0x1ada3b5c4e71631)) (q (w 0x1fca35bc2ef021a 0x106c30d477588ba 0x22b433d85d10c02 0x186e2cd851f0646) (w 0x1dde38088c50df5 0x1de64d187c90b81 0x16ac2eac6a50ba9 0x286c2a28a2d132a))) (q (q (w 0x1e0617b854f0ab6 0x166a2eac9950ba9 0x28b43c085ab132e 0x153c2108a1b0a8a) (w 0x156c338839b05ee 0x16ac1ae88b28b57 0x20742cd82a90736 0xbdc2a784210f32)) (q (w 0x22da2d5c55b0ce2 0x21a2257c4af07c2 0x642d2478188ba 0x2afa00cc1f103de) (w 0x181c4bf41ef898a 0xca2303c5770b4a 0xc9215ac213056a 0x12e4434865f022e)))))) (q (q (q (q (q (w 0xd7c2fd8694822f 0xe743c344b9832a 0x17ee1e7865e873b 0x1fda243c487077d) (w 0x6b41064695894a 0x153c13683248f0f 0xd2136c995115a 0x1fda0c0c17f0302)) (q (w 0xba215cc2b908c6 0xdd40d684a1030a 0x6162ad88570a8a 0x19d411b83e70b69) (w 0x236c34c869b0c6e 0x77c0c985930ad6 0x8041ac80410022 0x15241cc8a93040e))) (q (q (w 0x17242a7404189ce 0xefc26c8490846f 0x129c2548668877f 0x118e24384dc87cf) (w 0xf141bd816f06ed 0x136433486570116 0xfa423183cb0792 0x1bf2045c33f07c2)) (q (w 0x27e437e416f8a9a 0x118e567857e86ef 0x16b4243c5c50df9 0x2b92253c3df09ca) (w 0x120e37e87b90906 0xd0c33a89a71489 0x15240de8a2f0cc6 0x1b2437e434386f6)))) (q (q (q (w 0x153610f83288953 0xf342cf83210c05 0x159c58843cd8a3e 0x265419182b3056e) (w 0x11841e645678cf6 0x396072815088c3 0x1b0a2b5c06d0dd9 0x1d1a0a5c6b10296)) (q (w 0xa9436945ad8eaa 0x217a2e2c1910476 0x2a0437f466380da 0x100620086fc8ceb) (w 0x1bf212fc5a704bd 0x94437e424b8496 0x17062e086fc84a3 0x1bf22f6c5a70bd9))) (q (q (w 0x16ec37e46998f26 0x16de2db86fc8b77 0x103a12ec5a704b9 0x176c37e440f8b4e) (w 0x17862f086fc8bb7 0x1bf21fcc3f90df9 0x169c20643fd87fa 0x101620286fc881b)) (q (w 0x1bf212ac2550df9 0x1dcc37e45dd8bba 0x1b2640d86fc8d37 0x1ff2279c5a709e5) (w 0x212c37e47558b4e 0x1e3643086fc8ee7 0x1bf23c9c88b0df9 0x169c4014799907a))))) (q (q (q (q (w 0x1e962d388e68f3f 0x24b23dec8450df9 0x1d6c37e47bf8b4e 0x1f1e4b886fc8eb7) (w 0x1bf23ecc5a71241 0x253437e46a78d4e 0x1fa64fd86fc8fbb 0x1bf23feca230df9)) (q (w 0x169c4ff437186e2 0x200e2d38a108fff 0x1bf2404c5a7128d 0x17c437e47b98f72) (w 0x203655e86fc8be3 0x17aa407cabb0df9 0x169c55b45eb8b4e 0x206e56286fc9023))) (q (q (w 0x1bf201cc0390df9 0x24dc37e47898f12 0x208655786fc903f 0x26ca411c5a71465) (w 0x169c56b48278b4e 0x20b64fa86fc9057 0x1bf2419cae10df9 0x1c3c37e483b95d2)) (q (w 0x20a62d388288e1f 0x1bf241ec9ef0df9 0x2c9437e48439106 0x196e32d86fc908b) (w 0x1bf2423cb410df9 0x2c6c37e4849930a 0x6762d3819c9097 0x1bf23c1c7830df9)))) (q (q (q (w 0x169c4aa484d9736 0x21662d38a8290ab 0x1bf242dc5a71695 0x112437e485f97ca) (w 0x133e2d384ce8893 0x229208fc5a7023d 0x1d3c37e48618b4e 0x3de07b86fc8e9f)) (q (w 0x1bf2016c02d0df9 0x43437e477b8ef6 0x1a1634286fc821b 0x28fa431cb990df9) (w 0x20fc37e48698b4e 0x3662d380d8907f 0x1bf2204c5a70811 0x1eec37e44898912))) (q (q (w 0x21ae4c086fc8f77 0x1bf22b9c5730df9 0x169c06f416782ce 0x6660cc86fc81bf) (w 0xe3a14ac2950df9 0x169c0aa438f8b4e 0x21b62d3891482ab 0x1bf2439c5a71351)) (q (w 0x14c437e4427884e 0x1b3e2d386ce8a63 0x1bf2129c2530df9 0x169c1694027804e) (w 0x21f64d086fc85a7 0x1bf235cc5a70d71 0x2d8c37e46498c92 0x1b0636086fc9107)))))))) (q (q (q (q (q (q (q (w 0x1bf2314c6290df9 0x1c7437e41cf839e 0x96612c86fc8e3b 0x1bf235bc6b70df9) (w 0xf9437e472b8e56 0x13be27786fc87cb 0x1d5a3bcc7790df9 0x35c37e47578b4e)) (q (w 0x134626886fc81af 0x2f9a27fc4ff0df9 0x169c04f48858b4e 0x1cbe39786fc813f) (w 0x1bf204cc0990df9 0x82437e473b8e76 0x118e2d384628413 0x1bf22d3c5e30df9))) (q (q (w 0x4f437e45df8bbe 0x178e0a987ca827b 0xc9237ec4010fa9 0x115c30747cb8556) (w 0x222627385448c1f 0x1bdc37c87c514e9 0x279c089813a9117 0x223e28a8a92911b)) (q (w 0x1c120aec15d0a59 0x14b638c87171792 0x18d2382c3d5163d 0x1a842ec45798af2) (w 0x224e11d82749123 0x1da44ec9d91329 0x10cc1b748a181c2 0x26c2e0436f8666)))) (q (q (q (w 0x22960f483168867 0x12da453c2790595 0x1afc24b83270436 0x27ac26f845d0dd2) (w 0x89c4f586bc896f 0x221a35ec4c5041e 0x19e35f806707a2 0xf6c2d285131755)) (q (w 0x1bcc381874300ce 0x19e2bb85830b0a 0xb341e38b750a01 0x1bb40b684a5067e) (w 0x1b8a381c5770b0a 0x19c22e870311a2 0x129437986bd0b06 0x15a2033c7af098a))) (q (q (w 0x27ac08480090a0a 0x83c11387db05d2 0x25c2d287c9105a 0x20f441d880f06ee) (w 0x293c03384011596 0x56c0af82850f5e 0x19e26084c50aee 0x15a641680f7093d)) (q (w 0x1bcc22e82ad0c01 0x1c8c03586368d7b 0x1c943938149064a 0x1d0c356871f0fca) (w 0x1af414286e90e96 0x10042c286ed0de6 0x2ab42c08a4f0ad2 0x2db43d085c705de))))) (q (q (q (q (w 0x15dc0338631050a 0x27042d240678b06 0x13040f488c90a5e 0x19c32485db04e2) (w 0xa8c3b040678aee 0x16943ed81eb0c22 0x56c0af84e1078e 0xee434341eb8a5e)) (q (w 0xee629785770b4a 0x15dc25281eb0f5d 0x25aa0f5c4a50a4a 0x27ac0f543db87b6) (w 0x15dc3d7852f07b6 0xf7c4f641eb898a 0x8ec40285b301e2 0x14bc2c286ed0a5a))) (q (q (w 0x16042e382850a26 0x18c417787a10b06 0x19c0f58b6d0aee 0xc9c597831a8a5b) (w 0x85419345698476 0x27ac37685690d6a 0x14b42d287950b0a 0xbbc0f485e50b02)) (q (w 0x18c45568b6d0f42 0x7ae033857703d6 0x1b7430581490649 0x1fac1c1873c8a5b) (w 0x14b411d82d5165e 0xa142c285810dda 0x17ac189830d05de 0x1bfa033c06703d6)))) (q (q (q (w 0x160c03341eb855a 0x1c7c389860080cf 0x2bc1c1c28d0476 0xa140af82cb01d2) (w 0x14b60a0814f02b6 0x17ac3cf83130821 0x19c198c3310aee 0xf6411388f68ad3)) (q (w 0x17b419a863513d6 0x1ab62bb815b02be 0x16ca35ac1490dd1 0x1c4c21d85b38476) (w 0x18d435a86010706 0x14b42b486ad086a 0x28aa1c1c6f30aee 0xe0c2e385770c6a))) (q (q (w 0x17aa198c0670662 0x7a42f543838626 0x11fc19a836d0b4a 0x1e842bb875f0856) (w 0xcc60af83310eaa 0x10ae0af830d1045 0x28aa198c5770662 0x1945b444358626)) (q (w 0x1bcc5e686fe88ff 0x14b62bb862d0b8e 0x64216803311ed 0x50a00cc1e902b6) (w 0x1de42e0809706de 0x1e542f0862b084a 0xc4c16589eb0032 0xa14198852d061a)))))) (q (q (q (q (q (w 0x5042bb815b02be 0x17ac01686308033 0x19c00c84350aee 0xb2e27585488033) (w 0x6614285f50031 0x2ab2198c52f07b5 0xdbe2bb833111b2 0x6600c8a2b02a2)) (q (w 0x2ab400c83b911b1 0xf1c25284e08773 0x149455680190772 0xee600c8aad094a) (w 0x262c2d243838706 0xab42ff86870a26 0x171c31884a50032 0x10b62bb83130c5a))) (q (q (w 0xb42898bab0de5 0x1cdc18243db87b6 0x1f4410a821b054a 0x2d941ed86b30d7e) (w 0x1bb4216874b0e86 0x74c14286130b0a 0xee408a801900ce 0x15dc1c186310e56)) (q (w 0x86e2c085830626 0x20121c1ca0b0de1 0x18242ec43b985ea 0x195432386a10d2e) (w 0xe521edc2a50552 0x16143768aa503f6 0xc941778631094a 0x1c6438a83db0652)))) (q (q (q (w 0x15dc0e986130b1e 0x2d22216c0670032 0x1bb40b684358426 0x74c2c783290b0a) (w 0x171c2d8823307b6 0x163c216830d0c5a 0x642bb81d30c26 0x18142658a7e885b)) (q (w 0x1bcc100831b0a5e 0x5b4169859d035a 0x12942e385e50dda 0xc34318862d0b0a) (w 0x10b427387350e66 0x16042f98577050a 0xbbc192431b80ce 0x15dc2f5842b0c16))) (q (q (w 0x10ac18d86f68857 0x1b8a18dc019050a 0xf6a1dccbfb0772 0xab40798581143a) (w 0x163c17a869f100a 0xee400c81d30c26 0x10ae033821b0636 0x14a2216c4e70dc9)) (q (w 0x15dc31685c70b02 0xab421683da8997 0x132c17783250b02 0xc6c11d83b90856) (w 0x640e986130b1e 0x1ce218dc0670436 0x160c18d40f381e6 0x3ce07986e88637))))) (q (q (q (q (w 0x293c26f84570e5d 0x192425285db0773 0xf6c5b780f287b7 0x86c00c8067050a) (w 0xc92079c2cf0636 0x1bb42c083dd0fce 0x3ce07980190b0a 0x12942ed82cf0771)) (q (w 0x6414280f30c92 0x83c19340f38636 0x1ef429c84cd0eca 0x182c19243b98822) (w 0x160c52783b916da 0x64033815b050a 0x3ce079831b0436 0xee601684b70de5))) (q (q (w 0x3cc138830d07b5 0xc6c00c8577050a 0x12940e983b88033 0x23dc113820f0726) (w 0x18b421884cd0756 0x18c4033841102b6 0x6417782710436 0x26d200cc31b0aee)) (q (w 0x2a143798457015e 0x9f42d3868d127a 0x19e18880330282 0xf7c1f482510b81) (w 0x19c2b6862307da 0x1bcc26286f5094a 0x54446c80330d5e 0x19e264814f0282)))) (q (q (q (w 0x3ce113806100fd 0x584114850d00f9 0x1e54019806701e6 0x5040a8814f11b2) (w 0x28ac2638007000a 0xa3c1a48ba480cf 0x168c1b98025019a 0x235a012c27d015e)) (q (w 0x19e434986a30bae 0xfa41f0808b065a 0x98416683ed0792 0x184c11288dd0dda) (w 0x5441a986f50b1e 0x11dc379858108ae 0x2304353408b829e 0x169427886f70c46))) (q (q (w 0xdb4379808b0b06 0x129422b858108ee 0x3cc22584c50dea 0x132419a814f0066) (w 0x28ac0a884c70f2a 0x74038408b8282 0x1f4097805b14b2 0x17d4012401d80fe)) (q (w 0x2d4413d893d0dde 0x7411288dd0dda 0xcc07987f90116 0x5040a8814f0f2a) (w 0x131c264833500ce 0x3c409a401d9456 0x19e0a486e2804b 0xddc07b80970e1d))))))) (q (q (q (q (q (q (w 0x2f0c03d408b8fd2 0x129431940978a0e 0x3de0ec81c0819b 0x1382097c0c70ead) (w 0x1294329421b8e0a 0x9f64a5870084a3 0x4da18dc78b0e35 0x49a025c04b00aa)) (q (w 0x2ffc3ac405582a6 0x5040258a2a824f 0x1bec2fa878a8097 0xdb6207802c865b) (w 0x1f621b9c3330986 0x48a199c333070a 0x108458141238442 0x153c40b8325064e))) (q (q (w 0xee64568324870b 0x35a1edc0b50885 0x1f021f0c457094a 0x8c1154117822e) (w 0x232a011c15f057a 0x104617b894b0b8a 0x273a215c4c51455 0x2504238442d83ae)) (q (w 0x2512218c5db01ae 0x8c2aa44b79236 0x131e269837c8047 0xc92218c02d0861) (w 0x67c0d280750296 0x206c0b082a3057e 0xc1c18587ab04a6 0x1e24177811b0242)))) (q (q (q (w 0x4861108a5a8237 0x52e27e84510b69 0x2dc20d2c3c909c1 0x292110c1cd038e) (w 0x107c36140a587f6 0x1b0c33a887887f7 0xc7c10d441f894a 0x85c10988da8437)) (q (w 0x1a431b41df83be 0x19cc37f445180d6 0xf9c1ab8a448997 0x92458444cd89aa) (w 0x5845598a5289ab 0xc940c8851c8a0f 0x1a5c291450d864e 0x148e05e8aca8a3b))) (q (q (w 0x14961e3820f00fd 0xcd2294c4e70e8d 0x24ec24f833307fe 0x1407e89028667) (w 0x2f422743ff800e 0x14be20280a08a5b 0x28f208dc11b107d 0x197c380436d86da)) (q (w 0x100424f45398db2 0x22e12c808a893f 0xc9212cc02b0751 0xa5414d45558546) (w 0x18fa14ac2551036 0xc9c1948301056e 0xdfc0dd456993aa 0xb5402182d68377))))) (q (q (q (q (w 0x88c05389b086ff 0xb1c23d80ee8adb 0x53c0a0809681df 0x1e540a88a591456) (w 0xc7416a409782a2 0x2222163c23b15ba 0x135c1eb45858082 0x45e181811687af)) (q (w 0x1c32181c33f0789 0x1e8c361446b88d6 0x19d420f87f689af 0x16761af846e883f) (w 0xa8c22b851314f5 0xca458b859f0f22 0x9a41af824e8b4f 0x93e1938329162e))) (q (q (w 0xf241e0839709c1 0x304015827a872f 0x25e11280968b83 0x113a2e2c0c110e1) (w 0x10ca056c0ad04fe 0x192c05c427f880a 0xebc03a40b98002 0x9643b6440580fa)) (q (w 0x5043bd814f02a2 0x53a12cc73b101a 0x203412c893b08ee 0x141449d42599456) (w 0x21ea219c14f1456 0x233c24d83b50ab2 0x136c15d81608bc3 0x178437d85810452)))) (q (q (q (w 0x8400f80c110d2 0x233c24d83b503da 0x1bc376810504b2 0x10cc03b8065041e) (w 0x28ac3b6806300fe 0x5440a7802b0282 0x9642d189c884b3 0x10cc467849b076a)) (q (w 0x18c03b807f08f2 0xac0a08a2b0eda 0x1bea12cc151029e 0x8a44c68375144e) (w 0x4ec05381e902c2 0x1fc03282590bc6 0x11dc3b6806300ee 0xac51584330282))) (q (q (w 0x4ea12cc14f02a2 0x1f5a219c07f1292 0x18419a81610696 0xf8c03b434b80c6) (w 0x39c07680a90696 0x30401582590b82 0x5040a78a2b02a2 0x5440a084fa84b3)) (q (w 0x2a41a5449b829e 0xac2e080ed01ce 0x126c0a780c102a2 0xac056434b8282) (w 0xd2c0a189eb0182 0x4fa056c0050282 0x29c15d85c5114e 0x304079822902c2)))))) (q (q (q (q (q (w 0x504015807f08f2 0x544515876d00c6 0x44c2194143815a 0x140018253053e) (w 0x1bc03f822d003e 0x28ac031814100ee 0x22ec378422d82a2 0xed40f6857d0f1e)) (q (w 0x144437c83910b6e 0x1bbc23f86f70b0e 0xdcc0a189c9045a 0x1400188cf023e) (w 0x19423c80c104b2 0x1fc1078021003e 0xac03b806f0dda 0x28ac3b680630282))) (q (q (w 0x1be0a780ad02a2 0x2b60a8802b029d 0x20342dd82e51119 0x207437c838f0aae) (w 0xf1c00186310e02 0xeb41d783a910ee 0x5840f487db041e 0x10142e080ed033e)) (q (w 0x1bec1f18505066a 0x30407380a90f2a 0x1bc515814f015a 0xcd41b9814102a2) (w 0x2a4002850510ee 0x2b40a080c101ce 0x1dfa073ca2b029e 0xd3420286f7041e)))) (q (q (q (w 0x2b41e381410042 0x1bec3b684790dfe 0x53c07384730f2a 0x53a010c06f02a2) (w 0xc842cf411f8f4e 0xf1c0a1c5150fe6 0x1bec23c86ff08ae 0x53c07384730f2a)) (q (w 0x150a116c06f02a2 0x14ec28884e51082 0xc5c202815b003e 0x1be4053855b114a) (w 0x5040898587026e 0x11e41b48a2b015a 0x11cc3ca86fb075e 0x1bdc001870102a2))) (q (q (w 0x1d7c1d6862b045a 0x1db4010800500de 0x2b6a010c14f01ce 0x1bdc010877b046e) (w 0x1d7c3158701045a 0xeb43be84790dfe 0x11cc3ca86fb0eda 0x1bc0a8814f01ce)) (q (w 0x144c2fe402185de 0x115c0be8511015b 0x53c07384790dfe 0x1bdc1a684550b6e) (w 0x17b418981610ede 0x842e38281106e 0x1bfc22b80c11456 0x11cc3ca86fb08f2))))) (q (q (q (q (w 0x1bc0a8814f01ce 0x1be421186ec8043 0x50c37b85870b16 0x11e437f8457078e) (w 0x11cc0a887950df6 0xc3c380806f01ce 0x865158021029e 0x161c37c837b0919)) (q (w 0x1bdc1a6845507be 0xf1c55f86f50286 0x11e437f84570182 0x11cc3ca86fb0efa) (w 0x5043af802102a2 0x28ac037876d075e 0x182a060c14f01ce 0x60c1ef86ef0b66))) (q (q (w 0x144c1a68869023e 0x17240a185fd0dee 0x1d543198701109e 0x29c060888d0ef6) (w 0xeb437d8021027e 0x1bfc3ca877d075e 0x1d7c23c84730eda 0x28ac0a880e708ae)) (q (w 0xc03783c7029e 0x28ac34480218282 0x30656d86f680df 0x1941078b690f1e) (w 0x25c03b807f0dda 0x2402d81410f2a 0x53c0198a2b0042 0x1b34060409782a2)))) (q (q (q (w 0x1b1402c40c196d2 0x16c10b80c100ca 0x15b2060c1511456 0x6b43e982d505de) (w 0x1bec06086ed0cc6 0x1bc40a0823b012e 0x28ac010800900b6 0x25e0a8814f0066)) (q (w 0xd2416180f30125 0x114c076879d02c2 0x1bbc06182bb12c2 0x1db425f8141012e) (w 0x53c49d80330986 0x40c037862902a2 0x25e51580210012 0x28c49d876d01d5))) (q (q (w 0x1bc2618097017a 0x1be0a88a2b029e 0x100c07f842f0e01 0x285438040979456) (w 0x1bc04b80090206 0x1632037ca2b0042 0xd84111819710d2 0x1dc03a879506d6)) (q (w 0x2e1419a81610066 0xe1c24f80a70152 0x12c081838b00a2 0x1c0400484c500b6) (w 0x53c0108141012e 0x25e03781511456 0x15409d80a71149 0xd8455880c180b6))))))))) (q (q (q (q (q (q (q (q (w 0xcd4019807700ea 0x1441c38b910eda 0x28ac0a7814100b6 0x1aba073c61302a2) (w 0x3fe261893b0066 0x3fc09c8273021d 0x2405184030142 0x53c010814101ce)) (q (w 0x1ea430981511456 0x84515806f012e 0xf0c292820480df 0x201418e8adc812f) (w 0xcdc5228ada8143 0x841a886f5078e 0x159a073c06f06c2 0x18041e685d30ba2))) (q (q (w 0x11e437f8457055a 0x22da07fc2f7029e 0x1bd42c386f9144a 0x1bec0a186f707be) (w 0x53c23c86ff08ae 0xab43fa8600821f 0x11e401080928227 0x23cc4b2411f829e)) (q (w 0x44c377811f0c62 0x28ac1e38455021e 0x1d7c23c86ff08ae 0xeb423981510f2a) (w 0x2aa087c14f0eda 0xbbc0268323041e 0x1bbc0238137055a 0x37406180bd01aa)))) (q (q (q (w 0x28ac0378141021e 0x1d7c23c86ff01ce 0x3560a7876d075e 0x282087c3f90899) (w 0x113405784250352 0x2a4087814108a6 0x23bc37787950227 0x544515805b029e)) (q (w 0x50e10686ec823f 0x14c191861f041e 0x11c09b82ef009a 0xbcc0b5883482fb) (w 0x167c19186ed031e 0x63e01d820f0446 0x1bb437c85870e91 0x1d4032806d14ce))) (q (q (w 0x5f405380d1031e 0x1bc40a781410df6 0x544515805b0dea 0xab41478163051a) (w 0xf1c37780af0dfe 0x1cc578893c82fb 0x2b6c0c340738446 0x14c249820d06f6)) (q (w 0xc4068813701e2 0x504036807300ea 0x544515805b029e 0x159420e859c80a7) (w 0x19bc10b859f09ba 0x1bb437d8a2511f2 0x35c38082f700a6 0xf1c21c817d0be6))))) (q (q (q (q (w 0x53c47780cf0dea 0x1bc40108009023e 0xdb43d283df08a6 0x1bc07380d5089a) (w 0x84004805b0226 0x1bbc37881511456 0x53c07380d511de 0x14c05e845280a7)) (q (w 0x14e0a780e701aa 0x1bbc06181f312b1 0x2ae40108589055a 0x1bfc2e486f7029e) (w 0x172417b861c80e7 0x3562c086fa80eb 0x19ba039c70100e6 0x139c03c85b105a2))) (q (q (w 0x1cc37f85c90df2 0x1bc37a86f70e02 0x17344f940738de2 0x1bbc11d81690b62) (w 0x220419b833b11de 0x150c273855d0abe 0x1d22073c4e706f6 0x1be42c486ed079e)) (q (w 0x1bdc37f86f501ce 0x1bec037814f0de2 0x1e40db8a6e81cf 0x1bdc37a85810df2) (w 0x16fc111807a8227 0x1bb453c83b50622 0x1e42a181b70ab2 0x50437c84e706f6)))) (q (q (q (w 0x54403186f50de2 0x15c43cf411f9456 0x11dc3b688d9023e 0x1cc08980e708e6) (w 0x1bc51586f10dee 0x12a2039c14f00a6 0xc8453140e7817a 0x15642b786fb0fe6)) (q (w 0x44e37f8389076a 0xecc2fa820f0645 0x124c17780f1006a 0x44c37c837b091a) (w 0x840a084570eda 0x54402d86ff0dee 0x5845c280c08227 0x1dc13d819f009a))) (q (q (w 0xd441b380ed00fe 0x20641ef811308a6 0x1bd401680530282 0x39c004805b00de) (w 0x1cc5158021029e 0x2da4376411382a2 0x1dc107822300ca 0x16c05380d100fe)) (q (w 0xf7c512848e823f 0x37443a417d8dea 0xc4019896502fa 0x4fc078804d00ee) (w 0x30c377811f026e 0x1bdc004805b0226 0x14c010814102a2 0x39c037802d1456)))))) (q (q (q (q (q (w 0x1bba039c14f00e6 0x2bc06182a315ba 0x1abc19e88610c22 0x143c19780330f4a) (w 0x28ac010802d01a6 0x5040a7847902a2 0x37c53f87a281a7 0x30c3778add0546)) (q (w 0x11e40108861015e 0x2064075840881bf 0x37c05e80a30f9a 0x11e40a88a2b0042) (w 0x2745c640df829e 0x28c3e6844f066a 0x37c3784113817a 0x1ea06fc06f00e6))) (q (q (w 0x11c02a88a5009a 0x47c377417d80b6 0x30208fc1410186 0x61e03f8077009a) (w 0x47c229835106ce 0x39c004805b02fa 0x34c06f80d70bbe 0x544515806f0042)) (q (w 0x53c23c86f70de2 0x1ce039814100a6 0x1be2069c05b030d 0x5840f288b71052) (w 0xf7c04e813504f2 0x72c22780e90062 0x1bd405180bd0282 0x2b42d240df80de)))) (q (q (q (w 0x3fc37d822508ae 0x1c042e48a010dde 0xbdc3f640ad8dfe 0x37c23c86ff01cf) (w 0x18c1d883a5005a 0x236419a86f10e02 0x37e25287cd00de 0xfca07fc47701d5)) (q (w 0x12442498543082e 0xe441bd83b50ab2 0x1c27b84ef0df2 0x47e37a80f10102) (w 0x1c438085750341 0x2014377811100ea 0x840a0855903e2 0xdd41df407185de))) (q (q (w 0xcdc08f8071076a 0x1bc437a86ff08aa 0x11e4078809d0136 0x18c0898137027e) (w 0x10e407f833501be 0x1c029806f0282 0x28c03987cd017a 0x6fa038ca2b02a2)) (q (w 0x7642e78217043a 0x19bc40b859f145a 0x6ac377823b0ce2 0xbdc25288090a26) (w 0x1bfc2c186fb0ac2 0x1bd437882f70fda 0x8403880090076 0x1efc46c8701094a))))) (q (q (q (q (w 0x28ac039806f005a 0x2761618bea8137 0x4fc22780a9081d 0x201405082ef015e) (w 0x34422740a18282 0x2a44b2840f01a6 0x28407880550276 0x5044d5809d0dde)) (q (w 0x16c378805300de 0x28ac01080710012 0x156039809b02a2 0x2b7407a80130171) (w 0x8ec15680a10f2e 0x1bc406784390dde 0x1c4004805b0076 0x26c0a88a2b0042))) (q (q (w 0x5f2009c06f0dea 0x3a4023827912ca 0x2584227840f0152 0x14c03781410186) (w 0x1c400481511456 0x1bfa01dc09b0042 0x4e01d80550026 0x1bb201dc437021d)) (q (w 0x15ec02ac807044a 0xec19a83b50ab2 0xdec140827901d2 0x7a437c896502c2) (w 0x1ec2c380310066 0x12c023804d00ee 0x1bc40298141026e 0x16c039806f0dea)))) (q (q (q (w 0x28ac01080710012 0x4e009809b02a2 0x161c01dc78f0df1 0x83c11180650dda) (w 0x504068807f00ee 0x16c03986f100a6 0x54401080710012 0x11e5158013014e)) (q (w 0xc403f819f01d9 0x7c421f807a813b 0x2744b28161114a 0x11c2298349066a) (w 0x16c03980530282 0x54401080710012 0x4c05480a70136 0x7b453c40479456))) (q (q (w 0xc40198161066a 0x17bc026807700f6 0x4c05380a9008e 0x544004805b0136) (w 0x1bc01081411456 0x2282009c07100a6 0x5042f7813f009a 0xb2023c1511456)) (q (w 0x129446c870101ce 0x1bc423b8053008e 0x16c23c86ff00de 0x28ac01080710012) (w 0x462023c01302a2 0x26e51584a511b2 0x3042ac85711789 0x50404d83b50766))))))) (q (q (q (q (q (q (w 0x544515805b0de2 0x1be4107878e8137 0x26c01685870766 0x144036804d0dda) (w 0x1bc4039805300ca 0x11dc19a806f0dea 0x2423c86ff08e6 0x544515802100e2)) (q (w 0x13602382ef0026 0xdec2ac80550af9 0x161c02586f9076a 0x28ac02d86f5005a) (w 0x156403a405582a2 0x16c02583b480db 0x1bb2025c1511456 0x266409280ad0136))) (q (q (w 0x1c0402a806d0096 0x38407181e912ca 0x1dc03d803101ba 0xe4c02382ef009a) (w 0x2419a86ff00b6 0x28ac0a886f10dea 0x4c239847708f2 0x1bc010814100e2)) (q (w 0x4e0a7807300a6 0xcc41d80511741 0x2094291893b0012 0x414200849f0d92) (w 0x28ac0a780210282 0x4ea023c01302a2 0x40402d804b805a 0x14ba026c0130282)))) (q (q (q (w 0x2434c80fd0146 0x28ac0a780130042 0x14c080839e80a7 0x2da202ac0131456) (w 0x19437b816d127e 0x198c02c85870dda 0x1b60a88a2b00b6 0x1dc1b0899b0899)) (q (w 0xe24028876d066a 0x154117806d06ea 0xc1c38081610062 0x504026830f0616) (w 0x16c02386f5029e 0x1e3437781cd02a2 0x4c51580530202 0x2a4016805e809b))) (q (q (w 0x4c023814f009a 0x1bda026ca2b00a6 0xcd45b485bd0692 0xed410781a30eda) (w 0x46c377814100fe 0x2a403286630dda 0xc1c0b0803100be 0x16401685ef0616)) (q (w 0x14c02d8101008e 0x5440a780131456 0x1541e3842280ab 0x13437c86fb0afa) (w 0x1c0418586630dda 0x11c01685ef061e 0x544029805b0202 0x1fa02aca2b0026))))) (q (q (q (q (w 0xc402a87950452 0xc2c18380a902c2 0x50401685ef00be 0x4c0808047029e) (w 0x544515805300b6 0x29c183813480ab 0x289440b870080b3 0xb42f782ef061e)) (q (w 0xc43e982290df6 0x1be402381c502c2 0x54402d8059009a 0x53c51580530202) (w 0x1da02fc1410026 0x12a036c031071a 0x14403681610616 0x13402c805f00aa))) (q (q (w 0x11c029810100b6 0x28ac0a780130282 0x4045c1404782a2 0x18418581770012) (w 0x53c00980210282 0x4a025c1511456 0x8a4285404d85d2 0x1bd42ac868280a3)) (q (w 0x8dc37c808f02aa 0x1db437f80510df6 0x11c0a0847708f2 0x12c0b080310202) (w 0x1c041778151029e 0x1465158013061e 0x404003886d008d 0x2582003c0131456)))) (q (q (q (w 0x58400380538186 0x5040a781510096 0x40402c804d00a2 0x504009814f1456) (w 0x1bdc0f787be800f 0x80440e816d0e02 0x5041b480530dde 0x544515814f0026)) (q (w 0xa4a023c3c7008e 0xcd41d585ef061e 0xd8c37d80a9008e 0x83c114819f078e) (w 0x1f4c37686f900ee 0x7240e68057009e 0x5840188007035a 0x4c0a0810100b2))) (q (q (w 0x12c0a88a2b029e 0x1a340cf8364800f 0x16409b81610062 0x2407e80bd0146) (w 0x4c0108141000e 0x12c0a88a2b029e 0x58412680a4800f 0x28c0758031066a)) (q (w 0x1db435780fd017a 0x1c02d80630012 0x53c51581510096 0x1e00980210282) (w 0xa3a009c4a50fd9 0x2c5c36840218556 0x1c30887a308ae 0x15c43c940318546)))))) (q (q (q (q (q (w 0x13640ed8620808f 0x19e42cc859b02b2 0x12e2e8892b1396 0x12c1ea86150599) (w 0x180c15782a70bfa 0xa1c16a404b88ba 0x114431f8723035e 0xaa4152831d0592)) (q (w 0xd54271404d8642 0x12d458084970886 0x175c133828c80a3 0x2dba029c6790d46) (w 0x4453e405585de 0x1142a4400f801e 0x70c37640118086 0x16627288148087))) (q (q (w 0x2d6c148822f094d 0x1a5426f405f82da 0x1be179832680db 0x1bda038c3fd10f9) (w 0xfd2039c6f314e6 0x23d425883cb1026 0x1bea03ac4df09c6 0x1de37f85f50b2e)) (q (w 0x15a203dc3d509c5 0xbdc1c2407f93ae 0x12e28a804a8137 0x143204ec5610a71) (w 0x191427640a18422 0x28605088ca814b 0x2a61e7824f0b3d 0x2b61e484b509c1)))) (q (q (q (w 0x191c05cc1450d95 0x26b205ec0ad0562 0x1860a98061176a 0x2652037c06f0151) (w 0x22054c4b305f6 0x13143ee80c184ae 0x4bc01a40d18802 0x19e425981a481a7)) (q (w 0x37617d81590c8e 0x240206fc7870dd9 0x2c5c3298b0508ca 0x8fc50240e1879e) (w 0x34e06986ec81c7 0x39e0d985630a89 0xb442a28b450a91 0x191c34e86a50bb2))) (q (q (w 0x2a4a074c2f105e6 0xca407481930316 0xe72075c4e7064a 0x31c01a40ed83c2) (w 0x191c3528b4281eb 0x115c25286c081fb 0xc9a07fcb170ca6 0xe6c48041018602)) (q (w 0x1184379410f8656 0x8741944111800e 0x31425441138552 0x11c23880d6818b) (w 0x23e081808e808f 0x30208cc3f71129 0x3fc22b84a5101a 0x47e2008b170ca6))))) (q (q (q (q (w 0x10042ed87c70939 0x176c3e38494824b 0xf7c45e412f8802 0x18aa09ac875105e) (w 0x171c1ef88ab12de 0x225a09bc5b10b6a 0xcdc434413b8bba 0xf4c08784e0827f)) (q (w 0x1ee234807a821f 0x12e003804b0de5 0x51611a82f9165d 0x139c0b680410fdd) (w 0x1060db86f71116 0xf3c329833f0cfd 0x132a0aac45b08b2 0x100c29641778ac2))) (q (q (w 0x116c007809482fb 0xf7c24a86f30f6e 0xe842d885b50b8e 0x194c3e284570376) (w 0x1bdc37d823b162e 0x19641a340958de2 0x61e37a826b099a 0x2d402fc05f0889)) (q (w 0x2d6c3928727014a 0x62e29e816d067e 0x1dec068817d0215 0x1c7425286f3093e) (w 0x138433984570cea 0x1382068c6ff162e 0xb2a085cb1707c2 0x2bec1db833f0d1e)))) (q (q (q (w 0x19cc22e831500ea 0x21bc03a418f960a 0x65e2b084e280eb 0x67e3dc825b0911) (w 0x8ec56e80af0295 0x2f543f741a18f8a 0x6962ac89628347 0x1bb20bfc17f0dd9)) (q (w 0x7dc4ac41a98392 0x6ce3ff86ec8357 0x1bb20dfc1f71005 0x28d437641c394ba) (w 0x72652486ec838b 0x21620e5c1f710fd 0x7dc24c41db83ee 0x7b641886ec83c3))) (q (q (w 0x1a2a0f8c1f710cd 0x7dc33e41f383ee 0x89616d86ec841b 0x1b1a114c1f70f61) (w 0x7dc0f1422d83ee 0x55e0ab86ec83c7 0x1bb20e7c1f7039d 0x7d4376423594b2)) (q (w 0x88e11186ec83eb 0x1bb20fbc1f70ec5 0x1d3c37642098412 0x6060c086ec847f) (w 0x1bb2126c7b50dd9 0x39437641238246 0x48609086ec81cb 0x1c02127c0070de5)))))))) (q (q (q (q (q (q (w 0x9bc0ac404b8096 0x2dbc08786790432 0x11a419481130bfe 0x1dd43f9824f08ca) (w 0x17d430986fb0a2a 0x14f437f86f7050a 0x12c192410f8b02 0x354378870105ee)) (q (w 0x1bfc37b85f5021e 0xbc407e404b850a 0x1fc4192821d0432 0x55437940fd855a) (w 0x1c9c026410f81fe 0x18344978a7e809b 0x177c44141558c22 0x4bc016421990c6))) (q (q (w 0x3c42504047808e 0x1c9c05a89fc825f 0x10b212bc16d0522 0x1c5c5b48785007e) (w 0xbcc12b84e884b3 0x1e2c13482590476 0x95e10b8aed0226 0xbbc15183e51089)) (q (w 0x166a12dcaed0f16 0xc4289859f01da 0xc613482170c26 0x1e2c01882570de5) (w 0x17cc5068aed0226 0x11e40aa40318c26 0x1c9c05a863681db 0xaac36880ed0de6)))) (q (q (q (w 0xa4439187250546 0x1c6c0ee846b1416 0xc614280310e7e 0x96c177857104e1) (w 0x68c39f415595da 0x11c37981550347 0xa14018816f09ca 0xc602586bb0a7a)) (q (w 0x11e37b816d0705 0x75c0e080850cc9 0xa2c147803f001a 0x5b45b487851416) (w 0xbc40b284e8801b 0x1c5c11d82f31416 0x55610b861f001a 0x6be16a81af09d1))) (q (q (w 0x7063dd847b029d 0x3610b800d0c3d 0x6b447c81a51135 0x69610b84f30f0a) (w 0xc7415482a5035d 0x69438b823b02aa 0x184c02585f30a7a 0x1345054155849e)) (q (w 0xa140aa871b03ba 0x556018824f0d76 0x23620d2cb5b049d 0x156410c879308fa) (w 0x69403388f9029e 0x12c142816f09ca 0x5540b784e50346 0xa1435d8031049e))))) (q (q (q (q (w 0xa9412c40318096 0xc6c10b8aed0226 0x1044380404b8e36 0x19e37880310a7a) (w 0x55637d8b270e01 0x14f4033804b0062 0x11c0b6804c8097 0x12c12786f70de2)) (q (w 0x43c58b40478d76 0x121429e87450ea6 0x3fc02886f28097 0xa2437d89950ed2) (w 0x252c0c882a50da6 0x14f402582f71196 0x1bc40238031029a 0x12c0aa86f08097))) (q (q (w 0x62c37840318062 0xc412780470dee 0x21414740318d76 0x11ec09d8b8e808f) (w 0x1c8408c83348097 0x1604018404d88e2 0x3ec000864e8063 0xb5c1bf80b3016a)) (q (w 0x117403b4051851a 0x161c01840678dfe 0x2d40b582908063 0x19ec1ab88fc81f7) (w 0x58c09f40ff8d02 0x115c28a81a0821f 0x19c03b86fb0de6 0x1bfc37b86f10bea)))) (q (q (q (w 0x1be208cc031050a 0x25608c8031012a 0x14208cc47902f9 0x1bec17b85ab0642) (w 0x16c45dd85c90b9e 0x4fe127823b09ce 0x4fc380842b026d 0x8ec08a8bbb0dea)) (q (w 0x1bdc3788a2b09ce 0xc404a824f0df2 0x1d2c070873c812b 0x14a439f40e18e8e) (w 0x16542a98632826f 0xfc49a83c1094a 0xfbc2e383430022 0x1e42da85b10832))) (q (q (w 0x150c2ae855f0ab2 0x8f4448413f86f6 0x2520aac7e10caa 0xd7c580416b828e) (w 0x13dc10b806e82df 0x2540b5832d0be6 0x1be37d86f1050a 0x4e421480a30819)) (q (w 0x1f7a04ac4c50f86 0xbc417980b302ca 0x2cbc01e82c70336 0x1be401d81b71126) (w 0x93c018823b01f6 0x5ac37886fb042e 0x179c0cf403b80de 0xec01882850f72)))))) (q (q (q (q (q (w 0x23e2037c381007b 0xbbc13880a38ab2 0x267426f40fb95da 0xf541e982a91712) (w 0x85c40e878b15da 0x15fa09cc55b173a 0xbbc309830503a6 0x5f61e9861a82d7)) (q (w 0x2364264852b0381 0x176c5d98965108a 0x1bfc28a80fc8317 0xec30986f10dee) (w 0x108435540fd8df6 0x1bfc2fa87748323 0xa140cfc24f0dee 0x1bea07ec6fb01fa))) (q (q (w 0x3440c3419f833e 0xbc419485610436 0x17d437f807b08ca 0x19c37c807716ee) (w 0x3f427b86f10062 0x1de37d803b050a 0xb32068c14701f9 0x175c53a84210b22)) (q (w 0x195432b86a109d6 0x180417882f30c7e 0x2eb422e861f0a42 0x93c14286ff0bea) (w 0x151c1bc84ba830f 0x11420d0c1b7169a 0x14c334878f0166 0x10840d0855d0b26)))) (q (q (q (w 0x235430186010a3e 0x61c068405388ba 0x3f427b86130de2 0xc403b86f90076) (w 0x1be03780778df6 0x802068c0fb0df5 0x8c40ef8323050e 0xe6413882ef165e)) (q (w 0x6dc2a48a750ab2 0xf4272806f0df2 0xec018861300ee 0x7ac13e403d8de2) (w 0x67a037c03d0de2 0x51c03bc06f050a 0x85c396805281f7 0x5240f5824f0dfe))) (q (q (w 0x1bc401886f901f6 0xf6a029c06f0076 0x16e4008864306b2 0xf744ed82390d22) (w 0x2eb430082110426 0x1cb417b8a1b145a 0x14c3a987510e52 0x7ac0db824f000e)) (q (w 0x1bc37c807709ee 0x3ec018803d0de2 0x14e01e87008023 0x12d42ca80ff09c5) (w 0x265404d84b10956 0x232c2f987690baa 0xec19282a50df6 0x1bc402982f70022))))) (q (q (q (w 0x1754118805080a7 0x1364255881d0642 0xbdc0a4855b102e 0x1be438086fb049e) (w 0x1bc401e80110be6 0x4602980310076 0x1c0437d809b0df1 0xf653780108077)) (q (w 0x1bc430985830081 0xf401880110df2 0x54c032807c8083 0x1bdc33a8033095a) (w 0x160c0368b650f2a 0xbbc10780410e56 0xc9419486b10db2 0xa142fa8b550d3e))) (q (q (w 0x1be437881b70dfe 0xce0188011007a 0xf741ba812f04d5 0x18bc2ac82ef0a8e) (w 0x117430085c70c56 0x17d4019824f003a 0x1bc40db86ff050a 0xc4008803d0df2)) (q (w 0x10622e806c8067 0x1e12028c9050a4d 0x10c2029c1b10422 0x643fc406f824a) (w 0xce019801100ef 0xa3c17e82130b41 0x1f619283290516 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1761313),(6,34760786755519436240117807),(7,517972787932028935),(8,16107651127),(9,995364245246730300),(12,139104395567159),(14,139104395960353),(16,30239120105494),(17,1121499123834781831),(18,6936696433976766726171),(19,896319142465953906),(20,59847953079089831810809991),(22,121510666362994),(23,65289410679054060817121415),(24,15772106807),(25,16980066359),(26,126456119214201),(27,128649035210778),(28,1099002566443196530),(29,76171182126785309744521248),(30,12482699310),(32,1139477232017145888),(33,102815948431406),(35,252231819125374995),(36,1121499123834839191),(37,9187564028380088311922),(38,623997044324469261068536479859),(40,36271907132028932963270696),(41,481941788668846125),(42,103911969447968),(44,128108339191878),(46,616559730283776518244101374091),(47,3800421130838347210774),(48,596753294007457792766359249038),(51,1117024661197742112),(54,1139477232084254752),(55,1139547611097391218),(56,1121520566727778418),(57,1035947775424880728),(58,4612199477169258807328),(59,139104932995127),(60,517972787932651562),(61,66528037380128),(62,2535583468316906537168282895826976),(63,14315236417675976892448),(69,8338914727844826472562),(71,986401031759044747),(72,102814740168737),(73,1117024664419754118),(74,5131991912145547659635698408038515),(75,396184641297983586949361090574),(76,8338910223695779127410),(78,138554572505120),(79,950359589014364275),(80,309519466421079116569389645856),(81,15905726511),(82,4206335084793312657414),(84,4169383035010216763421),(85,792711609139134497),(86,8389238816),(92,1837537372544434201),(94,4611942747798088450073),(96,8634067138824708964486),(98,1035946124077326450),(101,138553095487520),(102,1139544861982556253),(104,9335174029553294499872),(105,69521167565563016778768430),(106,1925232),(107,1139547609688113266),(108,70730241085215083955568755),(110,25390098817797596054290461),(111,792724803412148267),(112,74962256307231154380816416),(113,2332732137901609417499431710023690),(114,12549734433),(115,563008783870550061),(116,2515315931222985490367574954172456),(117,2515315931222985490370323598999584),(118,75264118741659657742213170),(119,75263159303789047847223432),(121,72845455256526777952116872),(122,1035946124077359225),(123,10994750418568285085706),(124,2139948428184489377798),(128,68722698330144),(133,9335173960283995111456),(134,846779546564911218),(135,1044962114861064231),(136,66528037380129),(137,62126098292768),(139,68721624457242),(140,1121516718168154259),(141,842273747042017394),(142,108809485518330779562426408),(143,8080642258476668428320),(144,6383339152709354840110),(145,8707705471039519727662),(147,1135043459901522009),(148,62871116281940435107168392),(150,131951059501088),(152,121508719665298),(153,131951059730464),(154,616566683599771424287074705506),(155,8855491124144945102947),(156,37783138229571552943661088),(157,1121513417552896114),(158,824258247879999602),(159,344384865268606368705109751006912372391968),(161,792727004046802990),(162,4612203991212367454255),(163,1892398),(165,534855082268629758326092873778),(166,138554573013024),(167,1245217),(168,1179681),(170,1382809556954843585126305703070666581332000774),(171,986391134677852206),(172,222104838832168),(174,9335174029561080242357),(179,9187518983037898793074),(180,544992186337779753),(181,5132053817007226410688518497304604),(183,1837537374491091033),(184,16322417233370934451429382),(185,252556090431459955862663413800),(186,100616656707630),(187,136355548684320),(188,1121499123834757255),(190,309521583996839005209410011176),(191,100616522227758),(192,100616522113070),(194,66195588399807584363438178),(197,76473745609591838510825505),(198,56631425966121),(199,309521584033727994707084394528),(200,299616854461565931801964609580),(203,16106848288),(204,842273745968218226),(205,62125561430054),(206,623997044287575753677247668339),(211,8080516178031825715357),(212,102815813951534),(213,569508639874070957905364803631),(217,6899902023371278147630),(221,58830449238027),(223,569508639874070957905968783407),(225,765704855117422638),(226,824256598612434990),(228,968374537145081902),(229,8486331036855090610223),(231,70729097265501268687601711),(237,569508639911113083534466506799),(239,4575283464424284102703),(240,8486470650642897723439),(241,1053939631060500527),(243,435807185773817442327222927495),(246,6936818045460759494702),(247,1139531115805499549),(248,1035925232282550319),(249,126455045496879),(250,435807185773817442327222870062),(251,69521204589647310141702191),(260,9298276008673820950574),(261,626472924144785604036578148466),(262,8633846428353745231919),(271,16107307057),(272,71031291813405979613388946),(273,98967925956654),(274,6899911046514189877294),(276,8633923006042299793455),(277,1121499123901980838),(278,1053962721878499375),(282,80274080784430),(283,4612231017211802509372),(287,9334894775041994407982),(289,36272091640008663909163026),(292,828762948898177171),(293,100617462112370),(294,842267148361449518),(295,704545),(296,14831984672),(297,842273745229897842),(298,102816619585650),(302,819754100241612915),(303,837768498751094899),(306,34456636623030742931537938),(309,15705260107),(310,123617277250579845555224608),(314,481917599077490714),(315,4464630041924447559767),(319,1098996516981465202),(321,134700644655253),(329,1134969235685638192),(330,846779546632380530),(331,824256599686324359),(346,25841274978329),(348,9335043359741346840601),(349,55315034689386229911437448),(354,32439351550000),(358,66526628208720),(361,9334894774494520754291),(385,56630687907854),(406,1117024661197414432),(408,9187564045973415370897),(409,581898015048859899945064489075),(412,36271648796553706417479720),(416,48384350699527),(423,1139531116678127770),(439,9335174030107010637969),(440,1121520564580032626),(443,1017933926738837618),(446,1053963273782313164),(450,37783359595007339110301728),(458,4243233078744349106190),(459,5167644686),(464,58830449516621),(465,126449743487058),(467,623994323983066598097516199962),(468,7564079388915934544008),(476,1842040970829692960),(491,4243161013453393764378),(494,481918149437284378),(499,213311497658440),(502,128657490935890),(504,139102986346675),(506,102158438020457321854566470),(509,136349643145248),(511,1139513522344140947),(512,120410953375858),(515,517963990765748250),(517,121510397894811),(521,4612194984015260246063),(527,9335169477575625343008),(529,563012083009585199),(531,70730241089731879131857010),(538,2434166482140456027184517691572262),(544,4464512927989479342120),(547,1139531114798792861),(548,1017933924591100018),(549,139104395559032),(552,213858165866511),(561,626472622134709627167687671923),(563,1139513521673158810),(567,36271058496239748084465688),(568,136903762043084),(570,68725315903568),(576,563016479982411856),(577,9335174026259458310258),(579,124258908258418),(580,1139547610090717298),(587,224306345467980),(591,990912328974418034),(598,463901001343385614),(599,563008783401017429),(601,224306613780509),(603,71031328720404924974973062),(604,4132543599405718667321),(606,139104395862189),(611,76170960698353014797861020),(614,1747455485533708377),(615,9335169526510470668403),(616,986407080079573106),(618,6863017558367844589683),(619,1121523864993988632),(634,517970588104056854),(636,131957099831405),(639,968391028141899890),(643,9334894775044209459368),(644,62129655382063),(653,1053962170041860155),(654,15053047625036465766440),(664,9187464955233519591538),(665,12214804537),(666,33853797224871843798065199),(667,614088990132480248437309055066),(672,3948067150367910387726),(677,9298122869241979469856),(678,131951059468320),(679,563013732679901244),(680,15906463915),(682,12415631392),(688,1966161),(693,79724190720046),(697,9335174009766783688818),(700,9335151492319476555933),(703,9335151511563211866284),(706,307043890308155370335036063782),(723,62127776071712),(724,1139540460647653546),(726,9150666053128802877545),(732,33853797224871843798065196),(737,16912711741),(749,139104933027954),(757,9335169526508390031475),(759,990895282450432033),(760,9298276030114096889970),(762,16644489273),(765,68727060299805),(771,626472924402940925382088851629),(775,1121530463204606041),(783,62126433959983),(786,1117024661197946937),(787,1121523313090437255),(796,806213060897169490),(797,9150666050924545097760),(798,100615582834826),(800,34456525915544702910005266),(801,222652312666118),(803,224853617901608),(804,1139547609687761010),(806,8634098644228005576842),(808,216057524879400),(809,7584055328),(813,1139547609419415666),(814,47834124779545),(816,3186987),(819,3186995),(820,213310893555784),(821,168776242905094),(822,56630755123222),(823,68727262109756),(825,66526292607008),(826,16644243545),(827,3318099),(828,222656742391880),(829,224306009833544),(834,6936818045460960821362),(835,11878727712),(844,842271545871089778),(845,9187451427393482580082),(852,9334894775043940892811),(859,9297983257652658847805),(860,8080637785666051260531),(861,1925166),(870,68727060914224),(871,1053968764427460658),(874,136353804386393),(875,138554573144168),(877,6973711533054328791094),(879,16644243513),(880,1117010917370249273),(885,138553096110173),(894,8634062633022300176498),(903,986406526230118514),(917,1139527816330846322),(918,4612167936026800947247),(928,68727060914205),(932,1117024664418910255),(941,986407080079966322),(942,7583907910),(947,79724190687278),(949,4612203994514123972650),(950,119311441690777),(952,16107307089),(953,1017928977057505394),(955,1135039054674198608),(960,563016479713525789),(961,828762947018973298),(962,463901001410535466),(964,846779546565165170),(965,62126165450784),(970,132505379938449),(971,66524144877606),(972,842273746773524594),(973,1135043461982617785),(975,9335169523761758765171),(981,102814874558598),(982,707150362641645626),(983,139103053766856),(985,1121496924475826326),(988,1139547610090455154),(992,68722698223645),(993,1139531116342124698),(994,128650578813027),(997,32989040082969),(999,842274297670213779),(1000,30789479956497),(1001,6494024117452704669832),(1002,1053962723422060682),(1008,32340684347767820887670790),(1009,138555109056627),(1011,1117021357562339383),(1015,463924642386993199),(1016,66524144861216),(1020,139104932995244),(1021,1139531116342493384),(1022,9335174021861613166706),(1024,9664061455),(1029,517972787932512298),(1032,9298239943588489093232),(1035,563012083009683516),(1037,842274297670066290),(1039,842274297670320242),(1040,623996741834566266351730892914),(1041,9335169523759611019379),(1042,120410617782426),(1043,626472622134709627167352127603),(1044,1062978718233084019),(1045,626472622134709627167352168563),(1049,986406527370879090),(1051,1135043461982617789),(1052,100616656593031),(1055,842273747041992818),(1057,1121520564311597170),(1058,1139547609687883890),(1059,9335174000970690699378),(1060,76473745650164369412464754),(1061,8338910223695174844530),(1062,968374537346556018),(1063,563016481593032760),(1064,68725584314442),(1065,68723235094557),(1066,6936818044912748806259),(1067,563012083009732682),(1069,6973707030560253460595),(1070,7584186472),(1071,76473745650164369412382834),(1074,14831779872),(1077,76473745654662473360932978),(1079,68725584363552),(1081,981904029939548275),(1084,6174736409),(1088,544997684231815238),(1089,9335174016363585175666),(1090,1103484175300837491),(1092,517973337956999210),(1093,8634112117639532208175),(1095,4464630041924447559718),(1100,986403780672577675),(1101,62129319895114),(1102,15089945591491187703833),(1103,56630755123282),(1105,3691380761),(1110,224858516987944),(1117,1139544860908806301),(1125,68723436552224),(1133,37480832969660159670714408),(1134,132503232192657),(1136,102814740209692),(1143,972895730301067417),(1148,7584186415),(1149,1139514621117661341),(1157,4612231017211802509404),(1166,118207768879242),(1189,68723436617760),(1193,1139547609687875765),(1209,98410049232934),(1213,53199119357155448965939336),(1215,1139544862318100653),(1223,563013181917028405),(1224,76473708738656327737770163),(1230,309521281802277595749064212552),(1239,1121530463137489065),(1242,517963990832963606),(1243,517963990832963654),(1247,1139547609419407541),(1258,68727597342752),(1259,213308745850927),(1261,222104838873135),(1262,102816485294234),(1263,1139531114798727325),(1284,164380478373928),(1289,563016481593163832),(1293,562982392705753130),(1298,16913219677),(1300,138548934541344),(1301,1277985),(1302,68723436568618),(1314,58829979648070),(1327,990912328639144093),(1328,9187577558973266985127),(1331,58829979648014),(1335,1974318),(1336,6107562013),(1342,517972787932479526),(1346,55616380669045303061651592),(1349,75263159357832243644145800),(1350,56630687686673),(1353,517972787999858726),(1364,968375087236792473),(1369,842273747646120104),(1377,515037464498629473723766415502),(1385,101167351849095),(1386,118209782145048),(1389,1892458),(1393,101716906573991),(1398,62126433886240),(1407,90068884532268669761585190),(1410,8120770592),(1412,6863017558368784269427),(1419,7584022560),(1424,1837535174393954376),(1428,108807751488354105707266086),(1429,544965794837422121),(1431,481918149437308975),(1443,1121523314298642585),(1449,3154460689),(1453,463924643527843887),(1460,463901001410535438),(1461,4243233078744013266991),(1462,1139543211641364653),(1463,66524480462880),(1467,136351656149024),(1470,6752183897313234911246),(1476,563001085544341544),(1483,9187564034427402395801),(1491,1035858704312188975),(1496,103916399558813),(1504,124259109585010),(1508,4243233079294842822703),(1516,1117024659184517152),(1527,4612231017211802509341),(1530,15435751495),(1534,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561603 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12b411c845113ad 0x1bdc3968a2d1436 0x1bc401e81b70e02 0xc601880330df2) (w 0x59430181930401 0xd641fa4033855e 0x8444ed85b90cee 0x26e456851c807b)) (q (w 0x4600885830061 0x58c58440318dde 0x26bc2bc88fa81f7 0x176c4238573168e) (w 0xbdc05040fd8586 0x81408783c28143 0x43e10b85a681ff 0x1aec092c6fb079e))) (q (q (w 0x51c06986f2825f 0x19ea069c6ff02ee 0x4d41a9846f113a 0x1bec37b87c50742) (w 0x115c21c85f30df2 0x13842d381470836 0x34c37d83cf162e 0x4d609780310de2)) (q (w 0x2fd416180fb14f9 0x26fc0a386c30dee 0x1bcc58b845708be 0x34c37c86fb026a) (w 0x5ba069c031025e 0xf3c58b877704da 0xc9c37d821d0e02 0x34c38082f70ca6)))) (q (q (q (w 0x4bc37d86f90de2 0x34e37d83cf021e 0x134419b8a450de9 0x11b433a8ad511de) (w 0x1bfc1e78b1708ae 0x1bfc33986f301f7 0x4bc37c80d30062 0xea018c6fb079e)) (q (w 0x17cc37d83cf0216 0x34c09786f10062 0xee53e86f88063 0x7d435d81d10285) (w 0xc11a82230302 0x2fc01582bb000a 0x1d240a080110dde 0x28ac0a885610126))) (q (q (w 0xc400886ef029e 0xacc16240d38dfe 0x167c2af852102e6 0x51c10b88f9036e) (w 0x442b085870df2 0x34c27b86f10dfe 0x183c33640d38df6 0x135428980af110a)) (q (w 0x58c27e829f0532 0x1aec37c8a7d09ce 0x1bdc19f814f0586 0xc437780d3049e) (w 0x5fc14f410f8022 0x17414f412f817e 0xb0c424865b10be 0x37a09ac0110dde))))) (q (q (q (q (w 0x8bc1258a2d0446 0x171c530856b0532 0x4d438082f70a9e 0x4bc37880090ad6) (w 0x1aec37c814f0586 0x1e0c01880110dde 0x1bbc0a782c3021e 0x37e06980110062)) (q (w 0xf7c1c581030945 0x2bc27a84450dea 0x4437781ab0012 0x93c37b833f1456) (w 0x20e415d81da821f 0x1bbc0a080bf0056 0x216c04a41358022 0x1dac0b181030e02))) (q (q (w 0x13d40db8a7d0dea 0x2408780af0df2 0x28ac00381410356 0x1bbc0a782c30de2) (w 0x93c37b833f0022 0x2ec0f98a848207 0x28ac09a810309aa 0x44377814f0586)) (q (w 0x7cc0f880aa8207 0x34c08180308157 0x19404b410381be 0x5040b181f30156) (w 0x25e12786f7067e 0x3c424584a30de9 0x196c38082f705ae 0x19b4222845707be)))) (q (q (q (w 0xa7c14c80af045e 0x93c19f814f0586 0x28c2ab40ab86ea 0x6b40db84e50df2) (w 0xcfc378819b0a06 0x16424340a3849e 0x111422b83df0c22 0xcfc14e80af0cda)) (q (w 0x28c0b180aa80b3 0x37c081889b06ea 0x1bbc12786f10dee 0x28e06980110062) (w 0x28a055c1510061 0x2be05586fb028e 0x1bec05585870145 0x16c012827481bf))) (q (q (w 0x13540538009045e 0x58c42d8b090532 0x37c37c81b70336 0x2ac05181410c4e) (w 0x53c16186f11456 0x1bec05780110dde 0x1bd2012c0d30062 0x4ec19a808f0826)) (q (w 0xa7c05d8009168e 0x189c05782c30de2 0x3f438080df0df2 0x1bec0518a2b004a) (w 0x44377814f0156 0x66a012c03101a6 0x1be40db802502c6 0x1bec05786f101be)))))) (q (q (q (q (q (w 0x5840df897a804b 0x97c01288dd052e 0xac05f82bb000a 0xd453780110dde) (w 0x1bfc01280110dde 0x19cc27f86f28063 0x16e01283c70f2a 0x16c079883902c1)) (q (w 0xac05f82bb0062 0x1bbc37f8025006a 0x160c01240318022 0x642018c03100b7) (w 0x180c10882f10792 0xc9427184df0c02 0x19d453786ff0652 0x1b7c37880250dee))) (q (q (w 0x942c180310147 0xc40a980a28063 0x92018c0250b06 0xbcc22040a394de) (w 0xc9c27182b3056e 0x85437f87d1072e 0x1bc4358880107a2 0x2c82018c0310146)) (q (w 0x12cc27084df0792 0xadc1088647160a 0x1bfc19283270566 0xc436c86f105ea) (w 0x11416c40318146 0x1a41018303063e 0x2dc3258001036a 0x44336889f010e)))) (q (q (q (w 0xd422e800b049e 0x1bc400886ef0dfe 0x1bdc0518031049e 0x160c018814f019e) (w 0x7dc14f4001804a 0x2e1618479172e 0xde4597826311b5 0x3ac0c6854901d2)) (q (w 0x1be43e2888b036e 0x184c3fc858103a6 0x1bc42f980250b1e 0x2b5400540318dee) (w 0x84405e400b8d86 0x1ba022c8cb1296 0xad402287010062 0x1bbc051800b0de2))) (q (q (w 0x2e01280010022 0x29f4022c1bb01c5 0x1be43e28145165e 0xbdc46582110b02) (w 0x1bc401280310e02 0x1bdc0008bf50146 0x146a018c00b0de6 0x129419885810f5e)) (q (w 0x1fe4324857706de 0x29e3788001004a 0x7e422c84b90a01 0x28403a894b015a) (w 0xc405387011196 0x440518a8d0d62 0x1bdc37880250b1e 0x2e00586f317ea))))) (q (q (q (q (w 0x2a018c0ad0171 0x1604012400b80b6 0x2861b787f880b7 0x5140738045165d) (w 0x16c37c87c514fa 0x544050870105ee 0x1bdc37880251456 0x4005824f17ea)) (q (w 0x11601285830146 0x4a2050c01d10d5 0x2446e801b003e 0x112442180590bde) (w 0xb0c127808f0986 0xcbc00886ef029e 0x941ec8a2b00c6 0x12bc121401b82a2))) (q (q (w 0x22400d86f50cde 0xf7459780f1045e 0xbdc02d86f909e2 0x1c042c186f714de) (w 0x12c09d832f0142 0x1140a786f10586 0x17cc005824f0dde 0x601280110002)) (q (w 0x276a005c2b303bd 0xb3c00040118cf2 0x13141f888268037 0x7e000830f088e) (w 0x15241cc82fb11b5 0x5a44448b6f05fe 0x1d443738747026e 0x1e7a012c70d0e7e)))) (q (q (q (w 0x116444855904a2 0x2c1402cc0a90ca5 0x1d0c37187f116de 0x1161a780450e12) (w 0x2f6448e876d005d 0x1e7c3fd84a50982 0x16bc2ac837507be 0x6b427388890a92)) (q (w 0x171c2f482830dee 0x118c2bf88270012 0x9402282e1020e 0x430981ad003e) (w 0x9603386f2803f 0x7e30980e1003e 0x13143e185511321 0x41418781ef088e))) (q (q (w 0x1643f8402f8002 0x10c35d801e808b 0x28aa00fc0010352 0x5c200fc01f005e) (w 0xc945b7821d0566 0x16a442a82ef064e 0x217400085590abe 0x14544478881002e)) (q (w 0x1145b7401789ce 0x1ec00b87090dc6 0x5e00089df0dfe 0x1b417f846501b9) (w 0x4dc5b78169160a 0x1cfc3a886e70c4a 0x184c07080170e1a 0x7c00089df1456))))))) (q (q (q (q (q (q (w 0x1dac3ac40178d76 0x1f9c509401f8e86 0x1c2c3a5874d0b5a 0x1663b58700808b) (w 0x1bec02c85fb0e89 0x18e00f875080b7 0x8dc38481131711 0x1ec380876b1216)) (q (w 0x4dc40885ae80cf 0x4143ea83df00ce 0x114031805b0db2 0x9dc37d405b8002) (w 0x18c02d824f0dee 0x40d681a9008a 0x8dc5b7871080b7 0xba408285c280c7))) (q (q (w 0x11402d806305de 0x9dc37b405b8002 0x1bfc022805b049e 0x5e35d80170df6) (w 0xbb40d9809f0fa9 0x1bda022c00113ba 0x202cc6fb00b2 0xc24000405b848e)) (q (w 0x19e183800080c7 0x2036c1c70001 0x1a64000407b839a 0x23e08480008113) (w 0x204fc1070001 0xb8c00040a1820a 0x29e16f80008147 0x2054c2e50001)))) (q (q (q (w 0xbac00040ab85d2 0x2de1738000815f 0x205dc30f0001 0x6c12240cf85da) (w 0x37600d824081a7 0x206fc01b0379 0x10c00040e384aa 0x39e0d480008087)) (q (w 0x2074c2dd0001 0xc2c00040eb861a 0x3f6170800081e7 0x2081c01b0f59) (w 0x1dcc00041058f9e 0x4263cc8000820f 0x2087c9530001 0x1ff400041138db6))) (q (q (w 0x4d644c80008253 0x209bc3710001 0x277c000413b94be 0x5265598000828b) (w 0x201cc0390001 0x207c00041538f12 0x5c6410800082df 0x3e20b9c01b15fd)) (q (w 0x2ec400040f98036 0x6060f0800082ef 0x20c3c6a90001 0x2384000419183da) (w 0x2460488000833f 0x20d0c7ab0001 0x1a14000410d821a 0x69641f80008347))))) (q (q (q (q (w 0x20d4c2250001 0x69c00041ab90aa 0x6be1148000834f 0x20d9c22d0001) (w 0x111c000415782ae 0x59e0b38000836b 0x20bcc1790001 0x12400041b78456)) (q (w 0x6660cc80008093 0x20ddc01b0c81 0x9c00041bd84a6 0x6fe1698000804f) (w 0x20e0c1cf0001 0x2db400041c79176 0x26604c8000839b 0x20c2c1850001))) (q (q (w 0x82400041cf93ba 0x74e11f800083a3 0x20edc81b0001 0x6c07b41dd849a) (w 0x48e091800081ef 0x2072c0e50001 0x8c00041df97fa 0x46e08d80008047)) (q (w 0x20f0c2210001 0x12dc00041eb83de 0x7be233800083db 0x20f8c5070001) (w 0xa5400041f387fe 0x7d600d82648003 0x5aa09fc01b027d 0x6c03e416b8036)))) (q (q (q (w 0x1f635d86f88037 0xdd431880fd0941 0x222425285490ab2 0x6b437b865309ce) (w 0x1f402c86fb00fa 0x7ac3804059835a 0x1bdc405876b06ea 0x16437d86f91456)) (q (w 0xc9a02cc6bb035a 0x4b207ec1d503ae 0x6ac0b082ef0386 0x2432984a5021e) (w 0x114047809f0df6 0x43e0a281bf1456 0x4b63a685fb0dc9 0x11404ec0a10139))) (q (q (w 0x1aec00b8059021e 0x2842738184808b 0x1be451586f70e02 0x16408780450df6) (w 0x1bf200bc6bb002e 0x94022c3770146 0x1aec278801701ce 0x1ee4074857e80b3)) (q (w 0x145c5c440e98bb6 0x1be436b83850ca6 0x17cc37d86f70e02 0x3a409b81610312) (w 0x1aec02c84f10086 0x22c08f4059802e 0x7ba045c4f10df6 0x115c06b88830816)))))) (q (q (q (q (q (w 0x4dc24483df0746 0x13c404586f3004a 0x9602c80170d76 0x1d6c0b0836701dd) (w 0x11c419a80f30256 0xc0648131098e 0x1bf4387849f104a 0x2aa045c4010156)) (q (w 0x1bbc04e86ff00aa 0x1c041c286f880ab 0x17cc05582ef0df6 0x1640128055013a) (w 0x5e07280170d76 0x16d415f84e70c75 0xf7c14f822f0292 0x3643ea81c9018e))) (q (q (w 0x5fc00280e70086 0x1b540cb40258126 0x28c0e482a1017e 0x5fc30980e1004a) (w 0x18e43a540558126 0x940e483df01c2 0x1407380d90faa 0x2fbc00f40258126)) (q (w 0x1b6458b812d024e 0x9405180a10392 0x24c0d686fb00aa 0x71436a84e2803f) (w 0x38c0228025879e 0x1bec2788093003e 0x7e00b86bb01ce 0xa5c0e186d50265)))) (q (q (q (w 0x7c2022c0930392 0x1d04093405581d6 0x15436c8b17025a 0x33c0e480a1008a) (w 0x11604986fb0152 0xbbc07a8555053d 0x16637f80ab01b2 0x153204ec82b0285)) (q (w 0x1a1c0a140a38ece 0x1f0409340a38146 0x83c36c8b17018e 0x2b4c0a1809d053e) (w 0x28405380a30546 0x5fc022805b00b2 0x1bec0498003000a 0x1bec01280928007))) (q (q (w 0x7c00180e306ee 0xe35d801709e2 0x161608175036d 0xaf4124828114c1) (w 0x77404f819102c2 0xc00280430046 0x1dc42a5401f802e 0x7240e280550242)) (q (w 0x14004802302fe 0x2a40678157013e 0xc00f8005034e 0x6740db4025802e) (w 0xbbc19282a3008b 0x140a480ab03de 0x5fc15180a280ab 0x15404781df0352))))) (q (q (q (q (w 0xc0128049003e 0x6f40a14025802e 0xc6400481e902fe 0x11240a9884302ae) (w 0x69c01280e30252 0x13c40018005003e 0x742001c0170d76 0x2dc38082ef046e)) (q (w 0x28ac05086fb036a 0x9dc071401f8dfe 0x1be437d86ff003e 0x5c00186f7049e) (w 0x4bc0ee401f8d76 0x1416181a7020a 0xc0a78a2b003e 0x1bd2001ca6f002e))) (q (q (w 0x5e37c86f700f2 0x1c1a00fcb6f0e19 0xbbc3298b6f0226 0x33200fc2ef003e) (w 0x16542ff84e10b8e 0x1fc415685590b26 0x1263f886ee804b 0x158401285150b31)) (q (w 0x1bec00f86ef0dee 0xc0a680030dfe 0x3f406f401f81ca 0x1e43308a67007e) (w 0x138c270810b099a 0x1bdc2b086f90dea 0xc00f86bb0df6 0x29bc0728003029a)))) (q (q (q (w 0x9611780b6803f 0x72422b822f0295 0x2c5c273851501ea 0x1bec39c87310a6e) (w 0x21cc22a40558126 0x72202cc0f508a6 0x9dc09f86f3045e 0x15437b86ff0f8a)) (q (w 0x1bec049861301c2 0x9dc37f4055829a 0x15412786f90dee 0x7c0018a6f0df6) (w 0x74c41b40558d76 0x7240628009021a 0x38c04c80391782 0xc35d84f100aa))) (q (q (w 0x8c0ee4039803e 0x156409140238086 0x29c42a1821f0db2 0x1f1413585a702c2) (w 0x1f437a86f70ac2 0x140ae86fb0d76 0x7c01c8003029a 0xe9a002c0e514de)) (q (w 0x46c07882ef0dd6 0xf7c01181a502a6 0x1ee404c8107018a 0x38c00186bb09e2) (w 0x7c01c800514de 0x1602486fe8007 0x7e37f85331451 0x1b3a011c1ad0155)))))))) (q (q (q (q (q (q (q (w 0x51c00140398fc6 0x10e11780ae8007 0x1560eb8a0902e5 0x1bdc37780230f09) (w 0xc576821705de 0x76450480f680f3 0x1e603c86fa80fb 0x24e11982a50515)) (q (w 0x2ec37d80230335 0x1bbc37b816d1456 0x142426c86208047 0xc74154803f00fa) (w 0x85c049819b040a 0x1bdc380816d001a 0xc37d86ef0a7a 0x5b45fa8a7c801b))) (q (q (w 0x8c00686f70df2 0x1e4377824f0006 0x53c05d8094801b 0x8e00381411456) (w 0xc9203cc5810019 0x208c17783270016 0x22242a485590732 0x6b4021400b8c26)) (q (w 0x2c14582ef0087 0x14cc5bb87c502da 0x1bdc37786ff0df2 0x112a03ec00300f2) (w 0x1f42f986ef0032 0x943cb4019801a 0x14cc0b6832505de 0x1bbc00186f70dfe)))) (q (q (q (w 0x8cc153828a80fb 0x64c0d88050812b 0x32a028cb69095a 0x15642d283d9009a) (w 0xef41dd86f30a86 0x1444008bf511ba 0x1fbc2898359131e 0x1be438087c51792)) (q (w 0x163c00180790dee 0x3403e85f30032 0x213c2c240198dde 0xa3c059843d0fc2) (w 0xd1404a81690a66 0x1be2026c16d14fa 0x1bbc37b858116d6 0x340018019049e))) (q (q (w 0x1e60d681ce8033 0x1e2c15480550335 0x5b402ac21715da 0x6413086f70df6) (w 0x1f6377853d0006 0x8f414880870b69 0x66c5b4800f0fc2 0x5b45e48519042e)) (q (w 0x1bdc37d86f90f8a 0xc03e86ef04c2 0x1e43c2407d8032 0x1b0a043c00300f3) (w 0x2c415186f301da 0x8f4148828b0166 0x73c0d684ad08a2 0x64130808713ae))))) (q (q (q (q (w 0x21e00186f702da 0x7c3cb80670049 0x5b400c80870dfe 0x1f200fc0030dee) (w 0xaac26b40258b02 0x1fe2033c3290546 0xa2c2fa808782be 0x1e140d680af045e)) (q (w 0x1f82031c06302da 0xa3c2c2823d002a 0x112c2fa8a7d0f2e 0x18c04382130df2) (w 0x1bdc0b6801f0c26 0x1f400c826102be 0x7e3778003004a 0x1bbc00180790ded))) (q (q (w 0x13421a40258032 0x1be43e2816d00a6 0xc01285810dee 0x1bbc127801904c2) (w 0x36006858f003e 0x14f4049805501a9 0x1bbc00186f702da 0x16c411e87e08033)) (q (w 0x12b402885c902d2 0x5b453e8359131e 0x54147401f9792 0x263c028801f0a66) (w 0x2f240b68a7d06b2 0x7ec0338004803f 0x2fd41de86f30a92 0x1c043e2858f003e)))) (q (q (q (w 0x1be453e8bc90a26 0x2da2002c6f702da 0x1bec10b8857077a 0x1c040b68a7d000a) (w 0x6437b86f90f8a 0x161453e40058006 0xca40ca8154803f 0x2f2400781fb0fe2)) (q (w 0x5b4049801f0362 0x8f400a8642801f 0x1441568797051e 0x3c102821713b6) (w 0xd6400f81b90126 0x1f140b68a7d1792 0x1430986f70df2 0x160c37780190006))) (q (q (w 0x3e0928002800b 0x15843394005800a 0xe2c03d8828802b 0x9601781448033) (w 0xbe160817b036d 0xc92026c8ad0171 0x3a028c2b305f6 0x13419240558b06)) (q (w 0xee2026c0ad017a 0xc41088213017a 0x6dc349811c8063 0xbf4151818d0ca2) (w 0x17cc19383290602 0x19e2c0800e80c7 0x462e685cb0021 0x7e0fd81fd003d)))))) (q (q (q (q (q (w 0x1ac40e582270c0d 0x138436783d1045e 0x3ac4bf84a50b8e 0x1fe40ad84bd039a) (w 0x15c06740798b02 0x72a02bc7d50946 0x1b640bc88530546 0x15c04780a10012)) (q (w 0x28941ca407d8366 0x8bc1ef807d0dea 0x1c0437c86cf0b5e 0x15437b87c500f2) (w 0x14001800f0b02 0xa8c30b8324810f 0x58c0fc81b71112 0x173c32886931652))) (q (q (w 0x18c10982110be6 0x7ec03e80168127 0x16bc043822f07be 0x1c0403180930d9e) (w 0x160437c87c500f2 0xc002800f0b1e 0x2df200bc0550dee 0x199c1fd89d70c7a)) (q (w 0xdf406e808f094a 0x8bc1ef808d00ae 0x1f1414286cf0b5e 0x9436c80510dee) (w 0xe5c00840258dfe 0x133c01286ff160a 0x15400b8067001e 0x18ba008c003000a)))) (q (q (q (w 0xca417785f910ca 0x942e38011064e 0x1540018005099e 0x3c03380170dfe) (w 0x1bcc0c080588023 0x9ac1e28303066e 0x5c37f80050022 0x15437b800300ce)) (q (w 0x17dc0ff8a928023 0x8bc02d86cf0016 0xca417785eb035e 0x1c04008801f064e) (w 0x5c37f8005001e 0xc03387c50df2 0x1fa005c0550dee 0x16bc04680dd0cce))) (q (q (w 0x184c2e489d50072 0x1bfc03387c50016 0xc02a86f7002e 0x28aa002c005050a) (w 0x2e00280230142 0x2ba007c2c3036d 0x19a2008c06d01e6 0x204199845106a6)) (q (w 0x6240b040178142 0x1d7412e83390022 0xac1ba83a91516 0x19400b80090d72) (w 0x1c0a085f301fe 0x2840018005049e 0x117442740118a26 0x6400886ff0bea))))) (q (q (q (q (w 0x11d447c85590aca 0x1c04366859f0df2 0x28ac0a8824f0016 0xc10b8005029e) (w 0x129405d86308023 0x161c27c83ed0e02 0x156437a83e91456 0x93c2b0801111f2)) (q (w 0x4637d8003000a 0x7b40c382930df1 0x5dc08280910012 0x28ac01782c30c4e) (w 0x5e0018217029e 0x1bec38086cd15b5 0xef404184068033 0xf9c4db80ff08a2))) (q (q (w 0x167c08882cd0a26 0x6400586f5136a 0x4400b86ff08ba 0x1bec10b8005049e) (w 0x1ca008c5610006 0x3c405086f507ae 0x11200bc24f000e 0x78405580cf0176)) (q (w 0x4140b18a7d0df2 0x3437b82c3001e 0x15845fa80170e92 0x140a78a2b049e) (w 0x71a008c0110006 0x1c042e38019803a 0x4200ec84f0c02 0x58c01d401f8b06)))) (q (q (q (w 0x4ea011c00f0b02 0x2c1ef87010026 0x74039889f063a 0x3401186ff08ba) (w 0x28ac0038bf5002e 0x7c37b8011029e 0x17a002c005049e 0xa8c0ed400b867e)) (q (w 0xca4108801a801b 0x4e0d6811a8023 0x1bea00bc41f0dfd 0x53c00185830f16) (w 0x6e36186ef0556 0x7d200ec0210d85 0x1f2c4518ba70422 0x5b400e80b1056a))) (q (q (w 0xc002801b0dee 0x1b0c37782ab029e 0xc03780d08037 0x1b8400b401d800a) (w 0x53c00280e3003a 0xae422540178036 0x21e42b084a5039a 0x5c379845f0cba)) (q (w 0x13200bc14f0d86 0x5c38080310202 0x53c00186c3056a 0x6e04d8322802f) (w 0xa005c00b0005 0x1e5a00ec00501a2 0x29200fc16d03ea 0x2c5ad806b0166))))))) (q (q (q (q (q (q (w 0x2da401f80050006 0x5b412782170336 0x1bbc29e80d50006 0x862c386f700ce) (w 0x2b8a011c63d002d 0x8c084829b027a 0x38c08d807b00da 0x28ac0108017000a)) (q (w 0xe94269402180ce 0xddc04480c1026a 0x5c29884010232 0x22a012c00500e2) (w 0x9408180891066 0x5c298811906ee 0x13c40388137090a 0x13144224025800a))) (q (q (w 0x4e4380402b8176 0x1400186fb003a 0x8437c86ef003b 0x7437c402f8b06) (w 0x2fd403a401d8042 0x1401286f3092e 0x9637780770e02 0x19e429f841510a1)) (q (w 0x32c437835b133a 0x2ca401286f5144a 0x56432383930d2e 0xaa415280530096) (w 0x1dc38080110546 0x1bdc0b6801d0b1e 0x17cc37786f9005e 0x8400b80050006)))) (q (q (q (w 0x1400f80028023 0x740238796803b 0x84c2c186f702da 0xcb40248b770422) (w 0x4437785f50dfe 0xb0c24140118006 0x7600280e3002e 0x5c06184270211)) (q (w 0x2200fc00501c6 0x68413f83250d6e 0xa8c3cd84f10306 0x17c4084819909fe) (w 0x5c42680c31552 0x1a6a004c00501c6 0xc9c358820f00ba 0x6b402781e516a6))) (q (q (w 0xbbc0018017000a 0x3c408b819e804b 0x43808025034a 0xb0c007801d0c7a) (w 0x8407180170f66 0x3401a4001800a 0x1b62006c5830082 0x1c043c0818f0026)) (q (w 0x1bcc3398561001a 0x1be40028485003e 0x7340b0400f8dfe 0xb407d82bf0df6) (w 0x38c00b884d1552 0x3400a4013800a 0x1bfc00280130de6 0x117400486f2801b))))) (q (q (q (q (w 0x1c0437a86ff10de 0x437c800f001a 0x82a000c0210022 0xac05d872b0316) (w 0x145158007002e 0x108a004c0210002 0x1c042c186fb0ac2 0xc01086f90012)) (q (w 0xc744b980ae801b 0x13640d6881705de 0x3e00184230336 0x150403280611585) (w 0x3c37d879511ba 0x1bdc09b807102da 0x5c050800d09e2 0x1be40028a2b0282))) (q (q (w 0x1bbc004870102a2 0x840018001049e 0xd0403480f8801f 0x2c2a083eb0876) (w 0x1be41f6803706f6 0xc1278a2b022a 0x289400086f50042 0x3c00686f70012)) (q (w 0x8340a240098dde 0xc05d84c50bde 0x28ac05081510042 0x9bc0b5400b8002) (w 0x45437d861f0a42 0x180c30085c71456 0x117401080030bea 0x412780090dfe)))) (q (q (q (w 0x28ac30085c70032 0x2437f845d0bea 0x5f2006c001049e 0x13e410b84230a42) (w 0x93c22e86030df6 0x10c019400f8df2 0xb341ae809b1656 0xf419182ef0c32)) (q (w 0x1400184850142 0x18042e985d10c06 0x2d4335401188ba 0xa3c04280d30372) (w 0xc0b28b2b0066 0x14d400d4013800a 0x4437a848106ba 0x3c2c786031456))) (q (q (w 0x1c0430085d30026 0x1bfc2fa845d001a 0x1be400186ef0012 0x3e000824f0042) (w 0x1e5c14780850375 0x4c007816d00a6 0x3438086010ba6 0x2437f85f508ba)) (q (w 0x1be412780050dde 0x2601080030002 0x8c0de80270051 0x4340d1884b0c9a) (w 0x5c05d81f30016 0x38c0a880070042 0x140008a2b0012 0x36c3e98022800f)))))) (q (q (q (w 0x58c107810902de 0x1400182070406 0x5c2005c1ad002e 0x5c0028167057e) (w 0x68c0f181e6801b 0x5c001810d0382 0x5ba007c0050236 0x20e415f800d012e)) (q (w 0x2408d820d002e 0x1451580210006 0xe003800102a2 0x2c0328177001d) (w 0x544004811b0006 0x1400081411456 0x42 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h95 h96 h97 h103 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3451 u206 206)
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
  have good : Claims4 f s2561603 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2102,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z406,(R u82 Z1332 82),(R Z2271 u112 112),Z3670⟩,⟨Z652,(R u32 Z1515 32),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z3980 u15 15) u79 79)⟩,⟨Z961,Z1872,(R u127 (R u119 Z2834 119) 127),Z961⟩⟩,⟨⟨(R u65 Z127 65),Z1211,(R u34 Z2134 34),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z455,(R (R Z1393 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3847⟩,⟨Z705,(R u32 Z1623 32),Z2665,Z4064⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),(R u119 Z2888 119),(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1256 u17 17),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3324⟩,⟨Z547,Z1429,Z2363,Z3918⟩,⟨Z777,(R u39 Z1764 39),Z2719,Z4155⟩,⟨(R Z1048 u17 17),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R Z2961 u123 123) u125 125),(R Z1048 u17 17)⟩⟩,⟨⟨Z287,Z1288,Z2231,Z3517⟩,⟨Z606,Z1481,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3951⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),Z2761,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1094 18),Z2065,Z2997,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u119 Z1168 119),(R Z2111 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z423 1),Z1344,Z2285,Z3745⟩,⟨Z664,Z1533,Z2630,Z4044⟩,⟨Z970,Z1888,(R u127 (R u119 Z2847 119) 127),Z970⟩⟩,⟨⟨Z139,Z1227,(R u98 Z2152 98),Z3223⟩,⟨Z498,(R u32 Z1399 32),(R u48 Z2331 48),Z3866⟩,⟨Z711,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2678,Z4120⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),Z2920,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1264,Z2205,Z3424⟩,⟨(R Z559 u79 79),(R Z1441 u96 96),Z2375,Z3929⟩,⟨(R u48 (R u32 Z793 32) 48),Z1780,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4159⟩,⟨Z1063,(R u48 (R u39 Z2013 39) 48),Z2966,Z1063⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1299 18),(R u48 Z2240 48),Z3559⟩,⟨Z614,(R (R Z1497 u95 95) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3959⟩,⟨Z926,(R u98 Z1836 98),(R Z2778 u50 50),Z926⟩,⟨(R u82 Z1113 82),Z2076,Z3010,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1184 32),(R Z2116 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z440 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3774⟩,⟨(R Z668 u79 79),Z1545,(R Z2644 u123 123),Z4049⟩,⟨(R u18 Z981 18),(R (R Z1904 u97 97) u103 103),Z2871,(R u18 Z981 18)⟩⟩,⟨⟨Z184,Z1236,(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128)⟩,⟨Z515,(R u32 Z1406 32),(R u48 Z2341 48),(R (R Z3897 u15 15) u79 79)⟩,⟨Z716,(R u98 Z1736 98),Z2691,Z4127⟩,⟨Z1027,(R u98 Z1948 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z1027⟩⟩,⟨⟨(R u65 Z233 65),Z1271,(R Z2220 u123 123),Z3488⟩,⟨Z593,Z1452,(R Z2379 u112 112),Z3936⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z1795 u97 97) u103 103),Z2736,Z4163⟩,⟨(R Z1074 u81 81),(R u48 (R u39 Z2020 39) 48),Z2977,(R Z1074 u81 81)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u82 Z1316 82),Z2252,Z3613⟩,⟨Z618,(R u32 Z1501 32),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z938 u17 17),(R u98 Z1841 98),Z2787,(R Z938 u17 17)⟩,⟨(R u82 Z1120 82),(R Z2086 u33 33),(R Z3017 u114 114),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1197 32),(R u34 Z2125 34),Z3196⟩,⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),Z2311,Z3810⟩,⟨(R Z695 u142 142),(R Z1552 u96 96),Z2654,Z4060⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u82 Z998 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1247,Z2170,Z3318⟩,⟨(R Z534 u15 15),(R u32 Z1413 32),(R u48 Z2345 48),Z3913⟩,⟨Z720,(R u39 Z1751 39),(R Z2697 u114 114),Z4131⟩,⟨Z1039,(R u39 Z1962 39),Z2948,Z1039⟩⟩,⟨⟨Z244,Z1280,(R u48 Z2224 48),Z3495⟩,⟨Z598,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u48 Z2450 48),(R (R Z3940 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),Z2753,Z4167⟩,⟨(R u18 Z1083 18),Z2053,(R Z2991 u50 50),(R u18 Z1083 18)⟩⟩,⟨⟨Z402,(R u82 Z1325 82),Z2259,Z3639⟩,⟨(R Z639 u15 15),Z1507,Z2597,(R (R Z3976 u15 15) u79 79)⟩,⟨Z951,(R u39 Z1855 39),Z2799,Z951⟩,⟨Z1130,Z2093,Z3087,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2103,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),(R Z2275 u112 112),Z3697⟩,⟨Z653,(R u32 Z1516 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4032⟩,⟨Z963,(R Z1877 u33 33),(R u127 (R u119 Z2837 119) 127),Z963⟩⟩,⟨⟨(R u65 Z128 65),Z1214,(R u98 Z2145 98),Z3220⟩,⟨Z486,Z1394,(R (R Z2328 u111 111) u125 125),Z3848⟩,⟨Z706,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R Z2670 u50 50),Z4114⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),Z2898,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1259 u17 17),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3325⟩,⟨Z548,Z1430,Z2364,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u32 Z789 32),(R u39 Z1765 39),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4156⟩,⟨Z1051,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R Z2962 u123 123),Z1051⟩⟩,⟨⟨Z288,(R u18 Z1290 18),Z2233,Z3521⟩,⟨Z611,Z1490,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3955⟩,⟨Z917,(R u98 Z1827 98),Z2762,Z917⟩,⟨(R u82 Z1103 82),Z2067,Z2998,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z88,(R u119 Z1171 119),(R Z2112 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2294,Z3756⟩,⟨(R Z665 u79 79),Z1534,(R u119 Z2632 119),Z4045⟩,⟨(R u18 Z971 18),Z1898,(R u127 (R u119 Z2850 119) 127),(R u18 Z971 18)⟩⟩,⟨⟨Z172,(R Z1229 u96 96),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z509 u66 66),(R u32 Z1400 32),(R u48 Z2332 48),Z3868⟩,⟨Z713,(R u34 Z1719 34),Z2681,Z4121⟩,⟨Z1021,(R u98 Z1942 98),Z2921,Z1021⟩⟩,⟨⟨(R u65 Z227 65),Z1265,Z2211,Z3427⟩,⟨(R Z560 u79 79),(R Z1442 u96 96),(R Z2376 u112 112),Z3930⟩,⟨(R u32 Z794 32),Z1781,(R u119 Z2729 119),Z4160⟩,⟨Z1064,(R u48 (R u39 Z2016 39) 48),Z2968,Z1064⟩⟩,⟨⟨(R u39 Z319 39),(R u18 Z1302 18),(R u48 Z2241 48),Z3560⟩,⟨Z615,(R Z1498 u125 125),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3960⟩,⟨Z934,(R u98 Z1837 98),(R Z2779 u50 50),Z934⟩,⟨(R u82 Z1114 82),Z2077,(R Z3013 u114 114),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1187 32),Z2117,Z3177⟩,⟨(R u65 Z441 65),Z1370,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3794⟩,⟨(R Z670 u79 79),Z1546,Z2647,Z4054⟩,⟨(R u18 Z983 18),Z1905,Z2872,(R u18 Z983 18)⟩⟩,⟨⟨Z185,Z1239,(R u98 Z2161 98),(R Z3228 u125 125)⟩,⟨Z528,(R u32 Z1407 32),(R u48 Z2342 48),Z3901⟩,⟨Z717,(R u98 Z1739 98),Z2692,Z4128⟩,⟨Z1032,(R u98 Z1949 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z1032⟩⟩,⟨⟨(R u65 Z237 65),Z1273,(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z594,Z1455,(R Z2381 u112 112),Z3937⟩,⟨Z814,Z1799,(R u119 Z2739 119),Z4164⟩,⟨Z1076,(R u48 Z2025 48),Z2978,Z1076⟩⟩,⟨⟨Z398,(R u82 Z1319 82),Z2253,Z3632⟩,⟨Z628,(R u32 Z1502 32),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z941 u17 17),Z1850,Z2788,(R Z941 u17 17)⟩,⟨(R u82 Z1121 82),(R Z2088 u33 33),Z3071,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1199 32),(R u34 Z2128 34),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R (R Z1390 u95 95) u123 123),Z2320,Z3813⟩,⟨Z700,(R u32 Z1617 32),Z2655,Z4061⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u82 Z999 82)⟩⟩,⟨⟨Z194,Z1248,Z2174,Z3319⟩,⟨Z541,Z1423,Z2354,Z3914⟩,⟨Z721,(R u39 Z1752 39),(R Z2699 u114 114),Z4132⟩,⟨Z1043,(R u39 Z1965 39),Z2958,Z1043⟩⟩,⟨⟨Z275,(R Z1282 u81 81),(R u48 Z2228 48),Z3496⟩,⟨Z599,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u48 Z2453 48),Z3944⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2755,(R u82 Z906 82)⟩,⟨(R u18 Z1087 18),Z2056,Z2992,(R u18 Z1087 18)⟩⟩,⟨⟨Z403,(R u82 Z1328 82),Z2265,Z3641⟩,⟨(R Z640 u15 15),(R u32 Z1512 32),Z2598,(R (R Z3977 u15 15) u79 79)⟩,⟨Z952,(R u39 Z1866 39),(R Z2800 u114 114),Z952⟩,⟨Z1132,Z2094,Z3091,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2106,Z3111⟩,⟨(R u1 Z420 1),Z1341,Z2276,Z3704⟩,⟨Z654,Z1525,(R u119 Z2621 119),Z4034⟩,⟨(R Z966 u81 81),Z1886,(R u127 (R u119 Z2841 119) 127),(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1218,(R u98 Z2148 98),Z3221⟩,⟨Z489,(R u32 Z1395 32),Z2329,Z3849⟩,⟨Z707,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R Z2671 u50 50),Z4118⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),(R Z2911 u128 128),(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1260 u17 17),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3327⟩,⟨Z554,Z1436,Z2365,Z3923⟩,⟨(R u48 Z790 48),Z1766,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4157⟩,⟨Z1057,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z2964 u123 123) u125 125),Z1057⟩⟩,⟨⟨Z300,(R u18 Z1293 18),(R u48 Z2235 48),Z3524⟩,⟨Z612,(R (R Z1495 u95 95) u125 125),Z2488,Z3956⟩,⟨Z922,(R u98 Z1828 98),Z2767,Z922⟩,⟨(R u82 Z1107 82),Z2070,Z3003,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1176 u95 95),(R Z2114 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z426 1),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3765⟩,⟨(R Z666 u79 79),Z1535,(R u119 Z2633 119),Z4046⟩,⟨(R u18 Z972 18),(R (R Z1899 u97 97) u103 103),(R u119 (R Z2855 u103 103) 119),(R u18 Z972 18)⟩⟩,⟨⟨Z175,(R Z1230 u96 96),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z510 u66 66),(R u32 Z1401 32),(R u48 Z2333 48),Z3895⟩,⟨Z714,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z4122⟩,⟨Z1023,(R u98 Z1943 98),Z2932,Z1023⟩⟩,⟨⟨(R u65 Z231 65),Z1267,(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨(R Z564 u79 79),(R Z1446 u96 96),(R Z2377 u112 112),Z3934⟩,⟨(R u48 Z795 48),Z1792,(R u119 Z2730 119),Z4161⟩,⟨Z1069,(R u39 Z2017 39),Z2969,Z1069⟩⟩,⟨⟨Z329,(R u18 Z1303 18),(R u48 Z2242 48),Z3561⟩,⟨Z616,(R (R Z1499 u95 95) u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3963 u15 15) u79 79)⟩,⟨Z935,(R u98 Z1839 98),Z2781,Z935⟩,⟨(R u82 Z1115 82),Z2080,(R Z3015 u114 114),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1190 32),(R u34 Z2119 34),Z3194⟩,⟨(R u65 Z443 65),Z1381,Z2307,Z3799⟩,⟨Z671,(R Z1547 u96 96),Z2652,Z4055⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2875,(R u18 Z985 18)⟩⟩,⟨⟨Z186,Z1242,(R u98 Z2163 98),(R Z3229 u128 128)⟩,⟨Z532,(R u32 Z1411 32),(R u48 Z2343 48),Z3902⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z4129⟩,⟨Z1037,Z1955,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1037⟩⟩,⟨⟨(R u65 Z238 65),Z1274,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z595,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u48 Z2446 48),Z3938⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 Z1800 34),(R u119 Z2742 119),Z4165⟩,⟨(R u18 Z1077 18),(R u48 Z2028 48),(R Z2989 u50 50),(R u18 Z1077 18)⟩⟩,⟨⟨Z400,(R u82 Z1322 82),Z2257,Z3633⟩,⟨Z637,(R u32 Z1503 32),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3971 u15 15) u79 79)⟩,⟨Z948,Z1852,Z2793,Z948⟩,⟨Z1126,(R Z2089 u33 33),Z3085,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1200 32),(R u34 Z2131 34),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R Z1391 u123 123),(R (R Z2323 u111 111) u125 125),Z3817⟩,⟨Z701,(R u32 Z1618 32),Z2656,Z4062⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1251,Z2179,Z3321⟩,⟨Z542,Z1424,Z2361,Z3915⟩,⟨Z722,Z1754,Z2700,Z4153⟩,⟨(R Z1044 u17 17),(R u39 Z1971 39),(R (R Z2959 u123 123) u125 125),(R Z1044 u17 17)⟩⟩,⟨⟨Z277,(R Z1285 u81 81),(R u48 Z2229 48),Z3498⟩,⟨Z600,Z1478,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3945⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2756,(R u82 Z907 82)⟩,⟨(R u18 Z1088 18),(R (R Z2058 u103 103) u112 112),Z2994,(R u18 Z1088 18)⟩⟩,⟨⟨Z404,(R u82 Z1329 82),Z2269,Z3642⟩,⟨Z650,(R u32 Z1513 32),(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z3978 u15 15) u79 79)⟩,⟨Z953,(R u39 Z1867 39),(R Z2801 u114 114),Z953⟩,⟨Z1135,Z2096,(R (R (R Z3092 u59 59) u64 64) u188 188),Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2109,Z3112⟩,⟨(R u1 Z421 1),Z1343,Z2281,Z3726⟩,⟨Z663,Z1532,Z2623,Z4040⟩,⟨(R Z967 u81 81),Z1887,(R u127 (R u119 Z2843 119) 127),(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1224,(R u98 Z2151 98),Z3222⟩,⟨Z497,Z1398,(R u48 Z2330 48),Z3854⟩,⟨Z710,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R Z2673 u50 50),Z4119⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),Z2912,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1262,Z2200,Z3328⟩,⟨Z558,Z1440,Z2374,Z3924⟩,⟨(R u48 Z792 48),(R Z1770 u33 33),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4158⟩,⟨Z1058,Z2011,Z2965,Z1058⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1297 18),(R u48 Z2236 48),Z3553⟩,⟨Z613,(R (R Z1496 u95 95) u125 125),Z2499,Z3957⟩,⟨Z924,(R u98 Z1829 98),Z2768,Z924⟩,⟨(R u82 Z1109 82),Z2074,Z3004,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1182,(R Z2115 u97 97),(R Z3121 u123 123)⟩,⟨(R u65 Z437 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3773⟩,⟨(R Z667 u79 79),Z1536,Z2636,Z4048⟩,⟨(R u18 Z974 18),(R (R Z1901 u97 97) u103 103),Z2859,(R u18 Z974 18)⟩⟩,⟨⟨Z176,Z1235,(R u98 Z2158 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z512,Z1403,Z2335,Z3896⟩,⟨Z715,(R u98 Z1735 98),Z2690,Z4123⟩,⟨Z1025,(R u98 Z1944 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z1025⟩⟩,⟨⟨(R u65 Z232 65),Z1268,(R (R Z2219 u111 111) u123 123),Z3446⟩,⟨Z565,Z1447,(R Z2378 u112 112),Z3935⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z1794 u97 97) u103 103),Z2733,Z4162⟩,⟨(R Z1072 u81 81),(R u48 (R u39 Z2019 39) 48),Z2972,(R Z1072 u81 81)⟩⟩,⟨⟨Z332,(R u18 Z1306 18),Z2247,Z3602⟩,⟨Z617,Z1500,Z2525,(R (R Z3964 u15 15) u79 79)⟩,⟨Z936,(R u98 Z1840 98),Z2782,Z936⟩,⟨(R u82 Z1119 82),Z2083,(R Z3016 u114 114),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1191 32),(R u34 Z2122 34),Z3195⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2309,Z3800⟩,⟨(R Z694 u142 142),(R Z1548 u96 96),Z2653,Z4059⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2878,(R u82 Z997 82)⟩⟩,⟨⟨Z187,Z1245,Z2166,Z3317⟩,⟨(R Z533 u15 15),(R u32 Z1412 32),(R u48 Z2344 48),Z3912⟩,⟨Z719,Z1746,(R Z2696 u114 114),Z4130⟩,⟨Z1038,(R u39 Z1959 39),Z2946,Z1038⟩⟩,⟨⟨(R u65 Z239 65),Z1277,Z2223,Z3493⟩,⟨Z597,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u48 Z2448 48),Z3939⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z1801 34),(R Z2751 u125 125),Z4166⟩,⟨(R u18 Z1081 18),(R u48 Z2031 48),(R Z2990 u50 50),(R u18 Z1081 18)⟩⟩,⟨⟨Z401,(R u82 Z1323 82),Z2258,Z3635⟩,⟨Z638,(R u32 Z1504 32),Z2594,(R (R Z3975 u15 15) u79 79)⟩,⟨Z949,(R u39 Z1854 39),Z2794,Z949⟩,⟨Z1129,Z2091,Z3086,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1202 32),(R u34 Z2132 34),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z452 65),(R (R Z1392 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3823⟩,⟨Z703,(R u32 Z1620 32),Z2664,Z4063⟩,⟨(R u82 Z1007 82),(R u34 Z1918 34),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1254,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3323⟩,⟨Z546,Z1428,Z2362,Z3916⟩,⟨Z723,(R u39 Z1763 39),Z2706,Z4154⟩,⟨(R Z1046 u17 17),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R Z2960 u123 123) u125 125),(R Z1046 u17 17)⟩⟩,⟨⟨Z281,(R Z1286 u81 81),(R u48 Z2230 48),Z3500⟩,⟨Z604,Z1479,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3950⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2757,(R u82 Z910 82)⟩,⟨(R u18 Z1089 18),Z2064,Z2995,(R u18 Z1089 18)⟩⟩,⟨⟨Z405,(R u82 Z1331 82),(R Z2270 u112 112),Z3661⟩,⟨Z651,(R u32 Z1514 32),(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R Z3979 u15 15) u79 79)⟩,⟨Z960,(R u39 Z1868 39),(R Z2802 u114 114),Z960⟩,⟨Z1141,Z2097,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
