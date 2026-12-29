import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2576197 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 106115288719513) (lf 56631493189671) (lf 3408241)) (node (lf 3691175955) (lf 1728707) (lf 1974385) (lf 10469269532)) (node (lf 8117414157133615890572) (lf 614471) (lf 139104664527069) (lf 136351925076026)) (node (lf 62126769446953) (lf 1777753) (lf 3522871) (lf 62126769446953))) (node (node (lf 11476770955) (lf 103916399648939) (lf 66527500754985) (lf 3449251)) (node (lf 84628054252200188107210760) (lf 118210990497927) (lf 1666395641519816754) (lf 1425443)) (node (lf 88521223381137) (lf 63228026200147) (lf 8657969217) (lf 14631329882)) (node (lf 63225610002451) (lf 136903762043033) (lf 3227973) (lf 63225610002451))) (node (node (lf 936836693155217544) (lf 68723839311901) (lf 1630362445917470794) (lf 10201727000)) (node (lf 6107144219) (lf 14564270217) (lf 68727597867093) (lf 1425475)) (node (lf 127005875364007) (lf 8929206034056162730178) (lf 3211543) (lf 138552827412566)) (node (lf 7852204085) (lf 120410617757850) (lf 3408215) (lf 7852204085))) (node (node (lf 14161191059) (lf 35738221944865) (lf 13429788193594314358860) (lf 85772107743256)) (node (lf 981886983818403978) (lf 7315529805) (lf 13872528070710125199416) (lf 12214640694)) (node (lf 12550758539) (lf 14832803989) (lf 3211559) (lf 138553901154406)) (node (lf 101167352135830) (lf 193522637144096) (lf 3359079) (lf 101167352135830)))) (node (node (node (lf 1204363) (lf 105565532897432) (lf 1612345298024710182) (lf 3391859)) (node (lf 10256777044238889312274) (lf 1679555) (lf 13577380161132188991568) (lf 105563585773596)) (node (lf 221207) (lf 7583965261) (lf 139104597278908) (lf 117660629778496)) (node (lf 11879702673) (lf 5973401625) (lf 3506491) (lf 11879702673))) (node (node (lf 13624500363) (lf 103366643826842) (lf 108807751456828358694338600) (lf 3375485)) (node (lf 119307817394327) (lf 5973286983) (lf 134706483585203) (lf 1597475)) (node (lf 88521156264080) (lf 63228026183699) (lf 3195139) (lf 16107044931)) (node (lf 133603213631667) (lf 1117012018828214424) (lf 3342663) (lf 133603213631667))) (node (node (lf 7674638256168252833928) (lf 106115557187741) (lf 15906726115) (lf 12483428410)) (node (lf 6107389979) (lf 7181279307) (lf 112434676557187076642734132) (lf 1425509)) (node (lf 3288670247) (lf 1744981) (lf 3490077) (lf 131956025983066)) (node (lf 31339772796967) (lf 121510733389981) (lf 3293529) (lf 31339772796967))) (node (node (lf 12013756563) (lf 11806492703664302850080) (lf 16980484331) (lf 102264782405656)) (node (lf 10478020867438799962124) (lf 15906480331) (lf 136905641238713) (lf 133053121708086)) (node (lf 1548459) (lf 48934106587159) (lf 3309867) (lf 138554169589866)) (node (lf 35737953558581) (lf 63229100089443) (lf 3211625) (lf 35737953558581)))) (node (node (node (lf 13355786375) (lf 33539064487979) (lf 15504007335) (lf 3178869)) (node (lf 118207768879239) (lf 1745101) (lf 16175177961) (lf 119857237147676)) (node (lf 4362346525) (lf 7583965261) (lf 8658067577) (lf 128655746220096)) (node (lf 16174686353) (lf 8120901705) (lf 3350935) (lf 16174686353))) (node (node (lf 10537246859) (lf 35738222026805) (lf 136905372803273) (lf 3506557)) (node (lf 119309428072601) (lf 14027399367) (lf 134156727763122) (lf 15704342563)) (node (lf 417827) (lf 120410953392339) (lf 3293443) (lf 16913031292)) (node (lf 133053390700723) (lf 190221619118106) (lf 3359055) (lf 133053390700723))) (node (node (lf 3422740499) (lf 139100906021021) (lf 1062978719843958954) (lf 14630912090)) (node (lf 102814874558603) (lf 120410282221707) (lf 139104933028053) (lf 16241770610)) (node (lf 3288670217) (lf 5973385237) (lf 3490079) (lf 15704342629)) (node (lf 1396146674501828630) (lf 1135028616763703500) (lf 3318163) (lf 1396146674501828630))) (node (node (lf 86321931657363) (lf 106115221553312) (lf 16980484301) (lf 119856968712216)) (node (lf 121506572230797) (lf 14027432077) (lf 136905573990584) (lf 13087752250)) (node (lf 1941681) (lf 1540279456911376406) (lf 3309873) (lf 136355683172466)) (node (lf 66524816023607) (lf 128658297348290) (lf 3457387) (lf 66524816023607)))) (node (node (node (lf 84122371432583) (lf 1414163272303001642) (lf 66528037642343) (lf 3252619)) (node (lf 819738705199775878) (lf 56630687899719) (lf 1990771) (lf 131951865233436)) (node (lf 532513) (lf 131955422757064) (lf 8658034801) (lf 138551351017536)) (node (lf 63225610018867) (lf 136903762043093) (lf 3522881) (lf 63225610018867))) (node (node (lf 97316510998665) (lf 68723570860085) (lf 59930565173323) (lf 3441023)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 66528306159701) (lf 16912449571)) (node (lf 56628540153895) (lf 133605361377491) (lf 3482023) (lf 128657222615126)) (node (lf 4094074931) (lf 990912328639266970) (lf 3277139) (lf 4094074931))) (node (node (lf 5570453523) (lf 16980091037) (lf 68726792478797) (lf 16107307120)) (node (lf 120409073868939) (lf 1053954476615417994) (lf 2039929) (lf 105565330604086)) (node (lf 163831125205026) (lf 16443416787) (lf 3227941) (lf 128658296356966)) (node (lf 101717107957911) (lf 1135028616360984732) (lf 3490145) (lf 101717107957911))) (node (node (lf 1237015) (lf 680003) (lf 1925351) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 8707854109071898132620) (lf 1711438235534524524) (lf 126456320278586)) (node (lf 1062952877965000844) (lf 118761685926038) (lf 3326259) (lf 1062952877965000844)) (node (lf 66524816023605) (lf 860261) (lf 3309933) (lf 66524816023605))))) (node (node (node (node (lf 1138823) (lf 136902151184567) (lf 1612345848116297798) (lf 3457393)) (node (lf 5838659603) (lf 1859779) (lf 62129722695761) (lf 11678220316)) (node (lf 2214813719) (lf 183623811153990) (lf 139104664395965) (lf 138550948364346)) (node (lf 167130062790696) (lf 5973401685) (lf 3211577) (lf 167130062790696))) (node (node (lf 13624254603) (lf 103916399648923) (lf 66528037642313) (lf 3506553)) (node (lf 84122774184073) (lf 127008023044231) (lf 1666395641519685682) (lf 12214255651)) (node (lf 106113677893785) (lf 63228026216531) (lf 1056833) (lf 15436636262)) (node (lf 92487031301390908245950482) (lf 136903762026649) (lf 3260741) (lf 92487031301390908245950482))) (node (node (lf 936845489248239752) (lf 11658630518499585720348) (lf 1630362445917470762) (lf 10470162460)) (node (lf 50031738724379) (lf 15638012041) (lf 68727597867061) (lf 1597614)) (node (lf 127005875298439) (lf 8043744303020015894674) (lf 3490073) (lf 14630559834)) (node (lf 4094074901) (lf 139103053766869) (lf 3424599) (lf 4094074901))) (node (node (lf 10403111059) (lf 11806492703664571351088) (lf 139104396091627) (lf 10200834072)) (node (lf 981886983751221386) (lf 5436448781) (lf 13872528070710125068344) (lf 126456051843126)) (node (lf 15772115115) (lf 16443416725) (lf 3309863) (lf 131957099724906)) (node (lf 101167352037526) (lf 193522637078560) (lf 3424615) (lf 101167352037526)))) (node (node (node (lf 1597579) (lf 136352328261814) (lf 15638257891) (lf 3424627)) (node (lf 100615582834835) (lf 1745091) (lf 13577380161132188991536) (lf 10469531676)) (node (lf 157232310468630) (lf 663625) (lf 139104060407996) (lf 119859653066816)) (node (lf 106114751783057) (lf 66526426882121) (lf 3522875) (lf 106114751783057))) (node (node (lf 909820593553113227) (lf 103366643761306) (lf 108807751488355205353373736) (lf 3391869)) (node (lf 101715094462601) (lf 7047028807) (lf 133605898215603) (lf 14362001443)) (node (lf 105563922071704) (lf 102157552558725185994768402) (lf 3227907) (lf 16107724912)) (node (lf 133602945163411) (lf 1794139) (lf 3162443) (lf 133602945163411))) (node (node (lf 1204243) (lf 139101174472891) (lf 15906726091) (lf 12886081600)) (node (lf 10404369013426366930962) (lf 7181393995) (lf 139104933028083) (lf 15436464230)) (node (lf 3825541159) (lf 5973385299) (lf 3359007) (lf 136354072559706)) (node (lf 31339772796951) (lf 139103053766813) (lf 3359067) (lf 31339772796951))) (node (node (lf 14161240211) (lf 106115490054320) (lf 15906726093) (lf 105563317338136)) (node (lf 121506840682651) (lf 13758980237) (lf 136905641107641) (lf 136351656640566)) (node (lf 1941675) (lf 47834326425623) (lf 3326251) (lf 133057014022256)) (node (lf 66524279136309) (lf 106993846205060452603936802) (lf 3309929) (lf 66524279136309)))) (node (node (node (lf 11208417415) (lf 33539064487963) (lf 127008828350631) (lf 3277173)) (node (lf 118209782161559) (lf 116561924391106) (lf 16175145137) (lf 10469810204)) (node (lf 270365) (lf 7583965257) (lf 8658067569) (lf 131954281152576)) (node (lf 132504104607889) (lf 5973286937) (lf 3375425) (lf 132504104607889))) (node (node (lf 10537279629) (lf 35738222026781) (lf 131957033582792) (lf 3359103)) (node (lf 6789122479188201341064) (lf 14564270279) (lf 133605831098546) (lf 16107044899)) (node (lf 811043) (lf 133605092925651) (lf 3326211) (lf 119861129461846)) (node (lf 133053122240658) (lf 1558295504352788506) (lf 3457359) (lf 133053122240658))) (node (node (lf 5570224147) (lf 12953559197) (lf 1941613) (lf 1179749)) (node (lf 120407060603019) (lf 129206375243915) (lf 136355885498580) (lf 16644423800)) (node (lf 7046832169) (lf 7852433429) (lf 3522847) (lf 16107044965)) (node (lf 1396146674501730326) (lf 995415378645057692) (lf 3375457) (lf 1396146674501730326))) (node (node (lf 117108525703317) (lf 869298094524989600) (lf 1974507) (lf 10201374744)) (node (lf 121508719763613) (lf 15906611405) (lf 1121530463204868280) (lf 117660227125306)) (node (lf 1548429) (lf 1540278906820018198) (lf 3162419) (lf 138554706460786)) (node (lf 66524279136297) (lf 133056343859394) (lf 3506539) (lf 66524279136297)))) (node (node (node (lf 110511187435657) (lf 1414163272303001626) (lf 62129454243913) (lf 3375481)) (node (lf 1253401) (lf 6912925767) (lf 64329148555347) (lf 133051376877596)) (node (lf 2214830105) (lf 1728595) (lf 1056889) (lf 14362001475)) (node (lf 63225878454323) (lf 119311441764505) (lf 3547567) (lf 63225878454323))) (node (node (lf 114908697043081) (lf 68723570860061) (lf 59930565173291) (lf 3473791)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 66528306159669) (lf 12215238710)) (node (lf 1324087979945549858) (lf 120410953375891) (lf 3514795) (lf 131955757547606)) (node (lf 7852171315) (lf 120960977617050) (lf 3293523) (lf 7852171315))) (node (node (lf 10134659219) (lf 1581121) (lf 68727060930637) (lf 16241524850)) (node (lf 837755303000948874) (lf 1679437) (lf 66528306077785) (lf 13087719478)) (node (lf 163834346430498) (lf 14832836821) (lf 3260709) (lf 131956831289446)) (node (lf 101717107859607) (lf 5973352481) (lf 3514795) (lf 101717107859607))) (node (node (lf 1677910035) (lf 811075) (lf 1925295) (lf 133051108442136)) (node (lf 8117414157133615939732) (lf 5436432455) (lf 14020102025498824900668) (lf 128655343566906)) (node (lf 11745452199) (lf 972895731106496662) (lf 3359031) (lf 11745452199)) (node (lf 66524816023593) (lf 893029) (lf 3342701) (lf 66524816023593))))) (node (node (node (node (lf 1204359) (lf 136901614297241) (lf 1612345848116297766) (lf 3482023)) (node (lf 47832446984211) (lf 11953940565911115726914) (lf 62129722499121) (lf 100066027552796)) (node (lf 270363) (lf 1712209) (lf 139104597410012) (lf 12885450816)) (node (lf 167133284016168) (lf 5973401673) (lf 3359035) (lf 167133284016168))) (node (node (lf 11476885643) (lf 102816351084699) (lf 66528037642281) (lf 3187075)) (node (lf 101715094462613) (lf 1035937878814244998) (lf 1666395090623021106) (lf 12482723875)) (node (lf 106113677893777) (lf 50033618214931) (lf 3162371) (lf 15704342595)) (node (lf 92487031319405306755432466) (lf 136903761928345) (lf 3293509) (lf 92487031319405306755432466))) (node (node (lf 936845490254913676) (lf 11658900734477227950108) (lf 1630362445917274154) (lf 1425552)) (node (lf 3959644179) (lf 1663051) (lf 112434528969722038816768052) (lf 14362722390)) (node (lf 126455515504774) (lf 8929188018558074372242) (lf 3522841) (lf 126458467762266)) (node (lf 7852236853) (lf 121510733455517) (lf 3473751) (lf 7852236853))) (node (node (lf 12013723795) (lf 11806492703664571351072) (lf 132507057873101) (lf 11678187544)) (node (lf 1286173) (lf 14027432139) (lf 13872528070709319761976) (lf 128655075131446)) (node (lf 102816082649227) (lf 9003002018649834406036) (lf 3162411) (lf 133056611369066)) (node (lf 100617260679318) (lf 1585337443484827680) (lf 3457383) (lf 100617260679318)))) (node (node (node (lf 1597587) (lf 136351858475160) (lf 128108608643271) (lf 3506547)) (node (lf 118207768879251) (lf 1679561) (lf 13577380161132188794928) (lf 13087506460)) (node (lf 1318945) (lf 7583965257) (lf 1139544861982818492) (lf 12885729344)) (node (lf 12953460881) (lf 8120901717) (lf 3277117) (lf 12953460881))) (node (node (lf 86321394720907) (lf 102816283967642) (lf 136905372803303) (lf 3416479)) (node (lf 119307280507017) (lf 5973352521) (lf 134156727894226) (lf 14630469667)) (node (lf 319523) (lf 102158438002440724053245970) (lf 3260675) (lf 16241279043)) (node (lf 133603213598867) (lf 190221619183690) (lf 3244363) (lf 133603213598867))) (node (node (lf 1543675923) (lf 12685107357) (lf 130307900334283) (lf 1597584)) (node (lf 102814874558611) (lf 12175328519691929477186) (lf 136905641320661) (lf 15704899690)) (node (lf 7046766631) (lf 7852433491) (lf 3408159) (lf 138553095848026)) (node (lf 11437233557518980268054) (lf 139103053717661) (lf 3391835) (lf 11437233557518980268054))) (node (node (lf 14161436819) (lf 106115490054304) (lf 139104396091597) (lf 10201096216)) (node (lf 86322065875085) (lf 14832771277) (lf 136905574121688) (lf 138550679928886)) (node (lf 1548465) (lf 1540279456911474758) (lf 3211569) (lf 136355548954736)) (node (lf 35737953558569) (lf 106994141370980030466244642) (lf 3342697) (lf 35737953558569)))) (node (node (node (lf 13355901063) (lf 33539064422427) (lf 1044962122311188646) (lf 3309941)) (node (lf 118209782145171) (lf 1630279) (lf 132507057856721) (lf 126454307012636)) (node (lf 4362346521) (lf 132505178579089) (lf 1056893) (lf 133053792796736)) (node (lf 1466419) (lf 8120901657) (lf 3408193) (lf 1466419))) (node (node (lf 112710479126669) (lf 68723839311931) (lf 136355080093896) (lf 3383707)) (node (lf 7969714099905612644488) (lf 15638012103) (lf 2007157) (lf 16241279011)) (node (lf 1315106070263562274) (lf 118211795902611) (lf 3350935) (lf 14362124374)) (node (lf 133053390676114) (lf 121510733439131) (lf 3490127) (lf 133053390676114))) (node (node (lf 3422773267) (lf 16980123837) (lf 68727060930667) (lf 15436218470)) (node (lf 120409073885339) (lf 129207314768011) (lf 138554908754132) (lf 16912859260)) (node (lf 7046897705) (lf 14564368595) (lf 3178789) (lf 16643981413)) (node (lf 1396146124410372118) (lf 1135028616763703452) (lf 3408225) (lf 1396146124410372118))) (node (node (lf 116558434312338) (lf 581699) (lf 1974503) (lf 126454038577176)) (node (lf 121508719730837) (lf 14832738445) (lf 136904768684216) (lf 119859250413626)) (node (lf 1941693) (lf 119311441748119) (lf 3277107) (lf 138555109113976)) (node (lf 66524279136281) (lf 133056612294850) (lf 3178861) (lf 66524279136281)))) (node (node (node (lf 109960827576454) (lf 1414163272302936090) (lf 62129454243881) (lf 3408249)) (node (lf 31338296188951) (lf 12027736550504451858498) (lf 64329148424243) (lf 136349911810076)) (node (lf 4362346525) (lf 50033618231379) (lf 8658034753) (lf 14362894422)) (node (lf 32439284424723) (lf 136903762043081) (lf 3178821) (lf 32439284424723))) (node (node (lf 114910844559497) (lf 35738221977629) (lf 59930564976683) (lf 3506559)) (node (lf 1269787) (lf 14027399305) (lf 68727329415253) (lf 12483674170)) (node (lf 1324114368224616482) (lf 133605092909203) (lf 3547567) (lf 133055269191766)) (node (lf 4094107701) (lf 120960977551514) (lf 3342675) (lf 4094107701))) (node (node (lf 10403094675) (lf 35738222010417) (lf 13429734148749317144652) (lf 16644178040)) (node (lf 981870491076804746) (lf 5436448843) (lf 66528305946681) (lf 117659958689846)) (node (lf 12550791339) (lf 16443449557) (lf 3309861) (lf 133056342933606)) (node (lf 100617327796375) (lf 193522637144144) (lf 3539297) (lf 100617327796375))) (node (node (lf 3691192343) (lf 1630403) (lf 1892527) (lf 136349643374616)) (node (lf 8117414157133615939724) (lf 663627) (lf 1711438235534524476) (lf 131953878499386)) (node (lf 96768768688294) (lf 118761685827734) (lf 3408183) (lf 96768768688294)) (node (lf 66524816023577) (lf 958565) (lf 3285391) (lf 66524816023577))))) (node (node (node (node (lf 1597575) (lf 136902151184537) (lf 1612345848116068390) (lf 3506545)) (node (lf 5838921751) (lf 1646787) (lf 62129454063665) (lf 102265050841116)) (node (lf 270359) (lf 663629) (lf 139104597409980) (lf 13087801408)) (node (lf 12953460911) (lf 8120901719) (lf 3391803) (lf 12953460911))) (node (node (lf 13624369291) (lf 103366643826858) (lf 108807456308923179341512744) (lf 3219847)) (node (lf 101715631349911) (lf 1646665) (lf 134706483716275) (lf 12885426211)) (node (lf 106113677861009) (lf 63227757748243) (lf 3187075) (lf 15705071722)) (node (lf 102816619585683) (lf 977398781112287384) (lf 3342661) (lf 102816619585683))) (node (node (lf 936845490254913672) (lf 12953559227) (lf 1630361895557480490) (lf 12214992950)) (node (lf 6107127827) (lf 6107537483) (lf 112434676543674628493180980) (lf 14631157850)) (node (lf 126456052375686) (lf 8929206032956583854226) (lf 3244315) (lf 128657491050586)) (node (lf 1499191) (lf 139103053766861) (lf 3490135) (lf 1499191))) (node (node (lf 14161207443) (lf 11806492703664571285536) (lf 16175177963) (lf 100065759117336)) (node (lf 10478020867438799962132) (lf 14832738507) (lf 136905641238745) (lf 131953610063926)) (node (lf 1450155) (lf 1761367) (lf 3244331) (lf 136355146301546)) (node (lf 1515577) (lf 1859683) (lf 3506535) (lf 1515577)))) (node (node (node (lf 106662426919046) (lf 1531963) (lf 15504007367) (lf 3539315)) (node (lf 100615582834823) (lf 1745097) (lf 13577380161131920359472) (lf 117658213859356)) (node (lf 2214830105) (lf 925777) (lf 3129472) (lf 126456722931776)) (node (lf 16174817457) (lf 5973385241) (lf 3326269) (lf 16174817457))) (node (node (lf 9731940491) (lf 1548349) (lf 136904835915977) (lf 3441021)) (node (lf 119307280490633) (lf 7047094345) (lf 134156727894194) (lf 15435874339)) (node (lf 352291) (lf 102158438020455122562727954) (lf 3285391) (lf 16644595832)) (node (lf 102266796662930) (lf 190221619183642) (lf 3293515) (lf 102266796662930))) (node (node (lf 1812111379) (lf 16980091067) (lf 15772442827) (lf 14362476630)) (node (lf 120407060603027) (lf 129207314784459) (lf 139104664576213) (lf 16107552880)) (node (lf 3825606697) (lf 7852466261) (lf 3440927) (lf 15435874405)) (node (lf 1396146674501828646) (lf 139103053652125) (lf 3490139) (lf 1396146674501828646))) (node (node (lf 7748434236364146507923) (lf 106115489988768) (lf 16980517101) (lf 117657945423896)) (node (lf 121506572230805) (lf 15906513101) (lf 136905574121656) (lf 105565599039546)) (node (lf 1450125) (lf 1540279456911474710) (lf 3244337) (lf 138554572243056)) (node (lf 35737953558553) (lf 133606435250403) (lf 3391851) (lf 35737953558553)))) (node (node (node (lf 13356032135) (lf 32439015923739) (lf 1908841) (lf 3342709)) (node (lf 118209782145159) (lf 6912811079) (lf 1085497268139327664) (lf 128653330300956)) (node (lf 270361) (lf 132505178546321) (lf 8658067521) (lf 136352327729216)) (node (lf 32439284441139) (lf 103972048106303450790821912) (lf 3506497) (lf 32439284441139))) (node (node (lf 13758505101) (lf 33539064504349) (lf 1925227) (lf 3408255)) (node (lf 7969822190145161576596) (lf 13490512009) (lf 68727597867123) (lf 16643981347)) (node (lf 1368103) (lf 133605361361107) (lf 3449251) (lf 126458199326806)) (node (lf 3825639475) (lf 120960977617098) (lf 3162451) (lf 3825639475))) (node (node (lf 5570256915) (lf 139101174472861) (lf 62129722712141) (lf 15704653930)) (node (lf 120409073868947) (lf 1053962173263995074) (lf 138555110105300) (lf 102266795671606)) (node (lf 1400875) (lf 14832804051) (lf 3195173) (lf 16912449637)) (node (lf 101717107957927) (lf 1135028616763637916) (lf 3440993) (lf 101717107957927))) (node (node (lf 116558702747794) (lf 614467) (lf 1974447) (lf 128653061865496)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 2072701) (lf 12483076154)) (node (lf 1941645) (lf 118761685926086) (lf 3309875) (lf 1941645)) (node (lf 35737953542169) (lf 827491) (lf 3244397) (lf 35737953542169)))) (node (node (node (lf 109961364447366) (lf 1414162721943142426) (lf 66527500755017) (lf 3424633)) (node (lf 84628054252200188107210772) (lf 127008023060679) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 4362346521) (lf 63227757764691) (lf 1056881) (lf 14630469699)) (node (lf 63225878470707) (lf 119311441666201) (lf 3195205) (lf 63225878470707))) (node (node (lf 792721505079361672) (lf 68723839311925) (lf 58830516477995) (lf 3539327)) (node (lf 3959660571) (lf 15638143177) (lf 68727329415221) (lf 12886327360)) (node (lf 100617059360903) (lf 133605361344659) (lf 3383707) (lf 136353804124246)) (node (lf 3825639445) (lf 990912328639266970) (lf 3359063) (lf 3825639445))) (node (node (lf 12013707411) (lf 35738222010401) (lf 13429788191944845590604) (lf 16912613500)) (node (lf 981886983818403986) (lf 7315497035) (lf 13872528070710125199448) (lf 119858981978166)) (node (lf 11745452171) (lf 16443482325) (lf 3326245) (lf 136354877866086)) (node (lf 101167352135846) (lf 193519952724000) (lf 3309923) (lf 101167352135846))) (node (node (lf 5838675991) (lf 1663171) (lf 131957100691630) (lf 138548666662936)) (node (lf 8117414155484147122316) (lf 663623) (lf 1711438235534458940) (lf 133053390143546)) (node (lf 1450033) (lf 118211594469526) (lf 3424567) (lf 1450033)) (node (lf 94300641405253634983526424) (lf 1892455) (lf 3375473) (lf 94300641405253634983526424))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a3bbc33906ed 0x9ec2014779861e 0x4cc202477b84ea 0xae4149477d825a) (w 0x178631a85e08eff 0x164c2a5c6350a95 0x1e0e1ca86748f03 0x19e23c2c6350b25)) (q (w 0x42a3c3c76d072a 0x14f42cc47898192 0x1d7a3c5c2690b33 0x2f411447838f06) (w 0x1e3e310861e8f1b 0x175a3c8c39f0525 0xf923c9c61f0c42 0x106426f47958232))) (q (q (w 0x1e662a585d28f2f 0x14fe29f86330a1d 0x138a3cdc6350c35 0x18ca30fc5370c3e) (w 0x1e7e2e9879d8c6a 0x1e8e1f287a18a1e 0x15722c2c6350b09 0x1e9609a85a50ba2)) (q (w 0x14e42f247a7850a 0x186a3d5c4090f53 0x1eb6287879d8f3a 0x79c0f047af8f2e) (w 0x1ece172877e8f63 0x17da3dac53d0aa5 0xa1422f85a10c32 0x1ede31e850e88bf)))) (q (q (q (w 0x1ee6287853d0c7d 0x8cc34c45538aa6 0x1ef603c81e08f77 0x1e8a3dfc09106f9) (w 0x6b400747c1870e 0x155431285728f87 0x73a2b9c1350346 0xae41be47c583e2)) (q (w 0x8bc3c647c78562 0x5a40b585068f1b 0x1f2e2c285928f93 0x12c23e6c3a109e9) (w 0x18b42ea47cf8996 0x1c7400747d18c56 0x1f562ed85d88fa7 0x18142d947d78b2e))) (q (q (w 0x16d62ed85b48b67 0xf8a29bc5370afd 0x18b42ca457f8f32 0x18d42e545958c56) (w 0x161a3ecc5d30b97 0x148c37745878c5a 0x1f76291870a8fb7 0x3a3efc721001d)) (q (w 0x1c1c00747e18e62 0x1f96378800e8fc7 0x9b43f3c16d04e1 0x1fae31c850e8fd3) (w 0x1e423dcc7b90b01 0x2406f47918736 0x3406d40df81c2 0xa041db40e18016))))) (q (q (q (q (w 0x18d42bd47ed84fe 0x1fbe0ca821a8af7 0x153a3f8c6210b85 0x1b6c00747f38a6e) (w 0x9540c3826e8feb 0x1b740f8873e8fef 0x5040f247f98e12 0x1ff61e382928ff7)) (q (w 0x1ffe36e83870dd5 0x2ea400c62d0c55 0x14ec2a84803840e 0x160c31385568a77) (w 0x8140f04551826a 0x69429785748b07 0x1674142452f8ab6 0x201612a826e8aeb))) (q (q (w 0x14d609a85350abd 0x6fe14281bf0f49 0x89a2afc4cb09e1 0x1e96123826b02ce) (w 0xdfa403c7d704cd 0x12ba404c27d0502 0x18d42d8480b8996 0x18b42e6480d8ba6)) (q (w 0x145c2888716901f 0x204e26584ec9023 0x2056291851b0e2d 0x1da40bc18f04dd) (w 0x16e02d836101ea 0x1a7a03bc0df0055 0x18ca07ac2350466 0x1e1628782670f0a)))) (q (q (q (w 0xc8c38a48198482 0x90436a481b8e16 0x1064203481d8d06 0x1d542a881fe903f) (w 0x1546361800e83ff 0xcd61cd833506f1 0x208637c80bf0d29 0x1db231ec5db0c79)) (q (w 0x782411c51f0a36 0x180a412c08b034e 0xe1c36945398a72 0x188430548278d8a) (w 0x86010803e8c17 0x165627e859504c9 0x86a414c59304c9 0x189429247cb8f96))) (q (q (w 0x4d400085551057 0x18263168608905b 0x20be3b381f10e21 0x149629385250001) (w 0x19f2293c8010c01 0x1afa300c1ef03e2 0x162a418c6bb03e2 0x12dc27e453d8a7a)) (q (w 0x20ce20c84e48b17 0x1cba41ac4b50a09 0x1ff241bc70703e2 0x20e61db87fd8786) (w 0x20d624f84531069 0x14122f8c6050be1 0x67c10d483b89a6 0x17be31685ee907b)))))) (q (q (q (q (q (w 0xf0241fc53d0431 0x16da420c27f0502 0x100a2dbc59d0c4a 0x18942d54843882e) (w 0x211612585088b57 0x1c5a423c45509fd 0xce41e0484983ea 0x213631085e29097)) (q (w 0x213e009801706fd 0x16c2428c35b0525 0x6540f2479b8f36 0x215626a84ec90a7) (w 0x1c4242bc62d0b81 0x110242cc70f07d2 0x12d42764835906a 0x13b242ec41710b7))) (q (q (w 0x17c4222485f8866 0x218e0bf827090c3 0xa14000882b0b39 0x11f423d83f08b3b) (w 0x65c0ce882c9057 0x67628184d6832f 0xc6018825301ed 0x792432c20d04d9)) (q (w 0x6a411648678352 0x21ae123822a90d3 0x1412436c22f0a15 0x14f410d486f86ba) (w 0x1454291871890e3 0x201e40383e090e7 0xf561ea829107ad 0xde21ebc5db0c0d)))) (q (q (q (w 0x1e443df48758672 0x21de1af84ac8f7f 0xde243cc3370776 0x4d243dc37f0566) (w 0x1e641f0452f8a5e 0xf0417383ba90fb 0x220603f810a90ff 0x1532441c1a90965)) (q (w 0x1e7427148858c5a 0x221e25b879d8a1e 0x18da444c7a107c1 0x143c1d6888b901e) (w 0x1672447c515111b 0x9c16c4891858e 0x1412449c3bb076e 0x904132489582ea))) (q (q (w 0x85c25248978a2e 0x11542204899888e 0x2276091826c9137 0x1e24442c8850b99) (w 0x167244fc0c90762 0x143a450c325063a 0x1816302863b8c76 0x3041d845e58bca)) (q (w 0x57c00748a38596 0x229e3cc83e4914b 0xf82454c0bf0215 0x1832455c3af0fb2) (w 0x18362e7849f0bb6 0x12ba1ebc3d70bb1 0xc4c24448ad8352 0x1ee40e848af8836))))) (q (q (q (q (w 0x203640683028f73 0x154c08548b187ca 0x1fce3f981d09167 0x217a45ac4630da9) (w 0x22d436748b788ce 0x22e628c8511116b 0x22d245dc22d0d79 0x42a45ac51f0a2a)) (q (w 0xc3c24448a7914e 0x22fe016802a917b 0xf82460c30b07c9 0xc3c36748c3872a) (w 0x44c34148c587ca 0x177c1f68402918f 0x232e31b850e9193 0x1992466c62b0c5a))) (q (q (w 0x18a427c48cf822e 0x234628786330c6a 0x18f6287863d0b8d 0x235614d88d386e2) (w 0x1a0a46bc5530f11 0x18b431b48d984a2 0x119c36748db8c56 0x169e2d3828488cf)) (q (w 0x27408680b70cc9 0x138c1f0837103ce 0x18b430e85d50b82 0xd8c36a84f90c56) (w 0x27625a835d099e 0x18d430d879708cd 0x119e25a850f0c66 0x1e4315885706e1)))) (q (q (q (w 0x133c36a809d09f2 0x21c469409d896a 0x133423386d28b83 0x17942014467895a) (w 0x19922f2c6cf0832 0x2ac01f461d8126 0x215e18283e28c57 0xd7446ec4490959)) (q (w 0x2372470c37711bf 0x176c2e348e3899a 0x143c46d84fe8b8f 0xa6c04e88dc91b7) (w 0x1b4c362882708a6 0x1b0c15288e111c6 0x14f431f48e18d96 0x2396287821f11c7))) (q (q (w 0x239e2ee8599112d 0xde22c0c59b0b01 0x237c474c377002a 0x1b2c253846691bf) (w 0x119c22484b288cf 0x23ae08f888888cf 0x22da233c46711b9 0x238446f8827099a)) (q (w 0xf72233c4670702 0x13fa46ec48907ae 0x18c62ec85db0c62 0x1b3a233c47908cd) (w 0x145436a48df8a3e 0x119e45a846691c3 0x22d647482a506ed 0x1224301c6050c05))))))) (q (q (q (q (q (q (w 0x119c23582928c0b 0x1f641f144678d86 0x23be102866491db 0xa4c1aa835910bd) (w 0x11ae23386c308d6 0x114c28f830f0c09 0x1b3c23586d30832 0x21c085446b8d96)) (q (w 0x23ce3d684e491e3 0xdb247ac4190805 0x4241d948f78c7a 0x170c1b980831122) (w 0x18e431686210b9a 0x23dc1c5850f0c6e 0x1b0414d88b70da6 0xd2418d86c90d42))) (q (q (w 0xcdc363835906aa 0x119414983330d8a 0x1b2c23386c308d6 0x22e445b86d28717) (w 0xa4c1aa83590716 0x119c361846b08ca 0x119e03381e08717 0x1aea235c8950a11)) (q (w 0x168414245c391de 0x173604381d08b43 0x149e244852709f1 0xe2a316c4170911) (w 0x10b4276438b88f2 0x225610181e28c6f 0x141245bc7a107b9 0x23446748b98996)))) (q (q (q (w 0x22da477c6c3001e 0x227247cc30f0702 0x1a0c35f82070fce 0x45c08981190cca) (w 0x18d42e983e3021a 0xc3c3f3c50f0c66 0x6402048fb8d9e 0x1b3c28f88fa91fb)) (q (w 0x106c2e888c891ff 0xc9400088a10a62 0x18d42f385bf06da 0xf742ec85d30bb6) (w 0x13d22dfc30f0536 0x3241d848c98866 0xdfc04983a89203 0x1694142490386ee))) (q (q (w 0x100c2e88297120b 0x12b409a83e70aba 0x12d426084c3029e 0x181c3cb84e5091e) (w 0x17642ed86230bce 0xc3c20c851907ba 0x179e1f384ac8bb3 0xf72303c4d70959)) (q (w 0x60a311c5190ba6 0x123c20281190292 0x174c2ff85e307c6 0x18cc31c86350c42) (w 0x16942e885710a1e 0xf9c1c8838d050a 0x1b0427b86070bb2 0x106428c86c90d42))))) (q (q (q (q (w 0x117a2b8c30f0da6 0x188c2448391071a 0x146436486c10bfe 0x146428745e38832) (w 0xc3c2f186350c66 0x10dc36582db0d9e 0x1b3c36982db0ae2 0x1b0c14988ff0d96)) (q (w 0x10240a6842a8ae3 0x23433245e38806 0x18861c0839506f2 0x1af2311c1910c89) (w 0x18ce06480c111b2 0xa122b8c4730ae1 0xe6445a45b78b6e 0x16c43bc46398d86))) (q (q (w 0x16fc2e982c70c6a 0xa6c187838107ba 0x11cc36788df10be 0x126436486a10d82) (w 0x16c626686cb086e 0x46435f81930c89 0x173e2ed85ce8c6b 0x15c431c85b10d89)) (q (w 0x217c1ad83b68b63 0xf02227c473089e 0x238c287463981b2 0x16c422786c691b3) (w 0x113e2b884cd095a 0x16fa2d8c1171111 0x11cc36745bf88b6 0xa6c04e85bf11bf)))) (q (q (q (w 0x1b0445a86c5104e 0x126436186c90d42 0x1b2c22786d3086e 0x15c426786d506ba) (w 0x1de43cd8796813b 0x1b14413829b11be 0x1b1c1db82c5116a 0x113c36986c3013a)) (q (w 0xd7c1ae84b50d96 0x116c46e409d8ae2 0x1b3c18784190bb2 0x1b2435086c108e6) (w 0xe04365844f0da6 0x15c41ad85050daa 0x17922b8c38b013a 0x1b4c36586c50536))) (q (q (w 0x22d423984ad07ce 0x15c404e844f0d86 0xd960398364813b 0x11722b8c8e707c1) (w 0xa142d285d10bf2 0x16fe46c821a8b4b 0x1afc41881fd0c39 0x143c3cf83e28bb3)) (q (w 0x1876117826a8bcb 0x113c369851b0139 0x143c44583ae813b 0x1e6e1248228889f) (w 0x1de23cfc29b0605 0x11e404e48318536 0x222e09b8404813b 0xfca46cc20309e1)))))) (q (q (q (q (q (w 0xa041a143f38506 0xd1e14083468687 0xd121a0c2810681 0x9f415243458502) (w 0xb6613f82d8854b 0x1eca16bc27f05ad 0xd7c0ce47b384fe 0x56e097815a833b)) (q (w 0x109a3cbc5190f2d 0xff4263442787f2 0x1e562918794898f 0xb3214ec2750539) (w 0xfe421442cd84ee 0x10ae1fc842a8853 0x1312264c3fd0991 0x4c40d244c587fa))) (q (q (w 0x68e09881a2834b 0x118209dc12d0275 0xfec22e446187f6 0xcbe13c832e88bb) (w 0xcb2195c2790655 0x4bc0ac432d84f2 0x4f6096813c82b3 0xfb21f5c13307d5)) (q (w 0x23419a43ed8266 0x15ce0988572866b 0x22420ffc6b703fd 0x148c403489184ee) (w 0x228613c88a0900f 0x240cc5171031 0x14cc00045318a62 0x14a629480008a67)))) (q (q (q (w 0x2295c52b0001 0x155409a40018a5a 0x15562ab81348a5b 0x4d22abc5590269) (w 0x157409a45598ab6 0x156e2cf8284826b 0x143a142c5a30509 0x176c2a1450f8c7e)) (q (w 0x15262ed85488a87 0x15922a2c59b0a89 0x189c294455d8c4a 0x155631385548a53) (w 0x14aa2adc6270ab5 0x18642ab452b8c32 0x159630c85a08aaf 0x1562000c5fd0001))) (q (q (w 0x17f414245598bfa 0x166e2e885ae850b 0x17222cfc5d10b75 0x174429845a18ba2) (w 0x168e2e889048a63 0x15e22b5c5910ad5 0x16442c745798b22 0x14ce2c885328b1f)) (q (w 0xfb21f5c27b07d5 0xfdc1f543ed84f6 0xfb61fb83ec87d7 0x3a2c8c28307e1) (w 0x1c8c00745af8506 0x1726395800e8b77 0x3a2e8c68d001d 0x1c9c00745db8e5e))))) (q (q (q (q (w 0x1866326800e8bfb 0x1792312c5151111 0x4241b946278a2a 0x1fac40787f10766) (w 0xb2c3cf463f9196 0x1a362c3821a8c9b 0x13823cfc1d9035d 0x186c24584fb04ba)) (q (w 0x232c29f85391002 0x8cc132425d8c76 0x238e40788ca91bb 0x12ba446c2cb1119) (w 0x1e9a473c34300da 0x9aa20fc41f0842 0x9406e48ff89d2 0x8a2483c229120b))) (q (q (w 0x242e116890982d2 0x1232486c53f0b25 0x14c42bb46038c06 0x1a36346854c8aef) (w 0x21da487c0c111e1 0xd64259487786ae 0x17c431d4911895e 0x244e36686cf1136)) (q (w 0x9ba48ac1750a11 0x238c451491784a6 0x246e18d85e69233 0x16f248ec90d04d1) (w 0xc6c258491f8a66 0x248e22a88da9243 0x1872492c1950f61 0x1154301461d83ce)))) (q (q (q (w 0x6a448488688c07 0x249e19e837e9213 0x13f2494c3291121 0x11e4366492b919a) (w 0x24be0f3826c925b 0x99244bc90d112d 0x22141d7490d921a 0x24ce191844e9263)) (q (w 0x1424341836301f5 0xd8e05e86330182 0x1ef2431c8630919 0x168c2f547bd832a) (w 0x23a40318550926b 0xedc1dd802706f2 0x1e9a49cc331126f 0x1154244493b88b6))) (q (q (w 0x170e47885c2927b 0xeda49fc4d10a09 0xc0c18d8941858a 0x1edc3f885b506e6) (w 0xc6c1bc49438fd6 0x79c25a84f0928b 0x12d4293494789fa 0x252e11a87849293)) (q (w 0xeb24a6c20309e9 0x80444e460d8c1a 0x254614a837e929f 0x1b3c4a9c30f116d) (w 0x255e31a849692ab 0x11b41ee8889060a 0x109a4acc7b70faa 0x12b42f483f107fe)))))))) (q (q (q (q (q (q (q (w 0xabc183831b0ab6 0xd2426783dd075a 0x105c0aa89590526 0x1e3c40787d509be) (w 0x1fac46587b70f3a 0x1b2436186cd0596 0x120436886c70d82 0x1102157c6d308e6)) (q (w 0xf9c2fb834988c2 0xc2c18384ad0aca 0xeb41ee831b063a 0x1edc40785ef0faa) (w 0x1b0436482cb1196 0x1b324acc4b50902 0xabc4ac895b88e6 0x1b4436a86c70d8a))) (q (q (w 0x64c2ec8378855f 0x16dc19645d9892e 0x257616583ac92b3 0x203c45a86cd0636) (w 0x11d44afc8cb08e6 0x255415786c312c3 0xbec1ee42af8d8e 0x203c3ea836d075a)) (q (w 0x1fac46587b70fe2 0xa7614e877892ab 0x109a4b1c4750d95 0x126c3ce84df02aa) (w 0xd243f5878f07d2 0x156c2b285e90bee 0x17bc165888d0642 0xc1c4ad84279196)))) (q (q (q (w 0x1edc3ea83dd0616 0x1b3c2f4c6c10d92 0x1b1c15786d312a6 0xca429985a8855f) (w 0xb2c446829d853a 0xeb22d4c7b70b6a 0x24a424f429d853a 0xb1c2d185df07d6)) (q (w 0x136c20c85a9053a 0x1a8436086c90912 0x182c1c683870722 0x16d4465880f0fd6) (w 0xc3c29f85ff0f6e 0xf341e782928b53 0x95c4b2c50b0bef 0x44c08c86830d7e))) (q (q (w 0x16a422989678d86 0x1edc3ea830f07c6 0xd8c1e6868292d3 0x22321b1c3b11146) (w 0x2584367496b8636 0x1afa4b0c6c312d2 0x123c08c817f100a 0x2016187841907c6)) (q (w 0x30431989650d05 0x1b1a319c3b10d86 0x2586369882712c2 0x1f541d8810507c5) (w 0xb2c46587b7101e 0xc3c1c586cd12cb 0x1f544b383e292d3 0xb2c319496d8f6e))))) (q (q (q (q (w 0x25b24b7c4790d9a 0x25a6363830f12d2 0x11042f985cf06c5 0x133c19984ad07ce) (w 0x11b436682930596 0xd8e36184530716 0x232c407896f12bd 0x25a436783630d86)) (q (w 0x258436888270d8e 0xccc1b243638daa 0xd8c1574365899e 0xd8e47c86ce855f) (w 0x21ba2f4c4810bd1 0x17a436945f386b6 0x179c22045e98702 0xd5416588cb0bde))) (q (q (w 0x11b43668293099e 0x179e36184530716 0xe04437c9671111 0x1b542f486d10bce) (w 0xabe36382af06c6 0xf741858307084d 0x109e08f826486c7 0x13822f3c4b711a1)) (q (w 0x17a6212848f029e 0x1284270841907d5 0x17a409a81b9037a 0x13f422d85a30bbe) (w 0x14e41c8838d09f2 0x254c305878f1002 0x12dc3f588cb0c76 0x115427c45e9861e)))) (q (q (q (w 0x200425b85e911f3 0xeac157495f9196 0x1b0435086d312be 0x4341f142af8d92) (w 0x95c269850692c3 0x20ec1e981190d7e 0xa3436a84990756 0x1a844af8453051e)) (q (w 0x258415786c90d82 0xc3c3db87d507c6 0xabe36989530b52 0xdf41bb8067068d) (w 0x46440b86be8b53 0x117622e84f8902f 0x14ca4afc8df0d99 0x223419486a10d82))) (q (q (w 0x257c4b283070b4e 0x1b043648391071a 0x4d24afc6d3055e 0x137c27e81bd02aa) (w 0xc8425b88870b46 0x11cc366888d06c6 0x257c1ee830b060e 0x232c3ea878f1002)) (q (w 0x1b0436487b70fd6 0xabc36786d30d42 0xabe0c9826e82ab 0x1afc322868304ae) (w 0xd8e086811f0236 0x10644afc4790d95 0x259429c86cd0912 0x1b2a4b4c30f0c76)))))) (q (q (q (q (q (w 0x25b623c8805900a 0x1f5429c89610d9a 0xc3c3db863b12ca 0x258636986cf0daa) (w 0x4d426181eb09c1 0x101424781490276 0x1a8436486cb0832 0x14e43f5878f109a)) (q (w 0xfb423c86cf0c76 0x156c2d185610bbe 0x2594366896908b6 0xe341c886c10d92) (w 0x1b3c18786d302aa 0x16e4196455b92c2 0xc1c1d88285018e 0x22344658965101e))) (q (q (w 0x158636086c90596 0x256a4b0c0570659 0xe441c3838d0ac2 0x156e36981550ab6) (w 0x5fc0c982690d7d 0xec44b083ac8ac3 0x25862ad895292b7 0xbec20184210269)) (q (w 0x16e42ef895b07da 0x130418382850b46 0x1f5427c83dd0986 0x1edc426880f1002) (w 0x1b2c15387eb1196 0x118c23a838b0daa 0x1a8436086c9086e 0xa1622983670da2)))) (q (q (q (w 0x222440781050761 0xa1436682cb1196 0xbee08c86be850b 0x125a1c5c96111bd) (w 0xd3426f84170322 0xc2c18389590c8a 0xec41ee8057060a 0x1edc3c7880f0faa)) (q (w 0xb2c44687eb1196 0xd9c142838b0d9a 0x55436986c10d92 0x5564b086cf0ab6) (w 0x2282142c3070b39 0x1f541ee830b060e 0x255435086c90f6e 0x156c0aa838b8d8a))) (q (q (w 0xa16185828482ab 0x131e27281c1098d 0x156e26783330959 0xdf2263c4c709bd) (w 0x1fc33249558126 0x2586239889292b7 0x2596361883b0522 0x14c4b4c91f065d)) (q (w 0x20ea4b7c36d06e2 0x25964b2850506b2 0x2724b8c10706e1 0x25ce3618293066e) (w 0xcaa4bac12504dd 0x25de250849f00b2 0xef419d80d30aa1 0x64c1384979876e))))) (q (q (q (q (w 0xb36166830292f7 0x25924bec2eb0081 0x244467497f88de 0x1e408548cf91de) (w 0x100c14a837c91df 0x24de19c89369303 0x8bc35f819304e5 0x261629a85ec9307)) (q (w 0x261e4a989630d9d 0x13f40f3825f1305 0x43446588010f3a 0x261c14d89709307) (w 0x1b143f587f11112 0x25c617a80408fe3 0x261e42580d307b1 0x12b423a847307e1))) (q (q (w 0x12dc36883391313 0x22243618983096a 0x259423688929307 0xf2c46349658d86) (w 0xfa424f831b12ca 0x1fac30584730d9a 0x231e24c84750d96 0x141a4b2c49912fd)) (q (w 0x47423786bf04aa 0x12d44b283cb0d06 0x11b44b348c7918e 0x1b0c49b8893073e) (w 0x259619c83630cca 0x1ff4280839f0bb1 0x11cc1f884ad12ca 0x1e7423a84df082e)))) (q (q (q (w 0x19943f5878f0d86 0xdda2ecc33906c6 0x12d44c44965853e 0x231c36883390bb2) (w 0xc1432289830daa 0x1edc44487d507ba 0x1b4c36189530d9e 0x17660aa86c70fe2)) (q (w 0x1f4627e87d107c1 0x11723f8c7d707c1 0x205a22ec5a30bf2 0x117418383e3021a) (w 0xe4436086c9086e 0x13f41178481071a 0x16dc4bb445d896e 0x117436683e908b2))) (q (q (w 0x182c40087d509f2 0x1b2c3f588cb0f6e 0x1b2436884b708ea 0xe341c383910d82) (w 0xa34147898688bb 0x16de19c809d05aa 0x11d41f888770c0d 0x188447485510b6e)) (q (w 0x13dc22e8339126e 0x1b1c41383810d86 0x117636985d902aa 0x12844bb8059123d) (w 0xa5420184db093e 0xe0435086c106ee 0x20b202cc38d070e 0x24c35d81a10272))))))) (q (q (q (q (q (q (w 0x100c202829506fa 0x127c25284db0976 0x1b0436480590636 0xe5433283810d42) (w 0x182c23a86cb07d2 0x11cc36687eb109a 0x1b4c2ec88270da2 0x188c24b405982aa)) (q (w 0xfc425685010343 0xac415a829f08e6 0xce449b83770ffa 0x1b0c22e86d500b2) (w 0x55436388270702 0x25b436a40598bb2 0x1b0436484370bd2 0x18ec29c86d30d42))) (q (q (w 0x1edc3ea83e3021a 0x1b4402c86cf061e 0x17a625b88f888bb 0xa7c3bc87fd1281) (w 0x3f22fcc377052a 0x36412583cb005a 0x1af435f86830c8a 0x1aec0cf81190226)) (q (w 0x18860868093119e 0x1ff414984711075 0x128a311c6c3053e 0x188435d87b909ba) (w 0x188c1be80790126 0x1b0c2fc831b0662 0x55436388270702 0x182c2ec83950cca)))) (q (q (q (w 0x1f541f185b50fd6 0x17a436a830f0f6e 0x2004368845d0d9a 0x1b4c02c86cf1196) (w 0x1b342f486d5100a 0x200436986d108ba 0x43431d85391196 0xc3c3db87d507c6)) (q (w 0x212a22ec0590d9e 0xb1434185f981a6 0x233c14a87790226 0x117419c837906ee) (w 0x1edc2da87d507c6 0xe0402c86cf061e 0x17640aa86c7104e 0x556125822a80b3))) (q (q (w 0xdf222ec0d50451 0x6cc11642a38546 0x15fe2bf810a8bb3 0x8aa310c19503a1) (w 0x2342a8462381a2 0x1ac1a248058122 0xa6c1b64817877a 0x20ee18d836c904f)) (q (w 0x98a463c4dd09f9 0x130449d81fb0302 0x130e27f84fd0986 0x9b405c805b0175) (w 0xc2422d848880b7 0xa3c15885a891f3 0xa3c14f85a8923f 0x259e03c89449283))))) (q (q (q (q (w 0x77a4b6c2d90779 0xf1414949778352 0x159c0ad497f8792 0xc3c2f249838aae) (w 0xb342d58574930f 0x6c103805a8b57 0x24d649a842880b7 0x1124c4c20304d5)) (q (w 0x18c41f1498b82e6 0xe2433246318476 0xc6c1628834931b 0x79241ac3bb077a) (w 0x11d4367498f836a 0x158424b4991861e 0x13b427a850103ce 0x264e0f382688ac3))) (q (q (w 0x1b3c32284310ac1 0x2224182830f0702 0x1edc3ea805907c6 0xdca2b0c50f0b32) (w 0xa124cac3270106 0x26541b68303063e 0xe6414949978536 0x41c1f14999873a)) (q (w 0x1edc3ea829b1286 0x45c1f24943861e 0x266e1d083810cca 0xa8a4cec119130d) (w 0xe0c1ee42a3812e 0xe941d18292933f 0x2686129889c8747 0x250c46f49a3840e)))) (q (q (q (w 0x81c13849438d8e 0x269e33286bf134b 0xf8c08681170232 0x215420b848f02fe) (w 0x1edc3ea863b0a72 0x24e423986cf061e 0x1b3c187899b00b2 0x1644a186c508e6)) (q (w 0x1b2c3db87d50d8e 0xe0c2ce453988f2 0xc2c14d8995132e 0xbb43bf4943860e) (w 0x10c442a499786b6 0x16c4bf499b851e 0x1a0c32286650d7e 0x43408981170232))) (q (q (w 0x1edc1c087d507c6 0x11cc367830f12a6 0x1b1c29c80590d86 0x14e640b83b680b7) (w 0x1afc12b820704d9 0x45c08c86830cca 0xf8a40bc10d0226 0x1f5440b89a9861e)) (q (w 0x16423986cf0f6e 0x26ae10384f4902f 0x122433286bf082e 0x16a4d6c1170232) (w 0x44c2b0405b902e 0x15863fe83cb0d06 0x14fc2f285ff1359 0x26b611a8264902f)))))) (q (q (q (q (q (w 0x205a49ac1531269 0x16423a86cf061e 0xcec06783ba902f 0x25e64bc82d10aa2) (w 0x11d43678455102d 0x25e64bc8682902f 0x218a4d7c23504cd 0x1afc103853f0bfe)) (q (w 0x43408b81190cca 0x1794431c30f00b2 0x11d4367830f08aa 0x25824d8c6d50d9a) (w 0x2154276829106b2 0x15429249618d86 0xc4bc49b39166 0x15d44d988cf0226))) (q (q (w 0x127c25282db097a 0xdf418d829300f2 0xa5c36283771272 0x105c20182950536) (w 0x1b24361899b12c2 0x1b5402c86a10d82 0x1fac305884d07d2 0x1b3436889b10d96)) (q (w 0x12fc0cd84a09273 0x1b242b5853502b2 0x12f427c44bf8d42 0x122420e84bf0b4e) (w 0x115416488af0886 0x1b243678913061e 0x18a42ff83e90d82 0x17bc3f5860b0a7e)))) (q (q (q (w 0x269a25fc6cd1196 0x43408b81190c6a 0x12fc49c83811112 0x16436a89b10d96) (w 0x15ae02d86c70da2 0x171c2da89430605 0x22042e149398536 0x24e416283bf017a)) (q (w 0x13b425a849f0636 0xa6c201841709ea 0x14ec35086c10d92 0x127c42e8402877f) (w 0xde41be831b052a 0x20d405e88b300f2 0x1edc02c83bf0d8a 0x17bc3f5860b109a))) (q (q (w 0x9ca1dfc3e91196 0x199435f8257040e 0x45c08c86350d06 0x1b2c1df810d0226) (w 0x1b3a1dfc05908ea 0x1b342b583bf130e 0x170e36886c700b6 0x142c27a84530c59)) (q (w 0x199435f8257040e 0x44c08b81190d06 0x14fc2ff80590b86 0x15ac1df86cf061e) (w 0x1b44363805b0d9a 0x170e12b850a877f 0x218c35f868308a6 0xe041f287950226))))) (q (q (q (q (w 0x11d436787a1061e 0x4ec29885628c5b 0x10244ca85c1029a 0x1a84360829b0806) (w 0x231209dc5c707d2 0x1994437811708da 0x1b144cc839d0742 0x1fac2e9884d0276)) (q (w 0x18b4365853f0f6e 0x1642b583bf0702 0x16c36686c30da2 0x1b5440b86cc829b) (w 0x168c2f585e2877f 0x4ec16483850706 0x1b04364829b1272 0x26ca09dc3e90d42))) (q (q (w 0x15d414a837d00f2 0x105c16d830b0806 0x215414983e3097a 0xd5c089849f094a) (w 0x25fc45a86830636 0x182c09d86c51336 0x1fac24085d3109a 0xfa425f853f0f6e)) (q (w 0x1b2436183bf0d96 0x16426c86a10d82 0xefe36a86cd0da2 0xe042b5c991116d) (w 0x19941d086c48bc7 0x254c42681170276 0x1b2c3db87eb1112 0x13641df83810bc6)))) (q (q (q (w 0x158436686d100b2 0x1b1c361805b029a 0x8ac03481b280b7 0x11e41f9413b844e) (w 0x1fac305849e829b 0x23ea1f9c3e9077f 0x7922b0c05908e6 0xc6c1bd45eb834e)) (q (w 0x115424d85268c5b 0xb2c3678913061e 0x1b34368805b111a 0xa5c22c859c8937) (w 0x1b2c1f484030882 0x21342f7849b085a 0x1fac46583210652 0x1a8436086c9111a))) (q (q (w 0x1b3416586d100b2 0x22d224dc41700b6 0x13e422a86cf08ea 0x2154276828f096a) (w 0xc6c19186290d8a 0x164361888d0a7e 0x126c02d86cd0da2 0xa7224dc5610daa)) (q (w 0x22344a983230552 0xffc21686cf0ef2 0xb2c02c86a10d82 0x1b343db85cf0b6a) (w 0xa76368805b0ac2 0x14c42b480c902b1 0x111c44683b10652 0x17bc14e86cb07d2))))))))) (q (q (q (q (q (q (q (q (w 0x1b043db88cb0b9e 0x1b3416586d10d42 0x24d214ec05b0ac2 0x1de424684890556) (w 0x114c23786cf061e 0xffc26c86c10d92 0x250414982db0c66 0x173c19183210d8a)) (q (w 0x1edc44685ff0b6a 0x1b0c36883ab0a7e 0x16c2b086cd0596 0x16414e84ed09a2) (w 0x85c45d43298936 0x13b425a84a1032a 0xec422380bd02ae 0x232c2e7860b0bde))) (q (q (w 0x1b2c1f487b70fd6 0x1b4402c829d0652 0x16c2b086cd0596 0x123619089288653) (w 0x10224dc5e30651 0x254c46f4527821a 0x18ce19485618702 0xf844a983630d9d)) (q (w 0x18d6191882686c7 0x1afc3228193092d 0x18941ee811f060a 0x199429f85d3097e) (w 0x171c31a86c50742 0xca402c83810f6e 0xfa42208453053a 0x1b2c36888cb0bde)))) (q (q (q (w 0x18cc36682cb0936 0x174c1b1429d80b6 0x1b141d086650a7e 0x1b2c3db85c70c6a) (w 0x1b4402d83810936 0x16414e86d50652 0xa7630587ea80b7 0xca604e82b506ed)) (q (w 0x58e0d48163044d 0x165411782350d7a 0x81435f8665023e 0xca21b1c1e70406) (w 0xcfc25943298672 0x12fe03e810a8937 0xba617982e9076d 0x26622cac3c71171))) (q (q (w 0x2522319c33905d2 0x103436784ad08aa 0xad445a8991085a 0x1b5436686c3082e) (w 0x6a4114463586ee 0x199408b86248f2b 0x205e1c080590742 0xb321c5c3810716)) (q (w 0x11cc2cd86cf061e 0x1ea420183ed0bbe 0xa6c1b685c50b66 0xc6c16d84790d96) (w 0x126421b809d12e6 0xc3c49e459b8d8e 0xa6c41d84ac8b8b 0x1b3c21686cb07e2))))) (q (q (q (q (w 0x1edc2ff85c70b8a 0x139c2cd86cd0a7e 0x1643618417057e 0x1b1402d838b0702) (w 0xe944ad459b902e 0xdb41b8831b013a 0x1b2c14d863d0702 0x1b1402d805908f2)) (q (w 0x267c4b7463d902e 0x13e42298956904f 0xc1429f86291112 0xc6c25684b5104e) (w 0xffc14d83f106da 0x171c4a986cf12c6 0x18f429f87b70ba6 0xe2c40b86c50b36))) (q (q (w 0x1a8436086c30daa 0xe2e1c0805b0932 0xfc42cdc96b0959 0x132c36185e30c7b) (w 0x1b3402d838b00b2 0x18cc2ca48178ac2 0x245445c45959332 0x12b418d88f68c67)) (q (w 0x178c36583f10536 0x205c36385950d8a 0xe041c584cb0ac2 0xe2e02c805b0d86) (w 0x1b3c2ff85c51259 0x16420b842d0a7e 0xc2c15483028ac3 0xec41a5805712b2)))) (q (q (q (w 0x1b34165888d08b2 0x13b425a84f908f2 0x1edc31485b50b9e 0x126436086c90a7e) (w 0x15ac1c5805900b6 0x18f4366456b8ac2 0x1b0c31ec4730bc7 0x254c367856b00b6)) (q (w 0xdc0c88044902f 0x191440b84cd0526 0x1b3c08683050862 0x1b0c4a9862507ba) (w 0x14fc2e9805b00b2 0x7643dc86ba902f 0x18f447d8058904f 0x1b542b5805b0d86))) (q (q (w 0x43413986be8ad7 0x123c1f1817f04c2 0x1f9a130c22f061e 0xd2c02b89590616) (w 0x1b34165888d0762 0x10c414982db08e6 0x13a427e82610d9e 0x1b0c2b584b5099a)) (q (w 0x16c24c86c10d92 0x18a42ff85d300b2 0x105c3db85cf0a7e 0x162139c6d5102e) (w 0x25622b5c30f0fce 0xf74181834b0552 0x68618281a08553 0x11641d880570552)))))) (q (q (q (q (q (w 0x11cc36682cb111a 0x13e4229856b0d9e 0x173c13984ed096a 0x1edc2e986290b6a) (w 0x126436086c90a7e 0x1b541c5805900b6 0xe0c16385a284e7 0xc6c1b683ad070a)) (q (w 0x10dc1f684ad0bbe 0xa12154c3e70932 0x2234326831d064a 0x1b3a142c7b70b6a) (w 0x13a427e847304c2 0xa1436682a9096a 0x173c426829b0806 0x174c2ff86290b8e))) (q (q (w 0x14fc3db87eb0d96 0x1b0436484170ac2 0x98602c805b0d42 0xaa61c584ed00b1) (w 0x100c11f841d1275 0x177c10383ed0d7e 0xe141c485a30cca 0xc3c4a9845b133e)) (q (w 0x1b2427a84730d9e 0x16424c86a10d82 0x1fac42685d30716 0x1b2c14d843709fa) (w 0x12d427c805b08f2 0x14fc31482610552 0x11d414286ca863b 0xc7436684550d9e)))) (q (q (q (w 0x18a415484b509f2 0x1a8436086c90a7e 0x98636a827304c2 0x9ce19c83290c69) (w 0xc1c1c789b30ae9 0xf841f1866503a2 0x233c40282a70d76 0x1b242db809d06c6)) (q (w 0x14dc36a86a10d82 0xde403c89370fd6 0x79c27684b50672 0x984363827309ea) (w 0x16c29f85d30716 0x654413409d80b2 0x1b3c23a83f10966 0x13e404e86cd08aa))) (q (q (w 0x13b427a84b503ce 0xce41bc807904e6 0x1b541c580590d86 0x18a402d82610d8e) (w 0xa6c4af409d8a7e 0x15942d682cd04e7 0x254c47c899f070a 0x10dc23986cf061e)) (q (w 0x98436a86c10d92 0x16d429f85ff0ba6 0x105c04e86c50f6e 0x1aec0428532850b) (w 0xb6c2d38665040a 0xa4c1c283830712 0xc6c19b836d06e6 0x1b2436184f1095a))))) (q (q (q (q (w 0xe2c02c86a10d82 0xa6c02d82610d8e 0xf84090898c810b 0x11435f810d103a) (w 0x1914249803704d6 0x10e41178303060a 0x13a427c84fd0526 0x100c04284b5099a)) (q (w 0x10c436583f10536 0x1b342e286cf085a 0x1643618417050a 0x17fc2e986d500b6) (w 0x171c2da853f0c52 0x1b143f5884d0f6e 0x116c2d54037813a 0xe1427684b509f2))) (q (q (w 0x1b241878953133e 0x1b541c580590d82 0x14fc31485d304c2 0x9cc21b87b70b6a) (w 0x237c04e86c5006e 0x115442d84f8810b 0x18a436a838b00b2 0x21436680370a7e)) (q (w 0x199410382fa810b 0x6841ee83e30712 0x13d425a84f908a6 0xdc04286cf09da) (w 0x174c314809d0d8a 0x1b541c580590a7e 0x21611f8534806f 0x22e4283825107a5)))) (q (q (q (w 0x1b0c2f1409d8996 0x13b42b586cf085a 0xdc02d838b0996 0x11b445c41a180b2) (w 0x98619b87fd0526 0x12b413081a10d8d 0x10b4218847307e2 0x13b4361856b0d9e)) (q (w 0x16c1c580370996 0x239c256403780b2 0x16e123826a80b3 0x15b20d0c1490f4d) (w 0x9ce0c282618aaa 0xa1614784d110bd 0x141a154c4d10525 0x24fc14942cd88d2))) (q (q (w 0x79c27942fb8ffa 0x25fc1de431d896a 0xca63c983e0864b 0xf4a1b1c31b06fd) (w 0x60429a436d851e 0x108409c84048717 0x9b6092826c87db 0xfc62d186150989)) (q (w 0x9ba210c2e710a1 0x155612584e9831a 0xfc22b0c31b111d 0xde22b2c1c5069e) (w 0x12b22b5c33d012a 0x159427c456d899a 0x10bc276456589fe 0x16b62d186148b57))))))) (q (q (q (q (q (q (w 0x16de24483d707c9 0x137a2f1c355068d 0x121c13446358c36 0x1e3c2c983e509ca) (w 0x1edc3f5853f0faa 0xf5e1eb848e890f 0x141a31ec7c30451 0x139c149825505e6)) (q (w 0x139e1ad86c3057e 0x142c284846d0551 0xaa6361843104aa 0x10c623782550a15) (w 0xbb4283835f0525 0xaec24a82a904aa 0x23fc28344958d86 0x1246248849304aa))) (q (q (w 0x124e282899709d9 0x30c1d887d907bd 0x92c08686830d7a 0x13ac285827104ae) (w 0x1afc3618381132e 0x1b5428d86d30a46 0x1b121efc3050a2a 0x18341498323123e)) (q (w 0xf7c12a850b05da 0x132c26886d107d2 0x11bc24b8493096a 0x1b341658491031e) (w 0x1b5423a84730d96 0x145435f86d30d9e 0x1b0c291851b0a3e 0x14f410e43df8d8e)))) (q (q (q (w 0xf7e1ef8036843b 0x11be0c7846f092d 0x139c23742a98552 0x1b4c29186bf0552) (w 0x1b5428f86cf0a36 0xd5444942a98a2a 0x118e23684630526 0x1aec307819f10e1)) (q (w 0xfa40da81e1093e 0x2f418d833b06ea 0xedc36586cd0d7a 0x12d42758539077a) (w 0x11cc368822f0496 0x142c28282e508ea 0x118c17d85f31172 0x1b5415482b9132e))) (q (q (w 0x145435f86d30d9e 0x1b0c291851b0a3e 0x11ba154c3df006e 0x1b4c36786d50922) (w 0x146c28f85150d7e 0xda17dc0370a46 0x4a4137437591c2 0x26ac0c784ed0a06)) (q (w 0x1ff418b83cb092a 0xaa429186bf0862 0xbec1ef86c306ea 0x4a601b851f0d9e) (w 0xdc094851b0da5 0x4a60b88506806f 0xaa609b83e70809 0x3a17dc0c3075d))))) (q (q (q (q (w 0x8aa009c01300ce 0xd440df406782ca 0x3a4073814f05c6 0xd460fe86ea837f) (w 0x24ea1bac23b09fd 0x14ca1efc423084a 0x8fc1324423818a 0x70427e443183f2)) (q (w 0x992231c23f04ca 0x8aa236c23103ee 0xd54256446f81aa 0xd541a1449186ba) (w 0x12562d684c68927 0x8a224fc18d122d 0x148c3db44c7835a 0x3f402e810089a3))) (q (q (w 0x1fd43e1849a80bb 0x246c44d44e78db6 0x8ac03482268a07 0x3e40b980fa8a0b) (w 0x14e60ee822c81f7 0xa922d6c1af0965 0x17ce1bf83790566 0x5fc0be460d8676)) (q (w 0x191619c84b28c1f 0x1762332c3390b59 0xa7c149468382ca 0x141c17983d2853f) (w 0x67c0e746a18a12 0x9ec1fb882c8d7b 0xafc15a837c84f7 0x1b2625b84e08d87)))) (q (q (q (w 0x13ea365c13710a5 0xfa425046cd88aa 0x1b5626588ac8da7 0x16da3c9c2bf0865) (w 0x1a622dbc51f061e 0x1dba3ecc6fd017e 0x11ec01b47e78a42 0x205e28f88bc900b)) (q (w 0x207611a883f0a1d 0x209e0ac85310ad1 0x20d60be847d028d 0x142c283835f09a5) (w 0x4fc04781e489a7 0x12bc48884d69077 0x138e19484e2907f 0x214e387829b0e11))) (q (q (w 0x4ea42ac06b0961 0xd5c1a1485b849e 0x218e41584ae90bb 0x21be34e83950cc1) (w 0xc0a438c47d0be5 0xcf42f9489b8596 0xf0443f82d89173 0x22f609f81e49177)) (q (w 0x1642462c4b70ec9 0x141a467c47308ea 0xfa437148df8996 0x239e16388a091c3) (w 0x131a47bc4b51241 0x23a404c485590aa 0x1ff41e948fb86f2 0x23fe1af85f705da)))))) (q (q (q (q (q (w 0x244e277879309e1 0x13541ae828f1191 0x144c27c44d59226 0x245606983bc9193) (w 0x122a48dc5231239 0x6c05a491f8832 0x24a6125826a9243 0x23fe28388ff0a15)) (q (w 0x10d206dc02701b5 0x23aa21ac49708ea 0xb2c1d844978a46 0x24b618b829291d7) (w 0xd1c2d480050549 0x144c22a8604926b 0x24de01380e28c0b 0x1dd249cc20300b5))) (q (q (w 0x247249ec5150a36 0x24fe08f852303de 0x1eae1f487ab0c75 0x25061c383890cf9) (w 0x6d24a1c3950cdd 0x10ca4a4c4a900da 0x1cfa15dc2bb08ee 0x1da24a0c9411286)) (q (w 0x1ac1bc49438596 0xddc15a88b492af 0x61c12a826a92b7 0x77c03281b492bf) (w 0x55c0be496183c6 0x12fe08784be92c7 0x25be1bb82b509e9 0xfd21f2c30f07c9)))) (q (q (q (w 0xa0c41543f58506 0x4e14080129057 0x10824b9c1190c95 0x145c4d7442184fe) (w 0x162e288858a92f3 0x22f2423c513108d 0xe6c1b248bd812e 0x10c6288843086cb)) (q (w 0x26a213dc13304f5 0x148c213498d8a3e 0x25be1ce896e884f 0x224a3dfc0070f7d) (w 0x9e44ac49918fda 0xfc61fe83f092b3 0x209a2e2c51f0b89 0x11ec4494827825e))) (q (q (w 0x1ebe28c87ae9127 0x254a443c511110d 0xfec49d49538a3e 0xf7e1fc83de9277) (w 0x107a231c51708c5 0x144412e441f87f2 0x22be28f88ae84bb 0x23e21b2c3cd06c9)) (q (w 0x6b442a48f98a26 0x17a628c85e890ab 0x18c2341c0090d05 0x145c4a546318a2a) (w 0x207628b881c9297 0x263a4cfc1130d3d 0x5a40be49a7827e 0x26ae1f484049353))))) (q (q (q (q (w 0x26be005800d0fc5 0xdf24d8c29b0ec1 0x200442349b3854a 0x1ac25949b58baa) (w 0x26bc0d588a4936f 0x1d8420c8774914b 0x10a64c28428935f 0x1dc63ae84190ee1)) (q (w 0x26163ac84190ecd 0xeca4dcc1870e1d 0xb2c22349bb8596 0xca619484e4937b) (w 0x8a24dfc2c3003d 0x18c11449c1819a 0x271604981e09387 0x271e0be81d7044d))) (q (q (w 0x27260c3824702ba 0x1daa4e5c18700b5 0x16324e6c76f096e 0x1064270458d8ab2) (w 0x60e1308182939f 0x23a2130c3390959 0x26d44c649d18672 0x18e616a8638936b)) (q (w 0x11424e9c24d0455 0x6a4113414d829a 0x275e031822c93ab 0x21424ecc38b0b4d) (w 0xde41bf88090566 0x134e0b884d290a3 0x7824edc2c50781 0x23342c549dd812a)))) (q (q (q (w 0x23dc27e458b8a22 0x173c31488f7875e 0x7424efc7b70a7e 0xa442549e1833e) (w 0x8242784029804a 0x27960ae850493c7 0x13ba4f3c0bf0d21 0x11dc01b44ef8996)) (q (w 0x279e06489e693d3 0x89a4f5c2cb113d 0x92c28349ed8496 0x21c03e866e93df) (w 0x27ce28d85e493e3 0x1b724fac51b0f45 0x27c64f8866700fe 0x27de22982c50889))) (q (q (w 0xce443f88510775 0xad415f877693f3 0xac415c877693f7 0x1ddc206895a93fb) (w 0x27ec149842110ee 0xeec43f88411096 0x144c31d49fb8672 0x280604381d293ff)) (q (w 0x862501c0bf097d 0x70409a4a0582b6 0x185a0e0c3fd0296 0x6ec0d184c50af2) (w 0x6ee05f85be8347 0x9ba503c1f11239 0xa2c3034a098316 0x2752505c2830502)))))))) (q (q (q (q (q (q (q (w 0x6a42584a0d82c2 0x1eb63d684e0941f 0x211a213c1fd084d 0x284e3148a11846a) (w 0x2224188834f07e1 0x211c11f85e511a2 0x14fc2ff8629115e 0xe4446048af88aa)) (q (w 0x285624c89609183 0x285e0f981eb0a69 0x1f4a50cc0510349 0x119c2594a1b819a) (w 0x17c422144678356 0x287e1178846943b 0x14fc31488c71111 0xcb2414c53f1052))) (q (q (w 0x1fe448648c78696 0xc3c3d14a218232 0x115450e89fe9447 0x87610e850e943b) (w 0x2432512c8cd09f5 0x11ec39c4a278232 0x16fc08187b89453 0x2812081c59304ca)) (q (w 0x143c29e85570ace 0x8d428b86ab0e6a 0x8d428b892a8acf 0x16442578a05896a) (w 0x28a423e84370e12 0x12f42dc832a9457 0x32425084a50ab2 0x232c2df8609018a)))) (q (q (q (w 0x40a25ec2350a2e 0x8d428b81038a7e 0x1b7439e819f0e12 0x12f4062827a945b) (w 0x145c35587350b7e 0x7b40f4819f046a 0x28ac25ec73d145a 0x28ae37987090dba)) (q (w 0xd0a516c4b50d99 0xec2488c4b31222 0x23da21ec4ff087a 0x1ce247bc801101e) (w 0x11ec431873b145a 0x245a516c71d08ee 0x20045164a2f8246 0x11dc39d4a2d9196))) (q (q (w 0x28b651685131463 0x245a519c18b0c9d 0x28d6519864f024a 0x28aa51bc5d31319) (w 0x1bcc11d868f146a 0x61c5174a2d945a 0x28d609b817c945f 0x28bc0ab89f103aa)) (q (w 0x160429e868f0432 0x14542df850f017e 0x28cc36e873d033e 0x14543dc4a398de6) (w 0x27c4519826b03ce 0x8bc11d868f145e 0x1b7439e819f1472 0x28ae5158a2d0de6))))) (q (q (q (q (w 0x45c3478a2f0cdd 0x22bc0c24a2d8226 0x155c23e856f0e6e 0x7c40f681e90ace) (w 0x1cd438d894b144e 0x8d428b86dd0d56 0x28ac0ca84990e12 0x12f438481190de6)) (q (w 0x61637987090dba 0xd4c02682ad0b39 0xf841f184fd05c6 0x18a407480e70216) (w 0x16142a4853b0faa 0x8ec05f821b0b12 0x62c4ba404d8a2a 0x9c40f387b881cf))) (q (q (w 0x3a636e818b024a 0xb8e28a80c90afd 0x27c428a80e90c9d 0x28b4026868f145e) (w 0x1aac3798a2b032a 0x3a60c2871b0e6a 0x61607482590e81 0x11f439b84190f59)) (q (w 0x1cec25a84cb0e7e 0x1fe407487410a12 0x3a43a085090996 0xd4e384873b0a42) (w 0xe34118831113b1 0x1e745038a2713e6 0x141c39f87f9096a 0x1aac39a871b11be)))) (q (q (q (w 0x12f638485210dba 0x12f4280871d10c5 0x1cec1a985f7054e 0x1bcc38e818508ee) (w 0x28820c2c0e90e82 0x8cc291882b1016 0x3a43a087090d1e 0x27ca0c2c6f3030a)) (q (w 0x6c0234353861e 0x155e2918784897b 0x14222b3c34d0991 0x9ec250456f84b2) (w 0x18240f681e9018a 0x1c2446581030b7e 0x12d436e873d033e 0x1d04384856f0a46))) (q (q (w 0x1cda13dc6f301d2 0x128451483e908fa 0x142425a88cb0c12 0x8bc36e873d033e) (w 0x1c2407487410a46 0x16160c2827b0de6 0x1b7439e819f0375 0x1a3c29187090466)) (q (w 0x1bcc0c287090b0a 0x1bcc3fc81028b0b 0x40e0ca87090dba 0x9ec08184cb0add) (w 0x40e07485850e82 0x1a3a13dc4cb0c65 0x16140ca81030376 0x40e38485230de6)))))) (q (q (q (q (q (w 0x1a402f817701fd 0x142c25389490b5a 0x8cc34781b10a12 0x1bcc2c28103045e) (w 0x17e38480e90e82 0x6540cf81850e79 0x1672081c6dd0de6 0xf8c040834b05ba)) (q (w 0x1e2448083af07c2 0x14ec2e781858faa 0x324291821b0b12 0xf2c2fb8733054e) (w 0x1c7435587350e36 0x129e05f87ca8363 0x22a42b7c0810a49 0x86c2c4853b0a5a))) (q (q (w 0x1c6c13281ed03d2 0x1c2436e86ab0e6a 0x1a3c2538523017e 0x6c638486dd0362) (w 0x165c2a585cb0309 0x42a0c2c0c90b26 0xe5a253c0c90ade 0x174c1d783e10642)) (q (w 0x129c2a6854b101e 0x4d42d0855f0e7a 0x7c40f683a50a5a 0x1cd438d81e70ff2) (w 0xa9c04d86dd0d56 0xc8638485230192 0x1cec09083170979 0x129c29681810c9e)))) (q (q (q (w 0x5fc35587350e36 0x15a4165815a862f 0xf8c1a582dd0b46 0x87c48083af07c2) (w 0x152c2c3880f0ba6 0xc8413483170a9a 0xa9c0648523030a 0x1a3c1e585f70e66)) (q (w 0x1c6c0d882330462 0x1b7438e86ab0e6a 0xd2c0d041b18e12 0xb741d781cd07c2) (w 0x14dc2e9846d04d2 0x152c0c2857f101e 0x227c291854d0a9e 0x1ccc15380c90f12))) (q (q (w 0x1cd438d83cb0bee 0x6160f7871d0d56 0x8cc05f868d1405 0x19bc4f881850d1e) (w 0x1bcc081805f0362 0x1c2407487410dba 0x142202fc7090232 0x67c2df41038996)) (q (w 0x6862918986830b 0x1cfc23b83530e75 0x193a0d8c05f145a 0x9543a041cd824e) (w 0x193a074c05f01d2 0xc3c2bf4317824a 0x27c418b868f017e 0x3a4137826b040e))))) (q (q (q (q (w 0x1bcc28f8a2d030e 0x17c0d889e90e76 0xaac215405f8d8a 0x1492074c4050812) (w 0xe441ee41b1818a 0x12842b384a48557 0xfac25d84a0862f 0x6ba190c5df026a)) (q (w 0x32447b439780da 0x10ae2918a2687d7 0xfaa236c53f1425 0x24021f5c0c90fde) (w 0xc5449644a78596 0x11b6291846c862b 0x86a25ec3e91439 0x22c3e945678f7a))) (q (q (w 0x157c3c984ee8b0b 0x40c15f85f68b43 0x118215fc55f09de 0x17bc22342df85be) (w 0x68439d44479196 0x464362870908ee 0x118624f81a18e12 0x692277c1f10d09)) (q (w 0x57411541a58aee 0x177e3f882688aef 0x1db2311c1650c45 0x151c0654633931a) (w 0x1540d240cb8a56 0x1fcc47841a58262 0x1634122452b810e 0x151e0f4852c848b)))) (q (q (q (w 0x196200ec2c30039 0x61c01b42c3861e 0x3cc07582288b1b 0x18041a8866681e7) (w 0x1804424866a86a3 0x1cf614e84a28d1b 0xeba3c9c87d121d 0x1edc45985cf06d2)) (q (w 0xf5c4c643699112 0x9043b743d7861e 0x3043a447ad8d32 0x223439247bd8d32) (w 0xda2392c2790e3e 0x6542df43698192 0xff41fc84de8f97 0x1ccc04386de8fdf))) (q (q (w 0x13e417085a48fe3 0x203c16e83b08b4b 0x212646585e50fe7 0x93c0b0c1610455) (w 0x227e0688a1a90fb 0x3f2457c3050081 0x1406e48f78066 0x1894376490f8006)) (q (w 0xae015800e925b 0x23da4bac0c90dad 0x1cc07c48f784b2 0x93c0b14a13878a) (w 0x2262a080889437 0x1506234825911bd 0x1024e0c1a71381 0x26343734a21805a))))))) (q (q (q (q (q (q (w 0x28ae1658696944f 0xaaa516c30f091d 0x12341d742ab8616 0xa6c204448d8762) (w 0x210e42184f49467 0x2da277c4ef0d39 0x1c7c3d340b780e6 0x1e9a51cc7430d5a)) (q (w 0x1e9e35987530e52 0xe5e2568397095d 0x167251dc171007d 0x44c3444a3d863e) (w 0x29060898686947f 0x1d9a521c2070f99 0x29163ac8763139e 0x9ba523c1130c85))) (q (q (w 0xe417c4a49824e 0x14543b74039807a 0xe041bd403d8a3e 0x25ee093897a9497) (w 0x1e4a526c1131151 0x91c27447938226 0x19e408f8712949f 0x46408b866a823f)) (q (w 0x45c089866094a3 0x294e4a088888cc3 0x190252ac3950e01 0xe543ba4641872a) (w 0x29543344a578cfe 0x19fc1c4874094ab 0xf8c187878694b3 0x1e863d08a5b87c2)))) (q (q (q (w 0x46e33c811b0d31 0x58a136c25704d9 0x5c2f94163848e 0x181a00bc1e306fe) (w 0xd7c4c84a5d8922 0x118252fc4d70522 0x4940224461824a 0x1c0c064874c94c3)) (q (w 0x2954526886e94c7 0x299e092849e94cb 0x16ba534c2910751 0x1daa535c095012e) (w 0x169a536c76f110e 0x29be1888313071e 0xb32536ca6d0ed9 0xacc1d442cd84aa))) (q (q (w 0x23ca159c37906fe 0x6344c44a718832 0x29d60c689a494e7 0x1dac3b189cd0da5) (w 0x231622a88c494ef 0x1d743ac84b70d99 0x1a42366c75b0ec2 0x234253cc8a90f12)) (q (w 0xe2439d4a7b88aa 0x12dc3d74a7d8cf2 0x11415e801e94ff 0x4b40e042bd807e) (w 0x118623081a08383 0x247a4e1c0651385 0x146c155491f8a32 0x10a61fc84288557))))) (q (q (q (q (w 0x132192c8410649 0x4c40cb404d8226 0x24ae28a892a832f 0x12522b8c5150ae1) (w 0x148426144958fde 0x230628d88c08987 0xf5a27ec51509f9 0x147450343d78a3e)) (q (w 0x180e2898602940f 0xfaa2b8c11d0ae1 0x29dc3ad43eb8a2a 0xa444b64a778eda) (w 0xd1645d834506ae 0x12b2224c4490b21 0x344007496d8502 0x26ba540c86b0a0a))) (q (q (w 0x11ba443c8f3110e 0x43c454446f8492 0x2a0e0b3826e821f 0xda542c24b13aa) (w 0x69c0074a8788fa 0x2a2e0868a529513 0x2a2a546c10d1111 0xe1c3794a8f8402)) (q (w 0x23cc44387708de7 0x2a462e98632910f 0x61c48b4a938a7e 0x221e4438a6c952b) (w 0xca2536c82b107d 0x43437e86f90832 0x2a3c13543298e02 0xe1c3274a8f8b1a)))) (q (q (q (w 0x2a661c38740952f 0x2a5e0938a971519 0x1dd43b688470ecd 0x2a2c29f8629152e) (w 0xdc23d8a8f045e 0x2a3e0c382709517 0x79c53889b9122d 0x26e64a0825b151e)) (q (w 0x26e454bca670cb9 0x294c54580370cc2 0x2a6e53386589373 0x26e652989b90236) (w 0x11f44dc8201151d 0x26e64f480371516 0x240a445c88b03bd 0xda529c27d0516))) (q (q (w 0x272401b4a8b9396 0x1e0c54649c99516 0x1b44a884069517 0x25840da813703ba) (w 0x22a4129869692a3 0x78403c88470df6 0x143c3da841912a2 0x1fac426853f0c52)) (q (w 0x162c3b54961845e 0x14fc31486cd12c2 0x254444546cd845e 0x26bc1f487eb109a) (w 0x1dcc3b787690ec2 0x1db449187669117 0x434117888b0d9a 0x26e44e4827104d6)))))) (q (q (q (q (w 0xe5433d46cd8b1a 0x186c2708887096e 0x80420c8a570a7e 0x1e1c36681e7110e) (w 0x8040f388870f06 0x2a5c34e46cd8d9a 0x14fc314845506ea 0x1dd43b687010ece)) (q (w 0x1b364e486cd1117 0x5fc4a8ca1f04d5 0x6ea4b0c455123e 0x22220ddc9c5032a) (w 0x2fc2b349af94ae 0x6ec33f810f821e 0x6ee287853d0f6a 0x6ec34f8123135d))) (q (q (w 0x9c4135810d045e 0x43a0ddc703030e 0x43e287853d0f6a 0x19dc4e281950099) (w 0x195a026c751021e 0x8bc0268697024a 0x1bec0c3827104d6 0x1df401b81bb12c2)) (q (w 0x17fc314884d0ef6 0x26e420c853f0fd6 0x16344a8404d9392 0x1d843ac853f0c52) (w 0x49c161404d809a 0x43444487870bca 0x136026858d04e2 0x8040f38a550651)))) (q (q (q (w 0x9bc11784fe821f 0x13422a858d021e 0xe54272410f9392 0x19a4087862f0f1e) (w 0x13410081e71392 0x494320410f8832 0x6ec1ba886e8377 0x287c13741bb88aa)) (q (w 0x14fc53886290376 0x13410081e7021e 0xe54538410f8b1a 0x8040f3810f0cee) (w 0x295c538410f809a 0x13410081e7021e 0x1a545458916821f 0x115429f862906ea))) (q (q (w 0x43c3b086f90eb2 0x163402682011392 0x98419c8a5e809b 0x30c21e821c821f) (w 0x1dbc11d810f0e92 0x203c29f86290ec6 0x2a6c34c40c39196 0x26e402686fd0186)) (w 0x13636689c90b22 0x222a061c58d04dd 0x13640289c9009a 0x43e129818704d5))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(9,116009685147786),(11,8486470663287348846742),(14,128102769434758),(16,6494024117452704669832),(20,1094495120404078731),(21,61057911992935981476053126),(24,7121163874714264961163),(27,174),(28,71334740848004539675189385),(30,16913399937),(38,76171477301772565303713920),(44,9003105606939157643476),(45,106115422945456),(46,8117414157133615882380),(47,117660227911766),(51,846779546028163211),(59,65893910491366068329742475),(66,123617277192009961460531234),(68,14462634693044667080722),(78,626472924476854018960980017339),(91,65289853400915678606860438),(97,12953551008),(101,27203266172774358056132626),(109,914332989407846546),(111,119859250954395),(112,107214867234971),(115,869298093920854161),(116,891425031574052344718489354278),(121,995398333932773533),(122,1134992872366907451),(125,990879889489084564),(129,1139547611231649980),(135,106115221545117),(141,1080949682677350433),(143,1080969473886650401),(148,139104597016753),(154,1819509228529057826),(157,1089974476467519658),(158,161635054714919),(166,1090000867967975594),(170,1139516821147566234),(172,19998916651),(173,19999309867),(176,103366643630219),(177,1094503915020837047),(193,3689637073708653019170),(194,4722884429816101527578),(203,3689646084756601200680),(206,136355885326525),(208,14362869846),(209,36272091640008663909163026),(210,4206154918270511505435),(216,1751936542890541083),(223,25942769221037435847080815516898551768567796441114),(224,222109201014823),(230,963876433935147094),(255,74957828291419568188227608),(290,307039355139028688265290203164),(302,37783396497502685851615297),(304,1099011914909573335),(310,1139516820946133137),(313,4132521061064267595810),(317,139104933011676),(322,9335174029561080512725),(334,3039360),(335,8523364152535621886146),(337,1040450275608289415),(338,126457260597382),(340,1612413472376422503),(341,23623311433),(343,1085473625686147217),(345,9150553451042148909206),(349,128108541386927),(350,6493974573458757091462),(351,76473745663655377353769117),(353,16107307089),(358,139104597401793),(363,128657491853515),(364,128656552321162),(367,1639378441600868427),(369,4612095889977903415318),(372,130306826453197),(381,1558295504352665629),(394,1085484072456175761),(395,921139219441970303187357696050),(398,1121523865060548665),(400,67133518578307852735244229908847984674),(402,986399382491603098),(405,12470404365078758055954),(406,12470512451469814947858),(407,12470512453668838203410),(410,118211795427475),(416,1089990970954121427),(417,981902380739747986),(418,73148646149317537614151818),(419,1089990970819895442),(420,901329760961728956335557017674),(424,1116992773347090489),(425,8121098272),(433,118210788769875),(434,9335146994218279608473),(436,576510785921441824),(438,995415378108162204),(453,123616834470152191827386402),(459,1099011914909302966),(465,1121515617918664857),(479,576524531696156754),(490,138553297944732),(491,62129386684448),(495,2535600816102142132265419658395682),(498,1585337445162614816),(501,126042102344546816096698427),(502,13208413748962376736809),(504,297140974714950986839901093940),(505,4722888963655520280658),(506,16242262243),(527,299613227610234533880162320418),(528,121510599155912),(529,1842008535437951003),(531,1441218405574606873),(532,36271648864101102147403810),(533,4362567736),(536,11806479223652350337056),(538,9150670557826466250928),(547,576519582752784426),(548,15906685155),(551,70374851756058),(558,986391685037965469),(559,307042076882518956593744773186),(560,117658281451606),(561,14020966716623857033248),(563,1094498966614499475),(565,16980541660),(566,563012083009462331),(567,986394433816969373),(579,38690090848689112069111840),(582,104576326598212372157186074),(584,133605831155925),(585,981904030141407378),(586,511805950012342414503419243233543486767170),(587,5906112537),(589,1094498968963268755),(591,106113610784913),(595,190222692999227),(606,4612203994514123972650),(607,1288059731944095769),(609,517282369375258677201055497822108406743074),(610,13724918087124272185396),(611,1094478076094660755),(612,13724936103172250435636),(616,3506241),(617,1139547061408465073),(618,9298280542513844240568),(625,4722911482202137493536),(627,601707171482019217629267410998),(628,106115489857681),(631,9150404801458388541468),(638,208915598835772),(641,896342341883292443312474710090),(642,103366643761299),(647,3539072),(658,213859441066002),(659,936828446482432033),(660,216058464321554),(661,3209985700644520198170),(662,1747451634491129890),(663,282280554242613596177530372114),(664,222655534088210),(665,224854557343762),(666,1842027226665910306),(667,3449143),(668,6899906535768877908119),(669,3514655),(670,3547451),(671,3383424),(672,1139547611231772829),(673,3514649),(674,3547417),(675,117269494144199087408611362),(676,3514653),(677,3383583),(680,95667310641286),(681,2351232),(682,1139516821147484305),(683,35738154827808),(684,1805998429646946338),(685,1139544311555875029),(686,3186987),(687,1139547611231617208),(688,116006866083914),(690,517250467903357363642553964614383215116354),(693,1094493471136735379),(694,1121529913046376658),(695,1751936542622105623),(696,562998336295469085),(697,34458075451054643992657938),(698,14315123807345938333762),(699,103366643802266),(700,3350835),(701,3383607),(703,576504734916231190),(704,3547447),(705,1121496924475826326),(706,64684283546847403920375894),(707,3416379),(709,68727597850684),(710,1581233),(711,3350845),(712,15705358563),(714,76473745663669123195527362),(716,3547457),(717,9003105606933116969051),(718,30226244885683271100547090),(719,3318099),(720,9335174031211019157688),(721,14942313105852063088706),(722,517250467903347459517702984785826153037890),(723,15052993570294320398402),(724,8929206035155875692742),(725,1121530463137759433),(726,8966135548799832473746),(727,124804368777350),(728,8590655513),(729,3481935),(730,3514703),(731,508966138500808736),(733,1035908187906162790),(735,576493741612089370),(736,576509136654090295),(737,1139540462862344349),(738,1657393389933256808),(739,3514711),(740,1080944184179867760),(741,3383643),(742,1396163716999209010),(743,3514715),(744,702641815480746012),(748,8929066404872709161106),(749,1116972981198831736),(751,4722762835374740209696),(752,3383655),(753,1089990971155439762),(754,8590589984),(755,576529479901274220),(756,14020088512500852465771),(757,842273746773524627),(759,3416427),(760,3481963),(761,1035946125889290374),(763,1139532215182966941),(764,8966104026352293486731),(766,1053922586415644778),(768,1116976274834137143),(769,563012083009585200),(770,563012083009781840),(771,9298276039463033012434),(772,3416435),(773,3449203),(774,8486488680432355401862),(775,96218677297201),(780,80274013634694),(782,106114683740217),(783,15532735037343984713784),(784,1396214294534086678),(785,846779546028187787),(786,8389328928),(787,8389263392),(789,55919313131750608245760140),(790,972895730300797011),(792,4612172451171568713757),(793,1585403424383369248),(794,15200693644017212915800),(795,1121530463808970968),(796,1058466323049701515),(797,3473536),(798,73449401725068866288173190),(799,4722776358269995270214),(802,1094498968963571890),(806,12322906983029065572432),(816,10470228001),(818,73450582456316567458594962),(833,8929066404873044705419),(838,1116998270905163831),(848,9335151499467107565724),(862,11437499272096421175334),(865,128107534688406),(868,113643749973274493660758072),(869,100615380688935),(873,13651113095330943262770),(874,9335174031210079281335),(889,963872582959571002),(914,128657491230787),(926,576524531696025650),(952,9150675058121249792105),(955,1094495120471548102),(956,183626025746502),(957,196819561537603),(958,196819561537571),(959,977397681399365826),(960,2629919),(961,1117019161626460249),(962,576496490458251296),(963,1117024659184681049),(964,1288079525166710806),(965,15975456864322661515296),(966,102816283074587),(967,3449209),(968,977399330331181209),(969,4722776358820086472733),(970,1094478076094898330),(971,13872496542763753201752),(972,2892063),(973,869297544366366874),(974,576527280542253112),(975,837771247530205330),(976,1117024659184812064),(977,70374650413088),(978,106115422945458),(979,72539681625894416395173928),(980,3481959),(981,4722884455657577693222),(982,9298239962829606625341),(983,544999334170386520),(984,100617260548153),(985,119311240405195),(986,3547423),(987,3506304),(988,576491542320398358),(989,8855139778499468304443),(990,1080983767806246939),(991,968386083359498375),(992,576527278596030496),(993,8965991420966902775942),(994,11437526296992653131814),(995,118211527385238),(996,16980541611),(997,806214706070511642),(998,1121523864993988761),(999,1139547611231568050),(1000,4722929496600647008288),(1001,963850593868234838),(1002,3514721),(1003,2892097),(1004,1080966175620202523),(1005,105565599572026),(1006,119859653386330),(1007,981864992377716826),(1008,1134987379708313724),(1009,864771402066083904),(1010,837749804301860922),(1011,1135039056150757441),(1012,12953518240),(1013,3440768),(1014,14765744323),(1015,1693423836756484184),(1016,981902378725490711),(1017,1878051077829009434),(1018,819735405792378934),(1019,139101174358176),(1020,9150548936445525671993),(1021,1040432131183337622),(1022,1139532216458084546),(1023,1117010367546597430),(1024,3416445),(1025,75263602133733207933354120),(1026,235),(1027,396352505363431456),(1028,14430003350),(1029,1139547611231699122),(1030,194069171617862),(1031,3416411),(1032,136352327803005),(1033,1139547611231748312),(1034,16644571265),(1035,202317723697256),(1036,562985690770702365),(1037,8929206021953145167936),(1038,562985691509047338),(1039,13208413754460270542886),(1040,1035930179346415643),(1041,16644964481),(1042,842274297670213779),(1043,36287776382994),(1044,4722929499347882573856),(1045,1859759),(1046,3689646080907303731218),(1047,9150639008432972570679),(1048,1504264404861640778),(1049,113643749955255696299327544),(1050,819751900950118534),(1051,1116999922856960055),(1052,9335038905077705801922),(1053,824256600088977543),(1054,11585073225236054728730),(1055,1135043461848514738),(1056,14698438810),(1057,108208048306936699987705926),(1058,1139544860908855483),(1059,1711436585461702716),(1060,576510785250131994),(1061,1094495120404332698),(1062,3449191),(1063,118211594215559),(1064,995413729243398294),(1065,1035945574924869696),(1066,1099011912359174291),(1067,193528073289760),(1068,8634112159971199967296),(1069,1139543759182545066),(1070,995415378779332754),(1071,9187577558973267247304),(1072,1914089222441615402),(1073,1099011912761753775),(1074,9150454358654328242328),(1075,1094477526070509718),(1076,1094477526070542490),(1077,106115422830746),(1078,139104060407869),(1080,968389380350853254),(1081,16913006721),(1082,1094495120471548054),(1083,133605831188693),(1084,1094498968963555482),(1085,118211594494102),(1086,139100771532939),(1087,120410617782426),(1088,1288077324331466777),(1089,1094498968359362743),(1090,2842911),(1091,5111781311528574055189794104475704),(1092,8590655520),(1094,70375925571666),(1095,68725584314442),(1096,30226503176130749723328530),(1097,8117553796213009563823),(1098,1121502422369616022),(1099,4722929468560952786973),(1100,7505387856700126030729720984199195),(1101,1504261105521393734),(1102,869298094524833945),(1103,7896048723000072126550),(1104,30226503189645946920697890),(1105,190222692999197),(1106,601696894284350887331099623488),(1107,4722762843619466625046),(1108,1288061931168702486),(1109,4722776358819750739994),(1110,1099011914909311159),(1111,720655664368648273),(1112,4722762843622285557792),(1113,70370891874326),(1114,8486475169637500256450),(1115,8590655568),(1116,8966153565944704819334),(1117,1053962723422060682),(1118,968374537145409671),(1119,7453250304037310570635),(1120,193522167259168),(1121,1585337445699026969),(1122,73148645725928042867335277),(1123,12470512453119216607250),(1124,1711436585663078508),(1125,3408000),(1126,3121280),(1127,1974499),(1128,70377133736044),(1129,576509136654090262),(1130,576517383058546710),(1131,576510784042172438),(1132,1121530462130938039),(1133,70377133670460),(1134,96718788228419618752167965),(1135,1139547611231781052),(1136,8486321992267675230262),(1137,2842752),(1138,576493191252230170),(1139,30226503189645946853589026),(1140,118761685926023),(1141,190222692999194),(1142,190773858009120),(1143,157240296472602),(1144,1288077325875019802),(1145,576527279736946744),(1146,13208413754460270772294),(1147,9335043381186522202257),(1148,1657393389933232205),(1149,7969961829223346929810),(1150,7674566194725924208775),(1151,9335115465721481019580),(1152,190221619118139),(1153,74961333870937287085834423),(1154,981878737481195666),(1155,65893393987040003142942866),(1156,133603213631642),(1157,12550815898),(1158,576496490458316832),(1159,119857237680263),(1160,8966135553199758000274),(1161,1121530463741853880),(1162,990912328102027403),(1164,70375925571613),(1165,35737886392352),(1166,576496490189815840),(1167,13577348635934797389872),(1168,65289410570967669760229521),(1169,576529479364337724),(1170,100615380738099),(1171,1094492920239800467),(1172,1139516821147680944),(1173,8389558332),(1174,1135007167561515040),(1175,106115489857593),(1176,157786026164250),(1177,576523980329639962),(1178,599232500292505206097327055048),(1179,981896331680506002),(1180,1121502422638190768),(1181,2535581007851665260734022372622370),(1182,16913465473),(1183,35737819283481),(1184,136353804386393),(1185,1135035757280059467),(1186,118761685434451),(1187,114857140314786375599095865),(1188,134704335896755),(1189,562985691509030944),(1190,1121523865061171383),(1191,869298094457725081),(1193,925784),(1194,972895730301067417),(1195,972895727415115923),(1196,282280555275775397087943393298),(1197,8597218685024632193218),(1198,190222692999250),(1199,139101174431919),(1201,96768768655403),(1202,1040450275608510665),(1203,118761684885527),(1204,34457706651298202059554834),(1205,116007067541595),(1206,134156727894211),(1207,1121514518809747640),(1208,8154397742012795330696),(1209,12886081569),(1210,837769592356388891),(1211,1094477526137757862),(1212,11806479192865622065184),(1213,1085473625417654417),(1214,7674768884197953249416),(1215,995415927595483293),(1216,108206830817305543899406434),(1217,3911160132179350323234),(1218,9150639029324163661929),(1219,8590860320),(1220,1121502422705299632),(1221,936852638154358929),(1222,23623245856),(1223,8929061901822569136274),(1224,1053963273782313164),(1225,11806749443478283223072),(1226,1540294300318351379),(1227,121510599205058),(1228,1121515618656944322),(1229,9298280542513911234761),(1230,8590860353),(1231,138548935098401),(1232,106115221397657),(1233,136902150955161),(1234,1121502421899804825),(1235,73146875099735434166681735),(1236,103915661418662),(1237,13208386729564038815782),(1238,96718788498638895130804256),(1240,1135033558256771143),(1241,8486475169636828758150),(1242,563012083009421344),(1243,1094498966211616915),(1245,1558304301049856026),(1246,1630361895557619754),(1247,128103306305670),(1248,846779546565058707),(1249,103366643605651),(1250,968375087236792473),(1251,56826413437437686773571754),(1253,106115422945455),(1254,9298249016208954138736),(1255,113643749955257346237980728),(1256,1094495120471548039),(1257,102815746990234),(1258,1094478076094898346),(1259,842270998262898835),(1260,18777373889419200718953653516160606242),(1261,120410617364555),(1262,968375087236792467),(1263,73448811159008440851333146),(1264,11437499272096421175318),(1265,9187577545776577298584),(1266,103366643802259),(1267,119857236893723),(1268,241),(1269,481935191867392022),(1270,1139516821147631786),(1271,1139544861982597307),(1272,117659959230487),(1273,8120827936),(1274,66526359715872),(1275,1630433370859986986),(1276,1094495120403939478),(1277,1094502817254269082),(1278,1094495120404390089),(1279,28455182449),(1280,1396163716999208998),(1281,1288061932712206361),(1282,134698563543099),(1283,544971292731113504),(1284,869298093920878737),(1285,138555110088899),(1286,1094478076094898315),(1287,1099011913835569335),(1288,14020088508102268690491),(1289,66196547657538609962229900),(1290,837770698042949747),(1291,15089981642828732096546),(1292,11289920815357093109783),(1293,1139544312159625399),(1294,563012083009732650),(1295,1711471770639147115),(1296,7674566196924947456136),(1297,70376328200224),(1298,576529479565672508),(1299,1585399022444003360),(1300,117659489091670),(1301,1053928080819183644),(1302,1657395039200673840),(1303,106114617417881),(1304,117659489140822),(1305,1612345298024849446),(1306,96768768688167),(1307,27649777696),(1308,65889777961274712714018856),(1309,1067441082348961928),(1310,2332724718724998253256492586385426),(1311,105563585773601),(1312,102265050841121),(1313,1121523864994062489),(1314,7626800101776696917023053826572344),(1315,10470162465),(1316,869298093987930257),(1317,968389381894357081),(1318,157234122432534),(1319,106115422748817),(1320,12886147105),(1321,9150553449941966545079),(1322,1116994972370542650),(1323,1135043455740772441),(1324,1135024764043100249),(1325,12987624852550709149728),(1326,9298276039463033053394),(1328,7674714826158816501900),(1329,1135026965348057115),(1330,86447346525261848728248342),(1331,12953297041),(1332,1117012018358452376),(1333,1022435325195247754),(1334,1135043461848121519),(1335,123314603015261730619539481),(1336,4722911480553876947000),(1337,1121502422705299601),(1338,1121502420826005649),(1339,7505115550093248009750285254524978),(1340,10552519480646496944150),(1341,576529479565713515),(1342,1080981568514555993),(1343,4612231017211802476632),(1344,58640023541301512552816774),(1345,106115489947808),(1346,9335146982121907085472),(1347,231),(1348,7158178974346951868550),(1350,10805575768),(1351,106115221545120),(1352,1855619402025599008),(1353,1117024657574133792),(1354,106114617442461),(1356,1135024762164027481),(1357,131954348630128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeda0ddc93b1191 0x2a1c026421d8672 0x8ee4b28292809b 0x132194c3811289) (w 0xe1c39d404d93d2 0x1bcc38043758eda 0x159e100895e887b 0x13401b8a8d0fed)) (q (w 0x129436584088c5f 0xde41be831b052a 0x190608689868813 0x1fda365c5670f0d) (w 0xdc31786cb0c82 0x134a026c9e9009a 0x18be125826f150a 0x2772320c25509d1))) (q (q (w 0xa0452946cb834e 0xfa420446cd850e 0x19ec20c86c88de7 0x1e0c52b87870c36) (w 0x1b26443853f072a 0x254258835d0565 0x1e0e19e856b0356 0x1c4c38c8a7f0e29)) (q (w 0x29fc33d486f8e1e 0x7f433c867f0cea 0x29b2443c88710de 0x514433488b8352) (w 0x19e411a8426828b 0x109e389876f0dfa 0x1e1c33b84551191 0x18a426e839514ae)))) (q (q (q (w 0x201429f86c9110e 0x222c01b44dd809a 0x109a26ec4dd0d93 0x294429f85931446) (w 0x130a213c4dd009a 0x8d429f85930c52 0x19cc331866d0cd6 0xe4452a8a570f0e)) (q (w 0x13426e8427072a 0x130e08c8888884f 0x1c4226ec04d10de 0x198e38c87150bd2) (w 0x1cb43ae89d9123d 0x12dc46288f90d6a 0xe441c683fd09b6 0x97622a825c8cd7))) (q (q (w 0x19b639b87390832 0x9763b8825d0ec9 0x27140f385e91489 0xc6c12e84a3032a) (w 0x19ac336809306f2 0x164c1c383810862 0x14fc314861b0bfe 0x1bca12ec8cb0c12)) (q (w 0x1dcc54c87690126 0x11ec331825d0ec2 0x14fc3148381009a 0x1fac42688cb0c12) (w 0x18a408c866284bb 0x13412e847b0a7e 0x1d8c18d83f284bb 0xdd423d809306f2))))) (q (q (q (q (w 0x9743ad89cd0ed6 0x109c26e8381006e 0x6821f9c6c904bb 0x137603c809306e2) (w 0x17a60f2806d131d 0x1344a984c30e25 0x1c2c44687108cc7 0x78c1c589928cd7)) (q (w 0x23e41fb81370b4e 0x1dec3be8403103e 0x1d621c5c4310832 0xe2a336c6f91422) (w 0x18a4426866d0232 0x14fc3f585930bfe 0xdf414a8391071a 0xe1c0d080930702))) (q (q (w 0xc3c44d438b809a 0x1da43a687b70b6a 0xdc23d866b0716 0xce41be82950636) (w 0xe1c0d0809306f2 0xfcc12e86630702 0x100a1c5c04d084e 0x213426d84ff0872)) (q (w 0x14fc3f5892b0c52 0xdc23d8763111e 0x1d6c37e8749046a 0xa541c587130ede) (w 0xde41be831b0672 0xe041c381a10126 0x109c1f9825d0cc6 0x93c115425d809a)))) (q (q (q (w 0x188c4e087e28717 0x93c4ea43f384a2 0x2a24114442782ca 0x13fe04985848873) (w 0x23da2c2c24f0871 0x19ae00d86638bee 0x19ac03881210165 0xe1c1bc81a08cd7)) (q (w 0x24c532466d8702 0x3241d7467380f2 0x19ec1f488988d6b 0xb5418d83390cee) (w 0x22cc1de83bb058a 0x24c3398a550796 0x17bc3db853b00f2 0x12c2339c8cb0c12))) (q (q (w 0x48407b46c98666 0x1b36366800e8e5b 0xfca39bc119147d 0x206a1f9c7370232) (w 0x1d661c3836f0232 0xc6c3aec3cb0775 0x78403c836f0eb2 0x6841c38737036a)) (q (w 0x125418883dc8ecb 0x13741b78299069a 0x12641c3841900f2 0x16424980b68533) (w 0xf2c47b4059895a 0x4dc20283e700b2 0x13dc3b2829903c6 0x43439b897314a2)))))) (q (q (q (q (q (w 0x171c29f861b0ba6 0x1fac426877b0f6e 0x12d453881e70832 0x2de0d083870f5e) (w 0xa541be839f0cc5 0x25cc0868137080e 0xdbe52880930e6e 0x5fc02287c70549)) (q (w 0xe041ed837d091e 0xdbc0f181e714e2 0x17fc42680b70126 0xfcc20c853f0fd6) (w 0x1cdc0168a510016 0x1c3a05bc10d12e6 0x2de05b83f38232 0x2dc249c1190fc5))) (q (q (w 0x12561288438816f 0xe1c53881e70cd5 0x78a26ec00d0342 0x2944045800d06de) (w 0x19b42b585e88cc7 0x79c538836f0702 0x1fac42684dd0cc6 0x1cdc4b9800d0832)) (q (w 0x1340868a510116 0x2439b849507e6 0x97402680b7001a 0x1cda05bc987006e) (w 0xa643ac436f81a2 0x174c52884f700f2 0x1edc2e3853f0c36 0x10643f5884d0ef6)))) (q (q (q (w 0xa660d083870f5e 0x125600481b503c1 0x12540f182a900b1 0x1ebc0f384b50532) (w 0x4340d0838714e2 0x106439b8a510012 0x1c2a02cc7eb109a 0xc6c08c87111376)) (q (w 0x101c14a837f08f6 0x24c0f381e3026e 0x28d4203429994a2 0xdf4247829502fe) (w 0xa64538838107b6 0x173c42680590126 0x14fc3db87eb0bfe 0x34c1f98a510832))) (q (q (w 0x2f4012836f0e6e 0xfcc3d88a7080b3 0x1a4031806b0cda 0x13405b80590926) (w 0x1664c3803704ba 0xdd205bc3751111 0x1d2444483950ce6 0x1edc29d80790f12)) (q (w 0x10fc20142998dfa 0x87c118815b083e 0xecc02882950b7e 0xc6c2b4853306fa) (w 0xdd433685a30b4e 0x22241c0838d0722 0x235c064884902b7 0x1d4c39486b30e92))))) (q (q (q (q (w 0x143c29e87b70b9e 0x21f437e87eb109a 0x1d8a10fc04d0e26 0x1dac20483e908f6) (w 0x22241c0837513f2 0x213443e8299043e 0x1d6c46587eb0c12 0x342c2825c843f)) (q (w 0xeca14cc0590b92 0xcec3a480c91122 0xdd427f866d0636 0xe1c1c683910f0e) (w 0x1343db85cf1112 0x172402587530d66 0x97410f82990dfa 0x1bca10fc059006e))) (q (q (w 0x182442680790702 0x1fac45988890ec6 0x1dac05b847b1196 0x1d6c01b825d084e) (w 0x2de10f80bd00b2 0x56a12ec1890089 0x173c29e884d00f2 0x143c3f588b31092)) (q (w 0x1acc02687130f6e 0x1d2437e87530e52 0x144416415b817a 0x10ac2df81f903f6) (w 0x56c06986990466 0x1c4c05b86fd1166 0x1d4c39486b3009a 0x87c05e80590eb6)))) (q (q (q (w 0xe041bc8374816f 0x1724031806b1112 0x46402c821f016e 0x16602680590e26) (w 0xf2c34e40b79526 0x87e0d5849a82b7 0x16438b8119016d 0xd544d94059809a)) (q (w 0xf8205bc347051e 0x2dc2f94299870e 0xaa644686fa816f 0x10e21aac9e900b1) (w 0x1b343e9406780ce 0xe5603489b686df 0xc92203c11d0ba1 0x33c249432585a2))) (q (q (w 0xc9c51e440981a6 0x161c11a83ea883f 0x109e04a89f887d7 0x162413289250435) (w 0x59411644398b2e 0x123e26786c8887f 0x12560d5833d0965 0xeda24dc0950c19)) (q (w 0x9f41bb44dd85a2 0xad415244ff8502 0x16bc5358926856b 0x13744c843f587ea) (w 0x1040b7804689bb 0x15a6120884682df 0xa7e3bb84ff053d 0x1ce439d85690e81))))))) (q (q (q (q (q (q (w 0x342d645858d1e 0x1d22c4c2830502 0x1a3436c406180c2 0x1464288876e8bd3) (w 0x1da4475874c8c1b 0xb5e17382d68cc7 0x1db2173c8e311d5 0x190a335c5110a26)) (q (w 0x32417346438222 0x1e2444286b485cf 0x19ce47186b48cdb 0x1c2a346c1190e21) (w 0x261c3a446c98232 0x1bce08886908d9b 0x23ac10ac215108d 0x17c42e78629088a))) (q (q (w 0x144c4ff87b70a7e 0x1d22222c2cb08aa 0x49432844a7894e 0x1d963e589de8eb3) (w 0x1dc6146828f07a1 0xc1c185846307e1 0x17942cc8801069e 0x143c465892b0c4a)) (q (w 0x203c17e89008ee7 0x1ec646586270ef7 0x232c2158801128d 0x23ac15786568857) (w 0x232c3b2880f045e 0xabe3d8810d0192 0xbd4176819314c1 0x232c3bd85e48f63)))) (q (q (q (w 0x197a3e9c74d0f8f 0x8d438847b18f62 0x232c407876511d6 0x111425347658192) (w 0x29ec26d8604888b 0x1d2c3a3830f12a6 0xcf40d744db8e92 0x207e18d86b49037)) (q (w 0x21be0f9813903a5 0x203c3b8881f1169 0xc0447a481f9196 0x207c23c87648603) (w 0x221e032879e910b 0x1c4a448c2051389 0x221444cc5130a2e 0x1034256488593d2))) (q (q (w 0x23ac32b48c589da 0xf8c2e985cb0192 0x232608681250586 0x2324471ca95006d) (w 0x22144f483d508f2 0x232640d84ae910b 0x19ca48bc8d9095a 0x221440f491f8636)) (q (w 0x23141bb481f8a2a 0x1d2428985e4910b 0x207c3a4830f0d92 0x1d64471492593d2) (w 0x1d6640f892507aa 0x207e08c88ed1201 0x1dbc38c85211339 0x24963ac89e90a43))))) (q (q (q (q (w 0x197a306c60d0ee9 0x1d6449283d514ce 0x1d9643987648eb3 0x1d94492c6c91111) (w 0x1c4a3b2c8730702 0x11cc4a988cb07d6 0x1d94492838110e6 0xfae43987590702)) (q (w 0xaba3b2ca511111 0x1d8a157c3eb0a2a 0x232c4a9880f088a 0xe0415784458a2a) (w 0x64c21a42af8eb2 0xabc4a987490ca2 0xbcc17687710702 0xfac3ac835b07a2))) (q (q (w 0xe044f48444855f 0xfac2d8867087d7 0xe0428a82af0742 0x1dec46542af8eb2) (w 0xfae3db87d507ba 0xfac222c9530e91 0xfae1c0893d08e6 0x22244a981170cf1)) (q (w 0xe8428a89e90b63 0xabc3ac83eb0702 0xfae2538762855f 0x1da42c8896b0c0d) (w 0x1d641c084c2894f 0x130e43982af0e32 0xb9e3a682e70ed1 0xb9c4a984730edd)))) (q (q (q (w 0x1d641578381127a 0x1f4c3d8803c85cf 0xb9c1d0867f022e 0xabc1ea83d10986) (w 0x1a5a157c75906b6 0x232c407888d05f6 0xde403c8a7885cf 0x1edc29d82e70636)) (q (w 0x1d6615087be8987 0x1f543b388c30ced 0x130a33bc7b7111a 0x1cdc36688150e6e) (w 0x12ca261c81513d2 0x1b361bc85ad00ca 0x1dc618d83790126 0x8ec04985910d99))) (q (q (w 0x296c35a831b06f2 0x232c3db880f0faa 0xabc1e683cf041e 0x205448f823a8ef7) (w 0x29423d8c3cd079e 0x232c40786b50ee2 0x1dec3d88591041e 0x27a42618815055e)) (q (w 0x1d2436483528987 0x130e4f484c30e96 0x2d235ac8150f8d 0xdb23b8c071011a) (w 0xbf41d8436d851a 0xc3c23987488ef7 0x130c35a88150bca 0xe3422f88168d6b)))))) (q (q (q (q (q (w 0x1a5415589530832 0x1a74349868b0d32 0x174c2ff85cf05f6 0x1c2a3d8c53f0f6e) (w 0xf4c16d87b10de6 0xdb445a831b06ae 0x10dc27b847308f2 0xabc26186b5102a)) (q (w 0x2404163845e8de7 0x17fc2e7838d102e 0x14fc3db89530832 0x1c3438287170e26) (w 0x10dc27b83f30232 0x17dc23c82a7102a 0x130c35a86f308e6 0xb1e35a86c9055e))) (q (q (w 0xbd410482a30055 0x1f744f3857e8057 0x29c02482c30cda 0x10341be80790156) (w 0xac10281af1016 0xbb417a816d0f92 0xcf41ab83d30d42 0xb5c21688850636)) (q (w 0x37c26584ed0abe 0xae10782af058e 0x132c01589e910bd 0x1cdc15782c706da) (w 0x12bc19e879e8057 0x10bc361859112b6 0x157c107802b0bee 0xabc16384cb09da)))) (q (q (q (w 0xdb4239885e8057 0x1c4a055c4790996 0x2aa06fc51f0a46 0xabc163802b0a82) (w 0x2ae462837a8057 0x1644431881b0959 0x1642151c03708fa 0x134151423b8476)) (q (w 0x83c01589e91046 0x63e0c784348547 0xa8c0ce850111fe 0xb1e1b682af0056) (w 0xb9a16bca871169 0x44c4c642e79046 0x174c17386910e92 0x208c16b831b0a7e))) (q (q (w 0x8ec36642c7858e 0xb1e1b682c68477 0x194216bc8230ce5 0xc3c2f2810d09d2) (w 0x27a441182d70e92 0x83c015823b0636 0xb1c1e7819d099e 0x208a11dc2a3055e)) (q (w 0xb1e02682a393d2 0x8ee402802b0476 0x1034149835706ed 0x237c2c882f3085e) (w 0x13b448b8255059a 0x83c015823b0996 0x1cdc444402b855e 0x8ee01588150702))))) (q (q (q (q (w 0xf3c1c087910ec9 0x8ec01582af102a 0xb3608e86988477 0x8ea16bc7bb0e25) (w 0xbcc176836d031e 0x63e015835b07a6 0x222408989530d31 0xac1c0818f1046)) (q (w 0x27a441185b0831f 0xe040c783cf0f22 0x47a0c7c2af0056 0x37c1f083dd061e) (w 0xbec51583ac823f 0x11f42c884ad0636 0x47c2e985cb006e 0x132c1d0838113d2))) (q (q (w 0x954157802b031e 0xabc265835b0d42 0x111208fc02b031e 0xac1c0811f13d2) (w 0x63c1ce82af0bee 0xf42015c8050056 0x240a08fc2890516 0x1624256811f0996)) (q (w 0xa1c140827d0516 0xae107802b0506 0x20443ba851d0e31 0x1c4448c8688831f) (w 0x1c4c49187108477 0x140a0c7c18f0e32 0x29ec44685ef096a 0x228a143c2cb1196)))) (q (q (q (w 0x19ac30642af901e 0x10b606084be85cf 0x23aa21ac6230c79 0x173c1838959018e) (w 0x1794446838d0722 0x1974329862509a2 0x11161b3864b0cae 0x3a22fc8290ee5)) (q (w 0x111432f44c3819a 0xe344ac444590e6 0x50c04b8866899f 0x1e5401284c28287) (w 0x46437744d193aa 0x140e06685ae8a03 0x10d2222c9730889 0x140a21ac6230986))) (q (q (w 0xe042d844c381a2 0x11f436345038742 0x136e26d874c8a83 0x9242bb80eb1529) (w 0x18360b3822a8b63 0xaa22d8c5b1006d 0x48447e42a985ce 0x294433b4445888a)) (q (w 0x117a222c499088a 0x63c25387250232 0x12642228435045e 0x181c18d82a905ce) (w 0xbb401583d513d2 0x164443b83d105ea 0x15da0c7c037150e 0x203c1d78445817a)))))))) (q (q (q (q (q (q (q (w 0xdc12482e71196 0xf5401582a9031e 0x21dc303831b13d2 0xb9c26d8a870b22) (w 0xa1c37d418f93d2 0xaa638186fd0a26 0xebe44c87e70e31 0x189a22fc165001d)) (q (w 0x136e34684a7861e 0x10ac1d8822f0889 0x232c143880f0e26 0x136c3b142878596) (w 0xebc2908503050e 0x27a40c7802b0552 0x3ac1374287806e 0xaa42d88286875f))) (q (q (w 0xa1e4f483d50056 0x1814400841b0ac9 0x1d0c38f88cb12a6 0xb6c18784550a26) (w 0x136443b849907a2 0x27a43a487470e9a 0x16440c782870e8a 0x22d20c7c47b150e)) (q (w 0xda143c35706b6 0xd7c507418f831e 0xd7c4f142a986ae 0xf8418384ce87a3) (w 0x23ac02b811907c6 0x1edc2e985cf0556 0xd9c380888d0a7e 0x1f6c37786fb0dee)))) (q (q (q (w 0x1bec2c8859a87ab 0xf542658a870837 0x1bd40c784990fb6 0x246434343d58056) (w 0x1c0428d86fb0dea 0x39c01b442b8056 0xac21582570c92 0x23b2215c18f07aa)) (q (w 0x1bd434388a30226 0x1bf4187851f0df6 0x106a222c02b13d2 0xf3c2fb89990b56) (w 0x27a437e851f088a 0x1bd40c7842b0996 0x1d9a20dc8050056 0x1792215c69d1232))) (q (q (w 0x1a62222c30f023a 0x1794407830f1146 0x8f429644db9196 0x15bc13482650302) (w 0x26342bf85dd0b32 0x1a5c3b180c1061e 0x7c426d86b10ea2 0x1c9439b823b0856)) (q (w 0x11d42a0823b902a 0x11d41a986e68857 0x1bac34286d9023a 0xe3451c411d8856) (w 0x994272823d0722 0x175c0c085990f1e 0x7c44c683d70bba 0x1c2c3a287490832))))) (q (q (q (q (w 0x205411d86910e96 0x156c1e982db0e6e 0x4744f4818f0b22 0x1b6422286e6823b) (w 0x20544f4811d0d0a 0x8ee1c687a6823b 0x1e8208ec8050239 0x10d401b42db902a)) (q (w 0x27a416d83d78eb2 0x106c12885f7079e 0x294216dc18f023a 0xf3c2fb82db07ae) (w 0x63c08e841b04a2 0x594487800e823b 0xcf425489ed0452 0x2c413742db8496))) (q (q (w 0x22d41d481871252 0x11f414386a105b6 0x63c20d811d0496 0xb6e41187a08163) (w 0x27b2058c0b1006d 0x2c21ebc24b120e 0x12a41eb40b186da 0x27a416d442b867a)) (q (w 0x4741258865021a 0x2a0216dc41b031e 0x48c3ac826f02ce 0xf3c2fb82db0496) (w 0x63c20d811d0162 0x47612786a08163 0x106c08e835b07a1 0xb6e0c780b10996)))) (q (q (q (w 0x132c20d82870239 0xd6e1b6818f0162 0xd6c44283570239 0x132c20d82db0742) (w 0x26208ec18f0162 0x217c1ab80ab121e 0x554282836d0d42 0x26642af820702d6)) (q (w 0x27a412589ef05e6 0x2c4265841b023a 0x34407b40ab831e 0x1d6405280a7001e) (w 0x202c4f181ad0d86 0x10bc15f859102ee 0x132c128899909da 0x29e2fb83cf08d2))) (q (q (w 0x5ac09483af02a9 0xf34128809d014e 0x2c426580ab079e 0x1bf204ec18f0836) (w 0x4644f480a786a6 0x2ae01586ef0e02 0x6743ca890513a9 0x2c64678495115a)) (q (w 0xdbc08ec24f1419 0x2ac0c783670286 0x28341b74129813a 0x11fc45688bd033a) (w 0x6a41b381290b22 0x2c604e80ab0162 0x12541fa840f0be5 0x243c1833d0116)))))) (q (q (q (q (q (w 0x2c604e80b1000a 0x1344094c8bd006d 0x2ac0d480b104a2 0x2aa058c09d031e) (w 0x63c04e80b11436 0x1a1c12b80e68157 0xf842e985cb1146 0x159c3348a55022e)) (q (w 0x1c0428d80370c92 0x13428c86fc8163 0x2c437d870108e6 0x274055818f0dea) (w 0xea41bd40b18056 0x17ac10085910826 0x10ac3658095092a 0x6a4350836d07ae))) (q (q (w 0x18ba0bbc24b0552 0x63c055817701e6 0x58c04e80b10352 0x2ae04e80ab0162) (w 0x16ba058c80507a9 0xcf436a8143023a 0x1642079c4cb141e 0x3ce36a80f31436)) (q (w 0x2664179825511bd 0x132c07980b111b2 0x2760c7809d0156 0x1ee43ce80791495) (w 0x1c1c41b851d0157 0x3444187f504fa 0x12cc0ca80070016 0xa0c14084ad096a)))) (q (q (q (w 0x79c13640b18e5e 0xf4c28d80ab0c32 0x12d4265872f0162 0x12cc25687f5032a) (w 0xa24378811f1106 0x9f4145800b001a 0x27414180070502 0xa1c49a402b8056)) (q (w 0x1daa04ec02b116a 0x25b2055c51f13d2 0x38442040b18506 0x574125813a81c3) (w 0x4760ae817881e7 0x47e1c783930b4d 0x5f20a1c30707c5 0x58e0b280d90a72))) (q (q (w 0x14ca0bbc6c30865 0x5b40be417980f6 0x80606a89d2831f 0x2a417b82f30201) (w 0x42a054c3a70526 0x13e03d809f009e 0x1ee28d8387116d 0x44c32d849f0d35)) (q (w 0x9b608c8715021a 0x7a0a6c2ef0299 0x524042401f8582 0x275a13ec26904ca) (w 0x12dc38c41a7834e 0xa262e788ea8507 0x17a2154c19f0df9 0x102c2c842c186a2))))) (q (q (q (q (w 0xbde0cf81d485b7 0x13b21a8c4ff0e39 0xd021a9c63712b6 0x27a406f4341926a) (w 0xd6e191837281bf 0x220214ec29d0941 0x171c1b9436d822a 0xdee00c804686df)) (q (w 0xea623081130d1d 0x149a1d7c8610c75 0xea432743d18032 0x17c129894e8753) (w 0xe041f043d58342 0xf5e2e980df0752 0x82a1fac0ed1475 0x1dfc024420b89d6))) (q (q (w 0x1c74076817108e2 0x1cfc3fc861e8817 0x2a408583a50a9e 0x82c20580b300f2) (w 0xea438e84b506ba 0x2a61c080df017a 0x17740bf87f90f15 0xf3c1f080490746)) (q (w 0x2a4284899701e2 0x227c00c83a90e3a 0x2a61c0870901be 0xcb40a4849d039d) (w 0x79c2dc852d04d2 0x2cc000856f069a 0x20427c846307ea 0x42c2cc880100f2)))) (q (q (q (w 0x152c2bd85dd0baa 0x1d041eb83e11156 0x1aac39a83810152 0x1ccc05e83a90e36) (w 0x6436e824d01aa 0x1c2406f83d5113e 0xfd405a40a988a6 0x2f41d4810b00f2)) (q (w 0x5fc42b837a81e3 0x2ea196c0df0752 0xcb413481e707ea 0x3c42a585930ba6) (w 0x227c00c83a90152 0x2a638480df07aa 0x3c603c88af0afd 0x165c3ea88af07c5))) (q (q (w 0x3c405c81e704d2 0x6405e83a901da 0x1e0408540f1913e 0x2d40f3807904d2) (w 0x2f41d480f10176 0x177a05dc89f0032 0x1c2406f83a903ce 0x152c1eb40f18702)) (q (w 0x2f41d480790216 0x15bc0f6852c865b 0x8fc085859904d2 0xf84403854b0bba) (w 0x3bc285874107ae 0xe04078832d0166 0x1c6c35587350176 0x1b7412680bd0752))))))) (q (q (q (q (q (q (w 0x37c1ea889f0032 0x1b1205dc0a90e12 0x3b60bf80ed023a 0xe8c0a984e50e7d) (w 0xfc2b780350a5a 0x1664400878f08c6 0x17742ea85d70216 0x1d041eb83e10a96)) (q (w 0x2cc0f3820b0a0e 0x1aac39a8381065a 0x1b7405e83a90e36 0x37c38e889f0032) (w 0x2a405d80ed02fe 0x2ce1ea824d0e12 0xdec03c83050afd 0x5fc07680b3016a))) (q (q (w 0xea406f80a90176 0x227c00c824d017a 0x15da054ca6707aa 0x2a402f80b3849a) (w 0x2892054c6c50242 0x180a05dc4550a26 0x11f436240ed861e 0x3c60ae803681df)) (q (w 0x6ca08eca6f07c5 0x49c527420b80da 0xdee0dc852e865b 0xe961d4838107c9) (w 0x26321e7c0df0a7d 0xf3e1e785d30752 0x193c1eac1271411 0x5744f643d7943e)))) (q (q (q (w 0x6544f883d70e82 0x1b7402f81cf03a6 0x1fac29b83cf0d8a 0xf9629f86290e72) (w 0x1b141f281e71395 0x11ec28f83cf00be 0x11ec36243cf8d8a 0x1d040e687f687cb)) (q (w 0x22cc31489f107ae 0x1b141d4851f0a7e 0x73605e83e50e72 0x15da1ebc9f10f71) (w 0x73602f86c5039a 0x1ce41258a1f0e81 0x233402f81cd07ca 0x73412587410a26))) (q (q (w 0x93c2c241cd80be 0x7bc337864f0152 0xea402f822f04ca 0x10dc38484810dba) (w 0x73406f86290b26 0x1b140ae813a87cb 0xed42bb43f580be 0x12b414288550686)) (q (w 0x3bc08184cb0b22 0x1b1424083a507ea 0x17c21b81cd01be 0x168c18889f281df) (w 0xe341c8823d026a 0x281c24382650302 0x1aac39a873f0ff2 0x37c36e83a90e36))))) (q (q (q (q (w 0x125a09ac1cd0e12 0x3bc09a411d823a 0x3be1f285d30b26 0x60412281b907ad) (w 0x19bc0f7893f04ca 0x1cd4077868f0152 0x83c36e83a90d56 0x73438480df00be)) (q (w 0x17e32784f70b26 0x19bc0f7827d0239 0x1d042c2864f0152 0x1c6c355873500be) (w 0xf3c24086dd0752 0x10dc0e6870901be 0x14fc31485d30b26 0x1b1451481cd01be))) (q (q (w 0x724074405f9462 0x3a62da87b68153 0xeba02fc05f0d89 0x1ac1a140ef8596) (w 0x26ea08ec357076a 0x4d636f86e50646 0xbec029834b0b39 0x22cc3db85cf1092)) (q (w 0x179444482ad017e 0xe0c1c285a68393 0x146441986e2839b 0x3a4326423d8dd6) (w 0xcec19c81b2848b 0x5440e1882c84fb 0x284134804f013e 0x27e11a88da809f)))) (q (q (q (w 0x2861db80db0775 0x237206dc47d00b1 0x21c439d41518222 0x182c252831b0646) (w 0x37c3b187eb07d2 0x3644af847b0e92 0x17240ca81d70ed6 0x1d6c282822713aa)) (q (w 0x4fc39580670282 0x225a0e1c24f02ba 0x88c08881e103ce 0x1c4c06f81c30ede) (w 0xbee1268699048e 0x7840ca84d514ed 0x182c2cc826503ce 0xb3411787eb0a1e))) (q (q (w 0x1c4c17d886908f6 0x91c0b4824d01be 0x19a17dc1c30282 0x19e17d813f0e56) (w 0x113c14a83630e75 0xb9a188c7ab1266 0x11ec3b1831109aa 0x75c2e480d90e92)) (q (w 0x2f43ad813700d2 0x5043b5813f00ce 0x1a60e182fb13aa 0x75e06f820305cd) (w 0xc4606680d10b91 0x62438986431031 0x1a644e3817f030e 0x574034434382ba)))))) (q (q (q (q (q (w 0x70c3b7834303c2 0x4fc033831105f6 0x98a034c1e300cf 0x70e38980df0c1e) (w 0x164c0e182030099 0x70e11781e70a7e 0x70c06f824b03ad 0x2254411804c8387)) (q (w 0x182c53b41d780ce 0x5f4131c4d30fd6 0x182c53b815d049e 0x219c23e847b0fd6) (w 0x75c06f819500ce 0x454307891c85f7 0x79c0eb871301be 0xbec0ae82050cf2))) (q (q (w 0x19c0f2806700d2 0x13e027826480cf 0x7640ae81c3044d 0x77c034c06703b6) (w 0x1c4c08888b2822b 0x1a643d281c381be 0x2f408a813f0622 0x19c0348079045a)) (q (w 0x13412582e6822b 0x22ec0bf8162809b 0x70c08887bd0f0a 0x29dc18d82510d32) (w 0x1e43f5860b094a 0x1d6c1f4822f00ce 0x37c3b5847b0ec6 0x65423e804d0e26)))) (q (q (q (w 0x13608a81a90446 0x1a640be81870385 0x45611580bd0c46 0x5f40c380df04c5) (w 0x6540ee847d08f6 0x19c026822713aa 0xe04421404d82ba 0xfa43f588d5109a)) (q (w 0x4c25941c38536 0x70c3b581a912ee 0x1e423e882b0eb6 0x1d8c026806900ce) (w 0x25404b85c88027 0x134009873a809b 0x4e23d80df00ce 0x4e00980691395))) (q (q (w 0x63a0e1c0df1195 0x4520ebc01302ca 0x19c03c81d702ca 0xabc2a641158026) (w 0x1d2434c81110216 0x58c3b180bd01a2 0x59403c847b045a 0x45403381dd0026)) (q (w 0x594113816d0e26 0x45403381dd0026 0x1bba009c0691396 0x1bf2033c70103e2) (w 0xeea034c7490192 0x67c4724111833a 0xdcc1a5832e822b 0x8c4296416386e2))))) (q (q (q (q (w 0x75e084856f0436 0x22cc3dc81b10a8d 0x143c29e819703ae 0x7b40cbc25b01be) (w 0x37c29f859304d2 0x84413241d784b6 0x37c0a4814f039e 0xb944be41d984b6)) (q (w 0x776090892083b7 0x42a066c0cd01ed 0xaec02141df8f32 0xfa414e4263937e) (w 0xabe23e8550853b 0x9c215dc1170ce9 0xa6c1ad42e7831a 0x4e00986ce85f7))) (q (q (w 0x1d1a0a6c2e50299 0xd641a3432f8da6 0xaf21a1c5e309e2 0x138a15ec003005e) (w 0x1f2c0f043598a36 0x62401b41e180f2 0xd8e05e80f886b7 0x257a1d2c25514e5)) (q (w 0x78445943af8406 0x69c0b489c283c3 0x16bc1408882834f 0x10440a243b7801e) (w 0x79448483951056 0x5160d48005034e 0x1c44387829d0e29 0x6409541a781be)))) (q (q (q (w 0x1cda14ec0450086 0x94422e43cf8eba 0xf9626584ac87af 0x126a1fac51507c1) (w 0x145c4d6440b800a 0xd5628d8354881f 0x1d62208c5150fa1 0x11dc06d4413851a)) (q (w 0x106e27f88b481b7 0x207a215c4ff12b5 0xa3c14344338a46 0x10d60978982850f) (w 0x272222c51314f5 0x9e420f409d89fe 0x107e291882884f3 0x29c21aac4d906a9))) (q (q (w 0xa2c143445d8a32 0xa2e28885e6850f 0x288a04fc517013d 0xe844e844618a3e) (w 0x10fe06c843e88d3 0x196223fc1231505 0xf428f82c7074a 0x121e49c82c6874b)) (q (w 0xebe01b83af058d 0xdc0c389a91311 0x80c2334495858e 0x11543184467858e) (w 0x1f942e88497861e 0x119c3f085c90bfa 0x43c4e587e9021a 0x4fc1d782c70406))))))))) (q (q (q (q (q (q (q (q (w 0xdc23e8591092a 0xebc01b847d09aa 0xdc23d82c70406 0x1e8c3138a58821f) (w 0xb0c1d285e488cf 0xdc0c58486874b 0x87403b4487874a 0xae44cb87b3074e)) (q (w 0x98c4a6801f0086 0x1354266817b005e 0x2c00183af1226 0x49c092810f090e) (w 0xb1c101818b04e2 0x57c0be401f874a 0xe94087818b003e 0x4343f4401f806e))) (q (q (w 0x2a1c1638203003e 0x221c258401f93d2 0x1de5318662805f 0x12ca087c0c91375) (w 0xda0afc33d035a 0xe043d1417b827e 0x98e4a1874c8407 0x1b5a138c1190e2d)) (q (w 0x7c43b6406780ce 0x1db215cc6e70e26 0x43447142c788c2 0xe9e0f8840e874b) (w 0x8d420f43af8e96 0x12563c88770890f 0x1c0a24dc08d00dd 0x3d607a86870482)))) (q (q (q (w 0x6860d0801f00bd 0x17e224ec30f0e25 0xe841bc449f85aa 0x138e18786fc89b7) (w 0x9940a784630a59 0x10d410c426784ce 0x6fe15681be8433 0xe041c389d10341)) (q (w 0x33603880cc855b 0x23d221ac0790f71 0x1a1a231c29b07d2 0x279c37a80c10192) (w 0x1396498810a8183 0x13ae45980870c8d 0x161c4f0861d1079 0x13c62a785370a9a))) (q (q (w 0x13e633881ef0e15 0x22e227fc9750dbd 0x12644cd4503800a 0xb7417084408a23) (w 0x144e1f7839485bb 0x145e199839b06f1 0x1be228ac51511a1 0x1b9228dc6fb07d2)) (q (w 0x280c34d451d91c2 0x143c3da865b14ce 0x2ac374867b0dfe 0x3ac350452190b6) (w 0x1b40d7822b076a 0x132c1f2880b06ae 0x834137852104f6 0x5c40b584490412))))) (q (q (q (q (w 0xed41e9417582ea 0xed628484ad06ae 0x1b9c37587ff0f5d 0x2f402f86550a56) (w 0x79c0ca81af0456 0x112600289a687a7 0x220c488806b1211 0x121404f45218352)) (q (w 0x23a2242c94b0bca 0x7ec0dd452394ba 0x120c14541bb83f2 0x7ee29f85d307ba) (w 0x1a2400f8a170d09 0x13dc340869301ea 0xf7c0dc832081eb 0x146427089cf084a))) (q (q (w 0x83c1214321896e 0xc840dd81bd01ea 0x116c2d385a30b1e 0x162c14586290c16) (w 0x1a04349853f0fd6 0x12dc22285190d16 0xe341c8853f0c36 0x18d207ac69d0a32)) (q (w 0x146407a853f03f6 0x8aa07ac69d096e 0xeec2d68261033a 0x67425841bb8672) (w 0xccc20d41bd835e 0xf920fdc28f0732 0x1e22121c4cb1192 0xbc279432180fa)))) (q (q (q (w 0x4cc4de86b0805f 0x4cc2214399825e 0x3543cd43df825e 0x120e117892e88b7) (w 0x1f540a1811f1111 0x14c1d944f38f6e 0x1edc2e780c71166 0xa6c1c383708a33)) (q (w 0x24342a481be8a4f 0x6fe3db86250c4e 0x47a295c30f0ed5 0x9b42f2417982f2) (w 0x11dc29540ab8156 0xd52055c0ab0da2 0x1ee20a0c13f0282 0x37c459890d0426))) (q (q (w 0x11f435f421384b6 0x287c115425b803e 0x9b622a844302ae 0x226a295c4b70175) (w 0x251c20740e981d2 0x239c181452f846a 0x23541b9838507b6 0x1edc2e385b50536)) (q (w 0xf144cc829e8607 0x191405543738792 0x147c4f486788a73 0x40c08e83e48a83) (w 0x47425488448a8f 0x12b425a83d28953 0x151c106832d0952 0x5744f2886b044e)))))) (q (q (q (q (q (w 0x7c23e84771056 0x92c137810d04d6 0x57442d432d830e 0xcb601b801f065a) (w 0x1d221e9c51f0dcd 0xb6c40944a98a3e 0xbcc0758999076a 0x132c46f81030162)) (q (w 0x92c19681550276 0x37c00f803d1046 0x3ae41f80aa8163 0x1bf2081c4b30155) (w 0x147c34c424b8a3e 0x324278832085b7 0x1caa179c0df00fa 0x66c10d43b58a3e))) (q (q (w 0x1f3c05544b3846e 0x151e2c680de8a3f 0x126417980f30495 0x7c4f483d3006e) (w 0x18843e740f381be 0x19b42a7831b0a6e 0x1f24058824b0642 0x1f407980ab0996)) (q (w 0x27a400f83d30a82 0xa8c135820703ce 0x37c2a3826f021a 0x132c0ca886281e7) (w 0x13c429b80ab03a2 0x92c50180bf0a9e 0x1f40f38187076a 0xdc4af82070a82)))) (q (q (q (w 0x7c15189e907a6 0x57405841d181be 0xc6c44940b1806e 0x27842be86090946) (w 0x2ac25a8471033e 0xf2c13d85090a16 0x2c412581d105b6 0x79c103854100fa)) (q (w 0xed425487f712be 0xdc00f80f307a6 0x11ec06f82a313d2 0x2c606f8255006e) (w 0xf206fc3970155 0x154c01ec0b113d2 0xf428740b191e2 0x98413e811081e7))) (q (q (w 0xf410183768223 0x1d9c074829512d6 0xc3c01e847b0e96 0x11dc3b6882b0222) (w 0xc3418488a08223 0x1d2c16582450c7e 0xa6c3b386b70eaa 0xc6c1b7415d807a)) (q (w 0x93c01e86070f6e 0x21c14d815d10f2 0x8b43af81110e7e 0x20ac11588690dd6) (w 0x44623b876d08f6 0x8ac088824704e1 0x6cc09f818e8223 0x44611580050222))))) (q (q (q (q (w 0x4fe08885050bb5 0x173c451824d0d39 0x4fe09f803d0f6e 0x1d9c09f88bb0e95) (w 0x11ec08885db00da 0x211c23b876c8223 0x14fc314887d0eea 0x8ac117847b0ece)) (q (w 0x446116803d0222 0x1c4a09fc5030155 0x57638c87110a56 0x1c4c16b82cd0f09) (w 0x19820c7c03d0dfa 0x6ce0868a51152a 0x291a0e8c3a50cc1 0x62c4d24203874a))) (q (q (w 0x3d607a86988497 0x862135c9850ec5 0x8660a7819f03d2 0x2aa13ec03d0869) (w 0x12640da42a38672 0xb6e25780aa836b 0x2aa179c4ad0155 0xfbc05543098962)) (q (w 0xc863e180aa861b 0x9a219cc4ab0155 0x12641a34269807a 0xe5e01e83e0868f) (w 0x137a1dac4cb0155 0xf427043d3807a 0xcce19980aa87c3 0x2aa19bc3370155)))) (q (q (q (w 0xcf4055433f867e 0xfbe01e8488867b 0x13ea21ac03d0915 0xf41f14471807a) (w 0xf7601e83dc87c7 0x2aa0d4c1a90155 0x6b40554489899a 0x6ae0d580aa835b)) (q (w 0x2aa132c03d04c9 0xf4444448b9096 0x12a643c80aa8947 0x22c2255c6070155) (w 0xf43dc44ad807a 0x12c601e88a6895f 0x1702265c03d1155 0x12642d444cd807a))) (q (q (w 0x138601e863e89bf 0x2aa278c03d0a7d 0xf43f5436586ca 0x140e01e88ca89f7) (w 0x18ea282c03d0f6d 0xf4446450f807a 0x150601e88e48a7f 0x22ca2a3c8770155)) (q (w 0x1ddc0554549807a 0x154e2ca80aa8a9f 0x2aa2adc56b0155 0x199405544918922) (w 0x159e01e87a28acb 0x2aa2b5c4990d05 0xf43d544e789ce 0x135624c84d48aef))))))) (q (q (q (q (q (q (w 0xefa263c4c70155 0x202c05543bf807a 0x15f645280aa8af7 0x2aa2c2c9d10155) (w 0xf42f2426184c2 0x15fe01e857e8b17 0x2aa2c7c9d50155 0x126426945959416)) (q (w 0xa601480aa89a7 0x2aa2cbc03d0b7d 0x27f4055459b93f6 0x168e4fc80aa8b3b) (w 0x2aa2afc55f0155 0x168405542bf857e 0xda601e83688b43 0x1fba2d4c03d0f25))) (q (q (w 0xf42d245ab807a 0x4ee24c813a8b4b 0x29da0c2c03d0309 0xf447945ad8932) (w 0x16601e80588b63 0x2aa10fc21f0155 0xf421c448f891e 0x16fe01e88d68873)) (q (w 0x2aa05bc499016d 0xe540554427884e 0xae01580aa872b 0x2aa10ec21d0155) (w 0xa7c05544d189a2 0x113e01e844e853f 0x50a2c4c5890155 0x21a40554143807a)))) (q (q (q (w 0xd1624c83448b83 0x2aa1a0c4990681 0x204c05543e587ca 0x54601e81508b97) (w 0x13a08ac03d0229 0xf446a404f807a 0x111e01e84468bab 0x722077c03d01dd)) (q (w 0xf406d41c9807a 0x91601e824481b7 0x234a14cc03d0531 0x12641a145df807a) (w 0x78601e81e08687 0x119a0d3c499034d 0xedc0554467807a 0x53624c814c876f))) (q (q (w 0x2aa2ecc4990bb1 0x514055446988d2 0x178e01e873c828b 0x2aa2f2c49910b5) (w 0x9ec055456d8ada 0x13ae01e84ea84f7 0x2aa2f3c03d1219 0x127c05542ad855a)) (q (w 0x57e0af80aa893f 0x99a2f4c03d1459 0x90c0554267807a 0x144e28980aa8487) (w 0x12120dec1bd0155 0xf42794485807a 0x112624c844889e7 0x2aa017c02f0155))))) (q (q (q (q (w 0x145c05545eb90ea 0x82e24c820a8a2f 0x6fa24cc5230155 0x7ec05541bf807a) (w 0x148629080aa83f7 0x14620ddc1bb0155 0x222c0554519807a 0x17de01e87c08a47)) (q (w 0x14ba074c03d01d1 0xf4181452f807a 0x2ae1b980aa807b 0x8aa16bc2d70df9) (w 0x18a2181c4c708be 0x12dc1f0437389e2 0x131e0cf84ae88bf 0x3f22fcc31b021d))) (q (q (w 0x26aa071c05d01c6 0x7bc26346078832 0x183e38986790dce 0x128a30cc1130d2d) (w 0xa34534461d8702 0x264423983188c3f 0x8742ce82a305ca 0x188e08b866685cb)) (q (w 0x1b62317c1130d09 0x18be31782530232 0x1b64317818d1491 0x188e31186470232) (w 0x872317c2350bcd 0xe1c2514631859e 0x18de3d4850e8c6b 0x262a31dc381072d)))) (q (q (q (w 0x34249463d82da 0xc5a31fc0070016 0x14d430985ed0152 0x2a60f481ed0ab2) (w 0x124a2acc1f10bcd 0x12522f6c0070016 0x44c2e84495801a 0x1c005800d0ba3)) (q (w 0x43432087368c27 0x12d41304641948e 0x1b8c47a879707ce 0xf9e2a7829f052a) (w 0x27bc28380650379 0x16dc25a84530612 0x8f416084190f2e 0xf9c23c87910dc6))) (q (q (w 0xa8c42884730dce 0x178436d83c3078e 0xe5c2eb878f0ba6 0x168a11ec6eb0c46) (w 0x159429c839500ca 0xb043068928872b 0x674255835903ce 0xe043c889990dd6)) (q (w 0x98425a86db0c46 0x21fc2c884a9072a 0x10a0cec2a30776 0xc3c37386470322) (w 0x64440683e28323 0xa5415b80230c46 0x6742c2854f0fea 0x21fc14982c50b3a)))))) (q (q (q (q (q (w 0xa8c36d84a90916 0x16441ca8539035a 0x142c2258990833b 0x8742a783e50c3e) (w 0x139c04885390446 0xdfc1ca83bb01b2 0x77c1fa43c38546 0xeec05e83c30dda)) (q (w 0xa8c1bf80790c46 0x6720efc54f0702 0x161414f87f50c72 0xa8c36d887f1332) (w 0xf0e1ca8539035a 0x104021818d0255 0x1e41bf80110c8e 0x174c2a586230216))) (q (q (w 0x16142348381072e 0xf6427382ed05ea 0xf0c05e80d501b2 0xe5415186230956) (w 0x1ed447740438a8e 0xe5c1e385dd10a2 0x139c2c283810086 0xe54151862301b2)) (q (w 0x105411e819c8087 0x161442780150702 0xf0c25585a30b36 0x6ea00ac2a30a8e) (w 0xf0c00a87f50052 0x151c1ca8539035a 0x5405e8042802b 0xbac0c884ac802b)))) (q (q (q (w 0xe0424887b30526 0x139c2c282a10022 0x77c16280d9052a 0xe5400a821d0776) (w 0x5615186db0c46 0xe5c4c6838f0b49 0x10e2e9862907c6 0x540c8c82b006d)) (q (w 0x67623d86ba802b 0x6ee373862308c1 0x1f8a0efc6230c39 0xbfc2b3423d880e) (w 0xbd60f882648543 0x1c5a17fc36f0a09 0xdcc423436f82ba 0xbd43eb829886e7))) (q (q (w 0x7860f381e08787 0x11221f1c5e7017a 0x92413743e7812e 0x105654c8774880f) (w 0x2882224c5f70e2d 0x5d44f7444b8146 0x5d61da855f0412 0x826124847f0455)) (q (w 0xd8426b81af0611 0xaa07bc0fd01ee 0x48c0184347868e 0xc600f80030132) (w 0x26401880a51139 0xc6129801f0006 0xc00f81871069 0xc60188025006e))))) (q (q (q (q (w 0xd1a04cc99911f5 0x17fa052c2910792 0x15c4b4436189e2 0xa6c2ea82ff0696) (w 0x8644bc40578a92 0x1b0210cc235081e 0x9d43bc434b88ee 0x16d41a5872904ee)) (q (w 0xe0429742758a0a 0xd2e1ec899084ef 0x1432229c02b04f5 0x9921aec35d079a) (w 0x5f2132c10b0f02 0xa5431643cd8312 0xeea201c403094a 0xa4a23fc331050e))) (q (q (w 0x7bc31744918662 0xafe15f876e8953 0x1aba256c2c30b15 0x139e09681331466) (w 0x92a0f0c1e10bcd 0x11f4367424b824e 0x1dbc093855488fb 0x141e4fa86250586)) (q (w 0x126057818d0091 0x40405e848d0055 0x92401a80490e5a 0xf7418281130d32) (w 0x1d243a986b30556 0x1db439587910702 0x141c32c810d0742 0xe0428285cf0faa)))) (q (q (q (w 0x30a024c3a10eda 0x1722057c2490246 0x1a62061c0d701b2 0xb5c2f345078226) (w 0x64410f450d8e26 0x66c0a7882c8a5f 0x1acc2cb850d031e 0xb3416b86fd0ea6)) (q (w 0x14bc286c2750e26 0x35c05e804b003e 0x136c3b6452f819e 0x14b409c86bd03e6) (w 0x141c478873b0a4a 0x14dc11b84bf0cf2 0x141427d85970a76 0x1d4c359804b033e))) (q (q (w 0x1bf40358063017a 0x1d6c067869901ae 0x8de13a852f0dce 0x1cea26dc063027d) (w 0x2f426d85558162 0x141c11b852f0dce 0xd6211bc47d019e 0xe743b681f5022e)) (q (w 0x1e1c1ac452f8702 0x19e43b681f50eda 0x13c4021876e86b3 0x10dc08b83590a3e) (w 0xd7c14982a71176 0x19433c8309096a 0x2400685a3011a 0x8dc1dd887f0ea6)))))))) (q (q (q (q (q (q (q (w 0x128a021c275067e 0x196373804314fa 0x1964090801b02dd 0x152418287d912fe) (w 0x194043800d0b16 0x1cec19f82370776 0x200a032c6e70086 0x46432c87130036)) (q (w 0x25fc33c83a300e2 0x1940868507022e 0x8dc1dd887f001a 0x1e6414c4065867e) (w 0x2a6c34c85071152 0x1cec043876d0dfa 0x1d743b7416f8086 0x4641e182d7046a))) (q (q (w 0xcfc11b816f0e26 0x1db4021873b0dfa 0x1c4c50283088087 0x1dbc19f801f0356) (w 0x1b9c032804282df 0x1960b786fc8087 0x19428f83750945 0x10c0d58237084e)) (q (w 0x7c3898119067e 0xc8448540438086 0x8dc021800d000a 0x28bc34c40438012) (w 0xa842ef4065806e 0x75429881c082df 0xa8613a80870b9a 0x2445d847b0d9d)))) (q (q (q (w 0x242a036c23700da 0x1f6428642a7846e 0xa9e03682a686b3 0x5ba1afc3e90ec5) (w 0x19e453e807f022e 0xc1c2c543a38e76 0x5bc29981cd060f 0x268438943c384ea)) (q (w 0x293434c83c30232 0x1414257853b03ce 0xe8c3a986b30096 0x10c15386fd033e) (w 0x16221bc73b010e 0x143636787fb0b06 0xe8c21b86e70116 0x103a1d1c06d000a))) (q (q (w 0x1c43b781e714a2 0xd64037875d13ba 0x2400f804d0e26 0xcec03682370096) (w 0x10c27885930746 0xb9a026c2a70dfa 0x1a6432c81e7024a 0x1f450184af0c1e)) (q (w 0x67c282853b0cf2 0x8bc1ea406f8dce 0xd642cb8659006e 0x1bc24d80710fb2) (w 0x12c02686e7033e 0x10c15386fd046e 0x10e1d1833b00da 0xafa026c7d50871))))) (q (q (q (q (w 0x1522036c22f046a 0x134437e406f80f2 0x34002822f046a 0xd2211bc01f0e26) (w 0x8dc3d642bf8596 0x8de00f87130ede 0x22c0d580050a19 0x14f40d1821a8117)) (q (w 0x104426585dd069a 0x147c3b7823707ea 0x12c26c81450dfa 0x6ac0e380430e92) (w 0xcf400f87130232 0x107a0a2c55b0702 0xacc247876f046e 0xcf404a81450eda))) (q (q (w 0x7c38981190356 0x174c1cb41458116 0x29f41b681a38a96 0x22c33c81450e76) (w 0x22e00f87130232 0x1c4c33c89a30d31 0x155408c81170226 0x23c20a2c08b0dce)) (q (w 0x16a403241ab8346 0x10c3a4814506ea 0x19639d808b0dce 0x1b9c38981190355) (w 0x19e408b81aa846f 0x5141ba823700ca 0x19604586e70e76 0x1720a2c1a30215)))) (q (q (q (w 0x196401a80430056 0xcf404683790f22 0x45c33c8065001a 0x128c08681130d32) (w 0x44c389869904a6 0xde202ec4a30232 0xe043c381ab811a 0x176032833d00ba)) (q (w 0x15fc2a687f312b1 0xe3c1c9810b09ca 0x1e40468679022e 0x1d4c025838106f2) (w 0x19419e83670e92 0x1f40a242378086 0xe840d542b3822e 0x17411b82b30cf2))) (q (q (w 0x22c3738065067a 0x613a800080bb 0x14ca032c2750a61 0x9d42ba408b84ea) (w 0x8de13a85a68357 0x14a2159c2750a49 0x9d41f842e784ea 0xd2613a8422867b)) (q (w 0x15ba1acc275104d 0x9d40d8436d84ea 0x69613a81a48363 0x47a065c2750195) (w 0x9d4416411f84ea 0x65e13a81968747 0x75a027c275009d 0x9d40e641d784ea)))))) (q (q (q (q (q (w 0x72613a81c8839b 0x6fa1eac27509e5 0x9d40bc41bf84ea 0x15e13a805682f3) (w 0xb343898a750cb1 0x74a08dc10d0236 0x1e9c09c81cf1432 0x6e403e84ae8273)) (q (w 0x116408f85790272 0x1b9c3a9892b0a2a 0x16041c9838f003e 0x9f4361413981e6) (w 0xb6c42f84ed032a 0x5d43b78139096a 0x1d6c40287630b22 0x79c00f86e7041e))) (q (q (w 0x4342518a7d0cf2 0x16c103824704de 0x101c08d405b88fa 0x16c1c084a3021a) (w 0x44c2a4405b8b1a 0x1e6c3de411b8f7a 0xc84031804300ba 0x8b202ec72b0b92)) (q (w 0x1e408d80c30052 0x17400480310d32 0xc408d869880c7 0x2603c805d0012) (w 0x21fc0aa828707b1 0xa8c06180290776 0x17400481ad0062 0x168a004ca8700c6)))) (q (q (q (w 0x1ef422740318186 0xca4251405d8e92 0x18e34c805d0226 0x46e00480310412) (w 0x1a641248303006d 0x1cac08d8679085a 0x141429d87490dce 0x46e00f80090062)) (q (w 0xc408d831100c5 0xbb44b840098012 0x196409381db043a 0x442c2872b0f22) (w 0x1612018c2a306fe 0x152c2e980090c76 0x1b9c0188679097e 0x141c0378009003e))) (q (q (w 0x14001869901ba 0x512018c0bd0012 0x19e402d81170f0e 0x2403c809100c7) (w 0x1244a2844e80df 0x1f403140dd8e92 0x35403780dd0cf2 0x2f400f86e70062)) (q (w 0xc6c057805c8063 0x24048804906f2 0x1e6c0ca84ae8093 0x7d403e80630f7a) (w 0x1b9c33c805b0eda 0x1260248031003e 0x177418485810c41 0x7d42978397096a))))) (q (q (q (q (w 0x26433c876d022e 0xe0403c80910842 0xf042d183bb10fe 0xc402482a30b0a) (w 0x7c3738009000a 0x151402740098e56 0x18042ee85990f6a 0x2643738679072e)) (q (w 0x21fc03c80970122 0x1cac35987530b46 0x16141c080430546 0x68c25f40318232) (w 0x25c0f240498232 0xd6c14e405b8352 0xb9441c865905d6 0xae42b8876f078e))) (q (q (w 0x19e420984690f22 0x2f406a86990092 0x24389872b0062 0x16c37385850702) (w 0x20d2018c2a3109e 0x170432c80370312 0xc406185c90052 0x46438940298086)) (q (w 0x201429f87628063 0xa41bc831b0e92 0x12600480310c3a 0x179a02dc0090061) (w 0x65402d810b0f1a 0x1414257853b00bb 0x1e400487130572 0x12ba031c6e70092)))) (q (q (q (w 0x1e4004871300ba 0x176282853b0092 0xc0c159822f04cd 0x1d4c08580bd018e) (w 0x24389872b0d66 0x9ec3b780790e92 0x2004282853b0056 0xa407985990a06)) (q (w 0x19e2014c0490122 0x1c4c02e802903de 0x18c373805b0012 0x2172004c0130d9e) (w 0x7c2be4029868e 0x16e08981c88093 0x1b6202ec2b70081 0x1c62031c6ef030a))) (q (q (w 0x1be08c899f074a 0xe5204cc2a30775 0x164425540af82be 0x376533899e8187) (w 0x26f208dc1190e31 0x18dc4d5412786b2 0x165c0e585488273 0x1ea430580a8828b)) (q (w 0x143c27d891b07d2 0x1d4c3b18a071296 0x7640cb415f8d66 0x3cc08a85930b02) (w 0x1d4c3ad815f09e2 0x1154077415f8d66 0x11ec23b85fd0b92 0x3be42087df006e))))))) (q (q (q (q (w 0xac1f0832d106d 0x13c420c850b0c36 0x88423b85c902d6 0x1cbc42082f3096a) (w 0x894077873107ca 0x16ec1db87f50206 0x16bc1408157055e 0x2632077c037001e)) (q (w 0x1c8442080d50c82 0x111c3ea87310596 0x17241f48505097a 0x154423d84770bfa) (w 0x16ec007815701de 0x7c11e40ef855e 0x12840cf898d0db6 0x142c39084b50796))) (q (q (w 0x1cc430582cb0f92 0x12f427d85d3088e 0x16ec0ab84f107d2 0x17242fe87e5055e) (w 0x5a4007847702d6 0x36a0b4c0ef08f6 0x65440e873107ca 0x40c02482810206)) (q (w 0x16bc0ab81690b12 0x3bc3f2800f0502 0x6fc2ab4049806e 0xf2c07040db8482) (w 0xaa437340e18fda 0x1c2c06486ee81df 0x1e2417380888207 0x6ac1c684a28113)))) (q (q (w 0x524139416986da 0xbd450387c50462 0x5d61c0895282d7 0x67c0c28483095d) (w 0x3d607a869e8347 0x6341298a4903a1 0x6ae08684e8831b 0x8bc52081050309)) (q (w 0x634123801f0c46 0xdcc30c41058356 0x8bc12a899f100a 0x6ac0c681130d32) (w 0x373 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26910933010),(4,1080982120619196528),(9,131953946189936),(10,986406528108871734),(11,8486470663287348846742),(14,128102769434758),(15,1581239),(16,6494024117452704669832),(20,995415378645115026),(21,121510666362994),(23,616567892599378012461369319538),(24,131954281152545),(27,174),(28,71334740848004539675189385),(30,31133529613766840287502358),(33,131956093378672),(36,94018043199622),(38,874040981626041832441477595162),(39,435608955238972847604666963846975581265942),(43,34458186293667913147875350),(44,1117024664419754118),(45,450409994475814941),(46,7674750867600420511884),(47,14362787926),(48,116562393759893),(49,58035302350015978734583834),(50,27179368466),(51,9150449853955188408377),(52,1080983769819512859),(54,41377089627486734568253672773764227131),(55,16912449569),(59,12766281934770598789244),(61,8120885328),(66,123617277192009961460531234),(68,5800994477725609761187244215042066),(69,27447803922),(76,990912328974418034),(78,8486497689285307326664),(79,68726725025851),(80,8117553796211801292946),(82,8154429270511741804690),(83,1080966173270949920),(84,33801217365467661710479232388333880493770145194018),(85,616563963184649408843139489906),(87,8338914727844826472562),(88,47832447057946),(89,102816082534554),(91,69521278376613707965841523),(93,563013732679901244),(96,119859250954267),(97,76171477274750968814780530),(101,3320675160739683721234),(102,56826413324833400894414988),(109,37782621504524573244366874),(110,1135013218701246497),(111,1099002566376079474),(112,139102919352506),(113,544759510679549847462585925770),(115,869298093920854161),(116,58829979648070),(117,1135043460707270770),(118,68727060914224),(119,8855274924974552252467),(120,1532075),(121,432),(122,9298276037809067155484),(123,2810231490018892529717490990348084570091520114),(125,990879889489084564),(129,981890284365807643),(130,106112603807777),(135,1558304301049856059),(136,74961887160650264221007992),(138,517946396431958042),(141,138551351017505),(142,121510397894811),(143,1837523629521862681),(147,13355924648408021155858),(148,118209782366343),(154,856725237389530740534217719834),(156,517972787999858726),(157,846779546498056307),(158,161635054714919),(159,1035946121862733938),(160,100617059360889),(161,23622950944),(162,2213875032562933694490),(166,1058460825155879027),(168,1441187618846343197),(170,1139516821147566234),(172,19998916651),(173,9335169515515353694236),(174,623994323982949520452337795132),(175,39881586526881909498945701433584123930),(176,103366643630219),(177,846853145309220564801958363154),(180,299611715456781780870829965335),(181,435612939698086789559390399353373533159456),(183,48384350355478),(186,1777777),(187,1080992019110355094),(188,3689749676892470059031),(189,12282290311),(193,3689637073708653019170),(194,517946946456313882),(198,106113409359905),(199,8855301948774091194416),(200,227),(203,30225543832837928878620704),(206,15772074038),(208,1753174),(209,58336574272455841167917078),(210,513442246847520795),(211,70730646814484620961644594),(212,102816619585650),(213,106115489734689),(214,102816350888050),(216,213858971303963),(217,11745296417),(218,102266595065971),(220,131954348531745),(221,131953609867318),(222,614085060385566118166249226354),(224,222109201014823),(225,3408064),(230,1837523629521952844),(232,12953255969),(235,30225543832837929415491616),(237,923349534779777160),(238,65289410557456870878118033),(239,14564114486),(240,6751801097942783492122),(253,1121522765482598514),(255,74957828291419568188227608),(256,120409073991837),(257,12953190433),(261,116010692010099),(265,2398342472750273396758),(266,114852565058373784709718043),(268,53175488817531951890484530488921219104),(270,990912328974811250),(271,1017933924591100018),(283,1837523629186318408),(285,594247792995497409148164145192),(289,76473745587105728426328178),(290,481941791085092944),(293,1121502421832638609),(301,15503646784),(302,936844940499099788),(304,1099002568590942322),(305,1135035763588563019),(306,2398346976348357214230),(307,7870515857365382719084919089545248),(308,1441187618644951072),(309,9150666053128802877545),(310,940943844543340039500693594210),(312,136352327729185),(315,940931153109499726850718916640),(316,34760307054594133097775138),(317,139104932823154),(321,9298023770806375309376),(322,9335174029561080512725),(323,126458670014677),(324,235852425551898),(325,68727597850732),(332,193522167373856),(335,69823546729544850863652978),(336,93696067950090416581525522),(337,120410953375858),(338,126457260597382),(339,1080984319642722416),(341,23623311433),(342,986362543550120025),(345,26105626642),(346,128108541304966),(349,126454038577185),(350,792721505549164683),(351,901329760961728956335557140556),(352,1116998272919207993),(353,16107307089),(355,1117024657037000736),(363,8855301948774091194429),(364,128656552321162),(366,1630361895557537869),(367,1639378441600868427),(369,4612095889977903415318),(372,130306826453197),(378,11806461178467179749408),(379,11437499272096353927190),(381,12618090917005437362198),(383,47834259308566),(384,13208413754460270772299),(387,630816),(390,129208120270962),(394,1085484072456175761),(395,921139219441970303187357696050),(398,1121523865060548665),(400,7158178972145177116786),(402,8080597252170094690443),(405,12470404365078758055954),(406,139102583791803),(407,916146359274931756155043266610),(409,118211795902578),(410,118211795427475),(411,120410819158130),(412,124808731189362),(414,36272091640008665385730100),(415,120410684416114),(416,69521278381151396816289907),(417,9187460449436949430387),(418,70730241085215083955568755),(420,224854087581723),(421,76170960698353014797861020),(424,14497112150),(425,75264635367604908268863682),(426,126456119214201),(430,9335115470120399896733),(431,8855491060922825105507),(432,369),(433,8117288054694178029595),(434,9335020892325443477618),(436,50033618018336),(439,623996742056138868812214173756),(441,68727060914236),(442,1117024663345430617),(445,282280554353321082217551904786),(453,139100771664026),(458,8338914727845095194738),(459,23623041056),(460,199027308847139),(465,450388552724004882),(466,12953296929),(467,96718677800160054364004384),(468,14362001441),(471,6490985157319089344654892337651744),(474,139104933027954),(479,63779392733266),(481,3689740646603336892434),(486,96218677297297),(487,9335038905077034336289),(488,7674534665130150518817),(489,1693419988130267224),(490,224307083214873),(491,1139531114798792861),(494,23623041104),(495,199018853261347),(496,1693419988130267192),(497,6752206424658093236256),(498,1139547610090717298),(499,7932937721842857205875),(501,12766227891575069737019),(502,13208413748962376736809),(503,1657386792527921232),(505,126456722931745),(506,193522435817504),(513,61484056442545548688442607980019204146),(516,8080538681735304495137),(517,1035948325248360595),(519,11806479192865622130720),(521,118210990121095),(522,1135043459901522009),(525,1035946675981140168),(531,8080642278820318175346),(532,36271648864101102147403810),(533,1049465171511795922),(536,11806479223652350337056),(537,409871551522414651),(538,1657386792527921200),(540,1059731987518848873676346228762),(542,1117010367815032890),(543,986391134678147211),(546,68727262290027),(547,58830449360938),(548,9150449799522517778464),(549,515031419168469552435939123339),(551,6107578394),(553,1139547609553887346),(557,986394433817034909),(558,544997684231733304),(559,13872514559911175979064),(560,7584022560),(561,108203325485551235583762519),(563,1135024764042739744),(564,9187464955233519591538),(565,16980541660),(566,563012083009462331),(567,986394433816969373),(568,1711436585663037500),(575,1035948325248606362),(578,563012080190840864),(579,563016478237351968),(580,136905641074802),(581,986406529451376754),(582,104576326598212372157186074),(584,8080642294216836841666),(585,864771402066083873),(586,64987289796530653948436616),(587,4612194984013112541213),(588,76171477238713925323776114),(590,131954280898624),(591,8670956121169920614514),(593,720928),(595,8389533728),(596,4611978784842451255321),(598,16107307040),(599,30790016974870),(600,396360749821411350),(601,11585073224685896048666),(606,4612203994514123972650),(609,1022419930287661190),(610,13724918087124272185396),(611,517946396499173398),(612,13724936103172250435636),(614,48384350666807),(615,2454453842597238586166346861051922),(617,1139547057784496243),(618,9298280541413661147251),(621,1035946122198278258),(622,1053963273782313099),(623,8043753311868605218931),(624,409875400350056518),(625,131953878245434),(627,196828017123363),(629,819734302857363482),(631,9150404801458388541468),(632,413),(636,8043645190834743615543),(637,420),(638,208915598835772),(639,981886985562406939),(640,105565598990369),(641,416),(642,428),(643,131951865233441),(647,424),(648,9298280541962477576307),(649,1058472916428152946),(651,968391028141899890),(652,50032745381907),(653,8634112156672665083962),(654,8634112154473641828406),(656,8338910223695779127410),(657,9298276008673821450354),(659,1540297599927115798),(661,4612231017211802509372),(662,1747451634491129890),(666,1842027226665910306),(667,3449143),(668,1017933926738837618),(669,3514655),(670,3547451),(671,7181394002),(672,32438948806682),(673,3514649),(675,124259646742642),(676,2147696662),(677,3383583),(679,986407080079966322),(681,76473745555581632492617842),(684,544971293066715168),(686,3186987),(688,116006866083914),(691,5906235424),(692,14020088508102268690461),(693,6899902034917157068915),(694,1121520566325100658),(696,562998336295469085),(697,34458075451054643992657938),(699,517972787932479526),(701,1139547610090455154),(703,43982612807702),(704,3547447),(706,986407080079450226),(707,3416379),(708,107214867447922),(709,655392),(711,846779546565165170),(712,15705358563),(714,138555109695602),(715,32989308665882),(716,3547457),(719,3318099),(720,9335174029561080250482),(721,986406526230118514),(725,206716307021912),(726,7505115550093174195750185911320626),(727,124804368777350),(728,66527433523256),(729,3481935),(730,3514703),(735,50031738748950),(737,1139540462862344349),(738,1657393389933256808),(739,3514711),(740,1080944184179867760),(741,1139547610493419634),(742,1396163716999209010),(743,3514715),(744,702641815480746017),(746,56630755123222),(748,6899902032168378056819),(749,1116972981198831736),(753,63779392602162),(754,1139513522277138547),(755,35738154893344),(756,202317723664432),(757,986407080079573106),(758,107215269806113),(759,3416427),(760,3481963),(761,1035946125889290374),(764,1558361476728315963),(769,563012083009585200),(770,563012083009781840),(771,108203325485551235583762470),(772,3416435),(773,3449203),(777,13087506465),(780,128653330300961),(782,1777696),(785,12214255649),(786,8389328928),(787,8389263392),(789,55919313131750608245760140),(792,8670960626972464095346),(793,1585403424383369248),(794,8120885280),(798,114361894174865),(799,13087801377),(838,128655746220065),(862,11437499272096421175334),(868,119859653066785),(923,12886179873),(942,1139531116342124698),(952,65289927079803932852248712),(957,190221619175450),(958,196819561537571),(968,977399330331181209),(980,3481959),(982,9298239962829606625341),(986,3547423),(998,1121523864993988761),(1004,1080966175620202523),(1008,1134987379708313724),(1016,981902378725490711),(1019,139101174358176),(1022,1139532216458084546),(1023,1117010367546597430),(1026,235),(1028,14430003350),(1035,202317723697256),(1036,562985690770702365),(1038,562985691509047338),(1040,1035930179346415643),(1042,842274297670213779),(1047,9150639008432972570679),(1048,1504264404861640778),(1052,9335038905077705801922),(1053,824256600088977543),(1062,3449191),(1065,1035945574924869696),(1068,8634112159971199967296),(1070,995415378779332754),(1077,106115422830746),(1078,139104060407869),(1079,11437526317883373985814),(1085,118211594494102),(1087,120410617782426),(1091,102266997989527),(1095,68725584314442),(1096,1121514516997619865),(1104,30226503189645946920697890),(1117,1053962723422060682),(1118,968374537145409671),(1119,7453250304037310570635),(1120,193522167259168),(1123,12470512453119216607250),(1140,118761685926023),(1144,1288077325875019802),(1146,13208413754460270772294),(1147,9335043381186522202257),(1148,1657393389933232205),(1161,1121530463741853880),(1162,990912328102027403),(1165,35737886392352),(1174,1135007167561515040),(1179,981896331680506002),(1184,136353804386393),(1188,134704335896755),(1189,562985691509030944),(1193,925784),(1194,972895730301067417),(1195,972895727415115923),(1198,190222692999250),(1199,139101174431919),(1201,96768768655403),(1203,118761684885527),(1207,1121514518809747640),(1209,12886081569),(1212,11806479192865622065184),(1213,1085473625417654417),(1215,995415927595483293),(1216,108206830817305543899406434),(1222,23623245856),(1226,1540294300318351379),(1227,121510599205058),(1228,1121515618656944322),(1231,138548935098401),(1234,1121502421899804825),(1240,1135033558256771143),(1242,563012083009421344),(1261,120410617364555),(1264,11437499272096421175318),(1268,241),(1269,481935191867392022),(1272,117659959230487),(1275,1630433370859986986),(1280,1396163716999208998),(1289,66196547657538609962229900),(1290,837770698042949747),(1294,563012083009732650),(1296,7674566196924947456136),(1299,1585399022444003360),(1303,106114617417881),(1306,96768768688167),(1307,27649777696),(1312,102265050841121),(1313,1121523864994062489),(1320,12886147105),(1323,1135043455740772441),(1329,1135026965348057115),(1331,12953297041),(1347,231),(1348,7158178974346951868550),(1351,106115221545120),(1352,1855619402025599008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f418a862b0a2d 0x414309810d12f6 0x5cc0e881b90326 0x72082c18d0356) (w 0x4605c837d0022 0x80a00ec97f0c61 0xbc401f40b9820a 0xf444b94047808e)) (q (w 0x41605c8a510172 0x25ca0b9c0b914a1 0x1cdc05c81050066 0x2e44b941058172) (w 0x63400c8a50831b 0x89c07140198172 0x53422885850672 0x142c03786030d1a))) (q (q (w 0x76c47483050006 0x59c0bf82ef05e2 0x104c149804702da 0x2d403983150062) (w 0x1cdc52880190122 0x2e44b98105000e 0x23a414980a5021a 0x2d403980050826)) (q (w 0x294400c810d0122 0x6600380b90e6e 0xe6c18a81750061 0x414003804792e6) (w 0x6605c8a510032 0xee2052c9530061 0x124a05ac33b019e 0x1cdc00c80b5122a)))) (q (q (q (w 0x62401040b58172 0x124c0868037117e 0x294400d87370032 0x17b44bf80b912e6) (w 0x6424980d3016a 0x772010c0b90e6e 0x234038897f0f22 0x2d41e48021001a)) (q (w 0x2e44b9873714a2 0x33c1e7806e8043 0x1be05c87370676 0x124c1e580d311ed) (w 0x64086806f0236 0x1be05c89730e6e 0x2d6016816d01f9 0xc540bf86030061))) (q (q (w 0x6c020803f060a 0xb44509868d0526 0x2944086802d05aa 0x9fc05c89730e6e) (w 0x25fc00d8494819f 0x124c03880fb0792 0x294400c810d019e 0x9fc05c89730e6e)) (q (w 0x1cdc010806f0812 0xa4a010c0190172 0x131a037c80910f6 0x1a32067c18504be) (w 0x11e434640e381d2 0xc1414a80e901f7 0xac400c82a50d92 0x2942074c0210172))))) (q (q (q (q (w 0xdda023c0b9008e 0xd8c06740fd8666 0xdf41bb807906ae 0x33e03980fd021a) (w 0x51a07ec17d006d 0xecc0be82cb01f6 0x28c07c80bd004a 0x29440868189007e)) (q (w 0xdc4b98737005a 0x1b24012c5050b9e 0x642498a5112aa 0xddc014831b06fa) (w 0x3a405c863f008e 0x124c01680cf0042 0x14044b987370032 0x18fc02389550c46))) (q (q (w 0xa605c8a5101d2 0x11c014808d06f9 0x2e431f8a5101d2 0xbb44ab80f88053) (w 0x1dc40ee803b0526 0xee038808d021a 0x38a01fc25b00c5 0xa54152803f0a26)) (q (w 0x40c36483050032 0x3e41cf80290042 0xbc44cb8101045e 0x1c4086863f0f22) (w 0xdfc05c873714a2 0x265c17880f900d6 0x234038803b0f22 0x25cc39b8a51021a)))) (q (q (q (w 0x1c4a01dc0b90c7e 0x25cc014831502ea 0x92014c0b90c7e 0xac1be83770636) (w 0xec24980210d92 0xa407489550032 0x3a426f80b914a2 0xc62012c0210052)) (q (w 0x94147829113d2 0xa629a8236804b 0xfb425084bb0972 0xa5c4aa8623033e) (w 0xfa422b88f5052a 0x13ec42684190efa 0xfa4165844107f6 0xec402868c8077))) (q (q (w 0x18242f782710d92 0x2e428083f30386 0x2e4018802102e6 0x43412e80368077) (w 0x1e4439b8973006a 0x2e431f89e90076 0x4fa01ac173004a 0x1194052403b811a)) (q (w 0x1a3201fc2d305f2 0xe043c8803f12ba 0xb428285cf0c7e 0xa9201fc0b912e6) (w 0xc6c01f837d00ba 0xac012810d0be6 0x124c01680210d92 0x1cdc00c81730076)))))) (q (q (q (q (q (w 0xfe05c8973006a 0x2e4364831b089d 0x11c056841a808f 0x3e405e80410036) (w 0x124c016803f0896 0x9400c810d12e6 0x8401580b90e6e 0xd60b980350076)) (q (w 0x24c0f384c70c45 0xad405b84f500f2 0xa3400d84df092a 0x64015809d050e) (w 0x29441d089730e6e 0x1f3201fc0b9021a 0x131c0f383430856 0x2dc03c80930c46))) (q (q (w 0xd02020c3a10032 0x1c419a85f303ba 0x1cdc00c8041011a 0x2e452883a112e6) (w 0x8401a80b90a02 0x1cc01c82928083 0x2d4080893702e2 0x2884022801b02da)) (q (w 0x29440868493005a 0xec31f89730e6e 0x8400c803f0082 0x2e40128a510a02) (w 0x58200dca87006a 0x934066849301a2 0x6c00c810d0066 0x2e44b9873714a2)))) (q (q (q (w 0xe0423086788033 0x79c00c84f50f9a 0x130447c80288037 0x84189807a8043) (w 0x186c0f981eb07a6 0xe1c27885b10bfe 0x195c533868c8043 0x259c22740258c32)) (q (w 0x7cc1f040298a92 0xd62788a368067 0xe64f48763004a 0x174c2df814302d1) (w 0x129c3b4403b89e2 0x1061258036807f 0x10e2022c0830115 0x1ff2023c5cf00f2))) (q (q (w 0x17613d85cb085e 0x18e35680570e89 0x150c29d8593009d 0x1b7c28284f109f2) (w 0x13e35687430e16 0x158a035c3370ad9 0x1c4a038c13d00ca 0x174c5134073931a)) (q (w 0x46412d409d89e2 0x2b604382f68147 0x172205ac98d06e9 0x2d425140b98086) (w 0x174c4c6875a816b 0x164c10c40cd89e2 0x33e281858709e2 0x4d2068c7ff0375))))) (q (q (q (q (w 0x106401040e391e2 0x1d9c18782448043 0x3a63a5876d0ebe 0x1a1437284970dcd) (w 0x127422440f98dae 0x406043819c81f7 0x41635b80570ebd 0x416082838702dd)) (q (w 0xfcc1c3829b0999 0x4f63ff84a2826b 0x73206fc3b501bd 0x16ac3aa4045808a) (w 0x1a1402d86de828f 0x16e37086a30dae 0xde20a6c77b0b15 0x5860ef86e50bf2))) (q (q (w 0xa6415584cf0a7d 0xfd437b87010df6 0x3240638a630286 0xec417e807a82cf) (w 0x5a621e83f480f7 0xee01d83910945 0x53628285cf0299 0xd43a441718192)) (q (w 0xee01d86e682e7 0x7dc29a811f072d 0x73208fc1ff0286 0x15242e983490286) (w 0x65a0b7c16f09e2 0x1c020bac1d70302 0xa6431940a7814e 0xeec192849082fb)))) (q (q (q (w 0x7341cb418d81a6 0xfe41fd88168327 0x8dc1c68396832f 0x1ae20cec1431182) (w 0x5420d5c131103a 0x164c05f8233028a 0xb8419e415189e2 0x8d42c5809f09fa)) (q (w 0xe141c184f10c52 0x21c10981e90946 0x6e60708594813f 0x22a0dfc3490a91) (w 0xd520e4c1bf0102 0x56c1de41cb87ce 0xda0adc0bd017e 0x7460bf81cf946a))) (q (q (w 0x682053c9e9014d 0x1d0c29641d38c6a 0x2a420ebc0c90362 0x72c01b41d989e2) (w 0x1b9c077816a8397 0x1acc3a980b50396 0x14dc27885d30b26 0x7644c68a8709f6)) (q (w 0x29c27885d313d2 0x2d60bf8962814f 0x111a077c1b10a59 0xc5c108844305be) (w 0x8c429a85fb0c2e 0x4e20b5c4fb0c16 0x246c0b581530292 0xfba09cc3e90bce))))))) (q (q (q (q (q (q (w 0x1ca0b5c2dd08ae 0x27a40e5c4f10ba6 0x22c0ce40a7814e 0x1c3435380c5033b) (w 0x263403441d98dde 0x76e27885d313d2 0x174c4f4898d0df9 0xb1441841dd89e2)) (q (w 0x27a43b685050b6a 0x1a741e580990342 0x2f43af877502b6 0xab41cb415b817e) (w 0x79627885d306aa 0x7ae1ca84730b21 0x29c54381e503a6 0x7d624f800e83cb))) (q (q (w 0x76c0ee81e502b5 0x1a620f2ca87014e 0x174c151875d131a 0x5040f141f789e2) (w 0x2fc0fb81d283ff 0x76c05e81dd02b6 0x7de0f28a87014e 0x4840de802301ed)) (q (w 0x122c04680590fc2 0x197c15180990b46 0x128c20a8a57055a 0x3de08480568047) (w 0x7940fb80230d3d 0x76c0ee80bf02b6 0x8e05e80a7150e 0x168c090c09706a9)))) (q (q (q (w 0x6f601a86fc82b7 0x76e011814d0e95 0x65448d80b50a81 0x7fc0a088bd03ce) (w 0xdc2a4807906aa 0x8c0ee81db150e 0x13c42e9817c816b 0x27a405a81418342)) (q (w 0x1d4c01d8748816b 0x13c42e9898d0d66 0x7740ed89e9016a 0xe040f3845c8077) (w 0x5e15185eb002e 0x1e437c87010282 0x2a1c2a489e90dfa 0x2d6053803b0046))) (q (q (w 0x165a0a0c2ad0945 0x14e4174819510da 0x1ff4402859105b2 0xa8c43d8839004e) (w 0x9e2a480790b46 0xb1c0e682c91061 0x1d7c3b3876d0116 0x1620bec7550d6e)) (q (w 0x16d4402817d0282 0x9c0d080830a0a 0x9e2a481b913d2 0x1e43b0801703a5) (w 0x1dd42a489e90ede 0x29c54380b5004e 0x117200bc03b0046 0x7ac2f586fd0702))))) (q (q (q (q (w 0x1b5c03380870342 0x29c54387010df2 0xb3c2c8402780f2 0xa8c1ca821d00de) (w 0x68433e83cb06ca 0x544043807d0d3a 0x1ba05ac0790dd6 0x284167844d06ba)) (q (w 0x16443fe8839045e 0x17ac43d84db05ea 0xa8c00a83950b46 0x9c05a81d301c2) (w 0x13c42c980a70076 0x2a1c00b854900f2 0x743c840278046 0xe542f5887b0b22))) (q (q (w 0x1a7c0d0867f0546 0x1bb40a8808700fa 0x1e401387030e62 0x29c54380170a92) (w 0x67200bc03b0046 0x1ab43a184f10ba6 0x173200ec0c9018a 0x1b5c03388f1034a)) (q (w 0x174c0b34023814e 0x9e37a84f709e2 0x1bec01382890a09 0x29c40280170dea) (w 0x24c0ff8036804f 0x179c0f381fd0ce2 0x78411a80c90e96 0xee00b8027046a)))) (q (q (q (w 0x1be27885d302d1 0x784064801d0e95 0x5c01d806f046a 0x18941c08028803b) (w 0x13fc06483ae8077 0x14404486de80df 0x15242cb81450262 0x103c160809b00de)) (q (w 0x14ec1b38027046a 0x5c27885930a0a 0x10c40114027803a 0xda436f40238e02) (w 0x684011806f11e2 0x164c29d8537004e 0x74278850509f6 0x56c380401d802e))) (q (q (w 0x6841d580f68047 0x29c00e80bd0046 0x8e54386f90d4a 0xdc013c47b0b21) (w 0x21ec1bf82a50932 0x672049c2a300df 0x68404186a50dee 0x8c2a480790126)) (q (w 0x5c27b84f10ba6 0x2a1c380801d014e 0xf1416a80c28047 0x25c0ad869d0bb6) (w 0x109c2d1848b0132 0x1d7a049c0bd0546 0x6841d586b701ee 0x121c27b80bf0126)))))) (q (q (q (q (q (w 0xff41fd84708127 0x29c54380928137 0x24e00b8023003a 0x25e40db814f023d) (w 0x161c2c985d30436 0x42c132854d0a96 0x28635b8755046a 0x13dc050807900dd)) (q (w 0x15ca037c2a3038e 0x7e402880a18136 0x15242cb814f0c52 0x1bc4a584f10bce) (w 0x282037c235038e 0x53c3148083036e 0x13c42f385490b2e 0x24c03781a11296))) (q (q (w 0x2a1c0e38023046a 0x8e00e8017014e 0x39425780550195 0x1b5c35284f707b2) (w 0x26443f847f00f2 0x5c54382a30b46 0x19c053801d0756 0xdea037c0bd0046)) (q (w 0x12bc29b805510de 0x68404384fb0bce 0x1a9437b80a700de 0x1b5c54386f90e02) (w 0x152402ac02300ce 0x8741e4868680df 0xe043c882cf0ae2 0x1e403e85eb0cd2)))) (q (q (q (w 0x2a1c1ca859100de 0x1bc400e8017014e 0x19e01180670dae 0x15403380b10341) (w 0x176a02ac0230dae 0x127c2d18091011a 0x5142c884ef017a 0x541ca8151074e)) (q (w 0x13c42c982350bce 0x1be043805680cf 0xeac35b875f0dd6 0x179c16080670342) (w 0x5c0118055046a 0x236053801d150e 0x164c04683a70279 0x179c160806709e2))) (q (q (w 0x740118055046a 0x5e54380a7002e 0x5c081814d0e15 0x13c42e981d8803b) (w 0x74c30e85ea8047 0x1c5c011854900f2 0x5e00b80a7003a 0x41c2ea401d8232)) (q (w 0xe1c00c83a90047 0x1c3a02ac0190752 0xea438b83870046 0x7454380238032) (w 0xd840cb4017802e 0x19e0c08268803b 0x1d22046c6270e05 0x1ab43a186df02ea))))) (q (q (q (q (w 0x19e0f680668123 0x24e35c875702e9 0xafc2fa855d02b1 0x174c22385ef0286) (w 0x1bec27882cb0386 0x158420d40998a36 0x189c17d81a105fa 0x18941c085050b8e)) (q (w 0xe0424685110212 0x189c31285cf0616 0x1a9437c87030a0a 0x1e402640a18dee) (w 0x25604a813e809b 0xc3c4c6804d05c5 0x43c3a883d4809b 0x12c18d80890116))) (q (q (w 0x1e41cc80b70be6 0x16fc29d85cf0bde 0x71c1b385050386 0x201401b83e7037a) (w 0x6f2025c9e9150e 0x27a402581a106d2 0x103c20b831c8097 0x22611a86050176)) (q (w 0x12e4f4804b02e5 0x232053c3690341 0x9140d0802b04f6 0x23637c84e30df6) (w 0x98c3b7830f0865 0xfac02389ea8163 0x8d402680c90ec6 0x234064827b0162)))) (q (q (q (w 0x201404680a70056 0x12c4f48017150e 0x1bd2015c9e902e6 0x5c404840478142) (w 0x12e0158473037a 0x11a026c7f100c5 0x5c37a809909ee 0x2360b880478902)) (q (w 0xe84040804f0ce1 0xd9c1a9832b0702 0x13e18d86df0e42 0x13c0d083270541) (w 0x72425a834d0b7a 0x67c1f4832f094a 0x1d1435686df0e8e 0x182c29b8047011a))) (q (q (w 0x5d2023c01709f6 0xe640af804f803a 0x32428285cf02c2 0x38c0d085bf00f2) (w 0x14142e7853b0192 0x17bc02381bd0122 0x12c0158a870386 0x1894463888e808f)) (q (w 0x2361b384530e06 0xa6c04381cd06e1 0x22c2dc808d0342 0x171c28c81430002) (w 0x13c428282cb0ba6 0x1a9437c86d70df6 0x173c03b408d8dee 0x164412185050076)))))))) (q (q (q (q (q (q (q (w 0x234053808d0192 0x7b40f481d680ef 0x1d3411a840f028a 0x13c42c986ad08a6) (w 0x23402681a0811b 0x11c03b86f50dbe 0xac54380170096 0x50c1a481928057)) (q (w 0x172023c6b30ea6 0xa7a025c0e10aa6 0x136146828f073a 0x3fa03bc1cd0945) (w 0x4ac069802d04b2 0x1861988061005b 0x196405c817f0579 0xf2c4c6818f0256))) (q (q (w 0x1372046c4f10ba6 0x2e40c482bd00c2 0xb415e40618cb2 0xefc1f486570312) (w 0x1374235831b096a 0xa1403a800f08f6 0x23403084610702 0x102c23d81b51122)) (q (w 0xac54389e9019a 0x782016c01707ce 0x1dbc11a82670362 0x164c4c686b30ea6) (w 0xb427886290ba6 0xb601b89e9037a 0xd43a9830700ed 0x171c14d89950116)))) (q (q (q (w 0x139c06680618a0a 0xb40d084fb109a 0x1182016ca8713d2 0x1cac1a880758702) (w 0x1c8c4f486a900c2 0xf92016ca87005a 0x221c4b74027804e 0x25c0fa85910a72)) (q (w 0x168c43f83d912fe 0x9c0fd80950776 0x1dbc11a83e30546 0xa8c013898d0dfa) (w 0xac0168477150e 0x23600b84f10ba6 0x19e416b820500d9 0x15c084807f03c2))) (q (q (w 0x13ec42684e70eb6 0x6840de898d002e 0xeac27885d3011a 0xac0168477150e) (w 0x8d44da8726805b 0x38439587e108f6 0x1c005800d0de2 0xdc0158477005a)) (q (w 0xfa40548138805b 0xbfc0a1827880db 0x128c14d8087070a 0x1bdc35286f90dae) (w 0xc5a03fc4f10ba6 0x7a430b83c307ee 0x23c42e681bf018a 0x141429d819f010e))))) (q (q (q (q (w 0x23627d860b0a6e 0x23411a809b02dd 0x4b42788629010e 0x105c00d408d815a) (w 0x1abc35e840503de 0x213429b812d0266 0x1b43b1401b89f6 0x11ec027875b0ea6)) (q (w 0x213427b84d9006e 0x70c2f784fb0c16 0x2740ee801b002e 0x5c543802d13d2) (w 0x1b8c35180608037 0x6c0d0807f011a 0x136454384fb0a6e 0x6e4f4802d002e))) (q (q (w 0x6140f681e901dd 0x1d4c3b78235081e 0x13e27885930d66 0x4cc3588a1d0d71) (w 0x50c0224061825e 0x1b5c35181bb02de 0x11627885d30dc2 0x1b638184a70df9)) (q (w 0x1b5c37684850dcd 0x164c04480ce80ff 0x11841c0809309e2 0x6f4027830f003a) (w 0x5c4f4801b00fe 0x2f42bf401b805a 0xbc244829f10fe 0x17ac2a78079081a)))) (q (q (q (w 0x12c200ec3950546 0x19a443f807d017a 0x741c083a11332 0x54151858909c6) (w 0x19e423485ae803b 0x1a6425480ab031a 0xbe02680430ede 0xbc030819702e9)) (q (w 0x12c27881510bfe 0xe5423a801d061a 0xb40158589002a 0x68200ec0170036) (w 0x4bc0d5402f808a 0x1b4023819702ea 0x17fc2e980870a92 0x128c1c0805d09e2))) (q (q (w 0x740d08475005e 0x6c016802b0b12 0xcfc0d7401d802e 0x128a021c3e50af6) (w 0x1b5c02186ed04ee 0x164427886290b26 0x540d080570202 0x561d586e30d46)) (q (w 0x7540a5812d00e1 0x1160cf89e1018a 0x79c025c10d151d 0x6ca027c9e1009b) (w 0x290202ec04b040e 0xf2c2e1406d874a 0xbe1ca802e80e3 0x10e31a80430dd5)))))) (q (q (q (q (q (w 0xf2c03889f70779 0x1dbc01d874880e3 0x1b8c10a84bc80ff 0x18a43738039005e) (w 0x1bb4543859109e2 0x2694375402f803e 0x62c09284190cce 0x3e42e2814302f2)) (q (w 0xdc01c81bb0c8e 0x1b9c35186e10dc6 0x13c42ff85d3003e 0x1bb40178549150e) (w 0x39c323402f803e 0x2fc342808984ae 0x23d4264408d803e 0x128418f836b038a))) (q (q (w 0x1da048c21b094a 0x66c296841d02d6 0xacc04586110122 0x213427885ff0106) (w 0x3cc29e84fb0c16 0x152427b85030bde 0x71420e83a280ef 0x1294250840300a6)) (q (w 0x13ec305884d0436 0x14e03c80f30a7a 0x66c1d1841d1301 0x1dc0d0805300a2) (w 0x2a1c371851d03be 0x213400f86a30dc2 0x1462a4807909f6 0x1441ca80430341)))) (q (q (q (w 0xe42c8802f011a 0x7c3738a87006e 0xe0401481a0805f 0x1b7c27f892d06d2) (w 0x16c044801f005e 0xa600f802f006e 0x92c1d080110f99 0x48c145875f040e)) (q (w 0x1d84410867508aa 0xcaa008c1a1150e 0xbe25284a1069a 0xd242de801107d2) (w 0x182c03c808700fa 0x67c06280c909f6 0x704250401180c2 0x754032804507d2))) (q (q (w 0x14dc030801113c2 0x67c06284fb0c16 0xcac00085b88023 0x129425082a1069a) (w 0x443ad86b307d2 0x13ec3058537033e 0x4606280c9150e 0x1d7c09181871349)) (q (w 0x10e54388210cea 0x21c064806100ad 0x128c1c48043008e 0x441ca81a10c6a) (w 0xdc01c8591003e 0x2a1c01484f10ba6 0x4401a80688023 0x1d7c0bb8a428023))))) (q (q (q (q (w 0x12dc21280328087 0x19d411c852d0086 0x1d6c0d0874f0ec2 0x42dc802f07d2) (w 0x67c08a812f0566 0x7c1d58395030a 0x13ec30584f10c36 0xd403f40338342)) (q (w 0x1e4040807d0066 0x4447885490342 0x141429d80390b22 0x832008ca870052) (w 0xce2f1857b145e 0x208412b80e70ca9 0xcc4af4045950e 0xc6c28484b51292))) (q (q (w 0x1d7412b83cb042e 0x7c01a87d900e2 0x2a1c28185ef0b22 0x39c3284033817a) (w 0x32401980c104ae 0x1af40a484348067 0x12cc29681f3084a 0x19d40218a2f0d2a)) (q (w 0xfdc1f4843b0eb6 0xacc00085b9005e 0xe540cf8115025e 0x13c42ff801f0756) (w 0x14f427d860b0a6e 0x1d22000c1a101e6 0x1f4000803502e2 0x23c42a480790102)))) (q (q (q (w 0x141429d80110066 0xe454385910052 0x28bc4104001806e 0x2a1c00080370576) (w 0xea4043804e8023 0xa600f86230032 0x280410b84011439 0x188c1d4804d0b9a)) (q (w 0x1312017c01f0032 0x185422283730472 0x13342cf8383070e 0xea4043802f02c6) (w 0x32428285c70c46 0x13ec29b8029018a 0x197a014c01f0032 0x149c3b6402f81ba))) (q (q (w 0xa433c86590496 0xdc08b8039005e 0x171c31183a9010e 0x7c00080190a0a) (w 0xa6c0b140118022 0x4c402283490b7a 0x12c0f385cd13c2 0xdc06480c50022)) (q (w 0x171c31183a9010e 0x6427d85370a0a 0x68a008c01f0002 0x1740754029810e) (w 0x12c0f385cd032a 0x7c31180190752 0xa427d85370b22 0xea400f86230022))))))) (q (q (q (q (q (q (w 0xdc000810d0032 0x408687f7150e 0x601b847b006e 0x4600c80210751) (w 0x601b84770001 0x27a4000806d037a 0x861ca81a08003 0x129418d89db088d)) (q (w 0xda014c4fb0c16 0x15ac01b402f82ca 0x10e41d80368067 0xda022c43f006d) (w 0x148c01b40478222 0x13605980368097 0xda027c3cd006d 0x17401b4027804e))) (q (q (w 0x14600c83a8806f 0x13c42e9800100e5 0x1c6424e862680a7 0x1c34043803c80af) (w 0x1bc3b0403d80a2 0x16e27d884d09ce 0x5a02ec0010a01 0x400d40618002)) (q (w 0xa8200dc0010396 0x3cc2c080ad025a 0xc9c250819f00a2 0x13ec30583e9094a) (w 0xfcc02e8051033e 0x2014000801b0d1a 0x1b61af875a80cb 0x37a032ca8700c9)))) (q (q (q (w 0x1840c88065038e 0x128c1a784c480df 0x8fc0428617088a 0x1a9403084d906e6) (w 0x19400086ef0dee 0x13c42c980670df6 0x1bf400086ef100a 0x17602e806f0e06)) (q (w 0x60a033c0010039 0x180c1b9841d0472 0x1332038c3db0c0a 0x1a9c02e807110a6) (w 0x1c6438887130e1a 0x1bc029801900a2 0x1ce000870f100a 0xe141b982390851))) (q (q (w 0x17140a983dd00a2 0x136402e849d01da 0x1c4438986a700c2 0x13c42ff85d30e32) (w 0x4402806f00a6 0x17a039c07307fe 0xac1d5839500b6 0x1bc03281c70002)) (q (w 0x16e402859100e6 0x1214034809f0041 0x16c11a840f028a 0x136402e8065038e) (w 0x164c2c8807300c2 0x1cc033880509e2 0x46c23680308043 0x201402e806f004a))))) (q (q (q (q (w 0x86010800100e6 0x16e38b8283034d 0x9ea010c9e90041 0x4dc50a405d90ba) (w 0xac00e801480cb 0x8400086d9002e 0x40168052802b 0x760328576802f)) (q (w 0x5600d80170029 0xb2400bc8050e21 0x4386805104f2 0x46c03880168037) (w 0xe1418d801b004e 0x20c408385d505fe 0x16cc14d85010e1a 0xfcc28787a909ce))) (q (q (w 0x1a3200bc0510002 0x29441028805003a 0x14400083f30536 0x8400a862300c2) (w 0x23c0bd81e28037 0x188c10285a0803b 0x244a013c021002a 0x46c11a80bb096a)) (q (w 0x29441028501004e 0x8431188050d1a 0x5c00d8001002a 0xc40518061002a) (w 0x8400a86230002 0x56107800193d2 0x179400bc0f10001 0x1794000401b8002)))) (q (q (q (w 0x1d8422a828a8043 0x16b401483e90ebe 0x182c06a845b032a 0x1dd2013c00109f6) (w 0x117a014c75f097a 0x1d9c3b4826b105e 0xae278861b0dca 0x1ea41f48301088d)) (q (w 0x129c3b0402d8a1e 0x111a016c02d00a7 0x1dbc036862705fa 0xa43b6402d805a) (w 0xa4089802c8053 0x55c01c802701ea 0xac0168028804f 0xfcc2318030805b))) (q (q (w 0xac014802d00a2 0x143c3d48157004e 0xa62378000804f 0x106430381d10bd1) (w 0x143c3d484f10bfe 0x66411d402d80a6 0x50c46083f507da 0x1d6c3b7806d0b5a)) (q (w 0x13c42e9802d0dce 0x13ec305850f0f52 0x3d4089802d8c66 0x13c42e980390052) (w 0x14e402801b004e 0x14ac0ae82f50dd9 0x184117813a80c3 0xac01384f10b26)))))) (q (q (q (q (q (w 0x118c1f940618002 0x143c3d4806100a2 0x129c3ba402b8056 0x1eb2015c02b04e2) (w 0xc417a85d901aa 0x1b9c15387130eda 0x6c01380530056 0x440284f10b26)) (q (w 0xcc10588ba804f 0x1962015c001045a 0x1b9c03e86790082 0xac05e8549006a) (w 0x9c4028037002e 0xce1908000804f 0x2029c0d90001 0x354000406181ae))) (q (q (w 0x19e111800080cb 0x2034c2270001 0x8a4000406f8456 0x1ce128800080e3) (w 0x203bc22d0001 0xbc00040798352 0x1f60d68000805f 0x203fc24f0001)) (q (w 0x20940004081849a 0x21643580008107 0x2044c1550001 0x91c000408b8b1e) (w 0x23e2618000811b 0x2048c2010001 0x11400040138026 0x24e1eb8000808b)))) (q (q (q (w 0x204ac5210001 0x9b40004099865a 0x11e02380008137 0x2025c04b0001) (w 0x134000409d9512 0x27e1c58000809b 0x49a000c0090001 0x36c34c4009802a)) (q (w 0x1acc3a987130ede 0xac05e8065006a 0x201401380170042 0x1941f4809a802b) (w 0x9439b83f30236 0x5c01080150062 0x143c31485f1004e 0x41200ac80509e2))) (q (q (w 0x17c1d580d1010e 0x2bc24c800e8043 0xd400040278546 0x9ec08e809e8057) (w 0x1644015802107ca 0x8600b8015100a 0x9c26b854709b9 0xd2a013c2610546)) (q (w 0xa8c037887f0102 0xcc03a85848063 0x9c035803100a6 0x20142c880010a72) (w 0x560108017002a 0x8bc17a808d01f5 0x13c42c9804700de 0x9c05e88f0804f))))) (q (q (q (q (w 0x17c07980d10f6a 0x21c0e781d4804f 0x129c37640318b02 0xdcc37240338dce) (w 0x5b401886e70dda 0x1bc03b822f032a 0x13ac02089f08063 0x3cc3da805f0216)) (q (w 0x1b6406d86848083 0x23c435186e10dda 0xc405e80650082 0x9c07987b500be) (w 0x201400b8021002a 0x1a043498010802b 0x141c4cf869d0d2a 0x6404c80290226))) (q (q (w 0x8c0f884ae8043 0x19403b8087032a 0x5c01082710e6e 0x8600a862300a2) (w 0x5c01b80910e6d 0x159a00ac0150042 0x8618780431282 0x118401f85690829)) (q (w 0x19403f836f01ea 0x1a403b8129045e 0x13c43148013003e 0x179c42c402380b2) (w 0xc6c0f184a503ce 0xd1445d822f0242 0x182c00f804700de 0x134c07e402789f6)))) (q (q (q (w 0x5fc134805a8053 0x13c42c980fd0052 0x25c40c84148063 0x5fc07a846100b6) (w 0x79c07e802903c6 0x9c03280670062 0x140bd8023032a 0x4c00f80590006)) (q (w 0x4c01080588007 0x5c00180790a72 0xe40280150b22 0x1fc02782c308cd) (w 0x3c0bd81290086 0x1a403b804500c2 0x1352002c015002e 0x8bc0e585e703ce))) (q (q (w 0x8600f806f013e 0x2740bd804f0959 0x1400b802100a6 0x3f2001c0150006) (w 0x114007816d02f6 0xc03c821f0116 0x544028591002e 0x8bc295804a8007)) (q (w 0x4c04980710236 0x7c138873700ca 0x142318078800b 0x1ea4012801304e2) (w 0xc1f980510a1e 0x164028015003e 0x20c00e802f0091 0x1cdc00282050122))))))))) (q (q (q (q (q (w 0x5400f800314a2 0xbd4389400393d2 0x3cc01a85990dce 0x22439b8047045e) (w 0x1600b806f00e6 0x15a007c0170109 0x14019800f0ab2 0x5c037822f008e)) (q (w 0xe1c04280a4800b 0x5c023800500a2 0x447881a0800b 0x6c01640018dce) (w 0x5c27885d30072 0xd4000400f900a 0x2f400780f30f6a 0x4d41384001800a))) (q (q (w 0x1ec3a2400f80a2 0x26c422a83df0022 0x17c428285cf099a 0x4602883870a1e) (w 0x51c00880550eb5 0x201401280e9070e 0x14405e84f10c36 0x64311800f0132)) (q (w 0x600280030002 0xd403680090ec5 0x20140b98005818e 0x5ca007c50f0be2) (w 0x172007c00f029a 0x15ec1f2807d08a6 0x44028591001e 0x1464004400f8006)))) (q (q (q (w 0x1d843b4826307d2 0x143c2f888050e9a 0x2014002803a8013 0xeb2002c50f0be2) (w 0x1402f832305fa 0x173c00481730c4e 0x228429f40058a0a 0x1acc3a987630286)) (q (w 0x128c1c28063006a 0x174c015805f010e 0x14402803309e2 0xf2002c003001e) (w 0x4641f986c90d4e 0xc0028623006e 0x4a000c9e90002 0x27a400084f1146e))) (q (q (w 0xc8c16584e0800b 0x941f986c90536 0xc402800500a2 0x132004c001003e) (w 0x1cdc04a8043011e 0x1e4002801914a2 0xc000801f0012 0xe0038001950e)) (q (w 0x2002c2810001 0x3400040078016 0x2e13f80008013 0xf0403285d10b15) (w 0x2c00380090006 0x1442c54005800a 0xc3c0028721048a 0x1c9c54387230b92))))) (w 0xc0038001100a 0x9e90012 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h31 h39 h46 h48 h55 h59 h61 h79 h86 h95 h103 h112 h119 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1426,Z2610,Z3827⟩,⟨(R u15 Z524 15),(R u98 (R u65 Z1694 65) 98),Z2859,Z3941⟩,⟨Z723,(R u39 (R u7 Z1971 7) 39),Z3220,Z4063⟩,⟨Z1200,Z2223,Z3579,Z1200⟩⟩,⟨⟨(R u65 Z226 65),Z1478,Z2656,Z3861⟩,⟨Z590,Z1781,(R (R Z2934 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨Z814,Z2070,(R u63 Z3273 63),Z4084⟩,⟨Z1251,Z2259,Z3635,Z1251⟩⟩,⟨⟨(R Z401 u71 71),Z1516,(R (R Z2721 u55 55) u61 61),(R Z3895 u8 8)⟩,⟨(R u15 Z622 15),(R u98 Z1840 98),Z2977,(R Z4020 u23 23)⟩,⟨Z961,Z2111,Z3424,Z4123⟩,⟨(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3718,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z441 65),Z1620,(R Z2779 u22 22),Z3918⟩,⟨(R Z668 u79 79),(R u34 Z1917 34),(R Z3093 u59 59),Z4042⟩,⟨(R u86 Z1057 86),(R u98 Z2161 98),Z3500,Z4157⟩,⟨(R (R Z1390 u95 95) u123 123),(R u48 (R (R Z2458 u46 46) u47 47) 48),Z3784,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1441 u84 84) u90 90),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R Z536 u3 3),(R u98 Z1731 98),(R Z2880 u55 55),Z3946⟩,⟨(R u15 (R u7 Z735 7) 15),(R u39 Z2014 39),(R (R Z3226 u125 125) u128 128),Z4068⟩,⟨(R u86 Z1211 86),(R u48 Z2230 48),Z3595,(R u86 Z1211 86)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1496 u95 95) u125 125),Z2671,Z3873⟩,⟨Z598,(R u34 Z1801 34),Z2948,Z3990⟩,⟨(R (R Z825 u79 79) u112 112),Z2083,Z3319,Z4095⟩,⟨Z1274,(R Z2275 u112 112),Z3651,Z1274⟩⟩,⟨⟨Z405,Z1529,(R u119 Z2727 119),(R Z3902 u8 8)⟩,⟨(R u15 Z634 15),(R u39 Z1855 39),Z2991,(R Z4026 u23 23)⟩,⟨(R u18 Z971 18),Z2117,Z3456,Z4129⟩,⟨Z1343,Z2364,Z3730,Z1343⟩⟩,⟨⟨(R u65 Z449 65),(R Z1631 u31 31),(R u86 Z2788 86),Z3924⟩,⟨(R Z695 u46 46),(R u98 Z1937 98),Z3112,Z4047⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2174,Z3524,Z4161⟩,⟨Z1395,Z2499,Z3794,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1452,(R u119 Z2633 119),Z3842⟩,⟨Z547,(R u98 Z1739 98),(R u119 Z2886 119),Z3951⟩,⟨(R u15 Z780 15),(R u48 Z2025 48),(R u63 Z3265 63),Z4074⟩,⟨(R u86 Z1224 86),(R u48 Z2240 48),Z3613,(R u86 Z1224 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1501,Z2690,Z3878⟩,⟨Z610,(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),Z2091,Z3325,Z4102⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3680,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z420 1),Z1536,(R Z2751 u125 125),(R Z3908 u8 8)⟩,⟨Z652,Z1887,Z3003,(R Z4031 u23 23)⟩,⟨(R u18 Z982 18),(R u34 Z2132 34),Z3465,Z4143⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2376 u112 112),Z3756,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z486,(R (R Z1657 u95 95) u128 128),(R u86 Z2799 86),Z3930⟩,⟨Z706,(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128),Z4052⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2195 u47 47) u59 59),Z3550,Z4165⟩,⟨Z1401,(R (R Z2537 u81 81) u114 114),Z3806,Z1401⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1469 u31 31) u61 61),Z2652,Z3854⟩,⟨(R Z559 u79 79),Z1754,Z2912,Z3957⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R Z2058 u103 103) u112 112),(R u63 Z3269 63),Z4078⟩,⟨Z1239,Z2252,Z3619,Z1239⟩⟩,⟨⟨Z391,Z1507,Z2706,Z3883⟩,⟨Z616,(R u98 Z1836 98),Z2968,Z4015⟩,⟨Z926,Z2102,Z3335,Z4119⟩,⟨(R u18 Z1293 18),(R Z2324 u111 111),Z3703,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u86 Z1546 86),Z2761,(R Z3914 u8 8)⟩,⟨Z664,(R Z1901 u103 103),Z3071,Z4035⟩,⟨(R (R (R Z1044 u5 5) u22 22) u23 23),(R u98 Z2151 98),Z3491,Z4153⟩,⟨Z1370,(R Z2381 u112 112),Z3762,Z1370⟩⟩,⟨⟨Z512,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2843 119) 127),Z3936⟩,⟨Z719,Z1955,(R (R Z3198 u46 46) u61 61),Z4059⟩,⟨(R u86 Z1126 86),(R (R Z2219 u111 111) u123 123),Z3561,(R u86 Z1126 86)⟩,⟨Z1407,(R u34 (R u18 Z2557 18) 34),Z3816,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1427,(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R u15 Z525 15),(R u98 (R u65 Z1695 65) 98),Z2871,(R Z3943 u23 23)⟩,⟨(R u15 Z725 15),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3222,Z4064⟩,⟨(R (R (R Z1203 u8 8) u22 22) u23 23),(R u48 Z2224 48),Z3582,(R (R (R Z1203 u8 8) u22 22) u23 23)⟩⟩,⟨⟨(R u65 Z227 65),Z1479,Z2664,Z3863⟩,⟨Z593,Z1792,(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨Z815,Z2076,(R u63 (R u48 Z3274 48) 63),Z4092⟩,⟨Z1259,Z2265,Z3637,Z1259⟩⟩,⟨⟨(R Z402 u71 71),(R Z1521 u22 22),(R (R Z2722 u55 55) u61 61),(R Z3896 u8 8)⟩,⟨Z628,(R u98 Z1841 98),Z2978,(R Z4021 u23 23)⟩,⟨Z963,Z2112,Z3437,Z4125⟩,⟨(R u18 Z1305 18),Z2361,Z3719,(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1628 u31 31),Z2781,Z3920⟩,⟨(R Z670 u79 79),(R u34 Z1918 34),(R Z3094 u59 59),Z4044⟩,⟨(R u86 Z1058 86),(R u98 Z2163 98),Z3505,Z4158⟩,⟨(R (R Z1392 u95 95) u123 123),(R u48 (R (R Z2459 u46 46) u47 47) 48),Z3787,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1442 u84 84) u90 90),(R u119 Z2621 119),Z3837⟩,⟨Z541,(R u98 Z1732 98),(R Z2881 u55 55),Z3947⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u48 (R u39 Z2016 39) 48),(R (R Z3227 u125 125) u128 128),Z4069⟩,⟨Z1216,Z2231,Z3596,Z1216⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1497 u95 95) u125 125),Z2673,Z3874⟩,⟨Z599,(R u34 Z1802 34),Z2958,Z3995⟩,⟨(R (R Z826 u79 79) u112 112),Z2086,Z3321,Z4096⟩,⟨Z1277,Z2276,Z3661,Z1277⟩⟩,⟨⟨Z406,Z1530,(R u119 Z2729 119),(R Z3903 u8 8)⟩,⟨(R Z643 u5 5),(R u39 Z1866 39),Z2992,(R Z4028 u23 23)⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),Z3460,Z4131⟩,⟨Z1344,Z2365,Z3733,Z1344⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1654 u95 95) u128 128),(R u86 Z2789 86),Z3925⟩,⟨Z701,(R u98 Z1938 98),Z3113,Z4048⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2185,Z3525,Z4162⟩,⟨Z1398,Z2511,Z3799,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1453,Z2636,Z3847⟩,⟨Z548,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u119 Z2892 119),Z3953⟩,⟨(R u48 (R u15 Z781 15) 48),(R u48 Z2028 48),(R u63 Z3266 63),Z4075⟩,⟨Z1228,(R u48 Z2241 48),Z3614,Z1228⟩⟩,⟨⟨(R u86 Z287 86),Z1503,(R (R Z2696 u84 84) u114 114),Z3880⟩,⟨Z612,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4009⟩,⟨(R u18 (R u1 Z840 1) 18),Z2093,Z3327,Z4114⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2302 u47 47) u61 61),Z3684,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z421 1),(R u86 Z1540 86),Z2753,(R Z3910 u8 8)⟩,⟨Z653,Z1888,(R (R Z3015 u90 90) u114 114),(R Z4032 u23 23)⟩,⟨(R u18 Z983 18),(R u34 Z2137 34),Z3467,Z4145⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2377 u112 112),Z3758,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z498,(R Z1658 u128 128),(R u127 (R u119 Z2834 119) 127),Z3932⟩,⟨Z713,(R u98 Z1948 98),(R Z3121 u123 123),Z4054⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2196 u47 47) u59 59),Z3553,Z4166⟩,⟨Z1403,(R (R Z2538 u81 81) u114 114),Z3808,Z1403⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1470 u31 31) u61 61),Z2653,Z3858⟩,⟨Z565,(R u39 Z1763 39),Z2920,Z3958⟩,⟨(R u48 Z790 48),Z2064,(R u63 (R u48 Z3270 48) 63),Z4081⟩,⟨Z1242,Z2253,Z3620,Z1242⟩⟩,⟨⟨Z392,Z1510,Z2707,Z3884⟩,⟨Z617,(R u98 Z1837 98),Z2969,(R Z4017 u23 23)⟩,⟨(R (R Z938 u3 3) u23 23),Z2103,Z3337,Z4120⟩,⟨(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3704,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z434 65),Z1606,Z2767,(R Z3915 u8 8)⟩,⟨(R Z665 u79 79),Z1905,Z3085,Z4037⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),(R u98 Z2154 98),Z3493,Z4154⟩,⟨Z1375,(R u48 Z2453 48),Z3763,Z1375⟩⟩,⟨⟨(R u15 Z513 15),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2847 119) 127),Z3937⟩,⟨Z720,(R u39 Z1959 39),(R Z3199 u61 61),Z4060⟩,⟨(R u119 Z1168 119),(R Z2220 u123 123),Z3572,(R u119 Z1168 119)⟩,⟨Z1412,(R u34 (R u18 Z2560 18) 34),Z3817,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1430,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨Z528,(R u34 (R Z1729 u2 2) 34),Z2875,Z3944⟩,⟨(R u15 (R u7 Z726 7) 15),Z2011,(R (R Z3224 u125 125) u128 128),Z4065⟩,⟨(R (R (R Z1205 u8 8) u22 22) u23 23),(R u48 Z2228 48),Z3589,(R (R (R Z1205 u8 8) u22 22) u23 23)⟩⟩,⟨⟨(R u65 Z237 65),Z1490,Z2665,Z3866⟩,⟨Z594,(R Z1795 u103 103),(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨Z817,Z2077,Z3317,Z4093⟩,⟨Z1260,Z2269,Z3639,Z1260⟩⟩,⟨⟨(R Z403 u71 71),(R Z1525 u22 22),(R (R Z2724 u55 55) u61 61),(R (R Z3900 u8 8) u23 23)⟩,⟨(R u15 Z630 15),Z1852,Z2989,(R Z4023 u23 23)⟩,⟨(R (R Z966 u81 81) u84 84),Z2114,Z3439,Z4127⟩,⟨(R u18 Z1306 18),Z2362,Z3721,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1629 u31 31),Z2782,(R Z3922 u23 23)⟩,⟨Z671,(R u98 Z1932 98),(R Z3096 u59 59),Z4045⟩,⟨Z1063,Z2166,Z3517,Z4159⟩,⟨(R (R Z1393 u95 95) u123 123),(R u48 (R Z2460 u47 47) 48),Z3789,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1444 u84 84) u90 90),Z2623,Z3840⟩,⟨Z542,(R u98 Z1735 98),(R Z2883 u55 55),Z3948⟩,⟨Z777,(R u39 Z2017 39),(R Z3228 u125 125),Z4071⟩,⟨(R u86 Z1222 86),(R u48 Z2235 48),Z3602,(R u86 Z1222 86)⟩⟩,⟨⟨Z275,(R (R Z1499 u95 95) u125 125),Z2678,Z3875⟩,⟨Z600,(R u34 Z1810 34),(R (R Z2959 u123 123) u125 125),Z3997⟩,⟨(R u18 (R u1 Z833 1) 18),Z2088,Z3323,Z4097⟩,⟨Z1280,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3665,Z1280⟩⟩,⟨⟨(R u1 Z408 1),(R u86 Z1534 86),Z2732,(R Z3905 u8 8)⟩,⟨Z650,(R Z1877 u5 5),Z2994,(R Z4029 u23 23)⟩,⟨(R u18 Z974 18),(R u34 Z2125 34),Z3462,Z4132⟩,⟨(R Z1362 u31 31),Z2374,Z3735,(R Z1362 u31 31)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1655 u95 95) u128 128),Z2793,Z3926⟩,⟨Z702,(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),Z4049⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2191 u47 47) u59 59),Z3546,Z4163⟩,⟨Z1399,Z2513,Z3800,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1455,(R Z2644 u123 123),Z3848⟩,⟨Z554,Z1746,Z2897,Z3955⟩,⟨(R u15 Z783 15),Z2053,(R u63 (R u48 Z3267 48) 63),Z4076⟩,⟨Z1235,(R u48 Z2242 48),Z3615,Z1235⟩⟩,⟨⟨Z288,Z1504,(R (R Z2697 u84 84) u114 114),Z3881⟩,⟨Z613,(R u98 Z1828 98),Z2965,Z4011⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2094,Z3328,Z4116⟩,⟨(R (R Z1286 u81 81) u90 90),Z2309,Z3686,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z423 1),(R u86 Z1541 86),Z2755,(R Z3912 u8 8)⟩,⟨Z654,Z1898,(R (R Z3016 u90 90) u114 114),(R Z4033 u23 23)⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3488,Z4149⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2378 u112 112),Z3759,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2837 119) 127),Z3934⟩,⟨Z716,(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),Z4055⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2200,Z3559,Z4167⟩,⟨Z1404,(R (R Z2539 u81 81) u114 114),Z3810,Z1404⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1471 u31 31) u61 61),Z2654,Z3859⟩,⟨Z571,(R Z1770 u3 3),Z2922,Z3959⟩,⟨(R u48 Z793 48),Z2065,(R u63 Z3271 63),Z4082⟩,⟨Z1247,Z2257,Z3632,Z1247⟩⟩,⟨⟨Z398,Z1512,Z2710,Z3885⟩,⟨Z618,(R u98 Z1838 98),Z2971,(R Z4018 u23 23)⟩,⟨(R (R Z940 u3 3) u23 23),Z2106,Z3339,Z4121⟩,⟨(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3706,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z437 65),Z1617,(R Z2776 u22 22),(R Z3916 u8 8)⟩,⟨(R Z666 u79 79),(R u34 Z1906 34),Z3087,Z4039⟩,⟨(R u86 Z1051 86),(R u98 Z2157 98),Z3495,Z4155⟩,⟨Z1381,(R u48 (R (R Z2456 u46 46) u47 47) 48),Z3764,Z1381⟩⟩,⟨⟨(R u15 Z518 15),(R u98 (R u65 Z1689 65) 98),(R u127 (R u119 Z2850 119) 127),Z3938⟩,⟨Z721,(R u39 (R u7 Z1962 7) 39),(R (R Z3200 u46 46) u61 61),Z4061⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2221 u111 111) u123 123),Z3574,(R (R Z1176 u71 71) u95 95)⟩,⟨Z1413,(R u34 (R u18 Z2561 18) 34),Z3823,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1439,(R (R Z2619 u55 55) u59 59),Z3831⟩,⟨(R u15 Z531 15),(R u98 Z1730 98),Z2878,Z3945⟩,⟨(R u15 (R u7 Z729 7) 15),(R u48 (R u39 Z2013 39) 48),(R (R Z3225 u125 125) u128 128),Z4066⟩,⟨(R u86 Z1210 86),(R u48 Z2229 48),Z3591,(R u86 Z1210 86)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1495 u95 95) u125 125),Z2670,Z3868⟩,⟨Z597,Z1799,Z2947,Z3987⟩,⟨Z820,Z2080,Z3318,Z4094⟩,⟨Z1273,(R Z2271 u112 112),Z3641,Z1273⟩⟩,⟨⟨(R Z404 u71 71),(R u86 Z1528 86),(R (R Z2726 u55 55) u61 61),(R Z3901 u8 8)⟩,⟨(R u15 Z631 15),(R u39 Z1854 39),Z2990,(R Z4024 u23 23)⟩,⟨(R (R Z967 u81 81) u84 84),Z2115,Z3445,Z4128⟩,⟨Z1341,Z2363,Z3722,Z1341⟩⟩,⟨⟨(R u65 Z447 65),(R Z1630 u31 31),(R u86 Z2783 86),Z3923⟩,⟨(R Z694 u46 46),(R u98 Z1936 98),Z3111,Z4046⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2170,Z3521,Z4160⟩,⟨Z1394,Z2488,Z3791,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1447,(R u119 Z2632 119),Z3841⟩,⟨Z546,(R u98 Z1736 98),(R Z2884 u55 55),Z3950⟩,⟨(R u15 Z778 15),(R u48 (R u39 Z2019 39) 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4073⟩,⟨(R u86 Z1223 86),(R u48 Z2236 48),Z3604,(R u86 Z1223 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1500,Z2681,Z3876⟩,⟨Z606,(R u34 Z1811 34),(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),Z2089,Z3324,Z4100⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3668,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z411 1),(R u86 Z1535 86),(R u119 Z2738 119),(R Z3907 u8 8)⟩,⟨Z651,Z1886,Z2997,(R Z4030 u23 23)⟩,⟨(R u18 Z981 18),(R u34 Z2131 34),Z3463,Z4141⟩,⟨(R (R Z1363 u31 31) u59 59),Z2375,Z3739,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z455,(R (R Z1656 u95 95) u128 128),(R u86 Z2794 86),Z3929⟩,⟨Z704,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z4050⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2193 u47 47) u59 59),Z3547,Z4164⟩,⟨Z1400,Z2525,Z3803,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1464,Z2647,Z3849⟩,⟨Z558,(R u39 Z1752 39),(R Z2911 u128 128),Z3956⟩,⟨(R u48 (R u15 Z784 15) 48),Z2056,(R u63 Z3268 63),Z4077⟩,⟨Z1236,Z2247,Z3618,Z1236⟩⟩,⟨⟨(R u86 Z289 86),Z1506,Z2700,Z3882⟩,⟨Z614,(R u98 Z1829 98),Z2966,Z4013⟩,⟨Z917,Z2096,Z3333,Z4118⟩,⟨(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3697,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1542,Z2756,(R Z3913 u8 8)⟩,⟨Z663,(R Z1899 u103 103),(R (R Z3017 u90 90) u114 114),Z4034⟩,⟨Z1023,(R u98 Z2148 98),Z3489,Z4151⟩,⟨Z1369,(R Z2379 u112 112),Z3760,Z1369⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2841 119) 127),Z3935⟩,⟨Z718,(R u98 Z1950 98),Z3177,Z4057⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2217 u111 111) u123 123),Z3560,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1406,(R u34 (R u18 Z2551 18) 34),Z3813,Z1406⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1473 u31 31) u61 61),Z2655,Z3860⟩,⟨Z588,Z1780,(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R u48 Z796 48),Z2067,(R u63 (R u48 Z3272 48) 63),Z4083⟩,⟨Z1248,Z2258,Z3633,Z1248⟩⟩,⟨⟨(R Z400 u71 71),Z1513,Z2719,Z3886⟩,⟨(R u15 Z621 15),(R u98 Z1839 98),Z2972,(R Z4019 u23 23)⟩,⟨Z960,Z2109,Z3341,Z4122⟩,⟨(R u18 Z1302 18),(R Z2327 u125 125),Z3716,(R u18 Z1302 18)⟩⟩,⟨⟨(R u65 Z440 65),Z1618,(R Z2778 u22 22),(R Z3917 u8 8)⟩,⟨(R Z667 u79 79),(R u34 Z1911 34),(R Z3092 u59 59),Z4040⟩,⟨(R u86 Z1052 86),(R u98 Z2160 98),Z3496,Z4156⟩,⟨(R (R Z1389 u95 95) u123 123),(R u48 (R (R Z2457 u46 46) u47 47) 48),Z3773,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z519 15),(R u98 (R u65 Z1692 65) 98),(R u119 (R Z2855 u103 103) 119),Z3939⟩,⟨Z722,(R u39 (R u7 Z1965 7) 39),(R (R Z3201 u46 46) u61 61),Z4062⟩,⟨Z1182,(R (R Z2222 u111 111) u123 123),Z3575,Z1182⟩,⟨Z1418,Z2594,Z3826,Z1418⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
