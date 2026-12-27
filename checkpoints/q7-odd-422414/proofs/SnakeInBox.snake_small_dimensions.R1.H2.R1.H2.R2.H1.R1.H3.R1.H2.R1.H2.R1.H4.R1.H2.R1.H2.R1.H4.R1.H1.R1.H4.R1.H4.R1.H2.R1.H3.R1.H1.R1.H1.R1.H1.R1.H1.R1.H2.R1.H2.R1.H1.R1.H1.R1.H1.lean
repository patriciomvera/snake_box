import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2563691 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12215148598) (lf 548871) (lf 548871)) (lf 88859811120682653817520134) (lf 129207314800843) (lf 134156727894226)) (node (node (lf 17043571204107) (lf 16241279043) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349391) (lf 8855378520966094717072) (lf 3211543)) (node (lf 30238650327047) (lf 16443220149) (lf 123709890977997) (lf 3244369)) (node (lf 8117414157133615939724) (lf 11658617006051033448476) (lf 127008828350631) (lf 113259361976336))) (node (node (node (lf 9597689991) (lf 1966243) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 6241755149) (lf 16712114357)) (node (node (lf 113811198697611) (lf 16107913306) (lf 113811198697611) (lf 113811198697611)) (lf 11215841098488869093392) (lf 1744981) (lf 3211559)) (node (lf 101715631349911) (lf 101167352037526) (lf 6510338139) (lf 3539297)) (node (lf 2214846481) (lf 581699) (lf 9150634525732254580904) (lf 102264782405656))) (node (node (node (lf 110512261243017) (lf 133052584837166) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861259) (lf 12322848423588720623630) (lf 136905574121656)) (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 14094483606) (lf 3424567)) (node (lf 50029859659795) (lf 101717107875993) (lf 15101296800) (lf 3482023)) (node (lf 88521156264080) (lf 13893181639) (lf 15906726093) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 119859250413626) (lf 11476885643) (lf 11476885643)) (lf 4094042157) (lf 123709085573325) (lf 3187075)) (node (lf 15944596496403) (lf 8929061900174174208146) (lf 121510733439179) (lf 3547567)) (node (lf 981886983818403978) (lf 103916399648939) (lf 1941733) (lf 3359103)) (node (lf 1417385) (lf 15638077641) (lf 1695919) (lf 12214255646)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 1053962173398221003) (lf 2007157)) (node (node (lf 43433863553039) (lf 13825253454) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417102) (lf 63228026183699) (lf 3522845)) (node (lf 100615582834823) (lf 31339772796951) (lf 121510733455517) (lf 3359067)) (node (lf 17044242358287) (lf 12685107373) (lf 66527500755017) (lf 15369109520))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (lf 12416589993) (lf 13758980237) (lf 66528306077753)) (node (node (lf 1187857) (lf 15369764960) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 5973385237) (lf 3359023)) (node (lf 828750302635278484) (lf 31339772813337) (lf 6376087583) (lf 3178857)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 123155503644696))) (node (node (node (lf 1812062219) (lf 113261912113206) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 14027448523) (lf 15906611389)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 53332287332377) (lf 3359035)) (node (lf 50031738707987) (lf 136901614182553) (lf 1859683) (lf 3506547)) (node (lf 352291) (lf 13893165191) (lf 132507057627309) (lf 119857237147676))) (node (node (node (lf 9887797121270329483274) (lf 126456320278586) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11879686315) (lf 114912858284177) (lf 3285391)) (node (lf 86321931657363) (lf 7852171315) (lf 120960977617098) (lf 3260741)) (node (lf 85837127663781805736280076) (lf 103366643826858) (lf 57731273482279) (lf 3473791)) (node (lf 1876141) (lf 1663051) (lf 16175177905) (lf 14630469662)))) (node (node (node (node (lf 1335443) (lf 14631067738) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1679437) (lf 13724904574675183108148)) (node (node (lf 25840603750407) (lf 16107814990) (lf 25840603750407) (lf 25840603750407)) (lf 11745452199) (lf 16309199059) (lf 3473695)) (node (lf 12282159239) (lf 1396146674501730326) (lf 15101305045) (lf 3490139)) (node (lf 1318945) (lf 851282596235411612) (lf 136905372803303) (lf 133050571571216))) (node (node (node (lf 13355901063) (lf 113261375242286) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 15906611405) (lf 13872528070710125068344)) (node (node (lf 7674566190327676371080) (lf 133055940280416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080961229026295952) (lf 14295916693) (lf 3522863)) (node (lf 1269787) (lf 66524279136281) (lf 53332555800609) (lf 3342697)) (node (lf 2214797329) (lf 1876173) (lf 130307900334251) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 15369420854) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 1712209) (lf 15839494332)) (node (node (lf 14161191059) (lf 16108044394) (lf 14161191059) (lf 14161191059)) (lf 102816485367955) (lf 1794139) (lf 3277117)) (node (lf 102814874558603) (lf 33539064487979) (lf 1089997568963535010) (lf 3342709)) (node (lf 1400995) (lf 5436416071) (lf 1974503) (lf 126454307012636))) (node (node (node (lf 112710479093899) (lf 136351925076026) (lf 112710479093899) (lf 112710479093899)) (lf 12685025453) (lf 132506252353741) (lf 3449251)) (node (lf 954862087250813074) (lf 7852236853) (lf 1810525) (lf 3342663)) (node (lf 103914386186389) (lf 102816283967642) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 30239724216359) (lf 50033081278475) (lf 64329148555347) (lf 15435874334)))) (node (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 6241787981) (lf 136905641320629)) (node (node (lf 96216999387275) (lf 14630559834) (lf 96216999387275) (lf 96216999387275)) (lf 3288719405) (lf 14698569875) (lf 3195173)) (node (lf 48932092846089) (lf 100617327796375) (lf 15101304989) (lf 3375457)) (node (lf 53328528793629) (lf 1441222253529727024) (lf 136905372803241) (lf 10200834072))) (node (node (node (lf 110511187370119) (lf 15369355310) (lf 110511187370119) (lf 110511187370119)) (lf 58827026571307) (lf 1695823) (lf 136905574121656)) (node (node (lf 7674638256168252833928) (lf 15704342629) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878454323) (lf 14161600663) (lf 3277107)) (node (lf 50029859676187) (lf 8120639529) (lf 106390194929471084095471648) (lf 3178861)) (node (lf 88521223381137) (lf 56630151028807) (lf 1941613) (lf 10469228572))) (node (node (node (lf 13624254603) (lf 133053121708086) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 53331750412305) (lf 8658034785)) (node (node (lf 12013756563) (lf 16644964472) (lf 12013756563) (lf 12013756563)) (lf 133602945163411) (lf 12765570287955625001034) (lf 3440961)) (node (lf 120409073868939) (lf 1414163272303001642) (lf 893029) (lf 3449251)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 1925327) (lf 136349911810076))) (node (node (node (lf 112711552868493) (lf 827459) (lf 112711552868493) (lf 112711552868493)) (lf 15906218125) (lf 123709085524113) (lf 3383707)) (node (lf 30238247673875) (lf 16443154611) (lf 53332555767837) (lf 3408207)) (node (lf 121508719730837) (lf 4094124061) (lf 15638257863) (lf 95667175669776)) (node (lf 56628540203047) (lf 120410416455883) (lf 1666395090623021106) (lf 16643981342))))) (node (node (node (node (node (lf 548883) (lf 12482723875) (lf 548883) (lf 548883)) (lf 100617059377319) (lf 120410416439435) (lf 134156727894194)) (node (node (lf 17043571204103) (lf 16643981379) (lf 17043571204103) (lf 17043571204103)) (lf 26941189316623) (lf 1728595) (lf 3244315)) (node (lf 10256632912558071889926) (lf 16443154581) (lf 15101305051) (lf 3162451)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 15503777959) (lf 119856431841296))) (node (node (node (lf 10134560903) (lf 16241279011) (lf 10134560903) (lf 10134560903)) (lf 12416524455) (lf 14027432139) (lf 9150688575524852891828)) (node (node (lf 783705509597364358) (lf 133055537627226) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524526737) (lf 5973385299) (lf 3162411)) (node (lf 101715094462601) (lf 100617260679318) (lf 6510338127) (lf 3309923)) (node (lf 53328528793617) (lf 614467) (lf 1925227) (lf 10201096216))) (node (node (node (lf 900812294115631238) (lf 136351119769646) (lf 900812294115631238) (lf 900812294115631238)) (lf 90067113590792198824411146) (lf 12322848423588720590862) (lf 16443613405)) (node (node (lf 5570224147) (lf 16242221170) (lf 5570224147) (lf 5570224147)) (lf 63225878437907) (lf 1622166) (lf 3473719)) (node (lf 32437673615371) (lf 136901614297257) (lf 123709823778976) (lf 3391859)) (node (lf 123156108116120) (lf 15503794375) (lf 15906726061) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 123157785346106) (lf 13624369291) (lf 13624369291)) (lf 3288702989) (lf 114912858316945) (lf 3195139)) (node (lf 46731190542357) (lf 1482805) (lf 121510733439131) (lf 3178821)) (node (lf 981886983751221386) (lf 103916399648923) (lf 2007269) (lf 3383707)) (node (lf 1482921) (lf 14027399305) (lf 1080992568866095278) (lf 12482723870)))) (node (node (node (node (lf 1335431) (lf 13825064995) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 981897982156300426) (lf 66528306159701)) (node (node (lf 25840603750411) (lf 15369617486) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899384334) (lf 12470404363979179180050) (lf 3359007)) (node (lf 10268893319) (lf 31339772698647) (lf 14832853197) (lf 3391835)) (node (lf 10551960966121102983190) (lf 12685107357) (lf 66527500754985) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 100067235512366) (lf 11208351879) (lf 11208351879)) (lf 11879653513) (lf 14832771277) (lf 66528305946681)) (node (node (lf 44533509398543) (lf 126458870415456) (lf 44533509398543) (lf 44533509398543)) (lf 797232803100295312) (lf 7852499029) (lf 3408175)) (node (lf 828746454143238280) (lf 3825655849) (lf 6375989279) (lf 3211625)) (node (lf 2214830097) (lf 1679561) (lf 1630362445917274154) (lf 10201374744))) (node (node (node (lf 2885804043) (lf 119858981978166) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 14027448519) (lf 16376496348)) (node (node (lf 10134659219) (lf 16108011622) (lf 10134659219) (lf 10134659219)) (lf 102816619602099) (lf 66526963769417) (lf 3391803)) (node (lf 85231410240267290920763402) (lf 833265998702641304) (lf 63229100089443) (lf 3539315)) (node (lf 417827) (lf 15503777927) (lf 15906480301) (lf 123155772080156))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 12684992683) (lf 132506252353743) (lf 3293443)) (node (lf 117108257235091) (lf 4094107701) (lf 120960977617050) (lf 3293509)) (node (lf 85837127663781805736230924) (lf 103366643826842) (lf 56631493189671) (lf 3506559)) (node (lf 1876149) (lf 50033081294923) (lf 132507057856721) (lf 15033171998)))) (node (node (node (node (lf 89070240874630) (lf 15033172003) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 5436448843) (lf 13724918087123332661300)) (node (node (lf 43432789794823) (lf 133054732320846) (lf 43432789794823) (lf 43432789794823)) (lf 11745452175) (lf 14295916691) (lf 3490079)) (node (lf 819738705199775878) (lf 1396146124410372118) (lf 123709890928797) (lf 3539291)) (node (lf 18144022470681) (lf 4094107697) (lf 136904835915977) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 119858445107246) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 14832738445) (lf 13872528070709319761976)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 16443482325) (lf 3211569)) (node (lf 17044376608787) (lf 3825639449) (lf 53332555735073) (lf 3391851)) (node (lf 53328528744465) (lf 1876181) (lf 130307900137643) (lf 16107372568))) (node (node (node (lf 9597722763) (lf 126456051843126) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 53331750412365) (lf 134156258083004)) (node (node (lf 10403111059) (lf 133056611369066) (lf 10403111059) (lf 10403111059)) (lf 133603213615283) (lf 51133398278171) (lf 3350935)) (node (lf 120407060603019) (lf 33539064487963) (lf 1089999767986790562) (lf 3252619)) (node (lf 1466531) (lf 5973286983) (lf 1974479) (lf 128653330300956))) (node (node (node (lf 112711552835723) (lf 13825065027) (lf 112711552835723) (lf 112711552835723)) (lf 11879686285) (lf 123709085556881) (lf 3482023)) (node (lf 954862087519248530) (lf 12416622771) (lf 53332555817045) (lf 3162443)) (node (lf 103914654638229) (lf 1548349) (lf 1612345298024710182) (lf 9663922192)) (node (lf 56628003282983) (lf 58829174300683) (lf 1666395641519816786) (lf 15704342558)))) (node (node (node (node (lf 4764852231) (lf 15704342563) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 7315529805) (lf 16443662549)) (node (node (lf 113809185431691) (lf 15369715802) (lf 113809185431691) (lf 113809185431691)) (lf 3288719401) (lf 16309182611) (lf 3260709)) (node (lf 88520954929301) (lf 828762948696850582) (lf 14832803997) (lf 3440993)) (node (lf 18144022437905) (lf 1441222253529727008) (lf 132506789159081) (lf 10939990040))) (node (node (node (lf 92919001391241) (lf 126455514972206) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 44535523139655) (lf 16712106168)) (node (node (lf 1204243) (lf 15705350250) (lf 1204243) (lf 1204243)) (lf 63225475784723) (lf 1720518) (lf 3309875)) (node (lf 50029725442067) (lf 8120639513) (lf 106390194929471083827036192) (lf 3244397)) (node (lf 123705863938201) (lf 56630151012359) (lf 59930564993069) (lf 10469269532))) (node (node (node (lf 10403045515) (lf 136351656640566) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 53331750395921) (lf 1056889)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 12765570287955625000986) (lf 3473729)) (node (lf 837755303000948874) (lf 1414163272303001626) (lf 958565) (lf 3187075)) (node (lf 1384611) (lf 14027399367) (lf 1925295) (lf 286750))) (node (node (node (lf 112711552966797) (lf 15435874371) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 132505178546321) (lf 3178765)) (node (lf 17044108140551) (lf 12685090997) (lf 53332555702301) (lf 3457359)) (node (lf 6936696433977169445004) (lf 33539064504349) (lf 15638257831) (lf 100065222246416)) (node (lf 56628003266567) (lf 113813212455051) (lf 134706483716307) (lf 11677319203))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 129206509461643) (lf 134156727763122)) (node (node (lf 25840603766799) (lf 119860592590926) (lf 25840603766799) (lf 25840603766799)) (lf 25841409253391) (lf 63228026200147) (lf 3391773)) (node (lf 100615582834835) (lf 1499191) (lf 123709890977949) (lf 3277139)) (node (lf 8117414157133615890572) (lf 12685107381) (lf 1044962122311188646) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 16241680498) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 14832738507) (lf 2039929)) (node (node (lf 927837190414786698) (lf 136354072559706) (lf 927837190414786698) (lf 927837190414786698)) (lf 97318524493969) (lf 7852433491) (lf 3244331)) (node (lf 6789122479188201341064) (lf 1515577) (lf 6510338079) (lf 3424615)) (node (lf 6509830175) (lf 680003) (lf 58830516477995) (lf 113259898847256))) (node (node (node (lf 900812294652502150) (lf 102266795671606) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884478223274941366282) (lf 12322848423038629232654) (lf 16443613373)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 92484965266054652776169490) (lf 14094483606) (lf 3506487)) (node (lf 50029859659787) (lf 136901614297241) (lf 15101198496) (lf 3424627)) (node (lf 123156108116112) (lf 13490512007) (lf 16175177933) (lf 10469531676))) (node (node (node (lf 13624500363) (lf 12483076154) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 123709085573321) (lf 3227907)) (node (lf 46732801187861) (lf 3825639475) (lf 121510733373595) (lf 3195205)) (node (lf 1286173) (lf 103916399583387) (lf 1892455) (lf 3408255)) (node (lf 1876137) (lf 15638012041) (lf 16175177961) (lf 548894)))) (node (node (node (node (lf 1204363) (lf 13825761358) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 1053955576194228362) (lf 66528306159669)) (node (node (lf 43432789794827) (lf 126457662455886) (lf 43432789794827) (lf 43432789794827)) (lf 1360112928808026126) (lf 12470512450370236071954) (lf 3408159)) (node (lf 12282175639) (lf 1396146674501828646) (lf 121510733389981) (lf 3440987)) (node (lf 10551960966121102983182) (lf 12685058205) (lf 13282128667113555558440) (lf 128652524994576))) (node (node (node (lf 13355835527) (lf 102266258800686) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 15906513101) (lf 13872528070710125199448)) (node (node (lf 82209907429036952849055752) (lf 128657893703776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1080961229026328744) (lf 14832804051) (lf 3440943)) (node (lf 828750302635278472) (lf 3825655833) (lf 1843297) (lf 3228009)) (node (lf 53328528777233) (lf 1745097) (lf 1630361895557480490) (lf 15369175064))) (node (node (node (lf 5033287691) (lf 123157516910646) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 13893165199) (lf 16376496316)) (node (node (lf 10403094675) (lf 133056342933606) (lf 10403094675) (lf 10403094675)) (lf 100617462112403) (lf 53332287234073) (lf 3506491)) (node (lf 102814874558611) (lf 1116994424494424216) (lf 106994141370980030466244642) (lf 3277173)) (node (lf 811043) (lf 1035941177416278150) (lf 8855504637150434525356) (lf 10469810204))) (node (node (node (lf 95117487743115) (lf 16107651130) (lf 95117487743115) (lf 95117487743115)) (lf 11611234445) (lf 123709085573265) (lf 3326211)) (node (lf 99516339658901) (lf 3825639445) (lf 120960977551514) (lf 3342661)) (node (lf 103914654638235) (lf 103366643761306) (lf 1612345848116297798) (lf 3539327)) (node (lf 1026919682631073954) (lf 58829174317131) (lf 1085497268139327664) (lf 827422)))) (node (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 6241755211) (lf 16712114419)) (node (node (lf 43433863536647) (lf 136353267253326) (lf 43433863536647) (lf 43433863536647)) (lf 792729753094504590) (lf 133605361361107) (lf 3522847)) (node (lf 1253401) (lf 101717107957911) (lf 15101305037) (lf 3244381)) (node (lf 18144022470673) (lf 4094107681) (lf 136904835915945) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 123156980039726) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 15906480269) (lf 136905641238713)) (node (node (lf 7674638256168252850316) (lf 15435874405) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284441139) (lf 16443416725) (lf 3162419)) (node (lf 17044376608779) (lf 8120639541) (lf 106390194929471084095537232) (lf 3457387)) (node (lf 6509830169) (lf 125358554317000) (lf 15772442795) (lf 133051108442136))) (node (node (node (lf 10403029131) (lf 128655075131446) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 44535523155985) (lf 134156258083004)) (node (node (lf 12013723795) (lf 136355146301546) (lf 12013723795) (lf 12013723795)) (lf 102816619585683) (lf 51133398212635) (lf 3375425)) (node (lf 120409073885339) (lf 33539064422427) (lf 827491) (lf 3375481)) (node (lf 1859747) (lf 7047028807) (lf 1974447) (lf 16107405340))) (node (node (node (lf 95118293082253) (lf 14630469699) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 132505178579089) (lf 3514795)) (node (lf 1237015) (lf 12685058227) (lf 53332555817037) (lf 3342667)) (node (lf 121506840682645) (lf 4094124085) (lf 15638257891) (lf 9663963152)) (node (lf 56628540153895) (lf 99740291179273090748661770) (lf 1666395641519816754) (lf 1966110)))) (node (node (node (node (lf 2617434119) (lf 15704809578) (lf 2617434119) (lf 2617434119)) (lf 7046832169) (lf 5436448781) (lf 16443662517)) (node (node (lf 96216999387271) (lf 126458467762266) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 133605361344659) (lf 3309861)) (node (lf 84122774184073) (lf 101167352135846) (lf 14832738461) (lf 3490145)) (node (lf 2214846489) (lf 1441222253529661472) (lf 136904835670185) (lf 95667712540696))) (node (node (node (lf 110511187435657) (lf 128654538260526) (lf 110511187435657) (lf 110511187435657)) (lf 58827831894059) (lf 44535523139599) (lf 136905574121656)) (node (node (lf 5570207763) (lf 1966181) (lf 5570207763) (lf 5570207763)) (lf 32439284424723) (lf 14094483606) (lf 3359031)) (node (lf 50031738724379) (lf 101717107974297) (lf 123709890896033) (lf 3342701)) (node (lf 123705863938193) (lf 12027628456416746422278) (lf 1639370194458083372) (lf 10940022812))) (node (node (node (lf 11476787339) (lf 12482797626) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 53331750363153) (lf 1056865)) (node (lf 14161436819) (lf 6863008549520194945170) (lf 12765570287955624935450) (lf 3506497)) (node (lf 981870491076804746) (lf 1414163272302936090) (lf 1876195) (lf 3219847)) (node (lf 1417379) (lf 15638012103) (lf 1892559) (lf 1335326))) (node (node (node (lf 918828892453707914) (lf 15704342595) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 132506252353681) (lf 3490065)) (node (lf 30238650343447) (lf 12416622741) (lf 12839352759550854397980) (lf 3490127)) (node (lf 8117288054694580748428) (lf 4094074909) (lf 128108608413863) (lf 102264245534736)) (node (lf 56628540137479) (lf 129207314784459) (lf 134706483585203) (lf 11678277678))))) (node (node (node (node (node (lf 1138823) (lf 548899) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 129207314768011) (lf 133605831098546)) (node (node (lf 43432789811215) (lf 123159127523406) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417126) (lf 63227623530515) (lf 3490077)) (node (lf 10268893331) (lf 31339772796967) (lf 14832853205) (lf 3342675)) (node (lf 18144022454287) (lf 103916399599773) (lf 1908841) (lf 9664503824))) (node (node (node (lf 13355786375) (lf 16643981347) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 15906480331) (lf 66528306077785)) (node (node (lf 927837190414786694) (lf 15033213024) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833297) (lf 7852466261) (lf 3309867)) (node (lf 720660063086346376) (lf 3825655861) (lf 6376087631) (lf 3457383)) (node (lf 18143888220177) (lf 811075) (lf 1630362445917470794) (lf 119856968712216))) (node (node (node (lf 1138699) (lf 12214362166) (lf 1138699) (lf 1138699)) (lf 90068884532266470469812234) (lf 114912858300615) (lf 16443482301)) (node (node (lf 5570256915) (lf 16644874360) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 66526963769429) (lf 3522871)) (node (lf 50031738740763) (lf 136901614280857) (lf 123709823778976) (lf 3473779)) (node (lf 319523) (lf 15503843527) (lf 16175177901) (lf 113260167282716))) (node (node (node (lf 7453250302387237781643) (lf 15369453626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 132505178595529) (lf 3260675)) (node (lf 10182981059645284720658) (lf 4094074931) (lf 120410684874907) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 102816351084699) (lf 57731273482311) (lf 3441023)) (node (lf 1482925) (lf 1044949476249747592) (lf 16175177937) (lf 13825064990)))) (node (node (node (node (lf 1335435) (lf 14630469667) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 1053962173263995018) (lf 66528305913909)) (node (node (lf 43433863536651) (lf 128656685744206) (lf 43433863536651) (lf 43433863536651)) (lf 11879702699) (lf 14698586323) (lf 3440927)) (node (lf 12282159251) (lf 1396146674501828630) (lf 14832853149) (lf 3473755)) (node (lf 10551960966121102950414) (lf 12684992669) (lf 13282196222757233557544) (lf 16107307024))) (node (node (node (lf 11208417415) (lf 11677491246) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 14027432077) (lf 13872528070710125199416)) (node (node (lf 6493974569610265067656) (lf 16107962464) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080961229026328720) (lf 16443416787) (lf 3457327)) (node (lf 828750302635262088) (lf 8120639543) (lf 53332555800657) (lf 3309929)) (node (lf 6509830173) (lf 1745101) (lf 15906726059) (lf 126454038577176))) (node (node (node (lf 2885902347) (lf 12214640694) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 936862535504150670) (lf 16376365244)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 133602945179827) (lf 66526963769369) (lf 3522875)) (node (lf 120407060603027) (lf 1531963) (lf 1053968771944571042) (lf 3309941)) (node (lf 1368227) (lf 1646665) (lf 1974507) (lf 15369207836))) (node (node (node (lf 95118293049483) (lf 133053390143546) (lf 95118293049483) (lf 95118293049483)) (lf 15906218155) (lf 132505178595473) (lf 3350935)) (node (lf 117108525703317) (lf 7852204085) (lf 120410617757850) (lf 3211591)) (node (lf 121506840682651) (lf 846779546229620890) (lf 1612345848116297766) (lf 83572547584016)) (node (lf 1368103) (lf 58829979639883) (lf 1990771) (lf 1875998)))) (node (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 7315497035) (lf 136905641320661)) (node (node (lf 43433863667727) (lf 123159932829786) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 16309248211) (lf 3178789)) (node (lf 48932092846101) (lf 101717107859607) (lf 123709890863261) (lf 3318163)) (node (lf 2214846493) (lf 1441184869865881632) (lf 136905372803273) (lf 10200793112))) (node (node (node (lf 110510650499207) (lf 11677769774) (lf 110510650499207) (lf 110510650499207)) (lf 32438747504683) (lf 8707854109071898132620) (lf 16712106216)) (node (node (lf 7674638256168252850312) (lf 15436914790) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610018867) (lf 1098999269653364884) (lf 3195187)) (node (lf 32437673631771) (lf 3825541145) (lf 106390194929471084095537184) (lf 3506539)) (node (lf 6509830161) (lf 1630279) (lf 1062978719843958954) (lf 136349643374616))) (node (node (node (lf 11476770955) (lf 16107618358) (lf 11476770955) (lf 11476770955)) (lf 8633859947400709554314) (lf 53331750412361) (lf 25636634718)) (node (node (lf 14161207443) (lf 16242311282) (lf 14161207443) (lf 14161207443)) (lf 133603213631667) (lf 50033349713947) (lf 3408193)) (node (lf 120409073868947) (lf 32439015923739) (lf 860261) (lf 3424633)) (node (lf 434221) (lf 5973352521) (lf 1925351) (lf 133051376877596))) (node (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 132506252353737) (lf 3547567)) (node (lf 17044108140563) (lf 12148170901) (lf 53332555816989) (lf 3359055)) (node (lf 121506572181645) (lf 4094124077) (lf 128108608643271) (lf 10939924496)) (node (lf 30239724199943) (lf 99740291233316286277107722) (lf 1666395641519685682) (lf 16241279006)))) (node (node (node (node (lf 4764917767) (lf 1966115) (lf 4764917767) (lf 4764917767)) (lf 7046897705) (lf 7315628109) (lf 16712114389)) (node (node (lf 113809185431687) (lf 128657491050586) (lf 113809185431687) (lf 113809185431687)) (lf 3288670225) (lf 1089990970819895442) (lf 3326245)) (node (lf 101715094462613) (lf 101167352135830) (lf 8265136760400524181660) (lf 3514795)) (node (lf 53328528793625) (lf 1441222253261226016) (lf 8855486620552901755048) (lf 100065759117336))) (node (node (node (lf 110512261177481) (lf 16107552814) (lf 110512261177481) (lf 110512261177481)) (lf 58827026554891) (lf 12322848423588720623686) (lf 16712007864)) (node (node (lf 1812127763) (lf 1966309) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 1720470) (lf 3408183)) (node (lf 32437673615379) (lf 136901614297269) (lf 15101296848) (lf 3285391)) (node (lf 123705863905425) (lf 12027736542807803314182) (lf 16175177963) (lf 95667980976156))) (node (node (node (lf 13624270987) (lf 113262180548666) (lf 13624270987) (lf 13624270987)) (lf 7315234859) (lf 12396644407632368042000) (lf 3162371)) (node (lf 7748434236364146507923) (lf 8929043885775664726162) (lf 12765570287405265141786) (lf 3522881)) (node (lf 981886983818403986) (lf 1414162721943142426) (lf 1908965) (lf 3416479)) (node (lf 1482915) (lf 13490512009) (lf 1892527) (lf 11677319198))) (node (node (node (lf 1171471) (lf 1966147) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 8265082710607389065360) (lf 3277077)) (node (lf 30238650327059) (lf 16443187381) (lf 123709890978005) (lf 3539279)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 15504007335) (lf 9664225296)) (node (lf 88858040197222780681601030) (lf 120410282221707) (lf 133605898215603) (lf 12214255651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15b246ec4970975 0x12fa46fc3a1074e 0x15ba470c31f0bfa 0x1a2a471c1c7039a) (w 0x239636a868b8ec6 0x1b52473c4cf0f5d 0x133c3d948e98ec6 0x62a475c8d9115e)) (q (w 0x14840d288ed828e 0x23be45287f910e2 0x22aa36fc6770dbd 0x1b72473c8cf11ce) (w 0x23c6349839f0cea 0x1d5a479c13106d5 0x23d636c87578eb2 0x1aa247bc14710c5))) (q (q (w 0x1a2c38c48f98ec6 0x19e43b0865691f7 0x23fe3b1875491fb 0x1c64480c7630ec1) (w 0x241629d89038cae 0x1a72364c7630d91 0x241e0ec86eb0e2e 0x19cc39349098752)) (q (w 0xc7a486c5731217 0x24043aa490f8446 0x244647486a89203 0x13a247fc8ff0d79) (w 0x11a41da4913892e 0x364303446988c6 0x1a5633b8694922b 0xa1a33ec71f0cf9)))) (q (q (q (w 0x13dc3ea491783f2 0x1dac32b49199142 0x246e34986750ed7 0x247635787410d21) (w 0xc8a48fc3790fa9 0x130a490c57303de 0x51c0c649238216 0x215a493c1a5124b)) (q (w 0xa22494c8cb040e 0x6843c2492b847a 0xb6c009492d834a 0x1d6c35a492f83a6) (w 0x76416386970d6b 0x24ce197830c9263 0x63249ac3db0985 0xdcc4794937923a))) (q (q (w 0x1a441cd818d11e7 0x1abc33c86730daa 0xbcc16e46798d52 0x9ac137864c8d53) (w 0x24ee36486d49273 0x63a49ec6150c09 0x18da49fc39d11ca 0xe2c1b549418b2e)) (q (w 0x1c7638f871c9287 0x1bea4a2c5390dba 0x25263b489478e82 0x1faa4a5c4770a89) (w 0x19743d4494d8cba 0x1bf638f86fc929f 0x14e24a8c6710d81 0x1d8c384495391f6))))) (q (q (q (q (w 0x1b3633a86cc8e13 0x1c424aac75f0d95 0xe2c43146cd8d9a 0x256632e886292af) (w 0x4a4adc65d112d 0x25141ce48119022 0x205640a8012928b 0x1a6a402c8050025)) (q (w 0x39c0ec867f0e7e 0x19fe3b3865681cf 0x14441da46718ce2 0x13b24aec5150ecf) (w 0x1aba4afc50b07f2 0x1b6c14589618ce6 0x158c1c8864c8db7 0x258e0f481eb0ac2))) (q (q (w 0x57a4b2c3250621 0xed20afc161001a 0x1d8c35e416188c2 0x23fe47f83108d7b) (w 0x1b124b3c6bd0da9 0x1b1634983110cea 0x25a62b085630c95 0x4a4b5c9510d1d)) (q (w 0x1d043b448019002 0xa2c357c6570d5e 0x1ac633b86b092db 0x1a4a4b7c50b0769) (w 0xcbc45946758cea 0x19a435c4693909a 0xea2334c69b0592 0x158c32649718dc6)))) (q (q (q (w 0x19bc34f49738ac2 0xbb4483466f83b2 0x185431d469f8752 0x25d62b18602920f) (w 0xc8a4bbc499097d 0x180a4bcc1cf03a6 0x1d8c37b497b8c2a 0x25723b1c7190def)) (q (w 0x1d7c385497d88ee 0x1fbc4be87f492ff 0x260632d87f892fb 0x25741da84710a7d) (w 0x18ec31f861f0b2e 0x261630a86369307 0x110c4c3c9470d21 0x1fac32c87f89313))) (q (q (w 0x197432d88b29317 0x20c429587de931b 0x264620184e8931f 0x195c1ce88e90ec1) (w 0x1f5c1bc886e8ec3 0x23c6478818e91d3 0x4a3fec7fd0025 0x2034009497992f2)) (q (w 0x264e2a587f2901b 0x152c45649958fee 0xbde17b80f2932f 0x26663e58139112d) (w 0x266e2ae85630c01 0x8424cec493097d 0x4dc3e84211839e 0x63a4cfc8690fe2)))))) (q (q (q (q (q (w 0x158c31c49a19236 0xa741cf49a38abe 0x1d163ac8744934b 0x269e02b805d015d) (w 0xf9a155c2290555 0x1d5431949a98462 0xbcc17d836a9357 0x26be36a839a935b)) (q (w 0x1a5c4d8c75b0cbd 0x8fc4d9c1d9000a 0x182c31849b58472 0x1d0e3af8742936f) (w 0x23524dcc23d0519 0x24441ce49bb865e 0x197c00249bd8512 0x1d7c355465f8cc2))) (q (q (w 0xcbc3db46618d96 0x24ec1ae46cb865a 0x8f442149bf8736 0xcbc41549c190e2) (w 0x19de33b86ce9387 0x1542367c1f90ae5 0x1b0a2a8c1d50aba 0xcbc1cf46738ce6)) (q (w 0x148c29287e6938b 0x221c29587ea938f 0x182432549c7938e 0x272e1b9864e9393) (w 0x16fc32549cd8c12 0x25be283896e939f 0x126427749d189d2 0x259c18749d382ae)))) (q (q (q (w 0x17cc2dc89c892cf 0x1fac042878493ab 0x27660ab84ea93af 0x192a4edc7410e69) (w 0x1c9a4eec6510602 0xc0431146738ce6 0xd6a393c6510c96 0x8f42d549df857e)) (q (w 0x1cce3af873293c3 0x152c2d649e38d7e 0x279e2dc865093cb 0x19424f4c67706b1) (w 0x1d6c38149eb8966 0x1d6c37947038dc6 0x27b6235853e8de7 0x20fc4f7c29d0f1d))) (q (q (w 0x27ce1e084c293e3 0x1c924fac49709dd 0x243c10847258eb2 0x140628083b48eb3) (w 0x130a47fc8ff0c5d 0x9c41c8490f8066 0x27e61e484c493ef 0x130c21183db0769)) (q (w 0xacc19149fb8a7e 0x27fe0f0834c93fb 0x1402500c4ad0769 0x78415744ff89fe) (w 0xacc1b842af8562 0x111e22384ba8563 0x18da280c9d50b4d 0x18fa501c5870c12))))) (q (q (q (q (w 0xd2a502c3250b0e 0x8c42cf4a0785e6 0x16aa504c6370c76 0x11940b04a0b93b6) (w 0x28363ac832282c3 0x1b8a3cdc79b0025 0x1b8e1d480051362 0x26c62ef85db0a9d)) (q (w 0xad615a82bd1365 0x283e25f84ad0a81 0xed20edc1db0025 0x15243014a1188ee) (w 0x285616b83229427 0xdc250bc3250639 0xa5c2f64a1985ae 0x28762ce86369437))) (q (q (w 0xed22a7c55d0a9d 0x13aa01fc1e5007e 0x125c25f4a1f892e 0x142c1fe84ec9443) (w 0x289625986009447 0x18ea513c5030c9d 0x1dea514c6370462 0x762515c82b010a)) (q (w 0x10cc05946698cd2 0x23ec29b4a2d8856 0x10942754a2f8316 0xb5c3034a3189de) (w 0x28d63af868c9467 0x240632b89010c61 0x1d9251bc9030a6d 0x195c26c8a3992fe)))) (q (q (q (w 0xfac1f886e29477 0x28f613b864a87e3 0x13ac27480630819 0xc3c4b5818e947f) (w 0xbe42fe86229483 0x15040de84809487 0x29161d783ad0a7e 0x291e2d683570bf1)) (q (w 0x2842385ca350e15 0x4e426e4a1188e2 0x1d043874a3587de 0xfbc2d684d90e6a) (w 0xbe418083688e6b 0x23ee47d853a9493 0x1e52525c1370315 0x112526c76f032a))) (q (q (w 0x8605c80b50042 0x1c442f9871f0e91 0x19b436986f48e93 0x180a527c00507ea) (w 0x19c43604a5185ae 0x246c0c54671861e 0x246e1b9836c8d83 0x286247dc8fb0315)) (q (w 0x115c29d4a5384a6 0x295e0cf879c94ab 0x1efa3b2c7650cad 0x296e27b8a598716) (w 0x297610283410641 0x1e72376c6ed0751 0x4343ce4a5f8252 0x298e228853e94c3))))))) (q (q (q (q (q (q (w 0x10fa532c5eb0c6d 0x19dc3b64a6788a2 0x29ae32b835f14d3 0x1764536c3cd0975) (w 0x1b1e37086c694df 0x29c625d8031097d 0x29ba539c1b5146d 0x29b2537c5d714e2)) (q (w 0xd0c31f4a6d94e2 0xc7c017821094eb 0x12441da4a77863a 0x29be53788390b82) (w 0x29e6218842d0a7d 0x1d3a53dca650a7d 0xea430886eb0e2e 0x29fe06b831e94fb))) (q (q (w 0x18da373c6e70751 0x18543254a818b22 0x295e52b87de9507 0x2c2542c14706bd) (w 0x89c2cf4a87806a 0x2a2e0a384dc9513 0x192a375c6eb0751 0x8642c74a8d89e2)) (q (w 0x1e72547c56d0ae6 0x2a4626784bf020e 0x20b2549c1a50fbd 0x29660a3813914b2) (w 0x1c42381c7030751 0x56427747118e3e 0x29a65348656952b 0xd6a25bc0ef096d)))) (q (q (q (w 0xcec5304a6994d2 0x14443254a619386 0x14e254cc61b152f 0x28e426d49039206) (w 0x2a6e09e8a398cae 0x268254ec3c70975 0x252432b4a9f810e 0x2a86043818c9293)) (q (w 0x130c37d83b70885 0x26843b480f50e82 0x1bee3ef80870cae 0x114423987790322) (w 0x6323a0c53f0a82 0x20fa4c4c0871312 0x33c17b4aa38b9e 0xbde0ea854e819f))) (q (q (w 0x83a170c1d305c1 0x158c311420f839e 0x154e0ea85528a9f 0x95216fc1d305bd) (w 0x74412b425583a2 0xb760e982dc84af 0x167a2e6c5610b99 0x157c2d0459f8abe)) (q (w 0x188e0e986a88b43 0x290a354c1d51361 0x72412249b18ac6 0x16362ab858c848b) (w 0xefa308c55b0c21 0xe8c1fb43bf8742 0xfd61d183f487ef 0x163a123c1c9048d))))) (q (q (q (q (w 0x156c309458f8aae 0xb260e582c88c27 0xb12163c1cb058d 0x71c0ff42c58396) (w 0x16f62ac85bc83ff 0x1232245c3a50915 0x724121448d874a 0x8060e382008487)) (q (w 0x15321dec3a10779 0x41c4ce454d839a 0x23b629488ec9487 0x249a52ec10914b9) (w 0x72c49849278a4a 0x29162898a449263 0x26d2527c3a3149d 0xe8c1f849b58392))) (q (q (w 0x23ee29288fa87e3 0x260a4c4c52b1311 0x19ac00249839346 0x19b633680048cd7) (w 0x12331c6630009 0x199c00246658cca 0x199e34b81d8800b 0x76234bc69903b1)) (q (w 0x1a740ec46998d36 0x1a6e37283a883b3 0x195a1d4c6e90751 0x1da432b469d8eda) (w 0x1a163af86848caf 0x1a22343c71f0d0d 0x1d6c35146898dc2 0x1ade3ae86b68d47)))) (q (q (q (w 0x1a5a331c75d0cc5 0x1d7434d46978eba 0x1b863a9872c8d37 0x1b9a332c7530cc9) (w 0x1cfc00246e58ea6 0x1a6639f8698800b 0x19aa1d4c73f0751 0x1c5c375466b8e2e)) (q (w 0x19b6369866c8dcf 0x4a0e7c1cf0025 0x75400941df83be 0x7460e8801283ab) (w 0x4a0e9c1d30025 0x202400941dd83ba 0x1ba63ee80128da7 0x4a375c8190025))) (q (q (w 0x20840094717904a 0x1cb63de80128e3f 0x4a39fc8290025 0x1ddc0094753903a) (w 0x2e00581ec8027 0x7b2007c00f03d9 0xe9c2a640118022 0x15742a941ed8aaa)) (q (w 0x154e2ae86a88a9b 0x14fa354c4af1361 0x25fc37c475b884a 0x1d7e18a86228ebb) (w 0x18023b4c0d5097d 0x186c551876d85ee 0xed42488839076a 0x9410847779072)))))) (q (q (q (q (q (w 0x3c00581d2804b 0x1f761bc839a8f7b 0x25fc3b248098676 0x20761f78a3a9033) (w 0x178a410c95d0a7d 0x2422412c47108c2 0x95a414c5890b16 0x35c50649b180c2)) (q (w 0x20e44104a3b8012 0x2a8c3bb8825154b 0xdac13582568eef 0x3406d882586e2) (w 0x2aa647e86d4954f 0x1aea555c65b1085 0x7bc19046bb8cd6 0x2abe238883e955b))) (q (q (w 0x181a512c4ad1449 0x632558c603095e 0x1f7a559c445130e 0x9dc2e64ab5831a) (w 0x2a5e54b8ab78c9e 0x20fa30bc6171501 0x15242d34ab98ba2 0x25264a484409577)) (q (w 0x11cc55ec1bd0a85 0x2aa41cf4abf8a2e 0x1c1e33687069583 0x3c008800b0ff9) (w 0x284e1598a129587 0xc72562c7330b4d 0xf2c2624ac78442 0x186c5518a969593)))) (q (q (q (w 0x174441c83b50a22 0x2abc55247778eee 0x12241f847778eee 0x2abe554839a954b) (w 0xe6a565c9470889 0x20e43b34acd91ca 0x1efc25a817e8ecf 0x4c452c81390c9e)) (q (w 0x2b460c587de959f 0xc94530833b14bd 0x2b4e07a84c294bf 0x1cba56ac6090be5) (w 0x1d0c2f9472f8dce 0x29b4257864a95af 0x14fc4f685d10bce 0x1a5c395858c95b3))) (q (q (w 0x2b762e8883a95b7 0x1d9c41c8ad90769 0x34c3fe4767907e 0x1f7a56cc4bf14e2) (w 0x18c56c4adf8d82 0x123c56cc4e909d6 0x2b8e1bc8aae95c3 0x187c55bcab70c95)) (q (w 0x2b9e09884ec95cb 0x12fa574c61f0c95 0x37451d4aeb8906 0x2bb621687269477) (w 0x153a577c3010ca1 0x1d143864af18602 0x1d263a484d895e7 0x20e428a8aed0a85))))) (q (q (q (q (w 0x1dde3b383af0eee 0x2bb63258af10ca1 0x12ea578c6ef077d 0x2bde1db8af58906) (w 0x2be62d3825f0b79 0x23844e14afb8b5a 0xc942e28a8d14c2 0x18042dc8aba91c3)) (q (w 0xed430d8491151a 0x12fa4e1c83911c2 0x270c26c848314c2 0x1d94480897f0e66) (w 0x20e456149c387de 0x1c0e381848c9577 0x20f24e1c9c31081 0x210c4e18ac38b9e))) (q (q (w 0x12442e8876c9387 0x2a344e785c5076a 0x13623b6c83909e2 0x20f42418afd87de) (w 0x1d942e7897f14da 0x1db4580c5d115ff 0x20fc4e186091062 0x1db642088331062)) (q (w 0x270e2788a5b0ca1 0x24021dfc01b077d 0x2bb44e484b514be 0x152c56e49c9951a) (w 0x296e1f785b90b4e 0x13c442185ef1391 0x16fc52d883c9393 0x1d9439989c914b7)))) (q (q (q (w 0x16324e4c831107e 0x17c4480862d043e 0x2bec33f87570a96 0x1a6c372872b0e76) (w 0x1ccc1f7881d090a 0x115c2298ac30eca 0x20dc3b5871d0a6a 0x210c41f85f1905e)) (q (w 0x1db441888351392 0x297c1cd476d9066 0x2bb432884b506e6 0x27262788843151a) (w 0x110421f854b077d 0x16fc41e83ef0b4e 0x1bf44e485b9107e 0x1d943b586df0e66))) (q (q (w 0x1a6c37785ef0d3a 0x20dc27a85310a5e 0x210c26384cb105e 0x146c28e83b49393) (w 0x1efa56ec65114bf 0x2b3e51a8acf0a36 0x2bee4188b01107d 0x4e452c8add0f7d)) (q (w 0x296626e87df1072 0x20cc41889c915f5 0x14e40c387de9393 0x1bf438e84dd0882) (w 0xfbc3b2876b12fe 0x20f41f78a58830f 0x2b3c26e4a598bae 0x1f7c2d387370e22)))))))) (q (q (q (q (q (q (q (w 0x186c24886010a92 0x171441e83b507de 0x29be41c85b914de 0x1d944bf8a5915fd) (w 0x20cc41f883114de 0x12da52cc9c91082 0xe6a25bc61b0922 0x1714328837311c2)) (q (w 0x12dc1da8aa909e2 0x14c427b87bf107e 0x27244208a5909e2 0x20e43b684cf0f3a) (w 0x12de4198843106a 0x137a3b6c66f0e79 0x1bbc1df48e1948e 0x14bc34d8441087e))) (q (q (w 0x295c1cd43bf8996 0x272619d89008d37 0x127a52bc1b50735 0x296626184bb01ae) (w 0x2a8c41e4a6f8786 0x1114049866c959f 0x12ec3ef83b7028a 0x137437e87fb105e)) (q (w 0x120c3b5871107de 0x114c376881d0912 0x132c2638acf030e 0x17c4421882f106e) (w 0x29622f8c83f1086 0x12bc5364acf87ba 0x1744393864b075a 0x17bc21c883914b6)))) (q (q (q (w 0x17c427887650e66 0x1c1424645f1907e 0x13741d487df0282 0x1d940c3897f08a6) (w 0x20bc41b83ef103a 0x20fc26584c71586 0xe7a0c3c8430be2 0x2a4c51b448d852e)) (q (w 0x2b7a0c3c1870e0b 0x1f7a269c4d30186 0x19b426984df0282 0x10fc22083bb0096) (w 0x1ccc37e85ab077e 0xfbc3b2876b12fe 0x16e441f85bf107a 0x1bb429785310ff6))) (q (q (w 0x13d441788370996 0x52416343bf89e6 0x76412d835d06b2 0xe6c1ce8335065e) (w 0x84c34e86df0cee 0xe3c1c6882d1576 0xefc32889c306e6 0x13dc3df84f10ff6)) (q (w 0x1ae437385f10a62 0x20dc42184cb0752 0x61c27984f5105e 0x18cc1778610858f) (w 0x186c248860085df 0xbbe177862c877f 0x240430882f10735 0x4b2269c69d0dbe))))) (q (q (q (q (w 0xcec3ce81b9007a 0x134c52dc32514c2 0x10fc22c85330ef2 0xea43a682ef0ace) (w 0x169c1df83b5079e 0x171441e82f707de 0x20dc41c85b90b7e 0x13cc27a8841105e)) (q (w 0x19fc3ab84f70f7e 0x1dac37e87650e66 0x296c3bc42ef9076 0x210c0c881b7096e) (w 0x114450d43a98a5a 0xea429d839d096f 0x1824480862d0b0e 0xbbc3288a8d06e6))) (q (q (w 0x1dac36f87570e3a 0x20fc55c869d0cfe 0x13c426888430872 0x17c40c384f70f7e) (w 0x4342614187858e 0xbbe30e8602858f 0xebc1d4c5cf147d 0xce40ec44d395da)) (q (w 0xe741cf82e306fe 0x20dc14b82a91576 0x109c20645f18ff6 0x286e22b86e68c3b) (w 0x134c32584af15d9 0x1de415385f089a7 0x1b9438a84fc8be3 0x1c56241860089fb)))) (q (q (q (w 0x17d42f980c90915 0x296e21480b08917 0x6bc29d843d1569 0xfb427684fd0262) (w 0x17cc2d3860b07d2 0xf3c2e8883b0a96 0x28fc241848f076a 0x16e42df85c5107a)) (q (w 0x20bc41b883909a6 0x1a5427888430872 0x1ccc33f87450d3a 0x20cc3b5871d0eca) (w 0x134e41f85ef030e 0x210424b84f115b1 0x134e0c384d31066 0x2b42530c1111591))) (q (q (w 0x2ae441d4a8d81ea 0x2ad61db84c29527 0x4c43138a8d0ada 0xfa424184ed0be6) (w 0x16e42e285a7147e 0x17bc4218ae115da 0x169a546c83d0a96 0x20ca20fc41f082a)) (q (w 0x1c9434e8695151a 0x1d94399867f0e8a 0x10e45498aa3107e 0x134c298818709e2) (w 0x2a3624b8ad889a7 0x13c454684d31081 0x1cea269c1871066 0x19bc39846e18dc2)))))) (q (q (q (q (q (w 0x2b0e1e184ba9527 0x1c1a269c4d30e09 0x17cc2fa848b0192 0x15cc023862703fa) (w 0xedc3fe882b0ada 0x12fc25d8a71021a 0x131c3fd882f1522 0x169a245c4cf0f3a)) (q (w 0x1bb433383ed0b76 0x7d4023866d0cbe 0x42c41587fd0582 0xedc1dd84c3021a) (w 0x189c306856d0ade 0x120c24c85f30bf2 0x1fec41788370916 0x1e7441984c70996))) (q (q (w 0x174441d854b099e 0x1d9439287450e66 0x21042e7883d0cfe 0x122e0c3884309a6) (w 0x1b7c2f6866b0be1 0x190c09980870126 0x180436089a10d3a 0x173c02382f70332)) (q (w 0x1ff43ef83c30f7e 0x143c07a83db07ba 0x12fc25d8a7112de 0x122c24b8a8d1522) (w 0x20cc3fd882f1072 0x20fc42184d3030e 0x56420384ec830f 0x134e067812a8917)))) (q (q (q (w 0x16ee32785fd06d5 0x130a2f8c15506d5 0xbd416f43cb8796 0x1c161b8836d0c4f) (w 0x62a383c3c50985 0xacc18747fd92a6 0x2a36032836c92a7 0xdb2548c06306e1)) (q (w 0x2b461298ac982a2 0x2a9a56cc6d5073d 0x11c43b34aa781ba 0x296256ec53f08ee) (w 0x1dda56fc3ad07b6 0xeb453747779296 0x2bee07a8aea94df 0x13b257fc4830bed))) (q (q (w 0x1ddc41a4b0187d2 0xc723bbc83f030e 0x32c0794b0385ae 0xe6a065c12d025e) (w 0x20d24e6c901139a 0x2b7641f818715ba 0x4e43608afb09b5 0x6443b2897f0fbe)) (q (w 0x20cc28c87bf09e2 0x20d43bb8add0a06 0xc941cd4187830e 0x143428483b48eef) (w 0x2b762e2864a8a13 0x13b424183e90a01 0xbcc170450189d6 0xc8a582c3230642))))) (q (q (q (q (w 0x12342f64b07921e 0x18dc31f8643064a 0x14e4228883f0b2e 0x1dac38e818709e2) (w 0x952246c69d0dbe 0x4441e5425580c2 0x2c2e17d8aba9613 0x143c3df81990919)) (q (w 0x15f4190448d92de 0x15f6086863f0986 0x15b23dfc14f09d5 0x120c1db85f31406) (w 0x1b0407a84bf0986 0x1c940c385010262 0x1d94399867f0e8a 0x174441d81a50a96))) (q (q (w 0x88c18b820e9407 0x83e2618585005e 0x2a8c41e8a03107d 0x20d442088330fbe) (w 0x188419f86389407 0xf0c107863e961b 0x20e42468a02961f 0x12363ef88351066)) (q (w 0x280e2e183890ca1 0x2c4631083850c9d 0x170432883650b6d 0xb7a589c3fd1446) (w 0x2c561b4836d01b2 0x1de258bc5d70aa1 0x140c3a046fb8df6 0x1bea3a0c48d1066)))) (q (q (q (w 0x6443a0876708f2 0x140c29f84510a82 0x17ca246c48d1066 0xc8a37dc67f0e8a) (w 0x1de6087874185aa 0x194258cc33f0c75 0x2c762e18b1b871e 0x4b258fc59514e9)) (q (w 0xebc3b34b218076 0x164441f4767875a 0x12243364b23830e 0x1bb441688e10482) (w 0x20dc27a84f31386 0x16e42d687fb105e 0x2bd440e47fb8b4e 0xedc1dd83b90ff6))) (q (q (w 0x2c8c41d854b0ada 0x1c4439287450e66 0x21043b5867f0eca 0x1234551883d07de) (w 0x1a6a3fdc587106a 0xd4415f882b068a 0x18fc30483250bea 0x16e44e1882d0c6e)) (q (w 0x20ec2a585a70b5a 0x1b543a287331572 0x210447e867f0eca 0x1234551883d07de) (w 0x1a6e3fd8187106a 0xacc1ab83711059 0x8d431b86090bea 0x1ccc26e85ad0262))))))) (q (q (q (q (q (q (w 0x19fc3b287110e8a 0x2ae441d854b0ed6 0x21040c387fb0d36 0x1234551883d07de) (w 0x1fee1db8a588d37 0x25741db8a670a7d 0x1dac37e8a6f041e 0xfbc2a684d11072)) (q (w 0x18fc2468aa3107a 0x83e0c3869b1646 0x97c54786e10b79 0x169c2d683d90836) (w 0x1c94399843f0ada 0x1dac33f87650dfa 0x83c41d854b0ff6 0x20f41f7869b0ece))) (q (q (w 0x61c31288371546 0x83e420848d09a2 0x2c62246c4851549 0x1274303469b8c32) (w 0x1d9e15385ec8dc3 0x3f40c5482d8b92 0x10c421384e8906f 0x238621583b4884f)) (q (w 0x18124e1c2d706d5 0x2ba533c61905a6 0xe2c28f4a8f80ea 0x2a8e30a8a830c9a) (w 0x2072552c5c70c99 0x164441e82f70e2a 0x83c30a8637107e 0x17145414ab9830e)))) (q (q (q (w 0x12544b78b19876a 0x125455c8832892b 0x165c2e782f70c02 0x18dc41c883f0b22) (w 0x2ae60c3820f0c2a 0x2a0c32782771615 0x28a431d8ab909e2 0x61e0c3820f0c2a)) (q (w 0x2422107c2d714ed 0x1a5c3594ab9842a 0x187c50442a18542 0x174c41f46b3875a) (w 0x61e0c388311617 0xfd64b886f307e9 0xed2379cae50769 0x13b2572c96f15d2))) (q (q (w 0x17045764ae98a12 0xf0452c4b23876a 0x1aa43294b25875a 0x3ae07580de8ca7) (w 0x15ba593c3ad0a3d 0x24c2594c58b03ea 0x2bac26d4b2b85ca 0x126c08784be965b)) (q (w 0xb5c3ac8a14965f 0x2cce24d84be9663 0xdc259ac2f505b9 0x10945004b3785b6) (w 0x2ce635c82c49403 0x16b259dc2b30bf1 0x12743df4b3d8482 0x2cfe30485f68f7f))))) (q (q (q (q (w 0x2d061d785c515d9 0x12ea5a1c3af0b99 0xdaa5a2c3c10936 0x41c0934b47925e) (w 0x1b36366835c9693 0x125c5a5c3c10975 0x2c8e4ae8b22969b 0x18ea5a7c5030a7d)) (q (w 0x197441a4b518c42 0x2d56321863696a7 0x187c28885eb0c95 0x1cda5abc8391422) (w 0x2d5c31b47378dfa 0x2d5e41c8a110c3e 0xa9c25f81210381 0x8a43a48abb0906))) (q (q (w 0x190c42085ed0a96 0xfbc30486150c42 0x165c41d883d0c6e 0x20fc2e885cf1306) (w 0x20e44ae84f10a8a 0x61c5a9853f0a32 0x61c55588331062 0x20f633b835c9077)) (q (w 0x2d4c41d8b57107d 0x20ee0c38aab030e 0x20ea555c65d030d 0x2d3c41a483b9616) (w 0x61e41d81870cba 0x284241acaab1069 0x20d4281883f15c2 0x61e0c3883b1072)))) (q (q (q (w 0x130a41ac13d09b5 0xe2c3e048398792 0x93c1b6483b89ee 0xbb405e80e69557) (w 0x86c13181170952 0xe740b4816709b6 0x1b7c34487090736 0x2f61bc87210e32)) (q (w 0x98c20e84a90d3d 0x39e0b481670436 0xdc208bc33b10b5 0x1840e8426384a2) (w 0x4fc0a1866c85db 0xa6414d86668953 0x145c28983b48d13 0xdd4199839a8a2f))) (q (q (w 0xa6414d81d88d3f 0xdb417a83708e43 0x4400788009577 0x14443284ae190a2) (w 0x2d4e0aa836c9617 0xdb2570c00b15c1 0x3244984b5784a2 0x13b406d84e89263)) (q (w 0x2b864288ae096b3 0x1daa5adc2db06d5 0x3340c24b5d8cba 0xf940104b5f8302) (w 0x1b825b0c0b90466 0x180a370c801125e 0xda230cc2d30c32 0x6325b1c36d01b2)))))) (q (q (q (q (q (w 0x1fd25b2c1390a52 0x27c2274b678ba6 0x25bc275409f8792 0x2dae0f7828a96d3) (w 0x18f25b6c5b90b51 0x1ac45b5463d8c12 0x2dbe17c82de96d7 0x15ca5b8cb67138d)) (q (w 0x1ac414446738ce6 0x271c2e988ae96e7 0x11fa4e3cb710a4a 0xc641b84b718846) (w 0x2dde06a81d296eb 0x13bc27684ad11c1 0x180417c82dc96f3 0x126c48a4b7b8c0e))) (q (q (w 0x2df624b8606922b 0x125c30082f90c0d 0x2e0612e89b296ff 0x125c5bf82dd0c0d) (w 0x2e0e127870496ff 0xd725c2c20b0641 0xb8418f46618cc2 0x2c1410881e30446)) (q (w 0x7ec0f989b2970f 0x1934218851e9713 0x152c2f94b8b8c9e 0xc4c11a82b0971b) (w 0x1d0c2fb42b1850e 0x2e463588286971f 0xa1a5c9c2bf0619 0x15544d949119222)))) (q (q (q (w 0xf742614b95874e 0x17442e782f6972f 0xbd417c864e9733 0x2e76044828a9737) (w 0x18ec51482fb0695 0x2e1c0158b04973f 0x2e86323836c8057 0x13b25d1c0dd097d)) (q (w 0x7e44554ba58a1e 0x15142898160974f 0x2eae2e586509753 0x227a4fec1ef13f9) (w 0x3840b34bad8a96 0x152c2fa40e18276 0x2ebe30a8a508277 0x1ef42e183890c99))) (q (q (w 0x18dc31182f30abe 0x180406e863b1452 0x1dca5d8c6150c06 0x1e025d9c089012e) (w 0x2ece5d987e7010a 0xa324c7c98f030d 0x25c4d046af8d5e 0x25b60fc896c976b)) (q (w 0x18025d3cba71099 0x4dc3e34bb7892e 0x1f525dcc85f0fce 0x2eee43687f5026e) (w 0x1a725dec1370f95 0x19ac35349e993d2 0x2c38b4bbf8486 0x20125e0c8c3001e))))) (q (q (q (q (w 0x2f0e433800f0016 0x12fa3aec75d0881 0x445e14bc581b6 0x138c256849e9787) (w 0x2c00786e8978f 0x2f263f780110fde 0x2c525e5c2fb06d1 0x27ac2a74bcd8712)) (q (w 0xe601c812693d7 0x13c45e7c49909d5 0x2f2e1798bca97a3 0x2f4e11482230529) (w 0x19325eac4591121 0x154c3014bd793d6 0x1f64267879497b3 0x229426787a697b7))) (q (q (w 0x2f7e37b844097bb 0x10325f0c3ef087d 0x1c3a5f1c4ef1462 0x2b2e26c83b71596) (w 0x19325f2c2090645 0x152c4294be78c2a 0x2fae134836c97d3 0x193432784310b99)) (q (w 0x12fc538811297db 0x11cc23c83b497df 0x1fac5858a1097e3 0x2382585c7ef0cba) (w 0xebc23f48e18966 0xa9c1548bc897e7 0x2fde01e812697eb 0x273a5a9c38b16a5)))) (q (q (q (w 0x17b2577c5bf15de 0x23843284bf98b2e 0x2bd426c48e18c9a 0xfbc22086f912fe) (w 0x173c3ef87f31766 0x11ec1ed84510baa 0x119c3f38477138e 0x1be62e3865109e2)) (q (w 0x6b44e3894d1205 0x143c3f587730f72 0x194427886f90fd2 0x11ec23b84510b8e) (w 0xa7411e89bc8df3 0x19743ef87f31766 0x1ee40d685d50b9e 0xdcc1c4838f0fc6))) (q (q (w 0x11dc3f584670df2 0x1fca0d6c47b0ee6 0x119e4de823d0b9e 0x1f8c1b987eb0cba) (w 0xe3c3dc81ab0712 0x23843b9829d1766 0x1be63f785c7035a 0x192c30f898108cd)) (q (w 0xa7437c895d1422 0xe243f183731766 0xe3c3dc87730356 0x1fbc2e381ad11c2) (w 0x149c1f7894888cf 0x119c2ea87de8df3 0x14e405e8a3688cf 0x119a05ec4f7027a))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c05e44678ba6 0x2f632e81af0fda 0xea24a4c06302b5 0x1fa4283864b095e) (w 0x271c3f583b5017a 0x119c23e846f08ea 0xe241c787e30f72 0x1fbc22881ad11c2)) (q (w 0xe1432640bd8b8e 0x104c55c41ad8c42 0x14e42b785a704c2 0x242c4ed839f0736) (w 0x195c26686df0e32 0x197451b869d11fa 0xc941a38797035e 0x1f6c30c863b132a))) (q (q (w 0x271c17187ed0fca 0x18dc2c387f30a5a 0x128454087f105ee 0x14b427884d10a3e) (w 0x26c44d643a982ca 0x119e2ea86391796 0x1ee41d4895d0fd5 0x165c4b78a5f0fd2)) (q (w 0x10c431087ef08ce 0x6b42df85b91622 0x119e32e8a728753 0x17b2268c52d138e) (w 0x18fc32188e18452 0x1fbc4ae897d143a 0x11444814a738b32 0x1e5c2f68b0b036a)))) (q (q (q (w 0x190c32383490452 0x13c42cc8a290c7e 0x2ae653987eb138e 0x17ca585ca110a7d) (w 0x26540fc857315ee 0x1f7c3f8890b0e86 0x17542e886570eca 0x1fac3efc65d0fee)) (q (w 0xd0c3f08b0b138e 0x18fc30486150c3e 0x166455c85cf1452 0xea63f783a91792) (w 0x28a430486150fbd 0x1f8429689c70b9e 0x28a23efc59914ea 0x29cc3f78b0b0c3e))) (q (q (w 0x18da3efc7df0fd6 0x29ec32a4a738c42 0xf5c3814ab992ba 0x14dc15f841d01c6) (w 0x3840b481670a72 0x1a1438e835b106a 0x1b5c36e86c90e12 0xde409e839b0daa)) (q (w 0x25bc52f87e90f72 0x19740da864f09e2 0x1f8455c89c70fd6 0xbec1a3833f0f2e) (w 0x1fb43f287ef064a 0x29cc31d85970c42 0x1f8c3ef8bc90c42 0xfbc3f440e18752))))) (q (q (q (q (w 0x59e4ca87f081c7 0xed20b4c3ef09b9 0x55427543a988f6 0x296400483cc883b) (w 0xe3432746c9893e 0x1f7e11e85a88daf 0x58a55cc49b0c0d 0xe3c32a4bfb80c6)) (q (w 0xcb45604bfd94be 0x195a5ffc1b50cba 0x1e5a486c54b121a 0x3741704c01899e) (w 0x301617c85fd1807 0x301e1d683af0901 0x12fa604c4830c0d 0xbe418e4c0b980a))) (q (q (w 0x12ec1ee8a6c85f3 0xc7406a82e0981b 0xf8c0214c0f8642 0x11ac23e8bb29823) (w 0x20de0c988369827 0x305625d83dd0c7d 0x24b43b981b70fd5 0x305e04b8848925b)) (q (w 0x3066376808b0cd9 0x10d403b83910ca1 0x2f1e06d8bc69837 0x20b2544c55f1511) (w 0x14a4545482d88ea 0x1ef600887bc9517 0x28d25f2c11117c9 0x14ac5504a358a4e)))) (q (q (q (w 0x249629489249543 0x2e525aec52516b9 0x197452b4b95839a 0x1c0e1d2870294af) (w 0xfd2359c3b30d65 0x7245df43f58746 0x2ff60f48bfc977f 0x2e2239ac5270e69)) (q (w 0x155c4144b89838e 0x1e603c8c1a9053 0x2960528007014d 0x2e0a053c50b1625) (w 0x149c40e4b13801a 0x1e62198078903b 0x17325c1c3790ec1 0x13942074c1b84de))) (q (q (w 0x219c5e14c1d80c6 0x307e1048b049787 0x56e003800902b5 0x15ba5e2c0d31789) (w 0x241084c218a96 0xf342614c2385c2 0x309e08781d0984b 0x612614c57f0c05)) (q (w 0x4343cb4c2b81da 0x3c008873e985b 0x16b2617c8c70016 0x12bc25f4c3187de) (w 0xf961f280449867 0xc7a61ac0d306d5 0x171c3284c37821a 0x171c4f58aa49873)))))) (q (q (q (q (q (w 0x83c1108b0293d7 0x3c00881d4841f 0x1ef261dc55d0016 0x440e74c3d8596) (w 0x1b42620c00f187f 0x177c17b46d18d32 0xdb4031815c9887 0x125c5384c4596c6)) (q (w 0x4d4099866c988f 0x312607d866c8267 0x30f2625c15509d9 0x31361b8836d070e) (w 0x5aa58bcb170b6d 0xb5c1b4406980d2 0x313e087831e82d7 0xb5c581802f063d))) (q (q (w 0x81461e831e98a3 0x2f1c25f402f805e 0x2f5c5a1854e98a7 0x315617f8b4397da) (w 0x17d2272c4e51889 0xf8431f416782ce 0x315e16a8c4e988b 0x31665a1827517ad)) (q (w 0x316e14a8319097d 0x30f262ec0d30dd1 0x317e18f8321040e 0x30ea630c2bf061d) (w 0xdaa631c33f0686 0x1bf42224c65870a 0x1944fa4c678ed6 0x19841444c6980c2)))) (q (q (q (w 0x31ae1a5863a8cc3 0x1eb400780110f35 0x193a636c7ad0016 0x2c3a94a3d947a) (w 0x31be45d8011001e 0x742638c24916c5 0x2032639c0110016 0x222c008800f0016)) (q (w 0x22340fc884898eb 0x31e609b87c898ef 0x1a3a63dc18d124a 0x1f4a63ec5f50e8a) (w 0xd641ad823d026e 0x31fe63d868d12aa 0x225a640c6150c71 0x31e2641c88707de))) (q (q (w 0x25742a04c79828e 0x1f7c4f1830c990b 0x278e15f854b03f2 0x163c20b84a50e5d) (w 0x17e42fa83d5043a 0xa1c2b785730b5a 0x25842a5823d13c6 0x1d0c36189db1216)) (q (w 0x7e415f830d0d7e 0x1b0e04488928d7f 0x1cbe422823d10a9 0x28da4f1c6591205) (w 0x22c43da8659099e 0x2c40a4c87938e 0x2412644c00f0022 0x51c3dc4c8b8cb2))))) (q (q (q (q (w 0x14a43f34c8d827a 0x4e43e14c8f8a4e 0x7e407e87ae9923 0x32564bf8a349927) (w 0x325e0cd819f0f09 0x322264cc00f0025 0x2c3754c899152 0x326e45b800f0022)) (q (w 0x1a725e0c0111781 0x7e44674b919722 0xf7446e4c9d90b6 0x32861ed88dc993f) (w 0x284a559c52b1565 0x18bc499856f0c12 0x284e3ab89510e4a 0x5aa177c2d305dd))) (q (q (w 0x6741cd4ca3849a 0xbc1904ca5865a 0x32a6310898c994f 0x23c2655c097110d) (w 0x18da656c29d010a 0x2322657c5630abe 0xa2c495885503f2 0x32ce11482ac9963)) (q (w 0x2b0265ac65b11b1 0xd2463a4ac1865e 0x176c12a4cb7868e 0x181212ac5b7014e) (w 0x16d412b4cb985ae 0x79c4ff4cbb8aa6 0x1b3636684dc93ff 0x295265ec33b14ad)))) (q (q (q (w 0x17bc6074a558996 0x33060638702997f 0x197a661c9db0b51 0x3d44d04cc58286) (w 0x20f641e869c998f 0x332629281a5155d 0x2fc2665c46d0a89 0x144e2a285410a26)) (q (w 0x136a666c1010cbd 0x1c2c51a4ccf8e06 0x14fa669caa119a3 0x13dc41a4cd582c2) (w 0x1296252861299af 0x193a309c60915fd 0xf542c74aff8c2a 0xc4a66cc56f0ae6))) (q (q (w 0x2e5266dc28d0312 0x331266ec1f703e2 0x337e3338cc5827e 0x14d2666c0ff1999) (w 0x8f44f445358996 0x259607a896493d3 0x2e72670c1610a89 0x11f42a24b9d83f2)) (q (w 0x17d425285f899c7 0x244045866a894b 0x8de11b828699cb 0x2af2673c61b0c9d) (w 0x15342c24abd88fa 0x24741444ce98bae 0xea623a83a8923b 0x2caa675c23d06b1))))))) (q (q (q (q (q (q (w 0x2cae1ae8359018a 0xfdc1dc8457087d 0x19321fbc6f50dda 0x184237ac2ff05f6) (w 0x129e3178633094e 0x16f2308c76d0b79 0x1cf42de476d882e 0x746624ced882e)) (q (w 0x25c146818d1342 0x195c4b0876b0cea 0x33c63988cd899df 0xbec18e4cf38cde) (w 0x25c4924cf585ea 0x33e6672872099ef 0x303a4f0c3ef13c1 0x6fc2a04cfb8406))) (q (q (w 0x198611e866099fb 0xb2267fc32f0f81 0xa744e242c98d76 0x27161278ac88d77) (w 0xb22564c66b0e41 0x1a72164c1cb018a 0x1b441c04b7396e6 0x4aa368c2e70703)) (q (w 0xc9c3334d018076 0x17fe2ff8bb09a07 0x34161da859d0c7d 0x1e3a683c0850ee1) (w 0x4e45174bd597aa 0x3426323863a945f 0x1e7a60bcc170fc1 0x63a08bc6cb022e)))) (q (q (q (w 0x3c6394d0b812e 0x18841a3863a98e7 0x44007815c9a1b 0xed42e286509a1f) (w 0x24460c4d1194be 0x2d9424484a30826 0xf5c34a84db09ba 0x240c34e8a3712fe)) (q (w 0x128e09c84f70eca 0x306615382a90f79 0x22e443e881b0945 0x28ba689c8d30fa6) (w 0x230c5e04a2f89ee 0x30e61c48c389783 0x34563c9832f0ef5 0x16ce03285b30c39))) (q (q (w 0x2d7230ec1cf0639 0x12d40794d178cea 0x2aa44d240cd819a 0x1f5409c88a09553) (w 0x346e32f87389a33 0x2d9268ec2ab0c7d 0x13e43764cd199a2 0x207443e44fb89f6)) (q (w 0x2aba68fc3a510ea 0x34863f087f9065e 0x2d925b5cb6b0641 0xc9431f4d238d2a) (w 0x349e0a386c09a4b 0x268434e80f516d5 0x221409e87c696d7 0x6341aa8b729a53))))) (q (q (q (q (w 0x155c3164b739a2e 0xddc0ec4d178ab6 0x34ae37383350672 0xe7c0f783250641) (w 0x164431f4d2d8516 0x34c633a8b649a5f 0x240c4bf841309b9 0x602699c4f50eca)) (q (w 0x240ae4d3580ea 0x30f46324d37800e 0x4464c4d39801e 0xdcc13d4c998016) (w 0x34f60a388449a77 0x34d269fc07702f9 0x2d7c5fd4d35871e 0x3b40924b5f886e))) (q (q (w 0x18760e9861c97f7 0x23526a0c2250641 0x19745b949c19382 0x166431f4b73834a) (w 0x2b226a2c3491a87 0x24ca564c8bd10fe 0x328a6a3c38105ce 0xd045904d498712)) (q (w 0x352e34081029643 0x35362e1838f17cd 0xb3e19e82cf186d 0x33ba6a7c0ed0251) (w 0x19d4344818d06aa 0x69432e8b5d16e6 0x2aca5b9c375012e 0x2c2677c3a10746)))) (q (q (q (w 0x1c0422f4d5180d6 0x1c065af818088bf 0x52a5afc2bf14d1 0x1dc20a5c6650d06) (w 0x15ca0dbc1af036e 0x41437446838a92 0x14d622b8534820b 0x123626e848d09b5)) (q (w 0x19aa4f3c9e70b55 0x33fc3ec4d538096 0x2124197889499ff 0x2b841978c2e9aab) (w 0x2c008872c95c3 0x165431c472d801e 0xe345e145958692 0x4438f4d57871e))) (q (q (w 0x1f1a6acc00f0016 0x6bc5c14d5b835e 0x21fc4844b838cba 0x926aec81f117a) (w 0x3743114025844a 0x4b26afc6010c06 0x16741da4d419a82 0x34163598d049ac3)) (q (w 0x2a126b1c3890f79 0x13dc51a4a85847a 0x359e1348c729acb 0x35a64358d650f85) (w 0x1c4a6b5c1f91841 0x348e6b281991a46 0xc043014d65812e 0x21b411e88d09adb)))))) (q (q (q (q (q (w 0x4342698c369adf 0x217c04b87e289a7 0x35ce0cc8a4a9ae3 0x35d60d281b50f2d) (w 0x1e9c3d08cf70f2d 0x2c4084d778f4a 0x35626bcc011001e 0x133c44a4d59917e)) (q (w 0x33dc4504d7b8f4a 0x226c6bc4d7d90da 0x35fe26788709af3 0x32626c0c33f16a1) (w 0x2143be4c998f12 0x35fe6bf87a09b07 0x14da6c2c1390f8d 0x1e5a6c3c52d11d6))) (q (q (w 0x1dba0d9c1a30366 0x6ce0d98773033e 0x36260c6870b02d1 0x1b026c5c7bd12f5) (w 0x13126c6cbb51772 0x15e425d45838b06 0x363e21280668af3 0x2f6a262c5810989)) (q (w 0x60a2c0cd7f1ae6 0x51c3be406f80de 0x63c0c580850f06 0x224c22c87909ae7) (w 0x2c140198b869b23 0x11645ef4b059476 0xf1c2614bdf8e32 0x3c0058c3e878f)))) (q (q (q (w 0x26ae47e89aa987f 0x25c6b881471109 0x153a6c9c18f0316 0x4e44304c339866) (w 0x4345904d958f86 0x366601982109b2f 0x308e53b8c23181d 0x1f226cdcb891721)) (q (w 0x227a6ceca4b11da 0x152c2804d9f9a26 0x1f5425188a08a03 0x21fc40f88bd11ae) (w 0x2dae0428b6a9b43 0x368e18e811116ed 0x1cb249bc9370511 0x100c30e472d8f9e))) (q (q (w 0x2d41f180449b4b 0x1b0c3c84da7815e 0x30762128c1c8d87 0x3321f2c23307c9) (w 0xe2c6ab40cd8606 0x2f862938be09aaf 0x30d266bc52119ad 0x148c52a4c3581aa)) (q (w 0x14d632c853494ab 0x27aa54bc511152d 0x6e428949eb83ce 0x32b60d08cac9b53) (w 0x1ff22acc5590c21 0x197466445258a4a 0xad60e582b48c23 0x2ed23fec521145d))))) (q (q (q (q (w 0x13941b64a2f8a56 0x2ed62938c6689cb 0x2952251c5210945 0x148c29a45218cb2) (w 0x5a629381688a6b 0x1aea52ac61b152d 0x196c56046bb8cb6 0x1ff60cc87fc952f)) (q (w 0x123212ac5c104a9 0x148c1fb448d8a4e 0x128e0cc84a287ef 0x17b2291c3ad17e5) (w 0x2422293c4310856 0x369427649098c16 0x2fce13482569583 0x300e18f8c03097d))) (q (q (w 0x18b2633c13d0fa5 0x161c2f645678ace 0x2c5c2ec840a8c5b 0x33260cd87708817) (w 0x1f52526ca4d0f2d 0x33226d2c7f50326 0x2272664ca4d0326 0x74a6d5c7d1027a)) (q (w 0x1459c4dad85aa 0x1514608812e9673 0x36966d287b29823 0x1f2a569c3b715a5) (w 0x78c67d4bdb97b6 0x36be0988aa099f7 0x2fc26d8c13706b5 0x2b0c1da4a0f941e)))) (q (q (q (w 0x2c1e5838a0c9587 0x10da563cac714ed 0x69c3b9407380e6 0x69e6648a4d0f72) (w 0xedc2fc89fd0ae5 0x293625f84c30906 0x1d0c3928cc981ea 0x36d62a58a4c9b67)) (q (w 0x8426dbc10f12ed 0x43c5064225844a 0x6943fa4db985aa 0x36f608689789b77) (w 0x1d026dfc10d1b69 0x34e23a0c2d50eb2 0x2c0a3acc36d0712 0x16c687820317a6))) (q (q (w 0xdc41c2838902b2 0x370616b824f02d6 0x34e2680c3411a01 0x1ed23acc7590496) (w 0x1e5c3ca87a70946 0x34e63d587990f46 0x1f4444e84a31199 0x205c43d88b50fe2)) (q (w 0xf044af83b48947 0x8d45568b909b87 0xb540e84aad86da 0x134a6e2c36d06d6) (w 0x1d644b783410082 0x350468081c48083 0x5443dc41c58682 0x1ccc26a89e49a03)))))))) (q (q (q (q (q (q (q (w 0x1d9423386c111ae 0xdac468823505ae 0x1f541c58ad106da 0x1bb24f2c8a10ffa) (w 0x19b427a84f30b12 0x3dc07d84671356 0x21fc40f88a113ca 0x279619d8047117a)) (q (w 0x19427684f108cd 0xdb41b9861088cf 0xcec3fa89e508ce 0x232c29688eb0f66) (w 0xec0dc80ae88cf 0x15c02e829713de 0x36841c5836d155a 0x279645f87590682))) (q (q (w 0x24341c58ad111a1 0x4ac24783b7019e 0x89450684bf0986 0x1fd44f2832103de) (w 0xd040868b3111ae 0x22fc0c3875908ce 0x24441ce44679196 0x119c6dc871e9223)) (q (w 0x1ff408688ea88cf 0x22846d08b3101ea 0x5440ac87f50faa 0x1fd23fec1870a5a) (w 0x55c0a68b311b42 0x119c3fe871f01a6 0x2272233cdbb030e 0x1ff643487f11a4e)))) (q (q (q (w 0x279642f8d271109 0x25da556c5ef170d 0x6e40924d41821a 0x34c506412581d2) (w 0x2b246cd4da181b2 0xd7417380c106ee 0x207c4688d6f150a 0x1a7433b88bd10fe)) (q (w 0x1764564c86d028e 0x249c6cdc8910122 0x61c4508d7d1a4e 0x1dac33a804710da) (w 0xa342b584449b8f 0x35bc44885ad012e 0xfa4203840311a2 0x2e0c140883c9b93))) (q (q (w 0x372e3ea818d06f2 0x3724276850f1776 0x1ac439987f51b8e 0x1a743b286750dfa) (w 0x119c43681870ed6 0x35f46cd4dc79196 0x22843fa86c1031a 0x19d40988047030e)) (q (w 0x1fd26cdc8cb0ed6 0x19d46cd81531b96 0x4c443681870ed6 0x335a6cdc4671b8e) (w 0x137a66bc7d515d6 0x2b242d18a4f15d6 0x3d4048808b1a66 0x35f46938927028e))))) (q (q (q (q (w 0x21b440f88a10fea 0x1dac38886750176 0x2b265e88a36949f 0x293c5648d4111d5) (w 0x1c7c5e2871f0a5a 0x232c23381871b36 0x16043cb44679b76 0x2f722c0c0f5021a)) (q (w 0x4343cb8d7f11da 0x152c5234a4f81ea 0x120c24b87b10f6a 0x13b427583e9080e) (w 0x1e5c6bf850f0d82 0x19d407a810d0b02 0x1d943a187330ed6 0x3d43608c2c9593))) (q (q (w 0x30b6248860497a3 0x1e6a6a0c341186d 0x4541a64d7d9b7a 0x35f430e81db03be) (w 0x6bc0d287b8822b 0x35f60d287e683bf 0x1fc26cdc50f09d5 0x6943744dbd834a)) (q (w 0x37261c58dc49b8f 0x372e0ef814d1b8d 0x331a6e6cbc50e3d 0xa5c14a832100fe) (w 0x80c3088761064a 0x93c1b6875906e6 0x12ac4e487b2998f 0x322c20c84fd021a)))) (q (q (q (w 0x148445e887f146e 0x2b224e4c8fd0e32 0x100c44889c9099e 0x2eec450850f09da) (w 0x3d40c58a4b11da 0x21b43b586750fea 0x1dac3888cd69393 0x20a266bc8a110da)) (q (w 0x32f434f89ab06ee 0x373e47e86d50676 0x11743b08d2b073d 0x2ae47e86d50156) (w 0x2d407682a51ab1 0x1ac0dc817d1a6a 0x373c3d980ab0f1e 0x322c27884f308a2))) (q (q (w 0x22f443f881f146e 0x16942b64d2b80fe 0xddc1ba82451052 0x3041db8a6906be) (w 0x1a9c33684c309be 0x12fc37386ed0906 0x34ac6e8c4c70996 0x249c699801719ae)) (q (w 0x9f44508d27028e 0x11c45e887f103e 0x19dc3b587110cea 0x21b433f87250d3a) (w 0x2c266bc8bf198e 0x176c4684d2b807a 0x235c526854b1ba7 0x331c4e48cd71442)))))) (q (q (q (q (q (w 0x1d9433f87430e4a 0x27263fa88cb117e 0x184466bc32518ad 0x1c7c3fa8dc506e6) (w 0xc9401d81249bab 0xdcc1c686111ab2 0x3a40dc8d3502fe 0x373c05587b30f1e)) (q (w 0x349c49384f301ea 0x21fc40f88a11232 0x13c43b58675117a 0x2f3c51b8c8b0832) (w 0xfd2092ca3709e2 0x137c00b83f1009a 0x349c0a389271a66 0x120c24c854b1142))) (q (q (w 0x43446b84bf149a 0x131c26588eb165e 0x1c443a18725024a 0x1dac3b2867f0cea) (w 0x2ec45e881f0a5a 0x27246ea886d0e3e 0x49623388cb0fea 0x1d0c39280f51b69)) (q (w 0x1d9433f86c111a2 0x5446e088d70bb6 0x1fd446588bf08ce 0x30aa1fac1250262) (w 0xa8c3b0800f06e6 0x2c405a803b052e 0x2ac3d9878f0372 0x13c427984511b9e)))) (q (q (q (w 0x21fc40f8a371916 0x5c6e888bf117a 0x19dc39280f5124e 0x1b0469986750e22) (w 0x9f43b5869d0cfe 0x11c45e887f103e 0x1fd4450815f10da 0x2ae02d80550262)) (q (w 0xce4060825b1365 0x1844534883d066a 0x54c3ea83791706 0x19d40c680170156) (w 0xfd4436876b0d82 0x21fc40f8467008e 0x4c43fa88cb117a 0x2ae0928dcd024a))) (q (q (w 0x4960ec80171aa5 0xcd419c825b031a 0x2e0c308883d0cea 0xfd61bc876b0d82) (w 0x2cb2055cdbb0155 0x2362233c76b0e22 0x3d423340ab8156 0x1fe24e4c6c1124f)) (q (w 0x12d40c14b2d834a 0x2f3e2a78057096b 0x12fc24f83ad1849 0x29342e78994984b) (w 0x1d142678797021a 0x2ac33f8a370e4a 0x153a526c7f70fe2 0x78c5e744b5896a))))) (q (q (q (q (w 0xe2c3ac836d0c9e 0x293427884f70f72 0x1e5a2a7c7e90fde 0x2cc436a810d197a) (w 0xdac127837311fa 0x153e2a782d706e2 0x293627b87cf198d 0x2f3e0e581cd0bf1)) (q (w 0x78c5eb823516d9 0x2db63ac838b06da 0x28ba615c1b90169 0x174c3e38cc99992) (w 0x354e27b87d70a96 0x4e469c8dbf0fad 0x354c51b89c9099e 0x128c68987250e8a))) (q (q (w 0x1f4a251c1870cfe 0x1e543e887d71b7e 0x28dc4e484cf0272 0x19fc3928745149a) (w 0x2ac2e784a30b9e 0x152c5b644a38a9e 0x2aa41928b6a949b 0x25a45b64b6b853a)) (q (w 0x1d94399854b16db 0x78c25a864e9a27 0x12d63ac838b00d6 0x34e627888bb0f1a) (w 0x354e46184b50f21 0x344c45b84b50f15 0x13c45b58d391aa6 0x293225ac187146e)))) (q (q (q (w 0x1ec2526c38b12e6 0x17a4526878d1856 0x1741658bd70bce 0xe2c1b6836b00ae) (w 0x2dac26787650e66 0xe1c25681828bd3 0x2c8461e849f0962 0x4340dc8a0d097e)) (q (w 0x1e443da8a4d80d6 0x1e2a590c00d1186 0x17a445b88e7149a 0x12d42678b6b1642) (w 0x34055852d030e 0x2aa251c4a30a9e 0x128e25184b58baa 0x128a526c03b0165))) (q (q (w 0x1b02251c0ab0b9e 0x174c07a8a2f1b0a 0xe2c12781871662 0x128c16b836b06e2) (w 0x2212251c54f0156 0x174c44e88a31992 0x2ac2e78d9f0a96 0x19fc3a287251146)) (q (w 0x13c45b64b21913a 0x227c2f4854b146e 0x1d9439988a30156 0x153c251889d1642) (w 0x331a2f4c0ab0b9e 0x153c2f488331136 0x4343d345e98946 0x331c3088b310676))))))) (q (q (q (q (q (q (w 0x17a416b836b06e6 0x128e2a784a31136 0x128c2a7cdb90229 0x1f8a251c0ab0baa) (w 0x35dc3ed87e51b9e 0x1dac33a81871b26 0x13cc07a810d0ba6 0x1ff22f4ca3709ea)) (q (w 0x13544f347fd81ea 0x8f44f48a6b06e6 0xcd439044d589e2 0x1b9c1b98aaf0ec2) (w 0x217c35485210c9e 0x17a42e98a0d097e 0x61c055885d1006 0x1d5c68b876b0e3a))) (q (q (w 0x13d427984f10cfe 0x33dc3f94833946e 0x2abe26a888f13cf 0x17a42e98a0d0566) (w 0x19d40558a371066 0x61c3b287330ed6 0x14bc5f045e98946 0x21ac2e9885f103a)) (q (w 0x1fca419c76b0dfa 0x51c590c7e7103a 0x20cc2e98aaf08ce 0x130c24182b3076e) (w 0x133c52784bf141a 0x1ccc3b586750156 0x2abe25181870eca 0x1ff450682b309a9)))) (q (q (q (w 0x28dc2f488691192 0x61c3b28733155e 0x135605585d50946 0x13542f4c5cf0155) (w 0x43c51d84be89ab 0xb6451d86068ffb 0x23f436a89cc955f 0x27a41c98b90939b)) (q (w 0x30dc19082b303de 0x1e9c0868325047a 0x173c44f89cd0676 0x1fa25b5ca3709e2) (w 0x227c44289e916e6 0x28342e785d30566 0x2ac407889910ea 0x19d45b584cf149e))) (q (q (w 0x2ac43081870ed6 0x128c26a85d516d7 0x2aac6e244a38156 0x2aae0e9882489ab) (w 0x29363c88a4d0f69 0x17dc0e683a71211 0xed41e78a4d0bf2 0xa5c14c829d091e)) (q (w 0xdc41b982b30ec2 0x17c032805906da 0xce419d8aab0eb2 0x345c2418aa7066a) (w 0x13b45a08969139a 0x11443aa874509d6 0x23f433f84f10832 0x128c0c38a37120a))))) (q (q (q (q (w 0x242605585cf0156 0x152c3d8810d0389 0xacc0678c3d0bf2 0x33e1b589eb12e6) (w 0x152c1598c370f61 0xc9431586fb0bee 0x1b5406783730736 0x33e33f874511fa)) (q (w 0x25bc1a0803d09a5 0x230c6438d910eb2 0x71628784f10a5a 0x33c45b804111cd) (w 0x13c42878903038a 0x13bc2768483095a 0x174c2e784cf0a5a 0x1c9c2f38a4c8083))) (q (q (w 0x120c24787590bee 0x17b2067c4eb12d2 0x19244818c0d08a2 0x18ac06784f109c2) (w 0x1d841cd8297053a 0xdb41b883730566 0x10402f806500b2 0x23f433f86d50e8a)) (q (w 0x133c0c3854f0ba6 0x175405584a31212 0x37453f40418156 0x1ed428087b0819f) (w 0x28ec5c341c58f5e 0x273419d81c5021a 0x128c51b84f109d6 0x1d94399867f0e8a)))) (q (q (q (w 0x71602080ab0b9e 0x2e1c0868ac911cd 0x153e6db852d022a 0x13ac25f850f0b01) (w 0x133c2a74581899e 0x1062518041038a 0x1020e2c3df0255 0x287c020c0ab0baa)) (q (w 0x31a4412454f8946 0x1c9e16b8a190b9e 0x28dc33a84970b01 0x1c9c2a784f10ed6) (w 0x175425180410156 0xfc1f340418156 0x293c25f403f8b36 0x174c61244a3899e))) (q (q (w 0xcec2c0cbd10a9f 0x4c451b84f1139a 0x2732393c0410156 0x1c9c51b84f119ae) (w 0x16060988580916f 0x22dc26780ab0082 0x45245bc041178a 0x10445b815702b2)) (q (w 0x1c9c2678580916f 0x28322c0c0ab0082 0x34c06c87278baa 0x36602085810156) (w 0x16065e8833b1399 0x239e2ea8131170e 0x239a484c2fb0721 0x10451b84f11b42)))))) (q (q (q (q (q (w 0x239e05585d5116e 0x36dc2ea8bd1170d 0x10409888e7099e 0x36606c88b70156) (w 0xfc2f682ab041d 0x83e21b83b50b36 0x35ec3d884f71039 0x24142678bdd17b6)) (q (w 0x43425c820f08a2 0x19142e987271a1e 0x29243238dc10712 0x154030815102d6) (w 0x36c2b1811500c6 0x28cc5288ab10906 0x104055852d05ae 0x4ba107c2f701b2))) (q (q (w 0x5b41908d77044a 0x193c192833b02e2 0x283425f86a9139a 0x13c40af85d30b02) (w 0x4c434e8a370d2a 0x10410780ab030e 0x1aa44e58a6882e3 0x120c39388330566)) (q (w 0x130c1db84f10946 0x1a5452784670156 0x10409884cf0d3a 0x17540b8820f16d6) (w 0x2e0c5ed41718156 0x43414b8a371afe 0x12fc64f8ca10bda 0x13a4278896f0c86)))) (q (q (q (w 0x266c0e9806302a6 0x125c5be8bb71466 0x5c448a80ab0a5a 0x17a402080d905ee) (w 0x1fcc0b487e68083 0x35d4086854e81b3 0xfbc2e987e682e3 0x1fcc3f1823d0b5a)) (q (w 0x1d9439987e9132a 0x5c46dc85cf034a 0x10405581871b7a 0x77c0a88dca82e3) (w 0x77c16b8942841f 0x10fc3048566844b 0x13c429885330c96 0x278440e85ad0b72))) (q (q (w 0x12fc3f3848307de 0x1d543f9823d0ba6 0x251c3b2873311fa 0x1f8c2e787e90cae) (w 0x35d4055810d034a 0x89402082ab9b7a 0x5c60b88041030e 0x61c020820f0555)) (q (w 0x14043f9417182e2 0x1ccc3fb850f0b9e 0x69433f87650e8a 0x5c46de81df0156) (w 0x125c6cd420f8082 0x1040b8820f03be 0x54c0a78dc6841f 0x1040b881df041e))))) (q (q (q (q (w 0x5c62a58c308083 0x10605585d50081 0x17e42a585cf11a9 0x12fc50684830566) (w 0x174c44a8d0b01ea 0x1d143b5867511b6 0x2ac46788430cfe 0x83e02087f9034a)) (q (w 0x1f62112c2b31811 0x174c1c588951aca 0x294c16b88d506d6 0xb9c49842ab8e7e) (w 0x2a1426f82610536 0x27041f7892b06ba 0x21c40a388c511aa 0x25842e78843012e))) (q (q (w 0x1a34348895512fe 0x21c42e9889519ee 0x2ac18288a50556 0x10442187f9034a) (w 0x2882155c20f0bde 0x174c44a8d0b01ea 0x210c0d2876b0cea 0x1fe4055820f0556)) (q (w 0x83e05585d50082 0x174c44a42ab9b72 0x19d4155887119ee 0x69405588a50ed6) (w 0xaae02088430ff2 0x225451780f512ed 0x1fe40d280ab0ba6 0xaac0208843041e)))) (q (q (q (w 0x14ac442420f896a 0x20e2155cc8f0fd2 0x14ac44544378222 0x14ac44844678fde) (w 0x14a444d44b58fea 0x20e42f145018fde 0x174c15545318222 0x1ba4295880c8a67)) (q (w 0x153e28184ea8a57 0x14a645085290fe9 0x30b22b3c96919a9 0x124425f45818c36) (w 0xb6616c8ab88b37 0x13a22f4c2d51049 0x111e0b0848f088e 0x3c0a9838f00dd))) (q (q (w 0x2c3453a81c101e2 0x2cc0e0406f801a 0x1c9e1ff84e88c37 0x13b239fc4b1024d) (w 0x271a406c3ff02b2 0x12644ec48338a7e 0x210e28189c69073 0x13a2393c727147d)) (q (w 0x14aa45bca3f080e 0x12fc27588b701a6 0x11c4508848f14e2 0x20cc25a8467138e) (w 0x20cc4b4844688cf 0x12ea223c9c708ce 0x112c55b8467895e 0x20cc235846102c2)))))))))) (q (q (q (q (w 0x111c4e385010556 0x210c22382ab0bb2 0x111e1e0895c8557 0xaac29482ab0a65) (w 0x112e09089068557 0x151225ac1f91265 0x12d446545018322 0xf1425e452990ae)) (q (w 0x1386270853e8a57 0x180a299c529107d 0x20ce31d8a29140e 0x7ac0f2834b1345) (w 0x185c2488a6c907f 0x18545cf8afe9087 0x239e5328654916f 0xed2498c3db0975))) (q (q (w 0x328427f4977917e 0x4b417e80f2938f 0xaac47e40f3824e 0x1096212840893c3) (w 0x130a503c2ab1a41 0x70250fc02d0052 0x65c3b84a3b821a 0x21c3c14a498342)) (q (w 0x29361558d271342 0x2792527cb210fd1 0x136a4f2c2ab149a 0x2072526c2ab028e) (w 0x1c2c5264a7f8906 0x51c4e44a8591da 0x2ae647887e89557 0x6cc3d48c970fd5)))) (q (q (q (w 0x2b266be88868367 0x1fa2590c1a51159 0x2c843f94b6b834a 0x2db62418a4c9643) (w 0xaac1f78c8d0d99 0x2e1e0ce879496e7 0x61a5edc23d1079 0x8f45b94c098baa)) (q (w 0x2245ef853896e7 0x1b325efc2ab08b2 0x7e43574c2b87de 0x2dac44b46af8556) (w 0xaa41538d78985b 0x325e2cc8a74991f 0x293a561c99b1585 0x11e42a24cc7949a))) (q (q (w 0x29605280669993 0x282266ac345186d 0x10cc5b04a09995e 0x15dc3004b618856) (w 0x2a1a66bc4bb0c6e 0xaac4814a87943e 0x2e1e0cb8b869a27 0x1fca38ac7151039)) (q (w 0x33dc3f54afd95fa 0x8f44df4d17912e 0x223c1bc81a90676 0x225469487c70f4a) (w 0x137f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(16,515043509127709532471063355532),(18,126455515504777),(21,599232499111764944048062873743),(23,68915671629080378624761991),(28,7416311777694326096007),(31,596751179678757247349001887889),(32,614087779472288341232139903070),(52,386605299826214757733571640212996262854666),(55,338959789690066621616212611023171038085259),(57,71334740861516989502693515),(60,923340190273118349),(79,936862535503716487),(82,510092353359699846291398951051),(83,1058470171944526011),(85,614090803521052000414520320094),(94,132505178316830),(101,64079857652130375701569672),(102,134700644655253),(103,116010826260627),(108,104580717400684026562592794),(112,136905372303390),(113,981843547941068830),(115,212523165492200682788326650029407069528578917757329434),(117,64383048328715367900954771),(121,64078972100324597892792456),(130,6752197464743073595422),(138,1116993322700849286),(139,136351656902713),(146,16616688715104353277841031299877453839),(153,123615100178952994481725446),(157,13651113095330943262770),(165,1338782645162543749576811622776838),(173,102265051635847),(175,119859250954395),(176,1026944424327389391),(179,916148777717380206680179359774),(180,12765628834750780792858),(181,1094478076094898346),(184,109412029908202684592807978),(195,11677712430),(211,85772108693537),(214,136905036882101),(217,123155504037921),(219,85771571437601),(226,7416487435122425118868),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,10469777441),(246,194621209395299),(255,10846928735012546469894),(256,10847144912192706764806),(263,614087779472378416523691958366),(264,1035923583082487942),(274,133605830058035),(283,11142099159290017587238),(289,10994520702001000833034),(290,10994736874783114616842),(291,10994736881380184383498),(298,71032730817081812624703643),(299,1053937981860438154),(305,1058448728716075162),(336,247603725700719154157431570448),(341,95),(343,131953275027600),(344,6288294749438710112992674367979542),(346,2028404386284037923462673126735878),(354,11289668611578937106450),(355,13289054361),(356,282270278373146871828672757766),(359,133602945179801),(364,133605830877331),(366,837769598330101906),(367,1089971177462849682),(368,1089973376486105234),(374,94018647244934),(375,133605830910133),(379,15705358563),(380,1103483076057931942),(448,247606446115881701997610811420),(468,1085492868750647441),(478,1468216364308684806),(479,16309305557),(483,15503843478),(485,15503376519),(498,128103306305670),(504,2028466290842674116885172300431366),(506,11693362429860800012863747724347613108785090084882),(507,4549806655356813774617112663118893514687528970),(517,73148720008353628869181578),(526,990912328639144093),(527,1630361895557636173),(530,1053963823470985419),(531,130306826453197),(539,13893034119),(547,1026944424931352775),(549,1121529908683808919),(559,14610253696477514235920),(563,16443416774),(564,1026937277300465809),(581,1058466873409495179),(582,57491443542417847953778846112267059206),(586,75264598474123358187970760),(593,47524931426697780667544829889757257760),(594,112443752355270242096021554),(595,931043344366741608341088698420),(596,123615100291544634567647238),(602,11437526317883374059567),(603,1085497268138287153),(610,1040456322586566806),(616,53332488683545),(617,7822248250200070234248),(618,6936818045462168944774),(624,1013430326843277515),(626,8154375214670621786268),(637,123314123386407213708361757),(638,247616118703174372530829410332),(639,1026944424931451080),(640,15101198369),(644,1026942225773822109),(649,1026944420837302417),(651,1026944424931295389),(656,12987052816778052313120),(657,1008923428546789520),(658,316941969902744220258676195350),(659,1085495068377850032),(660,93700606493217119598428207),(661,115462211027079),(664,8855491124149509013639),(665,93700606493217123155779634),(666,12987052816778924777545),(678,16242262243),(679,123709756686490),(680,16242229475),(681,1859759),(684,4021732510230617849890),(691,123709823811791),(700,15638257874),(702,1121523313157791897),(704,16309199026),(705,127007687237782),(710,1621353597059530792),(711,1621361843598065704),(714,1121530463137374361),(717,16309198998),(719,1080992019110232232),(720,1117020816129196200),(729,130305953980587),(733,8966108527751958323354),(734,200118431744044),(742,1080994218401956012),(756,70729060353993773749002378),(760,986391685037965469),(767,9187573052623585460403),(776,53330340937759),(777,1666466566462398514),(779,1121529914053157077),(780,1121529913046163637),(781,515036255019335474890482483336),(782,828762946549137542),(785,837771247731761298),(787,1089975025887764626),(790,1085497266528452713),(798,136904768422005),(809,9150648031032437604531),(811,28455207006),(815,14351864145614343323654),(816,32340979549718945017839630),(817,14499438098204019736582),(818,14647012050793696149510),(819,14315123789751604543522),(820,2312442300355490579888528234397714),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,4722789852024635015190),(825,1400676115538296870),(826,3514655),(827,3547451),(828,6146033153283070633381850777903118),(830,3514641),(831,28186771550),(833,1612413468081176614),(834,3416349),(835,3514653),(836,14315123789751940145186),(837,3383583),(841,1117015865104793657),(842,3547423),(843,14499591230488700059682),(844,14794739135668052885538),(845,136905506611381),(846,28992077918),(847,11806492700365566509081),(849,3186987),(852,136355885244595),(855,4722830383870988599310),(856,3547439),(857,136905305669845),(858,3186995),(859,3219763),(861,11806461172968749006865),(862,3383607),(863,19940752678828459972228400124432670767),(864,4722789838828884672534),(865,8929151952371149299727),(866,1292563883072208918),(867,3547447),(868,73148498570860252624437448),(869,136349642858551),(870,232760536037143348928926007322),(871,13208332681418425950255),(872,247606446115877198397983440924),(873,80273610948675),(875,134155184021661),(877,1445681871819423758),(879,3547457),(880,601707171482019217629267410998),(881,2028448957264014187361744988487686),(882,14647165200672710262850),(883,14942313105852063088706),(884,80273610948638),(885,1035908187906162790),(886,15052993570294320398402),(889,75264487762133718606119112),(890,15839207605),(891,3383631),(892,4722848418062922276878),(893,4722888963654916227154),(894,3514703),(896,39216688545572550453213186462837874828),(897,34458075586179676921987090),(898,8929066404872709161106),(899,13490110599),(900,3383643),(901,2842911),(904,3514715),(906,604188189753312003772203622479),(907,1089951383434608754),(910,3514721),(911,131951194357894),(912,14905419600110645796898),(914,3449191),(915,8634067138824709456011),(918,810742502202245148),(919,8633913996085943459883),(921,3416427),(922,32342381650910976496230442),(923,2974031),(927,7859263322892843270280),(928,69520134534379144305860742),(929,3416435),(930,3449203),(932,287236849347507371761057022026),(937,1053922586415644778),(939,3449209),(940,8412557571358463312011),(941,123709018448075),(942,12802463769505168965646),(943,837771247530205330),(944,576512433376854048),(945,2892111),(946,27918336094),(947,8892393620597372199057),(948,14094327955),(949,28723642462),(950,200118431735852),(955,1441253594174554144),(956,102816619479187),(973,684627416971264024),(990,1026919683100868776),(991,1094495670428213395),(1006,11806492700365767835677),(1007,13355929156955920621615),(1021,133055538430023),(1022,126456119541907),(1024,819735405792378934),(1026,837749804301860922),(1028,96718788480621196274278425),(1030,990912328303599755),(1032,981864992377716826),(1034,1008886590141939808),(1036,23287824478),(1038,4722848418613416312911),(1040,125359426765000),(1042,8633918497494601515146),(1044,2454431560583041301546289728946210),(1046,1085495067303846033),(1049,9187577560622265974936),(1050,104575551798932480008347677),(1051,86441664338046867269173273),(1052,120960977428627),(1053,57128644878783260614418486),(1054,4722789854223926640666),(1055,136904567079064),(1057,9187573055922254758088),(1115,1121529912643469464),(1134,16309248198),(1135,196819561537603),(1136,8892393620597372297385),(1137,196819561537571),(1138,2629919),(1139,9187577559522351915196),(1140,1089973374874959933),(1141,1117024664016846937),(1142,10551947470165694996502),(1143,86447346669393527331102742),(1144,316941061880069820791631560718),(1145,102816283074587),(1146,3088705),(1147,8264979067335235330075),(1148,3383599),(1149,316941969755170267668999782422),(1150,27717009502),(1151,316949224343213723158590046230),(1152,4722911482202540408888),(1153,4722803383716721328160),(1154,4722803383716452892704),(1155,16712097976),(1156,851282596570955932),(1157,3481959),(1158,38689869460746878073749542),(1159,11208409223),(1160,38687840053155602192711712),(1161,133605428519114),(1162,133605830647955),(1163,11142297321521979711530),(1164,1080983767806124125),(1165,102815746965565),(1166,1292559484488859662),(1167,131951864815675),(1168,108205613165563492789141574),(1169,13288808583),(1170,10551947470165694996494),(1171,4722789871818260037655),(1172,1080956830509482038),(1173,11142315338119512449038),(1174,15033565217),(1175,1094477525801844870),(1176,14094573769),(1177,1396182408629731366),(1178,14027399318),(1179,232747236229669978938445873166),(1180,16375980203),(1181,2629947),(1182,136905506832562),(1183,316941062027643773381307973646),(1184,136905574195401),(1185,102816283861146),(1186,316941969976585266139268251680),(1187,3481935),(1188,914332989407846546),(1189,132506252288160),(1190,15033442334),(1191,123155503915032),(1192,3449143),(1193,1396214294534086678),(1194,3416379),(1195,1008910230916694074),(1196,123157785616442),(1197,123159933100122),(1198,125359426871496),(1199,120410416455834),(1200,3481903),(1201,15369453724),(1202,1396217599444312102),(1203,1445686270402904086),(1204,1876188),(1205,2547999),(1206,38689426680315922522431502),(1207,125359158419656),(1208,14315123807345938333762),(1209,1876156),(1210,133606032556210),(1211,131955624083656),(1212,824241204979908742),(1213,136905506963634),(1214,123709890895902),(1215,3416411),(1216,16644055070),(1217,136905372737720),(1218,16712098024),(1219,2744607),(1220,24181431293125797785845777),(1221,136354475286558),(1222,16644833409),(1223,13825851438),(1224,990912328639307915),(1225,1053905541636317214),(1226,1089999759597133854),(1227,8634085096041432768608),(1228,8265123215508995563547),(1229,16309330130),(1230,14295416979),(1231,1035930179346415643),(1232,4722789838828884639758),(1233,16711983288),(1234,11806492698715896414225),(1235,6494024117452704669832),(1236,7674750867052342616200),(1237,4722911475605470642232),(1238,102816753819802),(1239,1855553419247812640),(1240,1053937981860438171),(1241,2028404384168011861222355525255174),(1242,2170465435547780508135207559380998),(1243,113643749955256794804297784),(1244,11142315338119445266446),(1245,1117021357562339383),(1246,38687840053155602192662542),(1247,41210814492983769115101944298726711343),(1248,9150639005139001606187),(1249,1094478076094898330),(1250,846779546028187787),(1251,8966144564247773536465),(1252,38689094629935186631188506),(1253,16376365117),(1254,66495642990274712118427680),(1255,134156593750236),(1256,1026941125658230984),(1257,120410080764051),(1258,13651581469692323971154),(1259,1008885487811026959),(1260,990912328639144083),(1261,3481963),(1262,15839494325),(1263,11585073225236054728730),(1264,3383424),(1265,4464548966684787605536),(1266,4422075381112613579960434238414870),(1267,708172428542804587676204130336),(1268,38689574254271261716135983),(1269,1117025764669620397),(1270,132506252443855),(1271,131951059410991),(1272,131953073455153),(1273,13893181590),(1274,133605361270938),(1275,851282596235452572),(1276,115462613680263),(1277,8412728728488221696150),(1278,100615380688935),(1279,136351858401432),(1280,1026942225236975816),(1281,129207381745837),(1282,16710967353),(1283,9150404786064890003486),(1284,1121530463741853896),(1285,1914089222441615402),(1286,8486326530506415587462),(1287,8412728722437417648273),(1288,1085492869623087313),(1289,8539496120686536751460354921783334),(1290,1094477526070509718),(1291,100617260679225),(1292,1094477526070542490),(1293,1002761658545695085601533558850),(1294,136905573867689),(1295,1171591),(1296,16309248150),(1297,129207314784410),(1298,133605831188693),(1299,134155519877308),(1300,16712106153),(1301,6715398548333900587023),(1302,8154384215269987958920),(1303,4722722293080878473238),(1304,120410617782426),(1305,1094498968359362743),(1306,104576031414278396255133725),(1307,4722803383716721393696),(1308,4722789871818260496410),(1309,824247252965056656),(1310,16376365229),(1311,8634067138824709456076),(1312,232749654376493142173167042574),(1313,14295441555),(1314,1080987619922919581),(1315,7505387856700126030729720984199195),(1316,85771570913311),(1317,86441664356061815668711446),(1318,12765561280206010277919),(1319,70730204155683842242002974),(1320,1099011914909311159),(1321,8966176068551893532811),(1322,8966198612391372693708),(1323,1441205211099496473),(1324,133055538430150),(1325,62871706699349633019265160),(1326,100616656593031),(1327,125359158263965),(1328,127007687368839),(1329,15101296721),(1330,1121530463809020113),(1331,1121529911972421813),(1332,4722789854223926706202),(1333,4722789853673566847002),(1334,126457931743432),(1335,133056410894537),(1336,1720455),(1337,16712007861),(1338,136904768413865),(1339,8486331036855090659496),(1340,15906644173),(1341,9187577559523492896988),(1342,289712427268365160154757873716),(1343,7785102518687781052495),(1344,136905574195431),(1345,136905507045596),(1346,27808651527885493341773846),(1347,7674566194725924208775),(1348,1080992019110232231),(1349,12765561280205473407007),(1350,914334090999840907),(1351,53199119357155448965939336),(1352,914333540640178315),(1353,13318999609771288756258),(1354,986403780672577675),(1355,544987235649716256),(1356,133606502310101),(1357,38689094629935189986861085),(1358,15503868111),(1359,38689094571355955815170065),(1360,10551893412126692425745),(1361,616567590515533094590562795707),(1362,134156593365165),(1363,1053958323832209555),(1364,4722789852024097996817),(1365,38689094629935188443136031),(1366,569508639874179046496250413171),(1367,8966153571994233585811),(1368,133605831123122),(1369,23879015370781403396653070),(1370,1228871),(1371,1099010266179010764),(1372,4421882234659198636875897840517134),(1373,102816485294234),(1374,1085491220019650705),(1375,123708816728209),(1376,544759813611972031365770264710),(1377,1094501717272838348),(1378,1878060425422848074),(1379,8486331036855090684078),(1380,123159127375905),(1381,492728548786953075409384194062),(1382,1292603465826500640),(1383,1089999217559765193),(1384,1058449279075721355),(1385,581655),(1386,1666466560019808338),(1387,1878064824006230098),(1388,1855553418979311648),(1389,259998239548003133278107533346),(1390,134156593627341),(1391,133055538405577),(1392,9150404814659709632569),(1393,4722789853673969418269),(1394,9187541523578440220872),(1395,120960977551387),(1396,8412701696994047139994),(1397,1228883),(1398,1117025764334338260),(1399,132506923532469),(1400,1765467133854670854),(1401,3039579),(1402,1622099),(1403,680007),(1404,110025605509579661912916011),(1405,679959),(1406,856725232814332873093310701598),(1407,136905506914492),(1408,120960977158219),(1409,1094477526137757862),(1410,599232500034174211926862971030),(1411,1035928531555958934),(1412,15503646855),(1413,1085492869623152852),(1414,136904768413877),(1415,9187523510829667917998),(1416,136903963140277),(1417,8929066404873044705419),(1418,8929070911221921120426),(1419,1090000867967975594),(1420,75264598474123358255087816),(1421,129757137445021),(1422,129207381631133),(1423,136904701305001),(1424,128657893703713),(1425,74962330098709956113629384),(1426,133055538389193),(1427,8265136760399987286172),(1428,13208413748962376736809),(1429,52174511276858908223245567086349860904),(1430,136347495702561),(1431,16308953235),(1432,73450729886136376067539078),(1433,16308682899),(1434,851282596369686674),(1435,1094477525197996179),(1436,1338782651207984607975840436797446),(1437,1666430276136091730),(1438,13355924648406880313355),(1439,1666466560019677234),(1440,1117025764669882573),(1441,74962330121231250302075052),(1442,133604555956371),(1443,8965964399367460831366),(1444,720660062952120456),(1445,14094557385),(1446,133605361311945),(1447,15101288656),(1448,16711614645),(1449,120409073991837),(1450,136905104359645),(1451,1058449279075868826),(1452,120960977551507),(1453,1094478076094660755),(1454,28723388447),(1455,38689869402176441069002778),(1456,70428083376767420421308561),(1457,103366643761299),(1458,10551947455322220896270),(1459,1695774),(1460,1026941125658214554),(1461,119853277724705),(1462,12766097209112027160607),(1463,1103514961828012178),(1464,8265082710607321956496),(1465,386269634417324117662334672943),(1466,6899906535768877908119),(1467,98416425255046),(1468,8412701700842472407194),(1469,8966135548799832473746),(1470,133605831172274),(1471,8966135553747634798738),(1472,16616688737389691836617105506075492358),(1473,436900844861259805),(1474,1040432681274695830),(1475,85772107784223),(1476,2089335797133173826439968242941962),(1477,9003020034147788226716),(1478,13651113095330943262802),(1479,1878064824006098994),(1480,4722789847626051567654),(1481,11437499272096421175334),(1482,29922832695026112912244742),(1483,15638012054),(1484,1974499),(1485,14765433011),(1486,91277699765998297211592721),(1487,1121530460318908568),(1488,1103503417291391130),(1489,12013715603),(1490,120410080518298),(1491,8486511180284925698087),(1492,8412728729037641613469),(1493,120960037912749),(1494,8634058074443668545626),(1495,1121529913046163639),(1496,1121529913650462902),(1497,113259361722383),(1498,4722776353871411855374),(1499,134156727894235),(1500,927843788289327131),(1501,131953878859803),(1502,8264843959344266731547),(1503,163425616307353245215308726278),(1504,1089970077414260850),(1505,837768498281513018),(1506,1269907),(1507,133055739748507),(1508,98967590600734),(1509,102816753819818),(1510,8929066404873380405418),(1511,203417369329699),(1512,55313927740591976525021208),(1513,833262149740863630),(1514,1080977169931051089),(1515,1117025764334076084),(1516,134156727500975),(1517,38689574254271261716111386),(1518,9150566928848098377817),(1519,316941969902739739749866799121),(1520,12322906976431257542726),(1521,8634062630277010899082),(1522,100617260753031),(1523,136905507045564),(1524,8486321992267675230262),(1525,846779546162536602),(1526,1099010266178748588),(1527,115460935975058),(1528,1026944424327389329),(1529,1053939631262097546),(1530,1085466478122246174),(1531,7416311777694326096017),(1532,9187564045973885362352),(1533,55617266144289887205113992),(1534,1099008064873668765),(1535,436900844592824345),(1536,684613670324084766),(1537,8929061902373466046614),(1538,134704335896755),(1539,1080981022584717456),(1540,16174006318),(1541,134702658117782),(1542,128108541395150),(1543,8929061902373466046630),(1544,557128634464950065476003823750),(1545,1085491219280551951),(1546,136903292166328),(1547,927841582420713487),(1548,8892357563211104788625),(1549,1080994218401956011),(1550,128657693171867),(1551,73146875099735434166681735),(1552,13208386729564038815782),(1553,599232499111769452597506064552),(1554,73148498570856949995421830),(1555,824252750187544710),(1556,1099011915244781735),(1557,2170450588126765901229282950463514),(1558,123159932780577),(1559,1116991675178483832),(1560,13355924648408021327914),(1561,1117027414004105366),(1562,103366643605651),(1563,101167352135833),(1564,132505916629165),(1565,124806650757288),(1566,8412557571359201657000),(1567,1026919682631073959),(1568,8412526040113757872262),(1569,15705333935),(1570,136903225057464),(1571,16309248135),(1572,1012654900665982928595003260938),(1573,990912328102273181),(1574,68915671624569631903293594),(1575,101167352135827),(1576,1094477526137757831),(1577,133055739289750),(1578,614092315121305136628386701484),(1579,102816686727315),(1580,74962330121231250302075057),(1581,63475357844340111435972750),(1582,698140964632444958),(1583,69823878640316744065187990),(1584,11437499272096421175318),(1585,1121521114201645228),(1586,102816485359770),(1587,8633778846318163615771),(1588,133605361016971),(1589,9187577527084074205336),(1590,810742502202212376),(1591,1053941280395296874),(1592,846779546028318867),(1593,1026919682631098536),(1594,927840490828922958),(1595,8486430115490425069607),(1596,981870484633411611),(1597,708167594684214036332414230542),(1598,1292596872448065586),(1599,318540520065172189792365734151937308483598),(1600,136905507012792),(1601,8265123242997524987979),(1602,125359426699424),(1603,73148276912643758413807648),(1604,1008905284121591904),(1605,4464548966684519170080),(1606,85768014356507),(1607,8892312527214696603738),(1608,6862891406993494630427),(1609,69518842685763405895426071),(1610,126034464712438064106168349),(1611,136905372393641),(1612,810742502202146832),(1613,1035926881885814886),(1614,9150620988537844391975),(1615,133606300934345),(1616,133605361328329),(1617,8966176069101918019757),(1618,11806492700915456532505),(1619,68915671629080378624622727),(1620,134705208270977),(1621,8265069139324829949967),(1622,38689094467781410722856977),(1623,2040037),(1624,747786514375139103323181146126),(1625,1080965627274182828),(1626,16644964481),(1627,9187406391946964574286),(1628,1099011913835569335),(1629,124806113878154),(1630,1441218407722090521),(1631,6863017558368784269427),(1632,34458075586179676921987099),(1633,1914089222441812010),(1634,117570471193471488694116358),(1635,7018293144695921328721396037730363),(1636,123708548317329),(1637,123708950970513),(1638,117570471175457090184601610),(1639,470969739345992489385703566724623493185554),(1640,264946977058585738679398146062),(1641,2170445636063934371261629612638225),(1642,136901480038553),(1643,1121530463943188690),(1644,108816532174561988472799270),(1645,6288294709540321106910483858055195),(1646,245128752427198072621331791882),(1647,16616688732437931716369072554770653190),(1648,1026944424327372960),(1649,132506251952273),(1650,122406174417886809864421391),(1651,133605428469948),(1652,1089998668676251814),(1653,11585037196439035723823),(1654,224307687546924),(1655,2914887322415409610766),(1656,123323642009937538569273382),(1657,59485386955573298366970991795922845730),(1658,103916131229862),(1659,86441553765684210439553055),(1660,2028404384168196360188290884845583),(1661,8929061902373466005673),(1662,123709823328401),(1663,1116992773615460380),(1664,842258351797813276),(1665,117269494108169190139822114),(1666,75264487744119319022731433),(1667,5756032695184325312527),(1668,136904030265528),(1669,86441664446142054620454934),(1670,16711590041),(1671,68916815309192502525001883),(1672,8892357580804700209309),(1673,576514084792041504),(1674,1116992772810154000),(1675,708169410360348741612343779360),(1676,1080983767805583387),(1677,13466420430076284846086),(1678,9187523481139364069520),(1679,8634058081589755764803),(1680,74960116007462272485294110),(1681,32342344752912628957028366),(1682,16712007737),(1683,38689094625413994817773590),(1684,8043708243427744768027),(1685,62871558931738411075223692),(1686,6491118844266153752427700827717646),(1687,136905372786872),(1688,15827716260403152658446),(1689,38689205319406831163146266),(1690,8117346603139205382289),(1691,119857237680263),(1693,8707655931444491026493),(1694,6863008500583537827867),(1695,66498483964537087903039633),(1696,100617260703897),(1697,136905372401833),(1698,136905372278937),(1699,421970241583791948128575766526049615364124),(1700,1094503914618151085),(1701,14462490561363849658374),(1702,1121529913650028701),(1703,6789217058629136621718),(1704,62870046285209169762017416),(1706,1117005969499996217),(1707,103915124400186),(1708,131953476337832),(1709,927827291655487521),(1710,72538648572195291275821096),(1711,9003105606937009922230),(1712,9187528012779088347305),(1713,8412566580757546819752),(1715,1026919682966642856),(1716,7018293135022669957784852675117087),(1717,108203104088588605979025455),(1718,1094498966950027442),(1719,1080992565912002603),(1720,927843781712404495),(1721,5801308944721869864786460504481814),(1722,10201341985),(1724,981883686357368922),(1728,16711606453),(1729,6862837345655286128655),(1731,7140022271286031101436025530712096),(1732,2170450588126765901213887908495374),(1733,75264598415575460902961320),(1734,4178636939199688023613009341702166),(1735,66800715464475091397607563),(1737,5801308950768048489361797980348438),(1738,8043618171433854951451),(1739,824251651280019601),(1740,1035937327380496551),(1741,120410617389210),(1742,708167594684214036332414230550),(1745,828762947891421322),(1746,131951865561121),(1747,435805674616520401644369838214),(1748,1026944420635943057),(1749,8486484144393913065499),(1750,842273747645841542),(1751,10552235711536962986001),(1752,11584825526706189361181),(1753,127254827923219155044286487),(1755,14698340499),(1757,16106922017),(1758,126450683093025),(1760,73450656099160081296490635),(1761,8412701702492075384986),(1763,657601420891791393),(1764,6899906528621179781254),(1769,16107561066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563691,get4 s2563691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaac40e88350fa5 0x20d6155876512fe 0x26fc6044d399142 0x5a44f349bf8556) (w 0x25c63d49e7991a 0x17540c389e70fd2 0x1d943b5897f0cea 0x26fc155894b0322)) (q (w 0x1f9c49389e4937f 0xaac1a788851a52 0x279c63d87e8924f 0x19d42ea81871766) (w 0x249c3b2876b12fe 0x252c0c889bf037e 0x14644b1895d09e2 0x2b8a4dfc2ab069e))) (q (q (w 0x22543e387a50676 0x3d46ce49e58556 0x5a424187f3097e 0x1d944bf8c8d106a) (w 0x20d6155876b0cea 0x22943d388090f91 0xaac34e86df106a 0x33240d3480993ca)) (q (w 0x2a820d3c8090322 0x19d43f4878318f2 0x249c155876b106a 0x11e40df85449013) (w 0x1f9c0d08780924f 0xf6c25d84831a72 0x249c40481910a8a 0x257427889bf034e)))) (q (q (q (w 0x69e1a7851912c6 0x30aa404c65b1129 0x23544e0813d06f2 0xaac1a7865b0fb2) (w 0x279632d88a4937f 0x248a4dfc5d5137d 0x26fc65a49e7878a 0x14640d3880913ca)) (q (w 0xde436641a789e2 0x1f2c641823d027a 0x2722366c2ab115a 0x32344c687e71592) (w 0x28d43f549bf8556 0x77c4bf88ad0f96 0x20d615588350eca 0x2f6a4dfc98d137e))) (q (q (w 0x26fc3e4889f06f2 0x1754527818718f2 0x147c1d58a6d0906 0x13c42e882f7077e) (w 0x26fe15581a7131a 0x1faa41ac98d1069 0x77e0ef87cb032e 0x26fc45088351121)) (q (w 0x1faa41ac1a709e2 0x26fe4568c831516 0x12fc5bd80d50c0d 0x3d425188ee9393) (w 0x331c24184bf1392 0x26fc51b85d105ee 0x1d943b5897f0cea 0x69c4c6834f09e2))))) (q (q (q (q (w 0x4344e444a38556 0x331c477c483097e 0x26fc6ba85d105ee 0x69c4c6834f09e2) (w 0x69c4c684a31032 0x20a425344a38556 0x2a2e1cd837706ea 0xcbc096810d1095)) (q (w 0x6e401e8a8b064a 0x17443c1874f113a 0x131c22984590dce 0x240c36f875517ba) (w 0x13c434e88fd146e 0x203c44c88750bde 0x226c52f83cf114a 0x225c5b58a8b8556))) (q (q (w 0x69c4c684a3110a 0xbdc4e444a3906a 0x120c25f8ac3021a 0x1c744df8d87198e) (w 0xd3c3b2876b12fe 0x293457e4ae38556 0x13c45714a4d8556 0x2932571c51b0a3a)) (q (w 0x13c456184831032 0xaac28d851d131a 0x331c4778d749033 0xd3c3b2897f137e) (w 0x2b2440c82f70556 0x69c4c684f115c6 0x128c45084a3106a 0xaac362818a834f)))) (q (q (q (w 0x20660748b488947 0xfd436080c114d1 0xfd663c82ab06f2 0x32d241ac06b1021) (w 0xcec5e848ef8b9e 0x1fe41bc8d210736 0x12fc07a8d270f72 0x25fc36f84db0906)) (q (w 0xaac64687650d3a 0x69c47784f1137f 0x263455587ea949b 0xaac2788a4d0a32) (w 0x29342e788a0949b 0xeac5934a4d834e 0x1f241fa87e895c7 0x21d444c880f114a))) (q (q (w 0x14b44c684f1137e 0xaac55543f5949a 0x22824dfc5cf0fea 0x13c44df88851516) (w 0x29341fa852d131a 0x44438343f5834e 0xaac54d87ca8e0f 0x26fc4b1895c937f)) (q (w 0xd3c2788a6d0906 0x120c6468a3892c7 0x2b8c2a283db0976 0x69c27885d712c6) (w 0x258e15583f50322 0x14644dfc5cf115d 0x1e0a4b1c1a712c6 0x15143e48bf10356)))))) (q (q (q (q (q (w 0x226c44b85110a32 0xfd40c888ef12c6 0x173c6dd48ef834e 0x69e0d383f511de) (w 0xd6c1598c4312f5 0x61c0b487130cee 0x1f2c366813d06f2 0xaac4568897110e)) (q (w 0x180c18a883287eb 0x2e5c17b85450896 0x241c4ae859307c2 0x1b3630a8637195e) (w 0x177c5b080a503b9 0x10cc0e1834b1612 0x23be54287f4814b 0x1fa44ad8c790a49))) (q (q (w 0x48405c8bd511de 0x15dc26180f50246 0x2941a2862312f6 0xbec1c882711272) (w 0x147c5c5842b0866 0x335c241849b095a 0xfd42128a290b22 0x13c430a8637120e)) (q (w 0xd3c0d386cd02be 0x1f9c5b987f2814b 0x845d98c7f0fd2 0xe440e1818704e2) (w 0x10cc1b983450baa 0xacc31182f30856 0x180c24d851f1716 0xbdc5368a09077e)))) (q (q (q (w 0x28a448384f1014a 0x69c3668ae30c2a 0x1b340ef82ab069e 0x126c3af40a5834e) (w 0x2e5c17b8c0d0c06 0xd3c0528a5f0b26 0x185431b8caf120e 0x23bc45040a5834e)) (q (w 0x2e5c2a280f50322 0x13c44ae859707c2 0x48e30a8637195e 0x2b8c0afc5cf1411) (w 0x120c2eb86150246 0x228407a88ee8247 0x2ec46a68c3a87eb 0x22bc6ba8347068a))) (q (q (w 0x297c2cb8b9707ea 0x303424181230a32 0x241c27880a50bae 0x185431b8a29195e) (w 0x2b0c17b40a5834e 0x29fc45d41239392 0xe7a0d3c88b1336 0xaac3b043f5822e)) (q (w 0x1df409c8cd2884b 0x217c43587c30fc6 0x1d7e64a87648a4b 0x2e1c3cb81a90f71) (w 0x1f1c40e87d28ec3 0x1d944bf84db0272 0x2cc2477c2ab149e 0x1dea487ca15121e))))) (q (q (q (q (w 0x2fba49cc78b03f2 0x27145a347698ed2 0x266e1558d8892c7 0x1c0a4e4c92f1049) (w 0x120c5654a4d898e 0x29fe15584bf0986 0x2a1610681111429 0x270c030814d03a1)) (q (w 0x120c5364a8b82d6 0x5340e883689537 0x27144b18aab925e 0x11141f788d092c7) (w 0x81c18e4acb8556 0x2a2a103c2d718c6 0x5445554afd950a 0x251615589449557))) (q (q (w 0x342a555caab1391 0x215c3fa87b301fa 0x2bdc2224b278556 0x2d1e15583ef103a) (w 0x29b25a4c24f03a1 0xcbc5094b61895a 0x7e464987f09427 0x2544338830d16e7)) (q (w 0x32e25c3c2ab0cfe 0x215a5e8c4ad0966 0x31aa5edc8cb03f2 0x12b42598a671452) (w 0x21c432d881c94cf 0x21ac43084f10d9a 0x145428881230906 0x2f762e7886c8247)))) (q (q (q (w 0x302631b859710d9 0x29442f8bdd0245 0x14dc2298a4c8247 0x31c3f181a50a72) (w 0x1c64388853502d2 0x21c440e88fd0ed6 0x21ac431886509e2 0x31e155895910be)) (q (w 0x1c5643582f70e29 0x217c3f18d711a45 0x1854540886c949b 0x256406386150e2a) (w 0x217c43085ef09e2 0x2f72063c0a50246 0x1f9a063c0c7014a 0x6fc18887a501fa))) (q (q (w 0x2aa434e87810d8e 0x61c2e8819118ee 0xaac42485d51296 0x20246aa895d1122) (w 0x196c0d341239116 0x1e2a0d3c89b118e 0x19fa38ac2ab1552 0x251c5a34c2b8556)) (q (w 0x1b6c35d4b478cae 0x8945c346db853a 0xa2a112c2f711de 0x17b452782970cf2) (w 0x180c30386430906 0x284c49985870566 0x1c5461581f912a2 0x13c411289271766))))))) (q (q (q (q (q (q (w 0x64417b85d5030e 0x896155832f1296 0x19e615586c51a15 0x1e9c49386db0f05) (w 0x25c0fc867901fa 0xcbc11287e9113a 0x252c0c885d5030e 0x25c4cd42258556)) (q (w 0x1f6446a87f90272 0x61c0918225114a 0x252c0c885111422 0x17542e881a712ba) (w 0x89615584f1018e 0x196c3ec8cd111a9 0x8944f28981012e 0x252c0c881870246))) (q (q (w 0x13c42ea81a712ba 0x28d43f041a78556 0x196c112c76512fe 0x212c42d87c110aa) (w 0xaac09184f1034e 0x234440e88a0834f 0x13c45618483196a 0x69c09185110a2a)) (q (w 0x1b1c07a89528d8b 0x120c34e84bf0c0e 0x1b6e15584f1103a 0xbdc197871591a2) (w 0x23543af87f891df 0x23bc4a9c2ab0fb2 0x2a5a477c4f1196a 0x23bc4504a4f8556)))) (q (q (q (w 0x1b163628123034e 0x212c3e0822510a9 0x32d409184f10d8a 0x333a091c2ab034e) (w 0xf5c263897f01fe 0x28dc3b286c11a66 0x1f9c09c82ab13c6 0x222444288950f8e)) (q (w 0x1d7c3f541a7910e 0x89615587cb115a 0x25fc3fa8a350fa9 0x263446882ab0eca) (w 0x77c0d386c59142 0x26342f784f10ba2 0x174442b475f8246 0x284a3afc75f11df))) (q (q (w 0x19fc14b862d8c5a 0x223463b8d5b152e 0x263444388951092 0x2a6c40e467f8556) (w 0x30426386e29537 0x162429b8095011e 0x1c7414589330622 0x1b7447c86bd1426)) (q (w 0x7e41cf86d50db2 0x21522c4c2ab065e 0x1a3a36ec84b1536 0x16245b282970c5a) (w 0x1fcc464809703f2 0x2a6c40d88b90fa6 0x89668f8953044a 0xe6c146837d1369))))) (q (q (q (q (w 0x161c50986d90d5a 0xa6c08080ff0bda 0x7e42c48679052e 0x227444b832f012e) (w 0x1f2444f88a50fd2 0x77c1128899101e 0x61c33f8d1f0dba 0x13c4571898d0baa)) (q (w 0x147c218842b0822 0x48c3af82f7077e 0x356c0d342258556 0x1b144c688871092) (w 0x13c42f78123044a 0x144428a89768247 0x232c5ce878e834f 0x1ecc4b0892713e2))) (q (q (w 0x19e45b280fd0d22 0x1fd419781f9012e 0x61c46c87d51196 0x22440d388a10556) (w 0x48c2eb85cf0bb6 0x69e09185cf10ae 0x8963e781970fdd 0x1ee4316c1ab0ee5)) (q (w 0x15145f8867f9492 0x1b160c88511044a 0x131c6ae41a7834e 0xe6c29b853506fa) (w 0x14d615586d90e36 0xf340138a1f1459 0x254418880f50986 0x27bc14d82990a6a)))) (q (q (q (w 0xcbc0fc8589052e 0x21fc3ea88cb115e 0x13c446c88bd103e 0x2b8c4c688910822) (w 0x147c0c385cf10ae 0x48c2eb8b610bb6 0x77c15581a715c6 0x17444484123834e)) (q (w 0x1fa40a580d8834f 0x12c04b80950182 0xa2c49983110392 0x23e435e8709050e) (w 0x347c197839f0daa 0x234457a881c81b3 0x13c40d385d11142 0x297c1e18519131a))) (q (q (w 0x31c091838b12e6 0x1b1c6a3839a8297 0x1a7414d82990daa 0x355463b8a9711fa) (w 0xaac444880b112a 0x225c36d88ac834f 0x2e40358aaa8a6b 0x1ec40dc803d13ce)) (q (w 0x3d407e878d126a 0x36433c8297053a 0x5943f988c903f2 0xaac19785d5030e) (w 0x279c41a80b88b13 0x1e9c0dc803d0936 0x3f43c18935097e 0x19e414b829d01ea)))))) (q (q (q (q (q (w 0x22743f481f901b2 0x13c419785890db6 0x14644c68165014a 0xbdc1c5897314be) (w 0x36615585d5030e 0x30343218c190bd9 0x11443c986010c0e 0x20744818bdf0906)) (q (w 0x229446a88b307de 0x17540c381a701b2 0x26340b280a509e2 0x48c1c589730a32) (w 0x31c0a582f705de 0x1c5445040d98556 0x224446c82f7065e 0x48c28c898d01b2))) (q (q (w 0x5043f040d98296 0x114c26381690e06 0x1d944f18a3712fe 0x213c4268855103a) (w 0x364425884910b6 0x14644c685ef09e2 0xe2c4b98a5f079e 0x3661558123018e)) (q (w 0xacc0f686730a51 0x544335836f0e46 0x1c7c1db804704a6 0x1ecc24d89e70986) (w 0x3f408080ff097e 0x1fd40fc867901ea 0xcbc40f887f1196 0x236442b85a30bde)))) (q (q (q (w 0x176c0c385d71122 0x25cc52f80d90b9e 0xaac09180c70716 0x69e59688b281b3) (w 0x7b642681a50fc1 0x6945b586db0fe5 0x26340a582f70a6a 0x69c0f6832f1592)) (q (w 0x52e091851901b2 0x173c0d3cdbb115d 0x48c28c80d90296 0x48e1558b4681b3) (w 0x28e20a5c9e10e31 0x38c3f945298556 0x16644708c8081c7 0x174417b897b0f7a))) (q (q (w 0x162630a8a288a6b 0x19ce1c483851ab1 0xe2421585350b12 0x2e2c28f8649070a) (w 0x1854063883f14ce 0x2e2a29ac0d90d9a 0xbdc5b0897b1ac6 0x2b8c06c8615018e)) (q (w 0x19e661d8d8a8c93 0x335c2568b8b0712 0x241c51483470c92 0x31c3668535195e) (w 0xdba29ac0d90c2a 0x2f9c08985b11a6e 0x17fc2a2844b173e 0x30341f08b970936))))) (q (q (q (q (w 0x1854063895d0c6e 0x14d45d8855d0bae 0x28a461d45ff81b2 0x2d845c583850712) (w 0x185406385ff15c6 0x36429a8bb10bae 0x74c0a8817a8a6b 0x2e5c4f3811f0242)) (q (w 0x9e44bd883305b6 0x165c4838bed05ee 0x18541c586370b26 0x16c45e58c3a823f) (w 0x287408f8bb10b86 0x25cc52f8615120e 0x146c28c8aa30716 0x31c06c85350a3a))) (q (q (w 0x61c6b88122818f 0x21ac438865b0baa 0x13c443682ab10be 0xbb206cc0a510c2) (w 0x25744e1816b0e0e 0xb6452885630c8e 0xaac47887e6823f 0xfbc3ae84d88247)) (q (w 0x48c4688ab90556 0x11445f88bb313de 0xe1461d822f07ce 0xc944ff876117da) (w 0x2c0c4c780f5021a 0x32d426184830bf6 0xf0c561857f0aea 0xbdc2a98b9912ba)))) (q (q (q (w 0x13c428a811f0aba 0xaac06c80c717a2 0x5ac030815c8247 0xb6452886471386) (w 0x1840b542799732 0x27bc4a240619386 0x70c05c88af17aa 0x8bc1a081df131a)) (q (w 0x30a40078b030452 0xdcc32383850712 0x2a1408a898f00c2 0xec416b84f10bbe) (w 0x2f4428f84330856 0x31c06c812304f2 0x191c03081148247 0xbdc2f18a5117ca))) (q (q (w 0x36413c82d70246 0x4560638b2f018e 0xed412b89e713fd 0x25cc0308be518a2) (w 0x14741c58a8b02d6 0x36416b8bd1022a 0x2945ee80d9818e 0x342c19d8acc822b)) (q (w 0xaac46c87f50f66 0x4344c787611122 0x5ac487837301ea 0x47c2eb85db0b6a) (w 0x45406c85cf196a 0x2ac457411f818e 0xaac65a890f0222 0x173c08f85d70bb6)))))))) (q (q (q (q (q (q (q (w 0x47e063811501b2 0x2bf45458111121d 0x45408f838b0bb6 0x61a06cc0c701b2) (w 0x1f0c43085df149a 0x45615580a510c6 0x1c4c36f8777120d 0x2e2c241837309b2)) (q (w 0x45417b8b610c02 0x13c43e18ae3035e 0x218443583ef0c2a 0x1b344ac886310be) (w 0x45615580a501b2 0x2e5c17b831512f5 0x297c48386370b26 0x36430a80c7022a))) (q (q (w 0x257208ac0a510ce 0x47e43386151812 0x47c57185d702bd 0x36408a80a50c2a) (w 0x287434d8bc2823f 0x219c30a8d4d14be 0x31c0528115023e 0x81c61d40a581b2)) (q (w 0x75403083850712 0x32e424d8baf150a 0x318c48341158c2a 0x2ebc08a82f71a92) (w 0x29606380d9014a 0x6442a2847d0cfd 0x29b45b086c8818f 0x29bc28b40d9814a)))) (q (q (q (w 0xc8c5f28c26822b 0x48e155818a823f 0x14ea0afc2ab031d 0xaac29b418b8556) (w 0x636155818c831f 0x136a103c2ab09b9 0xaac26c42798556 0xbb6155853885b3)) (q (w 0x11021d8c2ab09bd 0xaac22144338556 0x10fe155843e8883 0x24fa221c2ab0889) (w 0xaac4d044458556 0x136e1558a4089b3 0x292a26ec2ab146d 0xaac33844df8556))) (q (q (w 0x14d615589008a3b 0x1d9229bc2ab0d39 0xaac3b545398556 0x15d615586568a77) (w 0x29aa2d8c2ab0e91 0xaac36045fb8556 0x61e15581868bff 0x2432324c2ab1209)) (q (w 0xaac37d46578556 0x1a761558bfe8ce3 0x31ea35ec2ab106d 0xaac53446c18556) (w 0x1b6e1558c8a8db3 0x27a236ec2ab13c5 0xaac5c846fb8556 0x1c26155896c8e07))))) (q (q (q (q (w 0x32b238ac2ab1079 0xaac54f471b8556 0x1d261558b828e47 0x24da3aec2ab16bd) (w 0xaac6ce475f8556 0x1dae1558d728ecb 0x36323bbc2ab1355 0xaac6c948358556)) (q (w 0x1061558040906f 0x2aa41ec2ab1551 0xaac69340ab8556 0x23861558d0a907f) (w 0x83a478c2ab1399 0x34c429d420f8556 0x193c17d8bc08557 0xed430f8a290c76))) (q (q (w 0x23e646185c50b8e 0x192a47ec4ff01b1 0x321247cc61f11f2 0x1982480c54508ee) (w 0x1f5c43788e9027a 0x11542ac85a68cc3 0x10cc1be856b03e6 0x276c1cb828b0886)) (q (w 0x1c3c36f86b1128e 0xdb409881690e26 0xa9c3c886c30cc2 0x8a45e0825904d2) (w 0x191c32185ed052e 0x18dc1f7832505fe 0x165c45187d71306 0x257428185190a7a)))) (q (q (q (w 0x174c449882309e2 0x174446685cf11a6 0x24040c885d51082 0xeb447c43979186) (w 0xe5e46183971616 0x2c2a22ac9691631 0x27b4421456b995e 0x15ae1cb856b075a)) (q (w 0x198631b859712b9 0xe5c2b58615195e 0x48c4768c90872f 0x1b0e043815e8ad7) (w 0x57a421cad70d19 0x1a5436148f9810a 0x241656984409207 0x452486c06b02f9))) (q (q (w 0x133437641158a0a 0x177c0c3490f8992 0xcfc17c863a926f 0xb361668c4e85f3) (w 0x70a49fc10f1339 0x303a4a2c0b300ea 0x25c220495385f2 0x1ce2e4807292db)) (q (w 0xbb22e4c2591781 0xa524bbc45309ea 0x263e127815916ea 0x167a4cec9870881) (w 0x4dc0c6459f972e 0x26ae07b866c9343 0x57a4e6c1551899 0xa1a48ec085123a)))))) (q (q (q (q (q (w 0x85c5c049e3842e 0xa2405f804f003a 0x1ac40af818d0516 0x2da4f4c2eb0d2a) (w 0x1d8c1764945928a 0xe7c4f4839c8ec7 0x1ac469649e98dbe 0x2a241904a378dbe)) (q (w 0xd14261863f07ba 0x29060d287f69473 0x1e42524c6950a6d 0x25743eb81ab124e) (w 0x290445888c30a32 0x293604d8d509497 0x292c52085411161 0x6743fb4a418322))) (q (q (w 0x61a520ca410f6a 0x8f42fd4a4b8bb6 0x299e267818e94a3 0xdc2272c4e5162d) (w 0xec2534c2d501a6 0x47a535c5f915e6 0x176460e4a8b849e 0xbec3274a97889e)) (q (w 0x1fe254dc6210c76 0x152c46a4a9f81c2 0x1c2e38583b09547 0x632554cd1b0b79) (w 0x1b0a555c6ff0d2a 0x32224cec087133a 0x18dc6548ab98cba 0x2b3632e88ae9587)))) (q (q (q (w 0x140c2ec86cd14b1 0x32d465781610a7e 0x58429f8447159a 0x174c65a8caf159a) (w 0x32d42ee86b28d9b 0x22c435f884c95a7 0x229c43b88ab115a 0x174c5694ad78cba)) (q (w 0x7a455c46cd8d9a 0x22b2569c1eb03ca 0x196c4384af38cba 0x2bf632e88aa95eb) (w 0x2c661a4834718e5 0x21b2596c65d1099 0xd1c3204b47857e 0x197445846419952))) (q (q (w 0x2dae32d88d496bf 0x25325bac65b185d 0x319a5c0c92d031a 0x221a5c1c89f19d6) (w 0x29aa5c3c6cd0cba 0x16f2535c4890586 0x8ec5544b8b8e72 0x5245354aa98482)) (q (w 0x2ae41a186228293 0x25ec30082f301ba 0x31f40c64a6b931a 0x1e125c8c2b30262) (w 0x2e1c0448b9d8cba 0x2e7e1538ab88113 0x17cc3a586951701 0x120c09886090a96))))) (q (q (q (q (w 0x13a45bc864b15e6 0x10b45b88ad30b9e 0x148c22a8b5f08fe 0x11564c68acd0d9a) (w 0xd7223fc5d5030d 0x2dd2133c26704be 0x148e0f581e503d2 0x15025b8c6cd1121)) (q (w 0x2cfa5bac519037a 0x5b4436864f057e 0x120c56685411896 0x112c2614b3f89d2) (w 0x34644c483b714b2 0x6ec3fa878f180e 0x114465a86cd19fa 0x2b342a081910a7e))) (q (q (w 0x51c1c5886c8897 0x1fd40e089890306 0x2a0c24f80d101b6 0x12fc2408a79085e) (w 0x6442288cb5126a 0x1e3c22588a10a82 0x2b3429f86cd180e 0x3d44ce87f481a3)) (q (w 0x14fc228878f01a2 0x34656685410322 0x2c4432783891ab1 0x170c6ac499d996a) (w 0x193c32586f305f6 0x187c31d8a29196a 0x32d423c847317e2 0x11ce566853f117e)))) (q (q (q (w 0x1a6c1a182771ab1 0x241c5418aff116e 0x301c06883b714b2 0x32d4366844b08e6) (w 0x1ba068cacd0a7e 0x356438f8a3d0c6a 0x2fc465a833f0222 0x1504090853f117e)) (q (w 0xbec513406f959a 0x26243fa444b8c42 0x27ec1db84ed0262 0x36dc03784738986) (w 0x1e3c2a0819108a2 0x2b3429f88bf17e2 0x484239406f81a2 0x644228806f0696))) (q (q (w 0x22fc5f8878f0a82 0x2b34068844b0a7e 0x277c42b406f996a 0x1a340958955021a) (w 0x7040ad8aa10086 0x4c4066886d0fea 0x13b41b9838f0712 0x356453c84230ca2)) (q (w 0x311446b86210902 0x1b3403789070c76 0x3442a08191196a 0x14fc45f8bf10f1e) (w 0x42c0ed406f959a 0xe44066880d0256 0x108c32884ed16b2 0x3114119848114f2))))))) (q (q (q (q (q (q (w 0x1b340dd83490c7e 0x78c56685410a7e 0x56e65a8a2903c2 0x2fc40ad81c10a81) (w 0x56e566853f117e 0x10cc07a89030dfd 0xd2e04383e913f6 0x1d0c0888b3f10ad)) (q (w 0x76c1db868d0986 0x4c40a989891542 0x1fd41a584ed16b2 0x15040c8845102b6) (w 0x22fc5f8878f01a2 0x185446b8acd0a7e 0x1be65a806f1452 0x18ec514899d1211))) (q (q (w 0x291430f8a27147a 0x2b3465a86cd00de 0x117c220406f81a2 0x12341f580930dca) (w 0x2a44bf8947040e 0x48c0e0868d0d22 0x121425f80f50242 0x21fc40f865d0906)) (q (w 0x22841e784f1117a 0xf7431f83b711ae 0x15140c8851114b2 0x257436680a515be) (w 0x1fd468c8cb5117e 0x2b3403785190a06 0x56e6e9818681a3 0x2d942f980970a96)))) (q (q (q (w 0x1c4c38686950e8a 0x1fd468c80d104f2 0x14643ea88a109e2 0x64453788cb11ae) (w 0x18dc3048adf0a8a 0x1b340528a5907ba 0x2b344ae85110a06 0x1be0378cb5117e)) (q (w 0x18da068c5cf15e5 0xd2e5408279981a 0xf3e6578b0b0c3e 0xfae2e285bf147d) (w 0x1152225c5cf00dd 0x17b42ea81870112 0x19442e8827115fa 0x2261d5850b105a))) (q (q (w 0x1b2222ac6470c6d 0x11ce325845f8c3e 0x11e64c68a6b120d 0x15842cb85eb1041) (w 0x12045aa8b0a8903 0x119c4e744818ac2 0x10cc1f7846796d6 0x262434883b7128e)) (q (w 0x6444f2813916ca 0x2c2c4c080871202 0x1bc29f84510a46 0x261c550448d931a) (w 0x2da41f481310866 0x11dc246848f09d2 0x64429f8b0b08a2 0x1e4c04381bb0fb2))))) (q (q (q (q (w 0x148c48081bf0cb6 0x12364c0898d00de 0x173c09c899b16d5 0x1234278850313ca) (w 0x196c3c987d9010e 0x6444c081bb037e 0x1bc4c685231202 0x196c09c87d8891b)) (q (w 0x17540c380971336 0x14644f285cf16d6 0x6444c084f10a06 0x1bc4c685231202) (w 0xe2c2f386508d37 0xfbc1db84668bcf 0x1a444a384330882 0x2c2c0c88981124a))) (q (q (w 0x7042f38af508a2 0x14fc291890108fa 0x1bc4c6848d0d36 0x179e32d879288cf) (w 0x366c1f5816d0ca1 0x21c23389e5091e 0x2c2c23e81c10bce 0x1b34246869b0a7e)) (q (w 0x263429189011302 0x2aac219416d80de 0x2da41f4813108cf 0x25c23f448d89d2) (w 0x2572291c06f129a 0x11f44be80870f12 0x2fd45d945e788ee 0x17b42ea8187012e)))) (q (q (q (w 0x165c31b86210c86 0x179e2f38caf12ba 0x179c29f8c1308fd 0x5b403786cd0a46) (w 0x179e5aa85ec8a47 0x2b0a34dcca90c6d 0x165c2f382a70552 0x2b4c2858507076a)) (q (w 0x1c4e037816d0a06 0xed42cb8d1d0bcd 0x140c569850b0a0e 0x2036389806f02da) (w 0x189458a8ad712b1 0x36cc356482182da 0x8f4495891d0d56 0xdb2355c54b0a46))) (q (q (w 0x1aac4ac83691722 0x182431f83251042 0x79c22a8269154a 0x174457e854b101a) (w 0x77c4a68523030e 0x173c5798b5f0a1e 0x165c2f38297130a 0x2b4c2858507076a)) (q (w 0x1c4c5ce806f02da 0x115603785d50a06 0x3d424188430d85 0x2bf42a584c30976) (w 0x25342e785d115e6 0x18241ed898516be 0x165c23d8b9d0c6e 0x1154355c16d00de)))))) (q (q (q (q (q (w 0x141c56981df076a 0x1156281850b0a1e 0x187c2e380890769 0x25a458686371572) (w 0x1bc0b68c9708aa 0x2ae41c48c228113 0x2b7432889dd0c6a 0x123c24a83b50b8a)) (q (w 0x1b340448591181a 0x175464b845512d2 0x17b2044c16d00de 0x171c32882710d56) (w 0x2242cb8b0d1572 0x11540b6806f192e 0xedc1f484428113 0x3d409884c309da))) (q (q (w 0x1a544a3815f031a 0x2ae224ac74b0e8e 0x3422e2ca3d1452 0x1aae2e88afd0a96) (w 0x1712356c06f0be6 0x1716327863b05f6 0x17da355c6ab00dd 0x2fba389c4db15f6)) (q (w 0x17cc1a4848313b2 0x25641c486ab1572 0x2cb41928713057e 0x148c4a684950112) (w 0x18545af86210c12 0x2260b684550b8a 0x173c2418b8d15e5 0x18fc6978c0d15fa)))) (q (q (q (w 0x253424a806f0d9a 0x18545af86090a46 0x1aae0b684550b8a 0x19441f584830d59) (w 0x18545af86ab0112 0x1b3424a85c50c12 0x1154291816d00de 0x171c58d4089929a)) (q (w 0x25340ce894e892b 0x2ae465486d68b8b 0x77c24a85c51a8a 0x11540b6806f0112) (w 0x2b9424783ea8113 0x14fc585847108ee 0x1b3422a89690112 0x110a044c16d00de))) (q (q (w 0x3f41f7815f130e 0xedc4ad8b2d15e6 0xd2452c8b0b129e 0x173c514863f0c3e) (w 0x325c0f280890a46 0x16644c281e101c2 0x179a1f5c16d00de 0x36431f8adf0452)) (q (w 0xfac2e88599130a 0x5b403780890d9a 0x31e28c80c687d7 0x5b40378d450b89) (w 0xfac0c8890107d6 0x15021f5c06f03ca 0x31e0c8806f018e 0x11ec3208b9f0bcd))))) (q (q (q (q (w 0x5b40378a5f0b2e 0x77c4968ad307d6 0x2ae222ac0c70b8a 0x343455c4471892a) (w 0x77c2e28455092a 0xfac0b6806f018e 0x1a342a58ac4818f 0xfbc4928b5f0b72)) (q (w 0x2bcc4ac8aff0caa 0x32a45778b11071a 0x164424a8afd1572 0xfac291816d00de) (w 0x2244ad894d018e 0x115434d847088ab 0x11561f5816d00de 0x16b420f88e31551))) (q (q (w 0x1c941dd81490b4e 0x266c559854b0e66 0x2d7c346868f19de 0xfbc23c86c1028e) (w 0x2c4457982f712b2 0x148c0f38ca915de 0x2244ad894d018e 0x164457e858708aa)) (q (w 0x29b20a4c16d00de 0x2ae42e38a8308e6 0x1b342cb85910292 0x2241f5816d00de) (w 0x107e32e89988293 0x5244c287fb1565 0x22422a841f02da 0x11564a680c70a46)))) (q (q (q (w 0x187c22a83ef01a1 0x256c0b6806f0c6e 0x5b20a4c1490112 0x266c06844558c6e) (w 0x165c068ca5f083e 0x148c0b6806f08aa 0x256c4a68ad3018e 0x107e0a484f10112)) (q (w 0x31c29180d100dd 0x2244ad894d15a6 0x179a068c14909e2 0x2ae43238adf17d6) (w 0x3442cb83eb0c42 0x5b420f861500de 0x266c0a389590262 0x13c4063844b15e6))) (q (q (w 0x256c4a685230292 0x48453f40d18112 0x146415381c10c7e 0x252c58585e709e2) (w 0x148c1d6859708ee 0x1bc0f4816d01a2 0x51c292414987de 0x11f405e83891336)) (q (w 0x257429f8651092a 0x34406385230d9a 0x168c03785c703d2 0x187c58541498292) (w 0x524278841f8c96 0x171c0f4816d01a2 0x32c4435414980de 0x7041a28961179a))))))))) (q (q (q (q (q (q (q (q (w 0x9a44c181870d22 0x17545b28297054e 0x17443f987d30bce 0x257450885cf0b2e) (w 0x31c29185110a32 0x79c0b683970bde 0x3440f481491202 0x7a42e3841f00de)) (q (w 0x526037816d01a2 0x31bc225c2fb1305 0x2c2c30f89cf0caa 0x17ac5398c6e88ab) (w 0x32bc22a44718b7e 0x260a22ac53f08e2 0x11c62e78c6f0dea 0x158432189410769))) (q (q (w 0x1154288851508e2 0x187c2888a7a88ab 0x1204037816d01a2 0x11c6037816d01a2) (w 0x11ce0a3870b1249 0x51c2398af71565 0x524070845507de 0x1bc06883eb018e)) (q (w 0x10ca239c16d0a46 0x13c44a3853f08a2 0xfbc0c6899b0d22 0x34436683ce88f3) (w 0x1f0a1e7c16d00de 0x117a240c72d035a 0x14fc1e7865508ee 0x4e424085191aae)))) (q (q (q (w 0x11c42e8847308f2 0x1b340a480e108aa 0x31c1f580890a46 0x5b406883970bde) (w 0x112c47340c780de 0x188433086210a7e 0x224063889b02da 0x21820a4c06f01a2)) (q (w 0xd144258bcd0d7e 0x260c0c381c1064a 0x227c2ea8c8f04d2 0x14f42e785970bce) (w 0x17bc312851912ba 0x240444c8875072e 0x35e42e8889d1136 0x5b406883eb0292))) (q (q (w 0x107c04480c700de 0x226c0a48d790b8e 0x2241f580d1018e 0x107a037c06f02da) (w 0x1b344048b871116 0x187c532806f16e2 0x222c404853f1616 0x1bc5b88b870d9a)) (q (w 0x1bc2ea8b708113 0x217c1348bcc818f 0x8a431086bf18ea 0x61c4c18637064a) (w 0x21cc4448849018e 0x165c29e85e70cb6 0x2242e7888f12ba 0x240440483970bde))))) (q (q (q (q (w 0x22345b8888b170e 0x702063c6cd00de 0x18fc63a8345054e 0x14640638c97161a) (w 0x165c480853d0bce 0x2244458b8712ba 0x1bc5b886cd1012 0x1be0378b710ba2)) (q (w 0x193a044c9e115b1 0x1bc04440c792de 0x218c3ee87ca81a3 0x27844d7414980de) (w 0x2182134c06f02db 0x9a21e7c7650ad6 0x1bc1cd43eb86e6 0x112e0c88268883f))) (q (q (w 0x5b222ac1b11079 0x6a4552847186e6 0xd145fe87a50f8e 0x18dc31d8597064a) (w 0x325c6c08c750b8e 0xa6c0f987028353 0x1f7c2d684170ab2 0x7ce29c8733047a)) (q (w 0x7cc239c5d51061 0x152c2fa82b903e7 0x30ac3a285cf111e 0x29da23bc2591016) (w 0x179c15984818c6a 0x1d1415383a90bea 0x152c22a8c2b0f02 0x194444585cf111e)))) (q (q (q (w 0xe242ea88310b8e 0x1854449847710be 0x22340d486090c3e 0x115664b8d8118ea) (w 0x2574443890f09a1 0x171c439865109e2 0xccc40583370cde 0x360463a82591112)) (q (w 0x187c1da8411192e 0xc9431f85971116 0x1bc2e881a908aa 0x7cc42f44118ba6) (w 0x223c2a584110712 0x202c22a83330b9e 0x18544498259111a 0x360463a806f0352))) (q (q (w 0x7ce2e885d3192e 0xacc2fa87451855 0x223c2a585d514ee 0x7cc3d283450b9e) (w 0x224c3048c97111a 0x1bc2e881a90c2a 0x259426041a98ba6 0x195c2c383b70c7e)) (q (w 0x17544188c770ade 0x30ac3928951111a 0x1bc30486710906 0x224c0d488490ba2) (w 0x31dc23941f38ba6 0x7cc31b85870ade 0x6a46158725111a 0x7ce03785d30ba2)))))) (q (q (q (q (q (w 0x374552838905b9 0x18043018d0d196e 0x6a448386151066 0x152c0f944118ba6) (w 0x168c17b84111126 0x7ce2e885d3111a 0x174c0f985cf111d 0x104627882ec83e7)) (q (w 0x1af222acb8f0a71 0x100427744738272 0x11de50585748803 0x13064a585170a81) (w 0x2e2268c8e50245 0x18da23ac07708ea 0x276c2ba45238aee 0x1ac436382b08a4b))) (q (q (w 0x37606e82de8563 0x14f667e892712b9 0xb222b5c2e70cd1 0x18845f643298652) (w 0x1bd45eb457783ce 0x171610e8ada8b23 0x33622f5c1bb0981 0xfbc23b4621860e)) (q (w 0xdac4d8836888ef 0x19761d485ec8c83 0x173c5cc8d6d0c81 0xec2169c2d303ce) (w 0x13fc2a0466187de 0x5c11d89b28d37 0x17fc0c6835d0096 0x14e44aa853b0cea)))) (q (q (q (w 0x1ab603784248d57 0x1af6274894909d5 0x1f7235fc8fd0a7d 0x2bac2fc46cd832e) (w 0x2344615854b0e8a 0xacc46b85db00de 0x82c465836902d6 0x1c7c17f8c568daf)) (q (w 0x924639824f17da 0x80c45f86d704a2 0x1b5e10186730412 0x1c4e0a681510e3d) (w 0x1e3a396c6d70641 0xa5c0d082950132 0x1b5403783990736 0xe661b9832513c2))) (q (q (w 0x93c36b806f0fea 0x56461247478e5a 0x28542f085df09aa 0x1d1c36b800d000e) (w 0x1d2e14b80888e8f 0xdcc1c58da50735 0x22fc61e8b4314ba 0x1d1c16a871f0596)) (q (w 0x278436a872d064a 0x1b5c50a85db00de 0x1fd40d0818c8ecb 0xa5403f809d0f1e) (w 0xe241b68c590262 0x14ec33a87650492 0xb2c36b8a150bb6 0x1bc3a382d50e3e))))) (q (q (q (q (w 0x1e3c6d787f48ecb 0xa541b9809d06da 0x224404482970736 0x1b7c29d86750bc2) (w 0x6743fa409d8a6e 0x1ecc192806f013a 0xd0c6ac8249068a 0x1c7c165872d0eca)) (q (w 0x27636b874705aa 0x1cb619e83411ab1 0x27636b809d0645 0x136403f8a8b0529) (w 0xc5c07a87f5033a 0x1bc114809d062a 0x2f4c02d83708daf 0x1b5c3d94747849e))) (q (q (w 0x2f2a36bc72d1ab2 0x47c5e5472d849e 0xc5418b86d70e5a 0x13441cd46d7813a) (w 0x1fd41b98131033a 0xc9407a836906e2 0x1b5c124809d062a 0x13461a287b300de)) (q (w 0x27fc08483990e3d 0x29a426887f500de 0xc5436b824906d2 0xc7418bc09d062e) (w 0x1bc0cb85fe8733 0x1b5e3ea84d18fea 0x4c41cc82090e26 0xe6604e80f506e2)))) (q (q (q (w 0x2f8c14b807f131d 0x65c68c842509b2 0x120c1c587d509a2 0x1fd461587450bf2) (w 0x17841b9809d01ea 0x176c46888cb0a96 0xacc2ef806f11ae 0x13461cc82d706c6)) (q (w 0xdb409889c50dad 0xa462c82948daf 0xc642ed86d716ee 0x13441b4816b0596) (w 0x1c7a268c09d01ea 0x93c6d1471398ae 0x1cb6268809d062e 0x93c39682090e25))) (q (q (w 0x1c7a268c4d1062e 0x274389c10f0222 0x1d9603785388e5b 0x20262fa87fb8e86) (w 0x232c2ed88d10a96 0x182418e82b311ae 0x1362406c3171606 0x1e3c3fa806f0342)) (q (w 0x8b414a807f0132 0x3d42ef880d0c72 0x1344396824f013a 0x1fc26c4099862e) (w 0x1f540378295032e 0x26461e8c4d04e2 0x27407a88bf06c6 0xc743fa872d049e))))))) (q (q (q (q (q (q (w 0x93c36b4099862e 0x1cb404e80f50132 0x1cb412783988133 0x26604c809d0632) (w 0x21c204ec5250b59 0x76c1564317865e 0x51c436431983ba 0xafc2fd43999142)) (q (w 0x1a540af87f489a3 0x234c11e87028a4b 0x337c0c6463990de 0x404193832b06ee) (w 0x136404484250d2a 0x199a36bc06f0a6e 0x624666835b06ea 0x14746628d028e5b))) (q (q (w 0x19dc15a872d0bfe 0x24c15ac06f0a6e 0x1b5c1bb832b011a 0x278436a839d073e) (w 0xd441cd46d780de 0x1bc10a821b061a 0x20362118a5a8e5b 0x2fda410c0fd107d)) (q (w 0x6ec2a1482d8372 0x5340bd45438a32 0x20ce04b84429063 0x1b62421c1a111f1) (w 0x70a45bc31f0566 0xdb432880b102de 0x25146b3827504e6 0x59a0b7c2cb0712)))) (q (q (q (w 0x1bc3b285ff0e86 0x1ea40ce87ea82cf 0x265c45548e39aea 0x2cc136825691cb) (w 0x14541c48baa84db 0x23e60888dac8a2b 0x9ec0b382a70c59 0x340402a8609162e)) (q (w 0x1744326813100c6 0x171c1c4824b0eb2 0xacc3fb80e103c2 0x268c47c80f505ae) (w 0x30443b0462d862a 0x1bc2ff819103be 0x544066827b054e 0x1d64326813100aa))) (q (q (w 0x7842e383890496 0x1362066c9a3000e 0x325c3de48fd80de 0x23e407a82cb019a) (w 0x33631683151346 0x228c316c13b113d 0x4ee09d87d29207 0x240e48181390fae)) (q (w 0x240c3e881391139 0x1bc3b285ff0e86 0x2426037853a9207 0x25bc48ec6471439) (w 0x135402f84ed0eb2 0x251647c8159000e 0x9c43de822d0c7d 0x56426a8945131e))))) (q (q (q (q (w 0x268c47c80070596 0x240c3f344d5862a 0x2526257849e928b 0x18fc4a485df1819) (w 0xc5416b84d50c76 0x1d8226ac18705aa 0x23e43ac8151021a 0x32a4a6c3151346)) (q (w 0x18ec30f863f0466 0x306a065c1910ec2 0x19440c0836d086a 0x32c568851902a2) (w 0x33447c82cb129a 0x238a21ac3150322 0x178a21ac435021a 0x253e3ac894d963e))) (q (q (w 0x25664d18ad102a2 0x1bc51781670fed 0x172c4a687bc82cf 0x135413e89a30596) (w 0x25124a6c315019a 0x4c40ac816782ce 0x306c1da836d0b26 0x10d407a82b3129a)) (q (w 0x18fc31d861f0c12 0x268c26a827d12b2 0xc5416b88f9019a 0x17046b087bc928b) (w 0x18fc32889451406 0x268c165863b0c3e 0x94c27245c1862a 0x182458f816684a7)))) (q (q (q (w 0xf940b741678c76 0xabc08682cb0f7a 0x10ac0b387bd04f6 0x16c0ac80550a3e) (w 0x3d4159836d0262 0x18fc30f8435000e 0x268c31d864304a6 0x135413e89590b82)) (q (w 0x23e41658315019a 0x149429b416785ae 0xed4516806f1766 0x1d64116859d0466) (w 0x17040b3805d06ce 0x3d431d863f0c3e 0x135418a89a311f2 0x9ea0b3c435019a))) (q (q (w 0x94c2f1416f8496 0x18ec31f86430b26 0x59c2e0851912ba 0x268c06688f905ae) (w 0x59e26a827d062a 0x8b64d1848b129d 0x178a119c9490c75 0x8b431f82330af2)) (q (w 0x9f40b383631a12 0xb5447c80cd09aa 0x3032157c31505ae 0x8b411982af0bae) (w 0x9f40b383631a12 0xb5447c80cd09aa 0x59e18a863f05ae 0x20ca116c06f145d)))))) (q (q (q (q (q (w 0x22ba157c8e1130e 0x27bc21243e597aa 0x32c3ac448b8136 0x268c47c82cb0716) (w 0x32e21a8363062a 0x16741ee8a970eb1 0x1faa21ac9a3188a 0x240c3fa44d58bfe)) (q (w 0x177421a896f14be 0x182431f89a30bb2 0x265440444358c76 0x240a272c7f70fe2) (w 0x15c032818309da 0x1bc2ff813106da 0x564560405789ca 0x3c402b4525800e))) (q (q (w 0x187c21a810d01ea 0x3d4159863b0c12 0x3342ee85d90196 0x59c16b82cb062a) (w 0x139202bc2d511f2 0x182432385251206 0x3d42ec85dd0c76 0x32c15980570716)) (q (w 0xb5418a88f902ce 0xdcc245405785ae 0x174050836d030e 0x33447c805700b6) (w 0x15e03780cb02ce 0x1b6003806d1b4d 0x22da050ca491249 0x48c3fa40cb81ea)))) (q (q (q (w 0x26b463940cd8d2a 0x4c40be41678446 0x32e06585fe886b 0x2abc245c50302b9) (w 0x9bc2c886511386 0x15c19045258496 0x27fc0dd85248af3 0x9bc6b385ed0c6a)) (q (w 0x78453b860302d6 0x17b2292c38905ae 0x8a411885918c8a 0x89c2c842318c06) (w 0x31d41188b03158e 0xb4c2e785250c82 0x284430185d50ba2 0x222c16b8b991562))) (q (q (w 0x2ac450885450ba6 0xb5c2e98b991116 0x270c27180a4844f 0x28cc1c485c70ca2) (w 0x2252118cb990ba6 0x278436a8cbd192e 0x173c320837300de 0x1754169823118ea)) (q (w 0x89c2e9888705ae 0x89c6a087a4844f 0x174c169823118ea 0x2852113c2d70baa) (w 0x30d2018c0330062 0x25d2118ca6904d6 0x286413581671876 0x59e17d822305ae))))) (q (q (q (q (w 0x9ae0b58c3503a1 0x35c1188cbb1465 0x270a169c00d14d2 0xb5c18f832302ce) (w 0x154c2bf8b3082cf 0xb4c1918167122a 0x30ea169c2d70012 0xbdc2da8bcb1a92)) (q (w 0xc8c18f82230afe 0xe2400544e385ae 0x88c30182ff0ac6 0x149616b8323063e) (w 0x2c2928ca30a61 0x158c1918223041a 0xb5c18f860305fe 0x31041c48060841b))) (q (q (w 0xb4c113820d039e 0xbfc2b183230446 0xb5c18f84e30c06 0x5ac1c48c40841b) (w 0xbfc10682910412 0x88c27186030ac6 0x83616b8323063e 0x33d45ec8c290421)) (q (w 0x2242108c1e30602 0x1112111c2f70bb2 0x27bc3c287eb010a 0x178c227846902c2) (w 0x2ac6e085b7030e 0x2ebc25c85630c8a 0x16041118a330c06 0x544031805b0ec2)))) (q (q (q (w 0x89c1b980f500de 0x834086836505ae 0x88e16982270e3e 0x2c0c1a180ab13ad) (w 0x6cc4de891103de 0x113c234816113de 0x31cc086806f0972 0x28cc3018ab10ac6)) (q (w 0x93c17b81870bc6 0x74402e806514a6 0xb4c1118a19046a 0x89c106838906e6) (w 0x2242108c2d70422 0x89c10882238bba 0x9aa108c20d0222 0x83410880610222))) (q (q (w 0x8462ce8480841b 0x2c2a113c1e71799 0x89c2e642ff8a06 0x187c06343019836) (w 0x15e418e40c7875a 0x234432e878c888b 0x123c5b44481853a 0xd0418d44e3875a)) (q (w 0xed218dc109040a 0xd0c22245258e0e 0x131417b4531840a 0x77a262cb7d092e) (w 0xe2c2f845799b36 0x41608481048aff 0x29522c8c6150c01 0x142c5a045b5875e)))))))) (q (q (q (q (q (q (w 0x9ae030826a8b6f 0x102063c3b3018d 0x243a040418cb2 0x17c64c887268b83) (w 0x332a2f4c00d0bd1 0x7840364601837e 0xece1d984e280db 0x2d8212ac3fd04a9)) (q (w 0x155c2e243fd875a 0x8462c9821089c7 0x94a01fc3ad007d 0xa5c240425395a2) (w 0x171632d8a128903 0x1232322c65b11e1 0x1bc1ce448d92de 0x10631280408cb3))) (q (q (w 0xfa32dc0d51745 0x43451c403f88f6 0x120645d84808cbb 0x61a22fc61508bd) (w 0xcbc3f047278bc2 0x20262ab856e8e83 0x25a451f848f05fd 0x230c052864a85ff)) (q (w 0x111245bc5630ac2 0x108c20448f183de 0x23e633a89088813 0x1fac4c58a670ff1) (w 0x1e9c07e884a9207 0x25161c589629223 0x1f9c442814710bd 0x19860a38660929b)))) (q (q (q (w 0x21343d4882110c5 0x6324a7c7eb112e 0x58a360c6c11b2a 0x29240c6416380b6) (w 0x68c22c8d1292b3 0xc4417282c892b7 0x6040ef49638626 0x1d043fc49658322)) (q (w 0xc5e18b884492eb 0x25f642b832f11b1 0x1d7e5d989ef0ebd 0x9de57f82771505) (w 0x1cde2d387370865 0x22424c0ccab0fd5 0x37a4c1c7f5012e 0x20a427140df820e))) (q (q (w 0x111e22384ba89c7 0x1e120eec70703b9 0x6ae0db87cb0356 0x2ddc06981d50c0d) (w 0x29c420384bf09d6 0x1fe20dbc913092e 0x30dc4c3c7970676 0xf5c073498b864a)) (q (w 0x29c462e84be81cf 0x20c6074883087af 0x19423f7c7ef12b9 0x25724c6c27104ea) (w 0x2f9c28881e9159e 0x2634281827104ea 0x15140c880d0931f 0x18fc4ae83db064a))))) (q (q (q (q (w 0xa5c5f3898f14b2 0x1444138827503d2 0x10ca4c6c98d0a06 0xbf4093498f87de) (w 0x31e46ca42fd825a 0x26562c9895c9323 0x1c524cbc3790f8d 0x6843bd499b847a)) (q (w 0x26b669e884a933b 0x27a24d7c5890cf1 0x1bc4f7878f0342 0x26c640f88bd10fe) (w 0x26ce3fa81970fa9 0x2d8c51e8949097d 0x1944137836900ae 0x77437940578712))) (q (q (w 0x14540f4805702b2 0xdb45b185c71406 0x15e1c4865104de 0x3d403780cd0a6d) (w 0x15c2a081911866 0x4c42e38a3d03ce 0xe24328826f06da 0x127c0f4844680af)) (q (w 0x9bc1c48b630a22 0x111a066c0570a06 0x140c2e081dd9292 0x19342f081e900ae) (w 0x111e2ee8389019a 0x1934223823103b9 0x140c1c481e9019a 0x94c20540cd80ae)))) (q (q (q (w 0xe2428a85c3049a 0x5ba0eec0570a06 0x5741c48055131a 0x178c638824906da) (w 0x14641c481e717ae 0x3340ee80570a06 0xdb45b1815c82df 0xda462d85e282bb)) (q (w 0x127c0ae836d00b6 0x9d4137851116c6 0x140c0ee80cd02de 0x3361c480570a32) (w 0x140c0f48a6f12b9 0x2fe2066c057019a 0x2634288895d1422 0x15c06689eb0b8e))) (q (q (w 0x122a02bc38903d2 0xb4c13786510a32 0x15c0b580611386 0x39c0c740578712) (w 0x1c641ce839b05da 0x1a3434586850daa 0x8dc33340cd86f2 0x576193832b0d12)) (q (w 0x5be209841b0b4d 0x77610f82170add 0x162465782fb0cf1 0x339a10bcaff120e) (w 0x357c31d42318a36 0x21ac2a58868846f 0x94e5f48854849b 0x163a169c23d122d)))))) (q (q (q (w 0x1a9c12342fb8e62 0x102e49384fe873b 0x1b8a10bc277042d 0x1214618804f0776) (w 0x110c0b783d10912 0x263c40e854b02d2 0x15d44ed894707de 0x27ba223c53b0e22)) (q (w 0x1fd2242c46d08d6 0x1f82244c78f0342 0x1e242f5448b933a 0x6740d085158ede) (w 0x170e04289e88b83 0x1a1644087f70f22 0x9b22e1c29d0b85 0x2143fa426d97e6))) (q (q (w 0x170c29b46e38f1e 0x26360048c1e8f13 0x34ea289c1bd0a25 0x26761cf839b052e) (w 0x60219ec33d17f5 0x1ee03d827b0862 0x312a13dcd990985 0x5440b98175151a)) (q (w 0x25e425884d3093e 0x4b40958205097e 0x315c2ea802504f6 0x30dc16b810d0642) (w 0x4b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(16,515043509127709532471063355532),(18,8892366574258985820313),(21,599232499111764944048062873743),(23,68915671629080378624761991),(24,1094484123408851079),(28,7416311777694326096007),(31,8892249488366194991249),(32,1035928528602734689),(43,123707608981677),(48,1094478076094898315),(52,386605299826214757733571640212996262854666),(54,53199119357152700186869899),(55,129),(57,72845898136035275971076235),(60,923340190273118349),(61,507612242114560930430376452250),(68,70372502667296),(76,131953946189999),(78,576519582752784426),(79,936862535503716487),(80,4722776342873476685838),(82,133605495619790),(83,1058470171944526011),(85,74962256289190918019350625),(94,132505178316830),(99,136903896244412),(101,455617247535904041732648722458),(102,390665426901651063250438003497962490273818),(103,116010826260627),(104,3758489632),(108,1035949424961503432),(110,1089987120515678387),(111,7748434236364347834515),(112,136905372303390),(113,1053962164874338334),(115,25942769225122153660669548427196984680334556897306),(117,64383048328715367900954771),(121,64078972100324597892792456),(130,824242854582894622),(138,8929264588548772438173),(139,136351656902713),(143,6752310067930112245898),(145,1288047087694594070),(146,16616688715104353277841031299877453839),(153,123615100178952994481725446),(157,916146356987535491015058538524),(164,96722330548270654896406560),(165,2891904),(173,16106995758),(174,7870322672225898957079418149060642),(175,1288047087694561294),(176,1026944424327389391),(177,981886983751221391),(179,1094477526070411414),(180,12765628834750780792858),(181,1094478076094898346),(182,70372771168288),(183,1630361895557537869),(184,109412029908202684592807978),(195,1425454),(197,12987084341976047943712),(198,1288047087694594062),(199,12987084341976316444704),(211,16107962401),(212,136905372393550),(213,123155772473377),(214,136905036882101),(217,123155504037921),(219,133606435160283),(226,7416487435122425118868),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,1612345298024603689),(239,15033663521),(246,123157516566561),(249,16712081486),(255,10846928735012546469894),(256,10847144912192706764806),(259,1558296054712582170),(262,133603213631566),(263,74961887142624318423302241),(264,75264672225056010184048814),(267,16712098012),(273,16108019790),(274,15369207841),(275,1089973926376087722),(278,355810211233259542),(280,133604958503069),(281,9187568539678109270162),(283,9187577560622266007734),(289,10994520702001000833034),(290,10994736874783114616842),(291,10994736881380184383498),(294,8634112156672665083962),(297,8634112154473641828406),(298,8670987648569556959387),(299,1053937981860438154),(305,1058448728716075162),(307,1414190210337841178),(308,4026990624),(309,8965964399369407094918),(310,579418808948415062281202778248),(315,136905506914477),(316,1121530463070601422),(317,1035923583082487958),(336,247603725700719154157431570448),(341,4722776328030002585614),(343,23879015370789649801011222),(344,1072112596985051201050039861270),(346,1115127104275570395223909618900013957127421958),(354,11289668611578937106450),(355,13289054361),(356,282270278373146871828672757766),(358,101167352160403),(359,133602945179801),(361,91277847448039477437923375),(364,1558296054712647754),(366,837769598330101906),(367,1089971177462849682),(368,1089973376486105234),(374,12987084341976316379168),(375,133605830910133),(379,15705358563),(380,136901480063142),(381,1837534625711849512),(382,815239503753166984),(383,72846414721438780982149324),(384,73148867591322213893497014),(395,1116994974383554617),(396,8855234388181939994758),(397,824256599686324359),(404,18942837722587165978532398015749111814),(414,55315034689386229911437448),(421,1121530463808798926),(448,247606446115881701997610811420),(459,136905372737650),(460,1080983769818849307),(462,14905446625006609326090),(468,1085492868750647441),(472,1558295504352788506),(473,14698586266),(478,1468216364308684806),(479,16309305557),(483,15503843478),(485,15503376519),(487,86446239720617418101612566),(491,115459123920926),(498,1080987069696835665),(501,12684034080),(504,2028466290842674116885172300431366),(506,96723215973969597569564704),(507,4549806655356813774617112663118893514687528970),(510,126458669998286),(512,1058466323049865370),(516,1053962173599563979),(517,8412728729038446862481),(520,12987503193784427610144),(526,990912328639144093),(527,175925887434784),(530,70372771102752),(531,130306826453197),(537,1504246261309063182),(538,8117288054694178029595),(539,13893034119),(543,1504246261309063238),(544,1504246261309030414),(545,1504245711217672206),(546,1121499123901980838),(547,174243681686432774924282416076835116040206),(549,10805018680),(554,576524531696025650),(559,75264672211554559030051016),(563,24181431311140196295327758),(564,1026937277300465809),(568,103912439218208),(569,10551947467966604615705),(570,72845344589573134576918664),(571,4722852930459380867114),(572,557105359801759038414996586510),(575,1974318),(576,71335257478441286274261039),(578,1013424829015400495),(580,16107307041),(581,100065222246433),(582,4624931670845772440949297649016846),(586,132505916514461),(593,16926990787607296603275286),(594,112443752355270242096021554),(595,931043344366741608341088698420),(596,123615100291544634567647238),(602,11437526317883374059567),(603,1085497268138287153),(608,1085492869622661277),(610,8966171582544116768918),(616,4722884429266077171738),(617,7822248250200070234248),(618,8264717858552888377366),(620,576478346570022926),(621,16926990841650492131688462),(622,576514084792107040),(623,10551803340134145040406),(624,1013430326843277515),(625,20106703297252134850209573165670432802),(626,8929278100439849910302),(637,123314123386407213708361757),(638,247616118703174372530829410332),(639,1026944424931451080),(640,15101198369),(644,1026942225773822109),(649,125359426347153),(650,8892344039765488893968),(651,1026944424931295389),(654,576491542320398358),(656,12987052816778052313120),(657,1121530463137849543),(658,1026937276964724871),(659,1085495068377850032),(660,576511335945879578),(661,115462211027079),(664,1121499123834757255),(665,93700606493217123155779634),(666,576527280542253112),(667,3539072),(668,3408000),(669,3506304),(670,125359426314385),(673,123709018054809),(678,16242262243),(679,123709756686490),(680,16242229475),(681,1859759),(684,4021732510230617849890),(691,123709823811791),(693,2312442301262406305528384630046738),(698,3473536),(699,1121528264315601077),(700,1008926727148355617),(702,1121523313157791897),(703,120409074057373),(704,16309199026),(705,127007687237782),(708,16712097961),(710,1621353597059530792),(711,1621361843598065704),(712,136905506963666),(714,1121530463137374361),(717,16309198998),(719,1080992019109970070),(720,1117020816129196200),(728,35063091961364546388115530),(729,130305953980587),(730,1094506666551681237),(731,1117025764669874381),(733,8966108527751958323354),(734,200118431744044),(736,8892344039765488967711),(737,8782600301256811023190869342937105),(738,127248408177052279909048358),(740,1089970077145382957),(742,1080994218401956012),(755,9187564043775734579376),(756,8633918500243380584595),(757,1085492869622636697),(760,1053963273782313099),(765,576493191252230170),(767,576478346570055702),(768,123708950913169),(776,53330340937759),(777,1666466566462398514),(779,1121529914053157077),(780,1121529913046163637),(781,515036255019335474890482483336),(782,828762946549137542),(784,7302553858654304744000000899833896),(785,837771247731761298),(787,1089975025887764626),(790,916146359274931756155043266610),(796,599233708037336827705537454118),(798,136904768422005),(800,8633923006042299809964),(802,990858444381028384),(804,576514084523606048),(809,9150648031032437604531),(811,4722884455657577693222),(812,175925887369248),(813,1466515),(814,1121528264047124633),(815,14351864145614343323654),(816,104576031409769848825667615),(817,14499438098204019736582),(818,14647012050793696149510),(819,14315123789751604543522),(820,2312442300355490579888528234397714),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,576524531696156754),(825,131954080440488),(826,3514655),(827,3547451),(828,9187573048773214306472),(830,3514641),(831,10470162465),(833,1612413468081176614),(834,71949373971548076471886374836971520032),(835,3514653),(836,14315123789751940145186),(837,3383583),(841,1117015865104793657),(842,3547423),(843,14499591230488700059682),(844,14794739135668052885538),(845,1026944424797077664),(846,53330005327897),(847,11806492700365566509081),(849,3186987),(852,136355885244595),(853,11693206324639258850398830625206598190873434079250),(854,4026925088),(855,4722830383870988599310),(856,3547439),(857,136905305669845),(858,3186995),(859,3219763),(861,11806461172968749006865),(862,8117553796211801292946),(863,8486529218330452672712),(864,86446239720617418101612558),(865,10551893412126692392977),(866,123709890461729),(867,3547447),(868,73148498570860252624437448),(869,136349642858551),(870,11806492700365767827485),(871,13208332681418425950255),(872,247606446115877198397983440924),(873,80273610948675),(875,2028436574840827119644608366379039),(876,576493741612089370),(877,544988887132012576),(878,544988887400448032),(879,3547457),(880,601707171482019217629267410998),(881,131951059394575),(882,14647165200672710262850),(883,14942313105852063088706),(884,80273610948638),(885,1035908187906162790),(886,15052993570294320398402),(889,75264487762133718606119112),(890,15839207605),(891,3383631),(892,4722848418062922276878),(893,4722848401019082522671),(894,3514703),(896,39216688545572550453213186462837874828),(897,576487143736950822),(898,8929066404872709161106),(899,13490380935),(900,4722830383871055749134),(901,1292583126337929242),(904,3514715),(905,131953677492362),(906,576493741612023834),(907,1089951383434608754),(909,4722618710289381769233),(910,3514721),(911,131951194357894),(912,14905419600110645796898),(913,4722722284834474082321),(914,3449191),(915,1695790),(918,792375319070627035314632597536),(919,8633913996085943459883),(921,3416427),(922,32342381650910976496230442),(923,32644945174223510810738702),(927,7859263322892843270280),(928,100063678767134),(929,3416435),(930,3449203),(931,6899915547366716153995),(932,53330273763357),(933,97315369451552),(937,1053922586415644778),(939,3449209),(940,8412557571358463312011),(941,123709018448075),(942,4722884429816101527578),(943,594273483849566670856806195226),(944,10470228001),(945,12359895043470191624224),(946,416),(947,8892393620597372199057),(948,115460936196248),(949,708167595791243854139286085654),(950,200118431735852),(955,576527279736946744),(956,102816619479187),(964,316942875637729621709536092177),(973,684627416971264024),(990,1026919683100868776),(991,1094495670428213395),(1006,11806492700365767835677),(1007,13355929156955920621615),(1015,123709890822174),(1021,371),(1022,126456119541907),(1024,819735405792378934),(1026,837749804301860922),(1028,1612345298226266150),(1030,7564079388915934544008),(1032,981864992377716826),(1034,1008886590141939808),(1036,720662262310920328),(1038,4722848418613416312911),(1040,38688983800832165461352473),(1042,8633918497494601515146),(1044,2454431560583041301546289728946210),(1046,7416298266895443984529),(1048,56826413324833400894414988),(1049,12322780866295170981919),(1050,510087516992149391105417535510),(1051,708167596529302768272017711126),(1052,120960977428627),(1053,57128644878783260614418486),(1054,576491541783379985),(1055,4722776342873476685846),(1057,1288055334031769617),(1115,125908712800370),(1134,16309248198),(1135,196819561537603),(1136,10551893420373096783894),(1137,15033630753),(1138,8634112177563386011744),(1139,9187577559522351915196),(1140,1089973374874959933),(1141,1117024664016846937),(1142,10551947470165694996502),(1143,15503638582),(1144,1121499123901980711),(1145,102816283074587),(1146,3088705),(1147,8264979067335235330075),(1148,287),(1149,316941969755170267668999782422),(1150,17594266599438),(1151,316949224343213723158590046230),(1152,132506453811360),(1153,106394622720004823525343257),(1154,1504246261308645390),(1155,16712097976),(1156,428),(1157,3481959),(1158,66496823744058005491163275),(1159,123314123386405014953541657),(1160,8043600154838469697559),(1161,133605428519114),(1162,133605830647955),(1163,11142297321521979711530),(1164,1080983767806124125),(1165,102815746965565),(1166,1121517816740552873),(1167,131951864815675),(1168,108205613165563492789141574),(1169,13288808583),(1170,10551947470165694996494),(1171,123708548259985),(1172,1080956830509482038),(1173,11142315338119512449038),(1174,15033565217),(1175,1094477525801844870),(1176,14094573769),(1177,1396182408629731366),(1178,14027399318),(1179,1892398),(1180,8486322008206566809616),(1181,2629947),(1182,136905506832562),(1183,14295687315),(1184,136905574195401),(1185,102816283861146),(1186,1094477525533565062),(1187,3481935),(1188,1103514964244193426),(1189,132506252288160),(1190,981897980947316763),(1191,554663030920027894568438202400),(1192,3449143),(1193,9187568522084111278246),(1194,3416379),(1195,1008910230916694074),(1196,576478346570055694),(1197,4722803382616336883729),(1198,125359426871496),(1199,120410416455834),(1200,3481903),(1201,51509897194785923004818461721001803782),(1202,8265132240304329556001),(1203,1445686270402904086),(1204,1876188),(1205,2547999),(1206,12322785372643577421855),(1207,125359158419656),(1208,14315123807345938333762),(1209,1876156),(1210,136351656124446),(1211,106390194929469433955590176),(1212,824241204979908742),(1213,136905506963634),(1214,136355549462585),(1215,3416411),(1216,1008919572671488015),(1217,131955220144143),(1218,16712098024),(1219,136349642858526),(1220,24181431293125797785845777),(1221,1116993324847669278),(1222,8929061901823173116039),(1223,12322906976431257542670),(1224,981886983817388059),(1225,1053905541636317214),(1226,9187528014429429702877),(1227,927827290380279867),(1228,8265123215508995563547),(1229,4722848401019082498074),(1230,792352958149339777471309348896),(1231,1035930179346415643),(1232,10551803340134145040398),(1233,16711983288),(1234,11806492698715896414225),(1235,6494024117452704669832),(1236,7674750867052342616200),(1237,1012654900665982928595003195398),(1238,8043618185727237677083),(1239,1121529913180324012),(1240,15975961310911032188942),(1241,16107405345),(1242,2170465435547780508135207559380998),(1243,113643749955256794804297784),(1244,11142315338119445266446),(1245,1117021357562339383),(1247,15772418144),(1248,9150639005139001606187),(1250,846779546028187787),(1251,8966144564247773536465),(1252,73450877460084016599351430),(1253,16376365117),(1254,68916852234211894783967389),(1256,1026941125658230984),(1257,120410080764051),(1258,13651581469692323971154),(1261,3481963),(1263,11585073225236054728730),(1264,3383424),(1265,11142090152090762821673),(1267,13490135175),(1268,71947061667895795938931637699494535182),(1269,1117025764669620397),(1270,132506252443855),(1271,131951059410991),(1272,131953073455153),(1273,13893181590),(1274,133605361270938),(1275,851282596235452572),(1276,115462613680263),(1278,100615380688935),(1279,136351858401432),(1280,1026942225236975816),(1282,16710967353),(1283,9150404786064890003486),(1284,1121530463741853896),(1286,8486326530506415587462),(1287,8412728722437417648273),(1288,1085492869623087313),(1290,1094477526070509718),(1291,100617260679225),(1292,1094477526070542490),(1293,1002761658545695085601533558850),(1295,1171591),(1296,16309248150),(1297,129207314784410),(1298,133605831188693),(1299,134155519877308),(1301,6715398548333900587023),(1303,4722722293080878473238),(1304,120410617782426),(1305,1094498968359362743),(1306,104576031414278396255133725),(1307,1072111387911986396603986739214),(1309,824247252965056656),(1310,16376365229),(1311,8634067138824709456076),(1312,16241279009),(1313,14295441555),(1315,7505387856700126030729720984199195),(1317,1925166),(1318,62871780292669494613074056),(1319,66524144861216),(1320,4722848400468722704410),(1323,1441205211099496473),(1324,133055538430150),(1327,125359158263965),(1328,127007687368839),(1329,15101296721),(1334,126457931743432),(1335,133056410894537),(1336,1720455),(1338,136904768413865),(1339,8486331036855090659496),(1340,15906644173),(1342,289712427268365160154757873716),(1343,5534437603311664840718),(1345,136905507045596),(1346,1094501715594895495),(1347,7674566194725924208775),(1348,1080992019110232231),(1351,53199119357155448965939336),(1352,914333540640178315),(1353,13318999609771288756258),(1354,986403780672577675),(1356,133606502310101),(1357,16711909557),(1358,15503868111),(1359,132502694854686),(1360,10551893412126692425745),(1361,9150638968851158327395),(1362,134156593365165),(1363,1053958323832209555),(1366,569508639874179046496250413171),(1368,133605831123122),(1370,1228871),(1371,1099010266179010764),(1373,102816485294234),(1374,1085491220019650705),(1375,123708816728209),(1380,123159127375905),(1381,100954161428869262558674958),(1386,1666466560019808338),(1391,133055538405577),(1392,9150404814659709632569),(1393,1008927827197239452),(1394,9187541523578440220872),(1395,120960977551387),(1396,8412701696994047139994),(1398,1117025764334338260),(1400,1765467133854670854),(1404,110025605509579661912916011),(1405,679959),(1407,136905506914492),(1408,120960977158219),(1410,599232500034174211926862971030),(1411,1035928531555958934),(1412,15503646855),(1413,1085492869623152852),(1414,136904768413877),(1415,9187523510829667917998),(1416,136903963140277),(1417,8929066404873044705419),(1420,9187505471138766872729),(1422,129207381631133),(1423,136904701305001),(1424,128657893703713),(1425,74962330098709956113629384),(1426,133055538389193),(1427,86447051359340066943393824),(1428,13208413748962376736809),(1429,52174511276858908223245567086349860904),(1431,16308953235),(1433,16308682899),(1434,851282596369686674),(1435,1094477525197996179),(1436,1338782651207984607975840436797446),(1437,1666430276136091730),(1438,13355924648406880313355),(1441,74962330121231250302075052),(1442,133604555956371),(1443,1080966172868272179),(1444,842269349062525062),(1445,14094557385),(1446,133605361311945),(1447,15101288656),(1448,16711614645),(1449,120409073991837),(1451,1058449279075868826),(1453,1094478076094660755),(1454,28723388447),(1457,103366643761299),(1459,1695774),(1460,1026941125658214554),(1462,12766097209112027160607),(1463,1103514961828012178),(1465,8486186851289478258711),(1466,15100780689),(1469,8966135548799832473746),(1470,133605831172274),(1471,8966135553747634798738),(1473,52176945458194211648724393209652174875),(1474,1040432681274695830),(1476,2089335797133173826439968242941962),(1477,213312571277356),(1481,11437499272096421175334),(1482,29922832695026112912244742),(1483,15638012054),(1484,1974499),(1485,14765433011),(1488,1103503417291391130),(1490,120410080518298),(1491,8486511180284925698087),(1492,8412728729037641613469),(1493,120960037912749),(1494,8634058074443668545626),(1497,113259361722383),(1498,4722776353871411855374),(1499,134156727894235),(1500,927843788289327131),(1501,131953878859803),(1502,8264843959344266731547),(1503,163425616307353245215308726278),(1504,1089970077414260850),(1505,837768498281513018),(1506,1269907),(1507,133055739748507),(1508,98967590600734),(1511,203417369329699),(1515,1117025764334076084),(1517,1080990366620311591),(1520,12322906976431257542726),(1521,8634062630277010899082),(1522,100617260753031),(1523,136905507045564),(1526,1099010266178748588),(1528,1026944424327389329),(1530,1085466478122246174),(1536,684613670324084766),(1537,8929061902373466046614),(1538,134704335896755),(1541,134702658117782),(1542,128108541395150),(1545,1085491219280551951),(1546,136903292166328),(1547,927841582420713487),(1552,13208386729564038815782),(1554,73148498570856949995421830),(1557,3440768),(1558,123159932780577),(1560,13355924648408021327914),(1563,101167352135833),(1564,132505916629165),(1566,8412557571359201657000),(1567,1026919682631073959),(1570,136903225057464),(1571,16309248135),(1572,1012654900665982928595003260938),(1573,990912328102273181),(1577,133055739289750),(1578,614092315121305136628386701484),(1583,69823878640316744065187990),(1584,11437499272096421175318),(1586,102816485359770),(1588,133605361016971),(1590,810742502202212376),(1593,1026919682631098536),(1594,927840490828922958),(1595,8486430115490425069607),(1600,136905507012792),(1601,8265123242997524987979),(1603,73148276912643758413807648),(1604,1008905284121591904),(1611,136905372393641),(1612,810742502202146832),(1613,1035926881885814886),(1614,9150620988537844391975),(1615,133606300934345),(1616,133605361328329),(1618,11806492700915456532505),(1619,68915671629080378624622727),(1623,2040037),(1625,1080965627274182828),(1631,6863017558368784269427),(1632,34458075586179676921987099),(1633,1914089222441812010),(1634,117570471193471488694116358),(1637,123708950970513),(1638,117570471175457090184601610),(1642,136901480038553),(1644,108816532174561988472799270),(1645,6288294709540321106910483858055195),(1646,245128752427198072621331791882),(1647,16616688732437931716369072554770653190),(1648,1026944424327372960),(1649,132506251952273),(1650,122406174417886809864421391),(1652,1089998668676251814),(1653,11585037196439035723823),(1654,224307687546924),(1656,123323642009937538569273382),(1657,59485386955573298366970991795922845730),(1658,103916131229862),(1659,86441553765684210439553055),(1660,2028404384168196360188290884845583),(1661,8929061902373466005673),(1662,123709823328401),(1663,1116992773615460380),(1666,75264487744119319022731433),(1667,5756032695184325312527),(1670,16711590041),(1671,68916815309192502525001883),(1672,8892357580804700209309),(1673,576514084792041504),(1674,1116992772810154000),(1675,708169410360348741612343779360),(1676,1080983767805583387),(1681,32342344752912628957028366),(1682,16712007737),(1685,62871558931738411075223692),(1690,8117346603139205382289),(1695,66498483964537087903039633),(1697,136905372401833),(1698,136905372278937),(1701,14462490561363849658374),(1702,1121529913650028701),(1703,6789217058629136621718),(1704,62870046285209169762017416),(1706,1117005969499996217),(1708,131953476337832),(1715,1026919682966642856),(1716,7018293135022669957784852675117087),(1717,108203104088588605979025455),(1719,1080992565912002603),(1720,927843781712404495),(1724,981883686357368922),(1728,16711606453),(1729,6862837345655286128655),(1735,66800715464475091397607563),(1739,824251651280019601),(1741,120410617389210),(1746,131951865561121),(1747,435805674616520401644369838214),(1748,1026944420635943057),(1749,8486484144393913065499),(1752,11584825526706189361181),(1755,14698340499),(1758,126450683093025),(1760,73450656099160081296490635),(1761,8412701702492075384986),(1763,657601420891791393),(1764,6899906528621179781254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283c3f781970f9d 0x64449385450a82 0x5ce0ef87610cfe 0x2eda0bac9270d35) (w 0x125c2758b7b1742 0x1a6e4988a6c840b 0x1644301849b1669 0x3f447649278c2a)) (q (w 0x249e4938afe9263 0x206a291c5230975 0x26f60e481cd1862 0x57c09180831989) (w 0x270e1c5816a8107 0x25841af89fd0519 0x634346869112aa 0x1a4634f8cde86bf))) (q (q (w 0x52a4e7c0fd145d 0xf64271414b80de 0x1ddc17882610956 0x10640b680890a6a) (w 0x208c0a5818f0316 0xcec0da806f1102 0x114c271414b899e 0xbc413084ab07b2)) (q (w 0x22429a87770c92 0x2204411816d190e 0xcec0da852d00de 0x1ed20c5c7b5099e) (w 0x143c625414b8296 0x19bc2cc85c889c7 0xcdc199863f16a2 0x17264608823064a)))) (q (q (q (w 0x3c4206806b0305 0x344441c8c4b0756 0xdf43eb81550a1e 0xdcc39080c705c6) (w 0x1b9c2e4816d0112 0x133422985cf121e 0x224c26e8d130992 0x230444088230ba6)) (q (w 0x6d403788411186 0x52c46b88db0f6a 0x1c842e4839e818f 0x2204411890f0dce) (w 0x6d403788411182 0x172626684c911b6 0x1724209841b0b55 0x1a7c2e788d3047a))) (q (q (w 0x278468989db0daa 0x31c43784dd0aea 0x6d4037884111ae 0x1fda063c14b0f6a) (w 0x28bc3fb4413812e 0x11041db84c301ea 0x1bc29d86fd1082 0x21042e988930826)) (q (w 0x31c3da81b50a5e 0xc940f789528827 0x1a741cf863910b2 0x1bc29b86df036a) (w 0xe4c595441b9082 0x360424a8bc08b93 0x325c2e4816d11d2 0xd3c03788c110b2))))) (q (q (q (q (w 0x2e5402685aa8b93 0x336415e80170ab2 0x7e418686af0622 0x233439585c9065a) (w 0xa6414d85d10d2e 0x236c46088230836 0x30ac39286770d8e 0x8f41a7857513b6)) (q (w 0x14dc36f869f11a6 0xaf603781b51082 0x29d442c89cf0fed 0x224c61c8bc10b32) (w 0x21bc46d8b110ba6 0x1bc3248419057a 0x104c2788841036a 0x173c0a587b5018e))) (q (q (w 0x9fc23b40c791ae 0xb9c2e9830d1126 0x5b414c829b0702 0x234c29b86c70d3a) (w 0xe2c32885b90b7e 0x13c44608823069e 0xcb446b84f70fae 0x52e03781b51082)) (q (w 0x1b9c48784570c91 0xa6c1ba87210cde 0x6d434e816d0532 0x174c46b4413865a) (w 0x104c20dc8930833 0x13cc27a814b10de 0x210446088811046 0xb9c186414b80de)))) (q (q (q (w 0x1bb4466866f03f2 0x114c14c829b0ba2 0x5b426484cd12a2 0x13746158d130d3a) (w 0x235c46088811046 0x1ed40da8841065a 0x7cc46d441380de 0x6d446b852d190e)) (q (w 0x1ed4451814b0826 0x18d4552414b818e 0x239a209c5c70bda 0xea4689861f09e2) (w 0xa5c1b9841308a2 0xd0c1cf8a571782 0x6d44618325067e 0x11de03789e10daa))) (q (q (w 0x5a426484cd1981 0x13c4469818f103a 0x2f042e386510b9e 0x1c744bb87111182) (w 0x224c03781b50a76 0x1ed406388a30832 0x132664b88da82d3 0xdcc2648d8102d1)) (q (w 0x1064449818b11b6 0x286a0b4c14b10b2 0x243c26e864909e6 0xe6c19987210cde) (w 0x208c14c829b02d2 0x278436a88c11102 0x210429d871d12ee 0x31c45187b5036a)))))) (q (q (q (q (q (w 0x5a603784191126 0x97443788f1050d 0x1bb2143c84106ee 0x137432484f308ae) (w 0x14ec38e8977121e 0xa6414384248737 0x1bc2ba89611082 0xccc0b4839e850f)) (q (w 0x278436a88230cde 0xa1c44088c10736 0x236c451806f08ee 0x216420c88930316) (w 0x1ed40da80c70296 0xa6c19b8088818f 0x22406388d68113 0x1ed40da806f1082))) (q (q (w 0x243c21080ac818f 0x19f468986490232 0x173c15e40ad8a76 0x137427c84f10702) (w 0x116c22e890f0dce 0xa1c33781d9015a 0xcec199885911b6 0x20f434e8425064a)) (q (w 0x1bc46088811046 0x21043c8829d036a 0x2b646b80c70f6a 0xcdc0da883d0f21) (w 0x21043da80c7015a 0x1bc41e40ad80de 0xccc1be816c818f 0x1f5c09a865f0d12)))) (q (q (q (w 0x63407b80fb0a26 0x230c04b8a2f13d2 0x1fdc2e187910d2a 0x14dc41188811182) (w 0x2b44588a4100de 0x2b620d88410f6a 0x230c14e853d0f21 0x1a1208cc0ad1082)) (q (w 0x230c46088230a7a 0x464056806f1082 0x466520806f0a6e 0x5042ff80c30761) (w 0x11c20a5c53b0e22 0x5a6094817f064a 0xb403a803f1781 0x11d405b80b9076a))) (q (q (w 0xfe0dc88c3006a 0x2f0403d817900e5 0x17c01e803b076a 0x1ac05a80b900ba) (w 0x3b41d4803f0e2e 0x6e446180e901de 0x20b452f8168807f 0x2b446181b9007e)) (q (w 0xa5c51780f511ae 0x208c29b888113d2 0x25c0c681311182 0x290442084191126) (w 0xfe037853b0cea 0x19ec072837d00d1 0x197c37684fb0e42 0x7c22981330cd6))))) (q (q (q (q (w 0x25c419843307a2 0x1a609a80bf0532 0x1ce14685a50ae5 0x2164308832509a5) (w 0x1cc5c481f906fa 0x174401e88d3119a 0x344c21d896f0b9e 0x13b427784f1095a)) (q (w 0x4d4451806907d2 0x2fc01f87d70272 0x27a40c682990262 0x10644498097145e) (w 0x19d437e872512c2 0x30ac2ba85370d0e 0x230444088230a76 0x22c403788411186))) (q (q (w 0x2a405681191482 0x1d8c219403f91ae 0x13bc27583e909e2 0x1c6420884e880d3) (w 0x634233868b07d2 0x1e22034c0690262 0x1bc46088811046 0x210401f87911482)) (q (w 0x16cc328403f8fee 0x17fc1a9830e80e7 0x1ee29b86c701fa 0x17fa054c5d511ad) (w 0x117c60640ad80de 0x466037871481cb 0x89a0b4c06f0bf5 0xa520bcc24900ae)))) (q (q (q (w 0x26ac487417f846a 0xc8401980408317 0x102019c4c3170a 0x15d2105c2090416) (w 0xaf64a3828780de 0xd4c28e433797c2 0x5b603785ff02da 0x241201fc0a9007d)) (q (w 0x1b0a054c6c3010e 0xfa452343d18336 0x366c287848309da 0xaec24385f88823) (w 0x1ce439d865f0dca 0x99410e85bd0ab2 0x1c0c1ea804d0036 0x14dc3588c21051a))) (q (q (w 0x14e43a185751216 0xaee2a5809d082e 0x1a6a20cc5ef1645 0x27b429f8b0b0922) (w 0x140c2e980a48837 0x10863d685d10836 0xfbc0c882af0f2d 0x240407a85d50f3a)) (q (w 0x29643d283b70f4e 0x257459285cf0f62 0x1eb458585030842 0xba430588288877) (w 0x17e43db816f04be 0x18dc5f0856d0b4e 0x251c48589db0e8a 0x1cd4387870d0c12))))))) (q (q (q (q (q (q (w 0x12fc24182d90b62 0x1ec42a583ef0876 0xedc1ee87a50b9e 0x1e8c3cc8a59164a) (w 0x257427887af007e 0x1eb458585030f4e 0xe2c328416f8842 0x51c2dc87950f42)) (q (w 0xfbc23c87370272 0x1e9c2e787b10a96 0xfc3d689010322 0x21c3d784510842) (w 0x14fc23e876f0f2e 0x5bc28889ed0f4a 0x1084247848c8843 0x24040c88797010e))) (q (q (w 0x1e9422883ad0f5a 0x14fc23e876f13da 0x5be2e8816f0a22 0x1086037891b0849) (w 0x10ee10b89951309 0x150222dc51914c5 0x6443b0845d8a32 0x119e03789e088bf)) (q (w 0x2920b7c16f0f65 0x11c62f08553176e 0x25c223ac9c70149 0xfa23bc4f309ea) (w 0x5bc3d4447996fa 0x123662a8bec890f 0x13263bd80871091 0x13363c980871129)))) (q (q (q (w 0x14463fc86db0fd5 0x17fc26c81371b05 0x5ba26cc4d91a0e 0x9c021416f81fa) (w 0x4ae25e812b038a 0x35e20e2c1390945 0xfa251cc751862 0x328401f44bd8c0e)) (q (w 0xdec15c835a8a73 0x29464f84fe86b7 0x14ee49e803e86f7 0x288a2b6c0a51505) (w 0x268c682425584aa 0x1666301803e8aeb 0x22922d2c10d0699 0x16c603788d50df2))) (q (q (w 0xfa2dfc5d511b1 0x2ccc01f45c9966e 0x247c4d984248bf7 0x33f2212c06f10da) (w 0x6446658175014a 0x77c3b0867f044a 0x252c3f78cfc82eb 0x1bc04b89588bff)) (q (w 0x1dcc0ce876e8c07 0x6c40d087968c0f 0x30043fc41a18c0e 0x125e24b803e8363) (w 0xfa170c5ef05c1 0x24bc01f46058c0a 0x15362f7854c8c0f 0xb7a1cfc06f073d))))) (q (q (q (q (w 0x17bc24f42df8bde 0x63e037818e893f 0x18c230ac615007d 0x1bc319463180de) (w 0x18be037862e8c67 0xfa248c491007d 0x126c01f449d893a 0x17f62fe803e8937)) (q (w 0xfa176c06f05d9 0xb6c01f42d785ae 0x18e64fa803e85b7 0x26da2a8c5ef0aa1) (w 0x1bc26e467b80de 0x19f6519803e89bb 0xfa28ec06f0a39 0x1bc47d4685942a))) (q (q (w 0x1b9654c803e8db7 0x2bb22dac5b5007d 0x17bc52c46f98bde 0x185e30b803e8e1b) (w 0x14d21dfc3bf007d 0x1bc29b453580de 0x1c3e0378c2a8a6f 0xfa38ac06f1039)) (q (w 0x2ac401f4717944a 0x1cd62f78a6e8e57 0x2b7a39bc8dd007d 0x2cbc01f473b8bde) (w 0x16ee2dd803e8ec7 0xfa3c8c5ef1649 0x2d3401f4795968a 0x1a7e037869e8f33)))) (q (q (q (w 0xfa3cec7bf007d 0x1bc32447a396fe 0x186630c803e8c93 0xaa3d4c5ef1625) (w 0x1b8401f402b8bde 0x1ed62f78bc68dc3 0xfa32bc06f0cad 0x1bc33847b796b6)) (q (w 0x1efe4bd803e8ce3 0xfa3ebcc47007d 0x1bc68947ef976e 0x20762f789ea8fef) (w 0xfa0b5c16b007d 0x17bc5eb482397ce 0x20f62f78b429073 0xfa420cc81007d))) (q (q (w 0x31a401f485996f6 0x1b6603786d890df 0xfa440c06f1949 0xbbc01f48939442) (w 0x228e0378bb485df 0x1bea458cc9f007d 0x2bfc01f46fb80de 0x230e483803e9183)) (q (w 0x1c0a253c06f094d 0xb3c01f470380de 0x23360378a06859f 0x1c22469c06f1349) (w 0x1bc38d470980de 0x1c8e03787228e37 0x300a3aec06f0eb9 0x17bc58248d78bde)))))) (q (q (q (q (q (w 0x1dde037877691b7 0x33ea41ac06f1069 0x1bc05548dd8bde 0x16062c0803e8157) (w 0x16da41fc06f107d 0x17bc61245b78bde 0x23a66e0803e91cf 0xfa107c06f041d)) (q (w 0x29401f48f1922a 0x23ee542803e814b 0xfd2357c06f0d5d 0x244c01f43f580de) (w 0x186030803e920b 0x189a483cd4d007d 0x171401f46278bde 0x14a603785288b8b))) (q (q (w 0x25da487c9c9007d 0x1bc4f4491380de 0x246e2f78ce8922b 0x28da497ca19007d) (w 0x17bc364493d80de 0x16462c8803e8d93 0x2dba4a5c985007d 0x1bc36649538bde)) (q (w 0x134603784d08d9b 0x2082355c06f0d55 0x1bc3ee482180de 0xaae03782aa8fbb) (w 0x27247fc06f11fd 0x17bc180409d80de 0x135603784d48603 0x8ca106c20d007d)))) (q (q (q (w 0x1bc06542338bde 0x59e0b3803e8197 0x1c12135c26b007d 0x131401f47058bde) (w 0x13962f784e4898b 0x252222ac06f08a9 0x17bc62949498bde 0xc6018803e92b3)) (q (w 0xfa113c5ef044d 0x251401f427784ee 0x19e633c803e928b 0xfa4bbc9af007d) (w 0x1bc52841b7836e 0x28603780a092f7 0x253a2c4c589007d 0x1bc066494f80de))) (q (q (w 0x1d2e037874a819b 0xfa493c927007d 0x1bc04442318462 0x1e2603787888113) (w 0x266a4c2c9c3007d 0x1bc223499580de 0x256e037895a888f 0x26321cdc06f0735)) (q (w 0x85c01f498d8bde 0x166e2cd803e842f 0x1a422e1c06f0b85 0x1bc4ce469180de) (w 0x3762f780dc9337 0xfa11bc237007d 0x1bc03d4205840a 0x1a6037806880f7))))) (q (q (q (q (w 0x5e20a5c06f0295 0x17bc08a41798bde 0xaee03782ba822b 0xfa20dc41b007d) (w 0x11c401f443b8876 0x11d623a803e88e3 0x1362246c5ef0919 0xdec01f406f80de)) (q (w 0x13662b6803e86f7 0x33f201fc175007d 0x247c43641758816 0xd142be865c8817) (w 0x33540868c0a8adb 0x12fa2bec3450c76 0x2d241b640cf819e 0xcb413445ef8f6e))) (q (q (w 0x11c63238470933b 0x3a4d2c2970d59 0x330a151c2a50546 0x223c152c2870a96) (w 0x1b2453649ab911a 0x26be35885368d93 0x1f7a4dbc4830cc1 0x270e3f887f31326)) (q (w 0xae467582f108a9 0x2112178c5370cee 0x271e43588691ad6 0x25ea4e4c74d0949) (w 0x174c42449cf857e 0x108c0db8a3e93af 0x1f82211c905092e 0x7b20c9c7c10326)))) (q (q (q (w 0x1e7a0f6c8510a7a 0x21320c9c1ed0326 0x7b43cf81b516ea 0x144a0c9c48b0326) (w 0x27b442b41b590a2 0x1cec05241ed8a32 0x150428b84650a0a 0x1c32232c54510a2)) (q (w 0x2ea42a0448b876e 0xecc1f8884a920b 0x10cc22081310772 0x3dc33a86fd1542) (w 0x128447e890901f6 0x2c2c22888490992 0x213c28c853f13da 0x1f840c988510ffe))) (q (q (w 0xee63cf81b50ef6 0xfc629f84510151 0x215c42981bb0771 0xee642888570982) (w 0x6d43bd811507e1 0xee43f0819310a2 0x242437e86751092 0x2a208ac3b90bba)) (q (w 0x2921dcc68b0dee 0x185c20d43f18a0a 0x110642883f11616 0x1942250c1bb0a81) (w 0x4541f8442d885a 0xee436a44c183da 0x14fc415845111a6 0x64c428841b0bbe)))))))) (q (q (q (q (q (q (q (w 0x7b408b88490982 0x6d43bd81150fc2 0x45422084650376 0xfd208ac8570ba6) (w 0x74c4f386cb12ce 0x359c1b681ab02b2 0xacc42c8297054e 0x3d406a85ed0c8e)) (q (w 0x22c429c87ef08f2 0x25bc5cc8497097e 0x7a40f081e7060a 0x6d6281850f0b8e) (w 0x125c42c88f109d5 0x6d41828c391732 0x142c4a08ae4836b 0x7a40da82770c2a))) (q (q (w 0xc944cd41b58b8e 0x17b46b382730c7e 0x7840f387f708a2 0x14dc36f859703d2) (w 0x17b4692874a83db 0x234a139c5970b8e 0x175431f8187064a 0x7b413983a90f0a)) (q (w 0x140c4b785970a0e 0x1b7c2e381e909e2 0x11ec3b341ed8a6e 0xee40d581ec8773) (w 0x171c0f4896f0b2e 0x2da20f6c50f0a06 0x1d742fb81310906 0x17540c389c7057e)))) (q (q (q (w 0x7a418285870b2e 0x1c3c3a287250c12 0xdcc51e85d10b9e 0x7b461c85c70ca2) (w 0x1bec24043f5836a 0x1ab2220c2bf0cb2 0x61c220877d053a 0xea450885d50356)) (q (w 0x14dc36f83f50bda 0xdcc138861f0b9e 0x194424a8c39147a 0x6d42e381e903da) (w 0x6bc48088628357 0x1f0c18b82690322 0x270425a88c883db 0x7b415f83590df6))) (q (q (w 0x61c29b86c70cee 0x7a418285d50b9e 0x20741c7838906e6 0x6ae2e881b50356) (w 0x6d60f383891071 0x7a4480838f03bd 0x174c05241ed8322 0x171c40e83f58ca2)) (q (w 0x218a0f6c1ab03da 0x2e0a220c7c3035e 0xafc3ae85cf0df6 0x14dc33b844109b2) (w 0x171c2e985d5030e 0xe241c783730356 0x644480444183da 0x11060f4844108cb))))) (q (q (q (q (w 0x17443288ae301b1 0x171c0d584410ba6 0xee62cb83b881b3 0x7a41dc8a5f0929) (w 0x7b406c892d0b8e 0x194206cc1e908ca 0x7b61c785c70a32 0x297a1dcc73b0d91)) (q (w 0x125406c81e904e6 0x22b4245833684e7 0x208c2e787f7112e 0x146c278838f0b8e) (w 0x6ac139845103e6 0x7b624a81ed01b2 0x7b60f6838f1039 0x7b4139c1ab07e9))) (q (q (w 0x14720f6c5c7071e 0xde43ae43f5857e 0x1cc431084a48883 0xcac34c866f0e9a) (w 0xa042234465864e 0x175442f81871862 0xdcc32884f10ba6 0x218423280d104d2)) (q (w 0x219442e880310d6 0x1c9406c85c704b2 0xa1c4ed870f0e8a 0xa6c679447b8356) (w 0x7e440481f90917 0x96406885d5030e 0x202224ac70f0e4a 0xadc24a8465060e)))) (q (q (q (w 0x193430485f50396 0x171c12c847b0712 0x1c3c3a2872501b2 0x11ee2e9888e860f) (w 0x1c0c240859701c9 0x11ec21c8227046a 0x175430f818703f2 0x152c12683890c9a)) (q (w 0x18942e38305060e 0xfaa072c1ab0b9e 0x171c40e81b5062e 0x227451a87f0836b) (w 0x12062e9888c860f 0xe2432884f1060e 0x39443488c90fa2 0x1d944bf81b50b9e))) (q (q (w 0x7b406c85c7060a 0x11043e840e58356 0x2eb423241b59b56 0x4f40e488990b9e) (w 0x1f744ef8359065e 0xafc06c825906f2 0x1c9429b86770dbe 0x3940da870f0e8a)) (q (w 0x1f4a183c1ab03da 0x173c09d43598a96 0x4ee2e3864d0c12 0x173c197835908c9) (w 0x1f3409d837304d2 0x1d140da83070f76 0x39415f870f0e4a 0x6ac0f680d904b2)))))) (q (q (q (q (q (w 0x4ee349814881cb 0x22920a4c32f04d1 0x1744072413d827a 0x18bc47a841e81cb) (w 0x4f43ec41b5865e 0xc1e5cc8236827b 0x52409e43598c2a 0x3640d5830506b2)) (q (w 0x4f61a780e503da 0x173c4ca89bb04d1 0x4f406c85d5030e 0x18541a78306827b) (w 0x4f60728305027a 0x168428f89a50a4d 0x9a20a4cae30e2e 0x2e640a48c39062e))) (q (q (w 0x6ac0f083050ba2 0x4f407281ed01b2 0x208c1c48358827b 0x3942e38305027a) (w 0x17b42e9837a827b 0x171c37281e91422 0x1ab20a4c0e5027a 0x2c2c0a4829701b2)) (q (w 0x4f42e386e503d2 0xdcc13940d981ca 0x36607285c701b2 0x3960cb81390c05) (w 0x4f640a81a30025 0x15e20a4c6c503bd 0x35444941978a9e 0x1b820f6c7a308f2)))) (q (q (q (w 0x9ce0f681590fae 0x1f5c400886f0409 0x9cc0f6847905b6 0x8145cc8856840b) (w 0x9ce07a893c840b 0x25a216dc32f083d 0x14641c843078a06 0x158c0f5864d12d2)) (q (w 0x32621acc56103d2 0xa5c14e85ed08fa 0x157c0f481e503d6 0x11fc1bdc8bf0ac2) (w 0x89467185c088fb 0x7a40f28bc90322 0x943d6422583d6 0x8941cf83250676))) (q (q (w 0x14dc36f88bf08fa 0x9665788c706b2 0xedc45d83ef1065 0xa2c0f785850bae) (w 0x8962af855d012e 0x251c11285dd1115 0x61c1bd828712c2 0x7945e480250bbe)) (q (w 0x9644d81e903d6 0x7ac19289a315c1 0x9a2112c1e903ca 0x25cc28c83730292) (w 0xc1c012822512d2 0x32e19280ca804b 0x128a112c5050839 0x152c28787650e66))))) (q (q (q (q (w 0x25cc4b48c9b0722 0x7940f585d10ba6 0x173c45d823d03d2 0x7962ea834f030e) (w 0xe4428785d3116d 0xd3c0f2864b12e6 0x15840f4856303d6 0x1ab425b87f683cb)) (q (w 0x13c41b985610abe 0xe2c3e781af12d2 0x22a40f2886712e6 0x4444c64025804a) (w 0x79621b80aa835f 0x14f4012c025117d 0x7ae6e3881483d3 0x113a183c92d0136))) (q (q (w 0x2ada1acc09b08d2 0xe46257837b895a 0x113c23484630bb2 0x23f220ec0250ba6) (w 0x26c3cd8463833a 0x35c07a841d00fe 0x24b220ec10d086e 0x23f4012819119c2)) (q (w 0x1fc5b3841d01ea 0x2d9c07a88fc88fb 0x5f433f449580fe 0x16c02984950322) (w 0x12b42588b67083a 0x1784051405388fa 0x2d9c20e843700a6 0x1874192871a80a7)))) (q (q (q (w 0x21447e447d8026 0x3012251c1a1092b 0x18fc544831d088a 0xcec3c9863b188a) (w 0x177419284a30ede 0x2d9c07a81a101a2 0x17840c389ef021a 0x107402985d3089e)) (q (w 0x51c385405396ce 0x1e0c3be876b083b 0x18c0d084950842 0x27bc23e840300ca) (w 0x120c2f085d3030e 0x1074476447d87d2 0x35c07a847c883b 0x14c086843716ce))) (q (q (w 0x128e2e9871288fb 0x1efc3c889491411 0x12c62ee82f70ba6 0x2cc11786f50699) (w 0xd364ff85cd1966 0x12d60c8854511c5 0x174c22484b10699 0x100c1fd809b0bc2)) (q (w 0x43406b8059080a 0x14c251847d062a 0x1c344a4837a869b 0x128e10788ae86f7) (w 0x18ec31f85fd0421 0x144c4c880ac8423 0x12441da82110946 0x10e421b837b041a))))))) (q (q (q (q (q (q (w 0x174c22484b5004a 0x101403185e10bba 0x35c07a83fb0806 0x11f4029810d16ce) (w 0x10dc1a6861d069a 0x18c0be405381ae 0x941ac406380b2 0xd3657380ac8423)) (q (w 0x14a1acc1b91219 0x345406840538972 0xdee2368485010a 0x209412b81e705bd) (w 0x371c0af42578e0a 0x1fc01486e9102a 0x1fda202c0d701ea 0x1fd4457834d09e2))) (q (q (w 0x11a438f810b0366 0x19d4202844f08a2 0x174c06b80f51212 0xd3601284b9091e) (w 0x22bc37181a302bd 0x68c24a44058f1e 0x1fd20d1c78b1156 0x61c4848675080a)) (q (w 0x174c1a682110bc2 0xd3624784b901ea 0x19d407a8405030d 0x31459c44059212) (w 0x17e4523804905d2 0x5447e80ad0ce2 0x20040c9885504a6 0x1c3c3a287ff108e)))) (q (q (q (w 0x1012224c7650e66 0x273a202c5d30bc2 0x1bac402854b148e 0xcc464e447d8ea6) (w 0x7e430487af0c76 0x318418985f7064a 0xf9c2c389c7057e 0x61c23e80230216)) (q (w 0x1d1439985e104ae 0x1d9422486c70e4a 0x101423485370e1e 0x12e406b848301ea) (w 0xfe41da84e707d2 0xd3420185dd091e 0x9424b80530bb2 0x8d438287e284af))) (q (q (w 0x1ccc2fc85ad057e 0x1c3c3b289930e8a 0x95c3f087f30fe2 0xd341f484e70bba) (w 0x14c06b8483092e 0x107442242578bb2 0x18c0ef43319096 0xd641e740638322)) (q (w 0x174c55b434d8ed6 0x12b41d780d71292 0x176412b84b90e1a 0x1dfc49c896286b3) (w 0x61c51580850122 0x1b1c1a780470bc2 0xf3e29b80ad11fa 0x19454885fd156d))))) (q (q (q (q (w 0xf3a1f3c21107f6 0x3d41f383f98bba 0x12442e98b670bb2 0xf9e02984b906b2) (w 0x1ac0dc8d2b1401 0x94234809b0422 0x112624883f9080b 0xfe223ec6151411)) (q (w 0x112428f83fb0422 0x2d9c12b80f507ce 0x44c25c83590922 0xf9e06b8053000e) (w 0x242433a876b0e4d 0x2b44c8840507f3 0x47452644058922 0x61c1a6876b0236))) (q (q (w 0x19d409889910bc2 0x46e07a8909015a 0x94248846907f1 0x3d41f384050236) (w 0x12e41ac8b6704ae 0x35c02980070226 0x1244234892c8237 0xd36012811b06b2)) (q (w 0xfec02c8d2b0769 0x24b402cc09b0422 0x12e41ac8491069a 0x64406b80070226) (w 0x46e01280530236 0x166012846900b1 0x4f609e810b0365 0x4f412b80f507f1)))) (q (q (q (w 0x6ce06b8b670236 0x4c47e80850e4d 0xc4c19483108027 0x2140fc877f0ede) (w 0x23f436380491456 0x61c0d18537015a 0x4c00a810b0bc2 0x3d409e81b3069e)) (q (w 0x17745b3805301ae 0xdb2009c3590236 0x213419882d91076 0x2174164413d9096) (w 0xc44158835705ca 0x4f40fc89170626 0x1ac436381310092 0x14dc05688fd0e22))) (q (q (w 0x4f600a84831212 0x48a0d1c2970841 0x21a40d181310e16 0xa5c09e889d083a) (w 0x103c0c384290166 0x27c2f0826d07d2 0x120c07a80230052 0x2d9c2ec825700a6)) (q (w 0x4c234811b0bba 0x27e01283590922 0x4c440285e1121d 0x27c40880ad107e) (w 0x176412b80d701ea 0x27e1ac811b16ce 0x203405a80230631 0x113c2e9840f0852)))))) (q (q (q (q (q (w 0x46c12b84b901ae 0x124400984690bb2 0x9404f819106b2 0x4c01483068027) (w 0x4e2f0809f01ae 0x123c0b084e1089d 0x1d6c207409f804a 0x11841c840b3889e)) (q (w 0x27c059816108d6 0x1804051409f804a 0x178404f80290226 0x4c25c805301ae) (w 0xdec47e40298bb2 0x64423581870fea 0x940b084ad0a82 0x1fd41e7806e813f))) (q (q (w 0x6ec2568b4f093e 0x14fc2e98191037e 0x3d404f85dd0a8a 0xa40038113030e) (w 0x1be00980d700a6 0x230a04fcb4f0025 0x484256809f093e 0x1c08985450a7e)) (q (w 0x4c06b80530052 0x4842a0409f80de 0x123c24884ad0466 0x4c037809f02c2) (w 0x14c01480070226 0x4e2f0802501ae 0x14a2014c23d0d5d 0x127c052405389e2)))) (q (q (q (w 0x1c46c7818080df 0xebc286806e80e3 0x28e01283b4813f 0x25ba059c02512b9) (w 0x940b040d7804a 0x46e0128a108227 0x3a008c0250021 0x94005400f804a)) (q (w 0x4f601286f28017 0x10620b0c0250a11 0x9452f41a3804a 0x84601287bc8367) (w 0x2fc2119c02513a1 0x945854257804a 0xac60128c3c84db 0x317a017c025005d))) (q (q (w 0x946534319804a 0xcc60128da88653 0x31ca1a6c0251a1d 0x945074359804a) (w 0xe460128ae886f7 0x370a1dac0250eb1 0x9427f43cf804a 0xfe6012851687cf)) (q (w 0xea21fdc0251631 0x9448043a9804a 0x103e01289cc880b 0x11a220cc0250bd5) (w 0x9461f441d804a 0x10a601286be8843 0x19e2224c0250a49 0x944bb4461804a))))) (q (q (q (q (w 0x11ae0128d1088d3 0x5d221dc0250875 0x9420d4175804a 0x11d601284748837) (w 0xa8a242c02511d1 0x9448242a3804a 0xcfc0178444804b 0xc2c068402f83ce)) (q (w 0x61c11e809c8617 0x125642e83a70746 0xf1e54e8013078d 0xe8c1d082bd1065) (w 0x12c648582868947 0x175441781f90ae6 0xe9c1d085d110f6 0x12e607a8892896f))) (q (q (w 0x21f2260c4a30fc9 0x132611a809d0bb6 0x17e225bc4b710fd 0x6dc2f844d98ff6) (w 0x36dc1e186d307ce 0x211c24b8a610e6e 0x175443f41b7896e 0x13862e7887e87cf)) (q (w 0x211c24b867d0929 0xbdc43e83e7096e 0x4f20dbc1b709c2 0x174c43f43e78a0e) (w 0xabc2ea882e89c3 0x1f940d2889301ea 0x6dc43b83a30742 0x6de270887310fe)))) (q (q (q (w 0x175424a85cf10f9 0x125416b8942892b 0xec427b81310f8a 0xe8c484871105b2) (w 0x211c0db8875074a 0x14fa273c877096e 0x16042e9811b014a 0x211c27381b705ae)) (q (w 0x85a08dc495096e 0x46c43f41b7814a 0xe941d384d88237 0xde46d844958236) (w 0xacc392892089b3 0x2172273c4950e1e 0x3441a98325088a 0x21dc3f281a50d5a))) (q (q (w 0x1c942b981ef092a 0xe9c25b88470e1e 0xa5227fc87b0742 0xa5c141882f0992) (w 0x7bc020888309fe 0x1c9403f85730222 0xe8438788fd015a 0x1f940d283a70746)) (q (w 0x21ec43b84b7108e 0xe8443d84e701ea 0x7be25b8847074e 0x128c43943a38bba) (w 0x7ba1d1c7e50746 0x7be1d1882f0bbe 0x138443984c1105d 0xddc22584048747))))))))) (q (q (q (q (q (q (q (q (w 0x1a8435b8697058a 0x8640ff862910fe 0xba4392857311be 0xe8424a86710e1e) (w 0x44038879074e 0x7bc25b83a50006 0x21ec08d83a304fa 0x61d185df1106)) (q (w 0x18da001c5df0745 0x182439288df0b0e 0xc43d86710e1e 0x408d83a5074e) (w 0xbc29883588003 0x2340a2818c8007 0x407b8c488237 0x7fe12b853e83df))) (q (q (w 0x8601082710559 0x21b210cc5310015 0x114c17642ad8132 0x123c1fe84ea85db) (w 0xe8e24780a28743 0x3aa1d2c45f11c5 0x240c3cb40eb8926 0xff626784dc874f)) (q (w 0x427a84f314f9 0x99414d85588897 0x12564be82688927 0x71c185884f1229) (w 0x14dc11680970516 0x128e000828712c2 0x404a808f0cbd 0xd441b4886c811f)))) (q (q (q (w 0x1a24047828d046a 0x293c15980c105ce 0x23644be8311061a 0x22f440f885717b6) (w 0x258438789511122 0x23e24a8373050e 0x3394146804f0319 0x1a2439087f5199a)) (q (w 0x14cc18880c105ce 0x293c4a889610cea 0x1c3c1438909092a 0x207c45e827d17b6) (w 0x44be88d910ae 0x7b617b81ec812b 0x1be2017c02f0431 0xe241b642198b66))) (q (q (w 0xb64297843e896f 0x32e065826885b3 0x115c08d8ccd08ed 0x242432484dd0cea) (w 0xf4c19b443f8002 0xf4e000852f08ee 0x110c331845715e1 0x23f437e81010866)) (q (w 0x48a221c0011212 0x2c9a23bc30f12d6 0x2dd40c388af033e 0x1f543fa87b30bbe) (w 0x215c1e884730f1e 0x22443fa87b311f6 0x3d408585dd11f2 0x22ba1e5c3cb1142))))) (q (q (q (q (w 0x1fd424481a50662 0xaf615e896c87a3 0x6ec40c822f0251 0x56438f422f81d2) (w 0x102c134447382ae 0x132614089a08983 0x242421281190cea 0x102c3ea886d0fea)) (q (w 0x9f450644cf9366 0x86c09289a089c3 0x109433a82b904b6 0x2b436c81190982) (w 0x1fd445e881f1212 0x26cc20587d510da 0x5d43c741258002 0x36940cc8195115e))) (q (q (w 0x2caa0ccc7d50fea 0x19dc32c841f0436 0x26441244e78dbe 0x1fd41578a4a89eb) (w 0x67c28288ae89ff 0xedc27f87f50332 0x1e5425d889117c6 0x1ecc30284b30146)) (q (w 0x224c07a810701aa 0x13bc1f48a31001a 0x67e24e8bc509d6 0x1eca24ec0fd0fe9) (w 0x89445744b3833a 0x6663fa8199034a 0x13d2112c08f1495 0x49227ac00d05aa)))) (q (q (q (w 0x2ec6cd81259776 0x13d40cf84ff978a 0x24aa27acbc50802 0x141e0c388d1135e) (w 0x25844dc8cf90e05 0x13d2284c001050e 0x366c5dd44f58932 0x61c27a8857139e)) (q (w 0x126420088d1033e 0x13d62f0886d178a 0x12fa1e8c3d10965 0x196c41244b3820e) (w 0x13d420085e1001a 0x12fa200c499178a 0x1fd411684f581ea 0x142e0cc84011122))) (q (q (w 0x142c0c3826317c5 0x12645e28401001a 0x152c46842638cb6 0x67c24c84fe8803) (w 0xdcc4ce419f84c6 0x1fd40a687b7033a 0x66c5ba878e84c7 0x2284131886d1042)) (q (w 0x17ea131c7f5033e 0x98c3d984ff820e 0x3438985fa84c7 0x92131c26310ae) (w 0x5346e4450b8376 0x33a286c00d0012 0x199a067c00d0e26 0xe7c32f8377053e)))))) (q (q (q (q (q (w 0x204192869f083e 0x28406786d5002e 0x207c05d8467107e 0x67c3fa88a1117a) (w 0x1e3c3d9850d10da 0x14642508b750002 0x1ecc1988488819f 0x33e3fa80cf033a)) (q (w 0x8bc02183e30a89 0xcc408380439032 0x22420ddc0090376 0x215c0b780250e46) (w 0x1ecc3c7819b019e 0x66e5ba87f50376 0x19445ab8a790601 0x8be28c814d0716))) (q (q (w 0x21b41cc82bf08ed 0x1c6c11781868663 0xcb419881bd0f1e 0x5bc0cd81910f66) (w 0x98c06788570376 0x2b2067c19f0fea 0x67c3fa80cf1a32 0x15120cdc0cf1366)) (q (w 0x5bc07a81bf06f6 0x8be3fa819b0377 0x1e3c0ca80870555 0x1f544508891045e) (w 0x8be3fa819f019e 0x6540c386e30555 0x22842f087f50f1e 0x8bc0cf80cf0faa)))) (q (q (q (w 0x66c0b7822f0c02 0x14c45041958fea 0x67c3fa80cf1a32 0x3438984bf0906) (w 0x7fc029c19510ae 0x66e0ca8857127e 0x33c0e080530a81 0x11444c441c18336)) (q (w 0xedc2b3853f1122 0x7042618a4300a6 0x26cc389819b0f1e 0x3464006819510ae) (w 0x14e0cf87f5019e 0x33e1f78af91861 0x63c17483d90895 0x1d5c38c86310c66))) (q (q (w 0x1b6c23b868f0d16 0x126c27a418f8246 0x14c45788d9031e 0x1fd445e819f1142) (w 0x1d8c4be876310ae 0x14c45787f5034a 0x63c25988ea831f 0x14ea0c7c49b00a6)) (q (w 0x63c24d84bf01aa 0x37e24d80de81ab 0x19920c7c0011369 0x400241958002) (w 0x66e000866a800b 0x13f20e0c0010cd9 0x437341ff8002 0x98e0008970845f))))) (q (q (q (q (w 0x197a1bdc0010dd9 0x433143d98002 0x112e00084a887c7 0x2e22254c001177d) (w 0x441444fd8002 0x4ce00081328a1b 0x33921fbc00107ed 0x466645138002)) (q (w 0x146e0008cc48a2f 0xb2227dc00109f5 0x448a42c98002 0x149600086aa8a3f) (w 0x1b5a15ac0010569 0x407345278002 0x33600080cc81cf 0x111a298c0010f11))) (q (q (w 0x41cd44478002 0x14ce00085c28737 0x2ce229dc0010d21 0x4041453d8002) (w 0xaee00082ba8107 0xc42000c0010315 0x2f6c0c5c5370d8e 0xa822aec857030e)) (q (w 0x220406882e704c2 0x7d43fa819d0d86 0x22f4188830f03f2 0x19d444888cb103e) (w 0x1b1c23386d51212 0x127442b832d0a6e 0x230c46c430f90ae 0x107a2afc3250676)))) (q (q (q (w 0x23841b9868b0daa 0x9ae07a811104d6 0x61c0ce855f160e 0x2244187809905ae) (w 0x1a2c0c6430f8fea 0x107c0b386d50262 0x3d4116426b84d6 0x6741358325063e)) (q (w 0x260c03087f506e6 0x1d8c58481870e3e 0x676448809905ae 0xabc0c384710bdd) (w 0x1fd40cc84bb076e 0x3d41f484031122 0x224c38f84ef09d6 0x67c24b87d708e6))) (q (q (w 0xcb424e855c8333 0x10e410688570bc2 0x19d4593426b861e 0x22442ef81871212) (w 0x1ecc13583c7033a 0x177c0f489f0833b 0x9ae46c8857149e 0xc8c03089290ce5)) (q (w 0x10ec135830505ae 0x14c38f819d0aca 0xf3449a853e80c3 0x130c0cc80a500c2) (w 0x61c23e809480c3 0x27cc135c20d0bc2 0x1860308439078e 0x11443fa80a90f1d))))))) (q (q (q (q (q (q (w 0x19d437e853f19fa 0xf2444880a51212 0x130c0cc819d00c2 0x151c12b848880c3) (w 0x1512157c191033b 0x64415780a50226 0x66425f849100c2 0xf1c1e0826a80c3)) (q (w 0x61a135c1a70872 0x246456589451306 0x234448487150dfa 0x66445083cd0bae) (w 0x9ac44883b7115e 0x12fc03084c30906 0x271448c8714855f 0x8940c3837311a2))) (q (q (w 0x215c04786df05b6 0x228446c80ab0a6e 0xabc1e182171122 0x2940d388af0e3e) (w 0x12fc241849b04d6 0xabe0cc80610986 0x23441f782d90c89 0x11f446c897d044a)) (q (w 0xf1448486fd0e22 0x29415783cb0062 0xedc241826b1122 0x66445084c3097e) (w 0xc603081a7115e 0x1862ee80950e4d 0x12ec25e83b70d05 0x254439283130566)))) (q (q (q (w 0x17840c38bdb0e1e 0xc400980f51196 0x177421c820d10ae 0xabe2a984bc84d7) (w 0x2940c8819d034d 0x9a20cec19904d6 0x12440ce812311e6 0x147433a82b3055e)) (q (w 0xc407a897d1212 0x6da0cec7f510ae 0x6760ce819904d6 0x69c157c22d0fe9) (w 0x6740c3803101ea 0xaba16cc26b1122 0x3d416c85410322 0x61c0cc80a50062))) (q (q (w 0x6661358891033a 0x1ecc3fa898308c5 0x66404c810d030e 0xc601880f504d6) (w 0x66632c83550511 0x19d436f86b1031a 0x8ca0cec9090a6e 0x8ce24b84030f32)) (q (w 0x2ab208cc1370231 0x1c277826b8026 0xabe1198403001a 0xecc00983cf0985) (w 0xb662018159152a 0xabe16c85dd055d 0xc3e3da8b4b01ad 0x1774187826b09d1))))) (q (q (q (q (w 0x8cc201800d000e 0x8ce2f082af05b2 0x113a135c96b0625 0x12b400983cf126a) (w 0x13b406b84ed09de 0x113426142af8806 0x100c27782af0026 0x5642ec81ec855f)) (q (w 0x194216cc233055e 0xd742dc8373061e 0x215439788450fbe 0x14dc33b813104a6) (w 0xabc0ac87650e66 0x17840c385d90466 0xc3e4e7886c8467 0xc3c43584410fa5))) (q (q (w 0x54c09882d90466 0x17642e985e1030e 0xc4a119c2af02b2 0x177411942af8582) (w 0xb6607a815e8467 0x12a2187c49709d5 0xfbc61885a704be 0xd562588c20863f)) (q (w 0x2cf21e4cbbb099d 0x15a425343cb87e6 0x124c3a882a50b52 0x276c1ba83930cde) (w 0x16f43ef43cf850e 0xcd4307862f0ad2 0xf6427e873904c6 0x276c37d8995018a)))) (q (q (q (w 0x145c3fa40c5850e 0x22f443683750cce 0xf444d943f3903e 0xd438f43d18fea) (w 0x6e4094812d01d2 0x1b6418480ac8253 0x242c3a284648613 0x1c3c068854b06ee)) (q (w 0x234452786ad050e 0xcc2201c81f117a 0xad2220c32d01fa 0x1b5436382410e5a) (w 0x119c29b84d10142 0x22f44658403089b 0x149a227c8d1103e 0x113c2ee8891089a))) (q (q (w 0x1136468881f117a 0x2284226837704d1 0x21b41cc83310202 0xe643ae886c889b) (w 0x204094878e88c7 0x48c07a8517008e 0x11e47c881f031a 0x22f4192832b0cce)) (q (w 0x11043d98399103e 0x118c205837706ea 0xe64023412990da 0x102c45e881f0cce) (w 0x224404680a0808f 0x145c58e81b30f22 0x21b440f8331089a 0xf1c17b43319142)))))) (q (q (q (q (q (w 0x18142cc806f08e3 0x230430a89070c46 0x356419880d50462 0xc1402383470692) (w 0x207c33383730732 0x1812023c40b117a 0x25fc31184f116da 0x35446188c10c2a)) (q (w 0x1ecc49884410d1a 0xe64182886d008e 0x167a023c3731142 0x199a06ac94b0b12) (w 0x6943f1433187b2 0x110615d82a4834b 0x702239c4d71675 0xe6c081447d828a))) (q (q (w 0x12265a388568207 0x12764ef893b05b5 0x1844356868701cd 0x4e45ae84dd0fee) (w 0x129e278864481cf 0x2b404981410381 0x213c1cd81ef11fa 0x242433a811b0ffe)) (q (w 0x10cc20a87f683df 0x105648486fd08a6 0xb1419982e7083d 0x12a656588a08867) (w 0x24c258c3e31a95 0x12f608d892511da 0x145c21f84c704c5 0x133e48486750236)))) (q (q (q (w 0xdd41bb82150541 0x135e16d8a4f1266 0x14da2afc0870141 0x3f411645618a3e) (w 0x42c01a82fc8ac7 0x15e61f186ee8ad3 0xfc61fc873b07e1 0x3ce079873f097d)) (q (w 0xe4201cc10b0071 0x10bc057439187fe 0xf144d4442f816e 0x1dc03a80a30016) (w 0x160650f80b0878b 0xfe22c2c191150d 0x1614496854713ce 0xdc2c045858322))) (q (q (w 0x238c0d0854707f2 0xe201bc1910b0a 0xe62a383f902ee 0x4b409380ef0789) (w 0xe449680350ad2 0x64401b84b50216 0x42c01a80f2806f 0x64401b87610cfe)) (q (w 0x36f445540378012 0x5de0d288628073 0x8e01380230985 0x14141fc806f0a55) (w 0x2407781130a82 0x117c0858127006e 0x42c07980230322 0x8c004819108be))))) (q (q (q (q (w 0x2c138842c804f 0x10bc2b4812d0452 0x3bc50f89e70146 0x238c011810b024e) (w 0x644496803703be 0x29c4051809f004e 0x3bc20e800913ce 0x8c0c8810b024e)) (q (w 0x9c49681df11c6 0x53c0cb4023806e 0x2e92013c1df0932 0x8c01381eb02a6) (w 0x246c2f1403783be 0xf841ed82a30442 0xf405880af0752 0x3bc69a80a3001e))) (q (q (w 0x17c1ff830f01da 0x18c1198153080e 0x9c0f5850f00d6 0x77c47180230322) (w 0x1502013c037125a 0xde01385050322 0xdc3b081750cfd 0x8ac0224027804e)) (q (w 0x150201bc0b1016a 0x1d82012c02507e2 0xfd2022c1e916ea 0x92031c75d072a) (w 0x11433f80270322 0xe3c1c6800e804b 0x27e06d849e808b 0xedc19b85d71641)))) (q (q (q (w 0xf346168ac908a2 0x9c01283db0046 0x44e24884ba81e7 0x3d4256843500c5) (w 0x44c0c884c30976 0xb1c0c983a901de 0x24b40ef806b11c6 0x5dc01181eb07a2)) (q (w 0x130a031c0f3004a 0x238c0798063020e 0x11bc0d34025804a 0x19fa031c025125a) (w 0x18c23681a10a16 0x174c1e84025804a 0x3ce012850080c7 0x69a089c66f06f5))) (q (q (w 0x8f423f414f81e6 0x30b42e78b2102e2 0x2b2401c87650e66 0x9c0798177029e) (w 0x34d4007414f80c6 0x2c417e822902c6 0xf341ef812d0172 0x29401281910986)) (q (w 0x13fc0f5806b004e 0xfc0118063074a 0x61a0bac92d029e 0xa5c151807f0e12) (w 0x3b408e80b90162 0xec022419780d6 0x5f40c281630162 0x4340c9819702fb)))))))) (q (q (q (q (q (q (w 0xe40f5806b02ea 0x940118191125a 0x13fc01380a5007e 0x151c03183a5029e) (w 0x644031814f014a 0x18fa01fc025004e 0x36c69f4063981a 0x3a452184bf0146)) (q (w 0x64441681b3020e 0x24b20a7c0e9020e 0x8c0c8814f0086 0x10e0838173020e) (w 0xf1c05287350365 0x3cc0ef803f004e 0x940c8817c829f 0x10c0f5806b004e))) (q (q (w 0x3cc49681df0046 0xaa42834173829e 0xa8c03f80450bae 0x47405c80b1052e) (w 0xfc0bb80250322 0x8c02181eb00d6 0x77c0b980ed125a 0x8a4096403f81e6)) (q (w 0xfc022803b0172 0x7ac03580250322 0x77c49680230086 0x9d4380403f81e6) (w 0xec01e800f0146 0x25940b180b1016a 0x5cc07680ef007e 0x24b40f5806b029e)))) (q (q (q (w 0x8c0c880f303be 0xe940218025004e 0x14e402f8d50804b 0x12cc0b081eb007a) (w 0x55424b830f0c72 0x77c47180230322 0x602013c025125a 0x5442ec806b014a)) (q (w 0x37a01fc0250322 0x7ac303814d01d2 0x77c47180250046 0x9c1c5803e8087) (w 0x940ef8043125a 0x2d61c58964807f 0x19c18380b9814a 0x544013800d0046))) (q (q (w 0x94496804300d6 0xe0c0bd400d83be 0x107405c406781da 0x2c4114812f01de) (w 0x174007803b134e 0x1ac03380270496 0x77c0218151125a 0x2e60c8802511c6)) (q (w 0x8a420e80ef025d 0xec05880af0812 0x1641e080a2815f 0x5ec03880a501de) (w 0x2bc00783870302 0x19c05c800d00be 0x10c0a8806b007e 0x238c0128191004e))))) (q (q (q (q (w 0x12da006c92d03be 0x20c40f581510496 0x8c0c88075070e 0x24b40ef88e3004a) (w 0xe2c1b68024804f 0xfe01281df02a2 0x7e401c84e30e69 0x6446cb81930e06)) (q (w 0x24b40ef88e3004a 0x10ac05a400d801a 0x4bc077800d0146 0x61c05882970452) (w 0x93c032805d134e 0x3c01d803f046a 0x940c8815100ce 0x9c49681df11c6))) (q (q (w 0x4401d8126801b 0x53408380e900ce 0x8c0c8800d03d6 0x24b40ef88e3004a) (w 0xb44075400d804e 0x20b401d80a30022 0x20640a6810701d2 0x34035807703d6)) (q (w 0x238c0ef892d004e 0x3601280230322 0xe9422e81e90cfd 0x3600680118322) (w 0x1fd2011c32d0315 0xcb44ce886d00f6 0x2b457d8528804b 0xe608589f8804f)))) (q (q (q (w 0x1c6441f8913099d 0x24c225403b88ce 0x6400d8656807f 0x13c028809c8033) (w 0x10e10d89e28037 0xed202cc249030d 0x164c06b405d82b2 0x137202fc2171296)) (q (w 0x23dc44b4067894e 0x1d61a38d4e80e3 0x1ca203bc19f0e3d 0x157c3c740af87b2) (w 0x2c645082ad0fea 0xa3205ac5310f01 0x81a05cc1c9038e 0x133a06fc7f7087a))) (q (q (w 0x219443888450a42 0x3a6484871d1226 0x235421f851707a5 0x19d408d88c510b6) (w 0x26dc25f40eb9212 0x22e2077c85501db 0x3ce39c8555019e 0x802083c4c706f5)) (q (w 0x16343058375036a 0x1cc41bd86890d42 0x740e083d907c6 0x3a4431401d8536) (w 0xfbc0a583d881d3 0x46c427885504c6 0x3ca085c9090cea 0x1484085803b0a2e)))))) (q (q (q (q (q (w 0x244c06f80eb09e6 0x2b408d89bd0e3a 0x242433a818d0126 0x216c0dd84cc81d7) (w 0x42e19c80d081e7 0xddc10a82410569 0x293c2688b930202 0x355441f80a1093a)) (q (w 0x253444a888f1092 0x1b1c444880b10be 0x51c301411d8a6e 0x4b63018936824f) (w 0x10fa097c5170ccd 0x2eca01dc03b0996 0x1464250414d96ea 0x54601d883e829f))) (q (q (w 0x17441cc812d1121 0x58e00685dd02c3 0x242434a86fd0151 0xe8a054c4590a6e) (w 0x5ce0a984eb0722 0x216c3ec82bf09b1 0xce4150417590e2 0x234400e89b882ef)) (q (w 0x10540a1813f117a 0x8b4290819d0172 0x1ac42b28097025a 0x224423387190a6e) (w 0x61c46c886d115e 0x342e885d70bbe 0x137c0468516803b 0x4b60ff82631342)))) (q (q (q (w 0x236200ec5dd0039 0xc24366417b8ba2 0x119c36a813706f2 0x6062e8886c82fb) (w 0x1af44d084f10199 0x22f40cf87d51776 0x6164488097103e 0x17c40e981d508f1)) (q (w 0x61424b850f0f3a 0x177c0c3849714c2 0x60400e85d702c6 0x342e888af0ba2) (w 0x62e080815e830b 0x81419784b902d9 0x5ec00e81630302 0x762ee800d030a))) (q (q (w 0xfe47e803f0159 0xfc08080ff0381 0x57c0a68834807f 0x2d20a6c9090cea) (w 0xaf45e782571112 0x12fc1db8483091e 0x1d1429f84510986 0x53407a85030e1e)) (q (w 0x2e428d8688816b 0x61a0bdc18d0332 0x58c00e85df016a 0x140c211853e816b) (w 0x340b180b5003a 0x35a4431401d8bba 0x265205ac86110be 0x1ce20b1c603132e))))) (q (q (q (q (w 0x33c0a5801507b2 0x244c1f7811b0082 0x218c4358845049a 0x2184401885f10e2) (w 0x242433a84670e32 0x3d44c68186830b 0x235441f804119ee 0x19d444f88ad111e)) (q (w 0x6bc02041939212 0x229444b8187032f 0x239a0ccc8ed106e 0x236a0cfc20f01b6) (w 0x130c25f819f131a 0x225c3308886833f 0x1c4425f8483033e 0x64c0cc80f51212))) (q (q (w 0x742e789090cea 0x21244d680ea8327 0x6140c9884b109a 0x24243b287110e66) (w 0x4620c2c01d0b9e 0x13c41fe411986f2 0x6c05f84ed0962 0x61c11686030262)) (q (w 0x1c00a840d0baa 0x21ac422824d0082 0x200c42f887110c6 0xf3c0fd80c48327) (w 0xa6c11e89b90a42 0x1f4c3ec87cd0532 0x50c20a80b9033a 0x180c04b899f026e)))) (q (q (q (w 0x119c3aa8719003a 0x58a062c5370d62 0x2ef20b1c88f1772 0x3160b18603018a) (w 0x16dc2e7819308fe 0x1a220b1c01d030a 0xf6446288d505e2 0x20cc003801f0082)) (q (w 0x67427683e9081a 0x25c0988143027e 0x242437e822d0c06 0x6663878745179e) (w 0x8f42a589d50549 0x1d140cc888f111a 0x66651f84830e1e 0xbc44dc81fb02f5))) (q (w 0x22b445388ab1302 0x120c2ea81870332 0x1b540b1850f147e 0x1ac4484867508ce) (w 0x16dc2e781930a6e 0xb1c01d030a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16617317561419300461217300369379508230),(1,9187320822454533054599),(2,1805962143481282566),(5,98967590600839),(6,33),(7,98967590600843),(8,1843233),(9,14161666199),(12,517972787932028935),(13,58830448975883),(14,136354945515551),(16,39881059109978179613914924384286548108),(17,30239120105494),(18,1080966168841551897),(19,414381195644887066),(20,3948067134974747598862),(21,569508639874179046496250486899),(23,1121499123834781831),(24,16107659378),(25,6789226074074258546785),(27,515043508537341656271311437958),(28,115462613704839),(29,164713282907300588284508478824441612328983),(31,1012658830597341971164761939978),(32,1035928528602734689),(33,1360118426701742121),(34,103915124400267),(35,2776769484514542246416970295562509913109561375),(41,16107970707),(43,123707608981677),(44,102815948431406),(46,986391135013634187),(47,136904701599858),(48,1117024662876241952),(49,1121522765146996920),(51,544988887131815968),(52,542281209391555010140188172302),(54,53199119357152700186869899),(55,8154442781860782784658),(56,8265123232001669980187),(57,990905181343809707),(58,9187293788211378331798),(59,131956093304966),(60,923340190273118349),(61,18438295717155610491609113),(65,963203790936997240536834424849),(68,25841274978329),(71,74962256289203565623631904),(74,9150666050926557913120),(76,131953946189999),(78,58830449360938),(79,981901281160552563),(80,409860003831472142),(81,14228750536),(82,121510666289266),(83,1058470171944526011),(84,436892596711972881),(85,9150666050926625734753),(86,17594266632214),(87,1625818158386462726),(88,72543592781548836587429920),(89,15101305032),(90,7018293146509753131333561172312095),(92,166029410197518),(94,132505178316830),(98,41210814507839050693349128483367026719),(99,30789479956497),(101,6751778579393078878234),(102,5821299173575732080023232848306202),(103,110025605509579662919589964),(104,3758489632),(106,1121528264046854258),(107,14832853192),(108,16174653495),(110,950359589014364275),(111,856683827031219585549185794063),(112,136905372303390),(113,1053962164874338334),(114,409870999954382877),(115,2028481148541439834960613202976797),(116,337597330142431757359596737468186002448407),(117,4036905872940675771270538977370574569487982618),(118,104577617901822729687359519),(119,7018293133813522750213142809591839),(121,614086269163780218714337763343),(129,555387015516306246437576397800479463194630),(130,824242854582894622),(131,123314898163171308555829320),(133,66523675041824),(137,247613398103517349159771635746),(138,123707273224246),(139,136351656902713),(140,32438411845661),(141,10551947481160811274251),(142,337598992326523045658965520909663547424799),(143,6752310067930112245898),(145,1288047087694594070),(146,1080966175620227090),(147,3357663238224448061471),(148,594277112176858269958474563615),(149,63475394688276016892379280),(150,26125456931149812207507656087857288450659552854047),(151,2028377149487147582856308617043978),(153,15089589791726120427526),(157,792356586808438597562869219360),(158,9187559541275551695048),(164,14832336929),(165,409868250168680467),(166,68009678249576630774390806),(167,15100780697),(168,20106601917395091343323788918999220255),(173,16106995758),(174,7870322672225898957079418149060642),(175,1288047087694561294),(176,8523377660034759786527),(177,41210956484706276255163724090860371999),(179,842273745968218226),(180,32438948806682),(181,846779546565165170),(182,2176968032515577339926),(183,1013393482733314071),(184,109412029908202684592807978),(185,990912327967809675),(186,777501304935043455967577399327),(187,2454419167278820808946402225045520),(188,1013412732241027187),(189,435611613816658866293130945919305459548166),(190,265742616732360733),(191,792729752825872427),(192,15503671354),(194,41210956484709903770505841725648666655),(195,1425454),(197,10551785325735635435527),(198,1288047087694594062),(199,264949393471234821048244518918),(201,185597648379641310895512939041643306468713529807732767),(202,1787947744971800582),(203,69520097640891544696152161),(205,1823976541990764550),(206,2176931999320511864846),(209,9150643530181656510579),(212,136905372393550),(213,132505849405495),(214,136905036882101),(215,837770147750010995),(216,1116976276981882910),(217,14832697501),(219,136903829078130),(221,1013389634442616855),(224,1841990940500246534),(226,225322014140726817328243908630),(231,91819019944070),(232,94018043199622),(236,14905419600110310195234),(237,92918531571846),(238,1612345298024603689),(239,15033663521),(242,9150666050928236748897),(244,15100747921),(246,8634112174819372351602),(247,450639494108667310295430193177),(249,16712081486),(258,120408737988662),(261,824254950284402785),(262,102816619053134),(264,98968060395688),(267,16711909490),(268,74961518338375825359200371),(273,16108019790),(274,74962256311734759511736352),(275,842273197487636595),(278,355810211233259542),(279,1824012830304206920),(280,117110606110834),(281,14698537099),(283,9187577551273732784242),(289,10994520702001000833034),(290,10994736874783114616842),(291,10994736881380184383498),(294,8634112156672665083962),(297,8634112154473641828406),(298,1058470171944525996),(299,123709286916241),(305,1747451636638908488),(307,1414190210337841178),(308,4026990624),(309,1292563332980850710),(310,132506252443860),(313,130872971697813208642543630),(315,136903963025522),(316,1121530463070601422),(317,1035923583082487958),(323,424),(336,247603725700719154157431570448),(337,810745251450986635),(338,517973337956999210),(341,409845160357371918),(343,11437499269896189689875),(344,842273747646120104),(349,19109863487005265641663488428377161762),(350,360331405596942367),(354,11289668611578937106450),(356,34456525915544701768908806),(358,101167352160403),(359,100617461899378),(361,91277847448039477437923375),(363,102816619585650),(364,1288112508703596558),(365,1441218405239021600),(366,837769598330101906),(367,819754100241612915),(368,837768498751094899),(374,12986944727638216384544),(375,124257364779122),(376,4243233067197262110767),(379,15705358563),(380,136901480063142),(381,1837534625711849512),(383,72846414721438780982149324),(384,72544293987523164351414387),(389,247724370401951767),(391,120960977158258),(395,1116994974383554617),(396,8523238036351483216022),(397,824256599686324359),(399,60149737269758787654810196241998233606),(404,6899911046515666370695),(408,247603725516224686323537100806),(414,55315034689386229911437448),(421,1121530463808798926),(422,8043591158639566749851),(426,517972787999858726),(428,98967590625448),(429,11585073224685896048666),(431,3712052357313431324092304363569166),(448,247606446115881701997610811420),(459,136905372737650),(460,1080983769818849307),(461,123314123386406114666217497),(462,14905446625006609326090),(463,175925618933792),(464,1035948325114331290),(467,106394622720037812900724766),(468,132505379938449),(472,1558295504352788506),(473,14698586266),(476,8486484175187420495987),(478,1468216364308684806),(479,15168348274),(484,131953878859823),(485,13355924648407215857675),(489,960673812940915499691307376719),(491,115459123920926),(492,1751918947952836614),(497,1769933346462318598),(498,1080987069696835665),(499,75264487762128770334032072),(501,12684034080),(505,594267436158345111372214493194),(507,555396320233986056471815510634630555992074),(509,1121498023584948377),(512,1080992561147732067),(513,594281945260645027912400371744),(514,16175079584),(517,131953878859837),(519,8080516178031825715357),(520,61484137579594074254026127533993844763),(521,75264524538506283131994285),(522,436892599731879950),(524,132506251927705),(525,1085493969134780530),(527,175925887434784),(528,98967590600871),(530,131953878859824),(531,130306826453197),(532,1035951623313670344),(537,792374110107909430037184716818),(539,13893034119),(541,136904701649010),(543,16617317566374689056132723329823137815),(544,2332742054721878693805620354924578),(545,138851324195685375636296540695680367312906),(546,1121499123901980838),(547,2332742054721878788405404268511246),(548,116561924251783),(550,4868357726708106335453450237902879),(551,2676407966336750356629760034552116330610507782),(554,63779392602162),(557,15100780625),(560,1121495274805854322),(561,72543592795026644483366943),(562,503677388429974210691872597977407865323554),(563,413),(564,136901278662770),(565,1085484071852146845),(568,15705333967),(569,111832242766699426004688923),(570,1013431426220671090),(571,16926990841650492131721238),(572,124259512238194),(573,132506855489614),(574,123616022516156679825014790),(575,1974318),(576,132506587021390),(578,6899906538516918657138),(579,10201333784),(580,1080966177365057587),(581,487304289940056460222226387314046782455842),(582,74962256307208068730814579),(585,4021732510230953451554),(586,1117024661197520928),(587,14698569842),(589,14161174642),(591,981901281160478835),(593,6714970653592272502815),(594,112443752355270242096021554),(596,100954161428939081547038734),(600,16321753051493542756696070),(604,14697775127),(606,47521746744197034613650580761506676754),(608,1080966175619743776),(610,8634062612682207576178),(612,708119535935069445070296178717),(616,517946396431958042),(617,7822248250200070234248),(618,1008859095236821014),(619,435612939698057066606588923758007199989776),(620,1414162721943052317),(621,16926990841650492131688462),(622,53332488683552),(624,8486326530504804843567),(625,120410080764061),(626,8634112118189757710366),(627,8782565638935489725668479102959648),(634,1720343),(637,15052993577442286829597),(638,255045873156951779398740230154),(644,17780452830676257372643791779796344850),(646,299613227610234533879222730786),(648,9150593915260349186078),(649,14942074387581001416719),(650,8892344039765488893968),(651,14351814606019314769930),(653,14351832620417824284678),(654,30790016974870),(655,1072086298937728802744458010638),(656,12987052816778052313120),(657,1121530463137849554),(658,145657469609199642671983077534381105168402),(659,247611886318976968973818789919),(664,3689560502618242146321),(665,130869909533786226404089873),(666,66528238829624),(667,432),(669,435578046205519662110949182453532078579718),(670,143617366974359995321851920390),(673,123709018054809),(678,15705333875),(679,123709756686490),(680,15436898419),(681,1859759),(684,4021732510230617849890),(686,8855473083362115518486),(688,30224916589484681816432654),(689,2914833287466285522969),(691,123709823811791),(693,2312442301262406305528384630046738),(694,136905305284761),(698,9187559539075454533801),(699,1121528264315601077),(700,1472695771055865862),(702,136901681406105),(703,120409074057373),(705,127007687237782),(710,1621353597059530792),(711,1621361843598065704),(712,136904365981810),(714,1121530463137374361),(717,14295416946),(722,9150418327108396056727),(728,74962034874184199735730190),(729,130305953980587),(730,1080992568530608242),(731,1117025213437550707),(733,8117517755320221515890),(735,16644431992),(738,127243907139973097386860582),(740,842266599142613106),(755,9187564043775734579376),(756,8633918500243380584595),(760,1053963273782313099),(766,134704335839346),(767,8892344041415361306654),(768,123708950913169),(769,355810211233259546),(771,842271545871089778),(776,53330340937759),(777,1666466566462398514),(778,16712114290),(780,1121520564580032626),(781,515036255019335474890482483336),(782,828762946549137542),(787,851280397144834163),(790,916146359274931756155043266610),(791,1693419988130267192),(798,136904768422005),(800,8633923006042299809964),(804,53332220182560),(809,9150648031032437604531),(811,517972787932479526),(812,175925887369248),(813,1466515),(814,1121528264047124633),(816,104576031409769848825667615),(819,14315123789751604543522),(820,2312442300355490579888528234397714),(823,15089887040847405711394),(824,63779392733266),(825,131954080440488),(826,3514655),(827,3547451),(829,13872496542212319518776),(830,1017928977057505394),(831,10470162465),(834,842273746773524594),(836,14315123789751940145186),(842,3547423),(844,14794739135668052885538),(845,126457931768014),(846,53330005327897),(847,1441184319908610073),(849,3186987),(852,136355885244595),(854,4026925088),(855,463901001343385614),(856,3547439),(857,136905305669845),(858,3186995),(861,11806461172968749006865),(864,86446239720617418101612558),(867,3547447),(870,1441184320109928477),(871,13208332681418425950255),(872,247606446115877198397983440924),(876,32989308665882),(878,544988887400448032),(879,3547457),(881,131951059394575),(893,481918149437308975),(894,3514703),(897,26391433527334),(898,6899902032168378056819),(899,13490380935),(900,463901001410535438),(902,119860996128883),(903,420),(904,3514715),(906,481935743771099215),(907,124259646742642),(910,3514721),(911,131951194357894),(912,14905419600110645796898),(914,3449191),(915,1695790),(917,124259109585010),(918,792375319070627035314632597536),(921,3416427),(925,119860794826867),(928,100063678767134),(929,3416435),(930,3449203),(931,6899915547366716153995),(932,53330273763357),(933,11878727712),(943,594273483849566670856806195226),(944,10470228001),(945,12282126450),(946,416),(948,115460936196248),(950,200118431735852),(955,66527433523256),(956,102816619479187),(968,119860660609139),(980,6899902034917157068915),(991,136904365719666),(1003,14697947250),(1006,1441184320109936669),(1007,13355929156955920621615),(1015,134155586986098),(1019,53332488618016),(1022,126456119541907),(1038,1117025211356913779),(1041,136905036890226),(1042,8633918497494601515146),(1049,12322780866295170981919),(1051,708167596529302768272017711126),(1052,1117022462577901683),(1053,57128644878783260614418486),(1054,74962256307208068395270259),(1055,409860003831472150),(1056,136904768422002),(1057,1288055334031769617),(1097,14698070130),(1105,409871001766641678),(1120,136903963148402),(1126,1116992767172804638),(1131,6863017558368784138355),(1134,6863017558368448749683),(1136,10551893420373096783894),(1137,15033630753),(1138,8634112177563386011744),(1139,69521278336081311319507059),(1143,15503638582),(1144,124255217016946),(1148,287),(1150,17594266599438),(1151,36574286156372784414244886),(1156,428),(1157,3481959),(1160,8043600154838469697559),(1161,12986944727088460570656),(1163,11142297321521979711530),(1166,1121517816740552873),(1167,131951864815675),(1169,13288808583),(1171,9187496483181905231986),(1175,842273747041992818),(1177,1396182408629731366),(1178,14027399318),(1179,1892398),(1180,8486322008206566809616),(1182,130872972157180921396854798),(1185,102816283861146),(1187,3481935),(1188,1103501769634365555),(1189,16712007794),(1190,981897980947316763),(1191,67707889516604967598424096),(1192,3449143),(1193,1103481976277581939),(1194,3416379),(1195,1008910230916694074),(1196,121506437972083),(1197,436899746691670033),(1199,120410416455834),(1200,3481903),(1203,1445686270402904086),(1210,136351656124446),(1212,824241204979908742),(1213,481917599077490714),(1214,136355549462585),(1217,131955220144143),(1218,842273747042017394),(1219,136349642858526),(1221,1116993324847669278),(1223,12322906976431257542670),(1224,981886983817388059),(1225,1053905541636317214),(1226,481918149437284378),(1227,927827290380279867),(1228,8265123215508995563547),(1230,32989040082969),(1232,10551803340134145040398),(1237,70730646877534465519370282),(1238,8043618185727237677083),(1240,15975961310911032188942),(1244,11142315338119445266446),(1245,1117021357562339383),(1246,1630431714076123171),(1247,15772418144),(1248,9150639005139001606187),(1249,896339319089083022074815307806),(1252,120906233092572646318964786),(1253,16376365117),(1255,4243233054552609906714),(1257,120410080764051),(1259,132503365599286),(1261,3481963),(1263,11585073225236054728730),(1267,13490135175),(1271,131951059410991),(1273,13893181590),(1275,851282596235452572),(1282,16710967353),(1284,1121530463741853896),(1291,100617260679225),(1297,129207314784410),(1299,134155519877308),(1309,824247252965056656),(1310,16376365229),(1311,8634067138824709456076),(1317,1925166),(1319,66524144861216),(1334,126457931743432),(1338,136904768413865),(1339,8486331036855090659496),(1340,15906644173),(1343,5534437603311664840718),(1348,1080992019110232231),(1351,53199119357155448965939336),(1353,13318999609771288756258),(1357,16711909557),(1359,132502694854686),(1360,10551893412126692425745),(1361,9150638968851158327395),(1362,134156593365165),(1363,1053958323832209555),(1370,1228871),(1371,1099010266179010764),(1373,102816485294234),(1374,1085491220019650705),(1375,123708816728209),(1386,1666466560019808338),(1408,120960977158219),(1414,136904768413877),(1415,9187523510829667917998),(1422,129207381631133),(1423,136904701305001),(1428,13208413748962376736809),(1444,842269349062525062),(1449,120409073991837),(1457,103366643761299),(1465,8486186851289478258711),(1466,15100780689),(1477,213312571277356),(1481,11437499272096421175334),(1482,29922832695026112912244742),(1483,15638012054),(1484,1974499),(1485,14765433011),(1491,8486511180284925698087),(1493,120960037912749),(1497,113259361722383),(1501,131953878859803),(1505,837768498281513018),(1508,98967590600734),(1517,1080990366620311591),(1521,8634062630277010899082),(1522,100617260753031),(1526,1099010266178748588),(1530,1085466478122246174),(1542,128108541395150),(1545,1085491219280551951),(1546,136903292166328),(1547,927841582420713487),(1552,13208386729564038815782),(1560,13355924648408021327914),(1563,101167352135833),(1564,132505916629165),(1586,102816485359770),(1590,810742502202212376),(1594,927840490828922958),(1595,8486430115490425069607),(1601,8265123242997524987979),(1604,1008905284121591904),(1611,136905372393641),(1613,1035926881885814886),(1614,9150620988537844391975),(1631,6863017558368784269427),(1642,136901480038553),(1644,108816532174561988472799270),(1645,6288294709540321106910483858055195),(1646,245128752427198072621331791882),(1653,11585037196439035723823),(1654,224307687546924),(1656,123323642009937538569273382),(1658,103916131229862),(1659,86441553765684210439553055),(1662,123709823328401),(1663,1116992773615460380),(1670,16711590041),(1674,1116992772810154000),(1675,708169410360348741612343779360),(1676,1080983767805583387),(1681,32342344752912628957028366),(1697,136905372401833),(1698,136905372278937),(1706,1117005969499996217),(1708,131953476337832),(1717,108203104088588605979025455),(1719,1080992565912002603),(1720,927843781712404495),(1728,16711606453),(1741,120410617389210),(1747,435805674616520401644369838214),(1755,14698340499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563691 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46412d8aa102ed 0x1d2409b86cd06b6 0x119c36a87c1018a 0x14dc33b89090cea) (w 0x216c4278849109a 0xd5c29240c58ffe 0x16e430882a50672 0x1824327864b06e6)) (q (w 0x17e42f982c30572 0x3142878a3f0906 0x216c3ff885504a6 0x58c429884d109e) (w 0x173c38787450326 0x31600e81850b6e 0x7243e487cd02a1 0x277c268817d132e))) (q (q (w 0x264405a813b02ea 0x1c4423386d5060a 0x2d629b86771212 0x2ca428e825b0da1) (w 0x3a452782db02e2 0x21ac18b8869049a 0x2194401885f10e2 0x119c36a830510c2)) (q (w 0x1d94399870f0e4a 0x2d605a8165003a 0x2424388814701d5 0x256c20a812c81d7) (w 0x135c290860b010e 0x2264452889d0c5a 0x1b5418280eb101e 0x242433a84670e32)))) (q (q (q (w 0xafc387874512a2 0x47608e8884825b 0x227444f80970051 0xa618280eb025a) (w 0x22cc68b8aa109ad 0xa40388813114e 0xc1405a82bf023a 0x242433a84670daa)) (q (w 0x1d94399870f12a2 0x13ec1764029803a 0xdf40ec866f045e 0x183417385f4816b) (w 0x98426380b50702 0xb6c29080671652 0xc5c434824d149e 0x200c42f887110c6))) (q (q (w 0x1c6436a830510ca 0x1c3c3a2872508ce 0xf2c07f833081d7 0xdd41bb81f503fa) (w 0xb6c499854b02da 0x1f4c3dd87cd19fe 0x1b5418281750fa2 0x19dc387895108ce)) (q (w 0x4760be82bf0a6e 0xb6c4dd854b119d 0x1824327837304d2 0x28fc24185f90bee) (w 0x1c3c3a284670daa 0x143c08e87c6825b 0x3ac15f817d025a 0x1d9439980290b6e))))) (q (q (q (q (w 0x174c00e80c50b9e 0x4dc20887ca818b 0x180c44840eb8262 0x314436411d8732) (w 0x4fc34f84b0825b 0x260c301817b0286 0x540cb8187045a 0x119c36a83050082)) (q (w 0x14dc35889090cea 0x4ee45e881f1122 0x7d4550814307e5 0x5b45c984d706ee) (w 0x215c4be848905b6 0x22f4465813b011e 0x119c36a8891103e 0x1c3c4a889090cea))) (q (q (w 0x4b406288d9003a 0x22ba09dc5d9025b 0x10209dc13b018a 0x4740c34151886e) (w 0x31400e88d9032e 0x3140148856823b 0x792014c11d0276 0xa6014801d018a)) (q (w 0xa44be844d10ad 0x31445780c50276 0x124c08585588053 0x120c09882f104ce) (w 0xfa420b84e909da 0x152c287809d0b52 0x232c46883c91ade 0x1ccc29b8677103e)))) (q (q (q (w 0x61c43688d90eca 0x4ec096801d0bc2 0x5fa014c029018a 0xa4457410b852e) (w 0x13f42844029818a 0x50c09f82b9018b 0x61c4e089950df6 0x47646a8827118a)) (q (w 0xd442d4876d0139 0x19bc39e8751094a 0x1c3c3a2837506ee 0x8ec13285a8825b) (w 0x4ec2ea811c8277 0x23140ee812d0d5a 0x233c46a854b104e 0x21c42e7870f0e4a))) (q (q (w 0x87410a8354823b 0x152c13480d1025a 0x1d94399811d02c7 0x209c46285cf11aa) (w 0x476438801d119e 0x27400b804d0335 0xd4c1a880ad031a 0x7643a884a50586)) (q (w 0x19d41ba83770cde 0x13638787451212 0x63208ec11d11b1 0x3dc29d819b0102) (w 0x199c150808301f6 0x140c17f408183b2 0x35c436080838b6e 0x14c43be85d316ea)))))) (q (q (q (q (q (w 0x242433a85d5030e 0x173c014880310ca 0x5d62e987a482cb 0x5d42a181e90ee1) (w 0x67404b8c13010a 0xcec1c985d5030e 0x2720bac3790052 0x8f433787df19da)) (q (w 0x1eec3e681778a96 0x5da0bfc7d30fa2 0x1e343c587750f0e 0xa6c0bf8519157a) (w 0x3442ea8187053a 0xde41ba837702ea 0x1ccc2e7811d0052 0x5d60b2801d0eca))) (q (q (w 0xa640bf84c90231 0x242433a85d5030e 0x9a419c83350d5a 0x61c14e851482ef) (w 0x5dc28c8abd0baa 0x5d413486ad0676 0x743b2873302ca 0x5962e7811d0052)) (q (w 0xcec3d9417590da 0x6160a7840a82ef 0xa7c040417782ee 0x1ecc5ba89ef0f1e) (w 0x1b54205881f117a 0xdd4484867508ce 0x6140bb80d106ee 0x1364161812482ef)))) (q (q (q (w 0x53c29b86770faa 0x5dc134833b0f66 0x59408e802902ea 0x86c19980808053) (w 0x30415c85248103 0x40a08ec0ad0db2 0xf8c0e088370d02 0x1042ea8015030e)) (q (w 0x40e4848675060a 0x40c074883708fd 0x21c4401886510be 0x19d44308141028a) (w 0x174c296801d1212 0x146420d40e98732 0x7407488630732 0x139a074c0291322))) (q (q (w 0x25c0bd81d706ea 0x175400a8187047a 0x40e35883050082 0x145c263841504c5) (w 0xcbc0b680670312 0x50c2908103135a 0x1b5429b8899101e 0x242433a84670e32)) (q (w 0x40e0a385cf113e 0x229408185d31299 0x40e0a388a1028e 0x2af40c385310f05) (w 0x228444c880f0baa 0x51c08180710a32 0xa400e899101d2 0x40e3eb804081d3))))) (q (q (q (q (w 0x40e08185cf03d9 0x49600e88710052 0x218c0b2c4970a9d 0x4964368029024a) (w 0x4c43ec850f061d 0x366c3e5416d826e 0x7408184970a9e 0x5b409b81310052)) (q (w 0xa40748131024a 0x125c6cd87d48207 0x3a40988125026e 0x102074c1030052) (w 0x174c6b841038222 0x11fc4848675031a 0x2252092c0e910da 0x17542e981870c06))) (q (q (w 0x3120b6c0e911b2 0x22c1ba83770182 0x63411e899512f6 0x223444788891016) (w 0x242405686030cea 0x17540c385cf018b 0x1ebc0f4878a82eb 0x174c0ba41779156)) (q (w 0x260c5254175803a 0x5a20c2c8f9031a 0xc9415980d10216 0x104019820b17ca) (w 0x1ecc19d84c08067 0x22bc05881e916ea 0x19d40c6807f0066 0x5d405680f51212)))) (q (q (q (w 0x224400e80c5030e 0x4940b68175030a 0xec42b403381d2 0x224440f88bd1142) (w 0x6ec3c7403b815a 0x19d45508857115e 0xec44880ad1212 0x4940b681750066)) (q (w 0x5b40a8803381d2 0x2afc371403b803a 0x27cc0c380a30792 0xbdc1df88af0bc2) (w 0x63401d80f50bb2 0x7448480ad0cea 0x3a409281750052 0x5d4030401d8066))) (q (q (w 0x3a400e8033024a 0x3a425c80ac803b 0x63200ec029003a 0x7a43d04029819a) (w 0x3400e40338efa 0x1ac405c851e803b 0x186049818a8077 0x90c049c3bb1065)) (q (w 0x97c39c86a307b2 0x244c08d85a7019e 0x19d437e809d0e66 0xfbc3b2814b0e32) (w 0x93443584671212 0x316401886910be 0x58c0ee812d0239 0x1d942a587250e66))))))) (q (q (q (q (q (q (w 0x2224405888f0e1e 0x33600e8625111a 0x51c066860308fd 0xb32067c5cf018a) (w 0x33c0db40e9867e 0x1e9a067c01d02c2 0x218413e80810afa 0x1562040c899101e)) (q (w 0x33ac3ef82b9082a 0x42e29b8677012e 0x4ec0858081030d 0x58c0ee812d0d5a) (w 0x18942e7889f0a96 0x221444c880f10c2 0x242433a84670daa 0x1ccc44e870f0e4a))) (q (q (w 0x33c0b0801d0eca 0x292a040c01d036e 0x33e448886d024e 0x70433088b90735) (w 0x12fc05d8483097a 0x5c04689bd11ce 0x19d4388873301ea 0x24243b2883f0142)) (q (w 0x6bc448886d060a 0x61c0938890811b 0x584067886d011a 0x20604088a10102) (w 0x20604081b70039 0x3d4076408d937e 0x218c48484d50e22 0x22b40388897110e)))) (q (q (q (w 0x11a038c081011a 0x13441ba83770e5a 0x215c09484630a4e 0x119c36a881f117a) (w 0x173c00e870f12a2 0x22842e78891028e 0x6dc03885cf10da 0x3144304047803a)) (q (w 0x15541e9843e8103 0x1d4435384a5048a 0x145c0cd837506ee 0x13444ef80ff007e) (w 0x46c4de80df057e 0x5c06680ef19ee 0x51c41f80a101ea 0x242438886750c4a))) (q (q (w 0x14dc33b870f0e8a 0x20400e87650e66 0x1824241834a807f 0xafc2a5862d0bf2) (w 0xfc44e884b113e 0x7438787450102 0x277c1bb844e807f 0x19dc484871101de)) (q (w 0x5c07a81470a6e 0x228444880a1107e 0x1c40b0803f10da 0x294493403f808e) (w 0x74023803f05ee 0x322201fc07102c2 0x6e46a2807501b2 0x21c3e58785115e))))) (q (q (q (q (w 0x20fc050817d01ea 0x221c44b884d129e 0x74038803f10c6 0x1546d3875e807f) (w 0x13b45dd81c300b6 0x35bc38f83ff02e6 0x18d451e8d58808f 0x35c2bd82f9197e)) (q (w 0x174458f803f0b26 0xa43ea4055803a 0x207c278850f1776 0x70c0104029917a) (w 0x1e42e58651071e 0x11441f28d59027a 0x11c088835e8043 0x19441c789f71776))) (q (q (w 0x61c6b78d590b96 0x35c09e8b0d163e 0x126400e85df161e 0x2c3c06b802100d2) (w 0x153458f8055161a 0x61c2b680970bae 0x60400e803f0bbe 0x862e888910ba2)) (q (w 0xfc010805f0039 0x35c2cb85e68043 0x169c1748558808f 0x120c1f485f30bf2) (w 0x93402384eb09da 0xe841d485cf10d6 0x15638787451006 0x1df414b829b0532)))) (q (q (q (w 0x14c428f84150262 0x17540c38d710c06 0x1ccc29b880310ca 0x5fa02dc01d0eca) (w 0x1ccc14d829906ea 0x1d940ce82690d9a 0x18fc19284670daa 0x61c28780d70b2e)) (q (w 0x1a600e85d50b9e 0x13b41f48ab51065 0x1bf409880f500e3 0x1a44848603045a) (w 0x17540c3809700b6 0xa5202dc03f0042 0x60c03280450406 0x1160a9806b09da))) (q (q (w 0x70a034c34311b9 0x143c3e94045808a 0x17e4304854b147a 0xc94134835308aa) (w 0x12fc46b800f0906 0x6344d080f512f2 0x242433a8db711fa 0x1a40d7870f0e8a)) (q (w 0xa5c03640798bb6 0x70c3c780771ab2 0x1b2040c50f084a 0x152c3c682a3008a) (w 0x28f424186090ce2 0x3e2ed800f0be2 0x73c192874b0529 0x3c4007861d03a2)))))) (q (q (q (q (q (w 0x1e403f80810d66 0x36dc6c082e119aa 0x16c43688cb0152 0x1a40d7803f0042) (w 0x3ec29d400f803a 0xa6c14c88bd0f66 0x180c11680b9033a 0x3c0c3865d012e)) (q (w 0x119c29b86d50d62 0x8402d886d003a 0x22440f9801c801f 0x18541a5400f801e) (w 0x185413c4045892e 0x3c00e805b892e 0x22ba007c03f0042 0x3aa010c00f0ba2))) (q (q (w 0x173c30188ad11ca 0x1d1443185d5030e 0x1ccc45788870e1e 0x3c010803f0eca) (w 0x3c02f805a801f 0x2f0a007c03f003a 0x1e841928d0d1a86 0x152010c69d01a2)) (q (w 0xa6c14c84150262 0xa5c0c38d710c06 0x6ac3be80210baa 0x8642f88450152) (w 0x152c0b1813b08c9 0x24e44dc878c80ab 0xea4023807080d3 0x4c407a83a100d2)))) (q (q (q (w 0x180c1168097052e 0x242437e80a90946 0x173c0f985370d62 0x1ccc01085d5030e) (w 0xfc00785d10eca 0x11e4368021803a 0xa405c8b010885 0x25c0988143027e)) (q (w 0x15942ef81870c06 0x215c44885370d62 0xfc010800f008e 0x1a62418ad48053) (w 0x15ba036ca6d1412 0x73440b8b93140a 0x1c3c3928951038e 0x2f6c0ae8b9280e3))) (q (q (w 0x2544301851b117a 0x18429b86b10e1e 0x100a03cc9090cea 0x232c45e88d100aa) (w 0x189403c81870bb6 0x1ccc38787450e4a 0x1e9202ac01d0eca 0xc941a4826900f6)) (q (w 0x95454d8c750aea 0x5f43e3850f163a 0x2adc213864a80f3 0x17d42fc86090906) (w 0x1e4447854b00f7 0x15444687c70a1e 0x11c0be82bf00e2 0x1c3c3a2802110ae))))) (q (q (q (q (w 0xa42a8800f007e 0x35c5804021803a 0xa61db83c31066 0x16443df849b05b9) (w 0x1561ea83bc808f 0x40407f85790779 0xc4417282c880e3 0x1240fc80910626)) (q (w 0x96c0cd839c8093 0x6243578709009e 0x57a027c0ff0202 0x1a5436381230092) (w 0x1f0409b86028093 0xaec36740799092 0x1fc44e1854b03f2 0x1d94399870f0e4a))) (q (q (w 0x20611e87db0fda 0x61a043c203030d 0x8240c3408d84a2 0x2a612781868143) (w 0x178a05dc293030d 0xa440c340c584fa 0x33e1478186819b 0x2a9a06fc553030d)) (q (w 0x1ea40c340eb84fa 0x3be13e882481db 0x61a015c27d0055 0x9f453b40f197ca) (w 0x44608f81868217 0x17a208ec27d0ff9 0x9f4320411f84fa 0x26604c8186824b)))) (q (q (q (w 0x9ea093c747030d 0x5e40c3412984fa 0x4f62df81868277 0x61a0a3c485030d) (w 0x9f42ae41519692 0x2c6058818682a7 0x8920aec27d161d 0x173c2ec800d060a)) (q (w 0x5861b986ac82bf 0x18fc31d86131819 0x85c02d80a482db 0x156c2aa85f480b7) (w 0x2e4c192816c82e7 0xc144368bdb0912 0x1c3c3a285370d8e 0x57c52585d900b6))) (q (q (w 0x94298803280b7 0x9640188650fc6 0x15c422a85870c79 0x130c25f83b70906) (w 0x14dc363831301ea 0xc42019c70f0e4a 0x173c02d415f8182 0x12b4291405b8bae)) (q (w 0x5d600e87f482db 0x232a0bcc3ad07cd 0x152c465417d8802 0x182413c817482ff) (w 0x5fc2fc85f50906 0x1c3c3a282bf11a2 0x5fe02d886d0e4e 0x63c34c82c11391)))))))) (q (q (q (q (q (q (q (w 0x60e19280328303 0x2e4a0c2c05b11a1 0x1bec0fc82d30726 0x21b40c288cb057e) (w 0x5fc29b86c70d62 0x820c2c93702ff 0x5fc45787f50bba 0x5fc012818482ff)) (q (w 0xddc66e807a804b 0x50c09f839906ea 0x273c37d851919b6 0x23441e48d6f0fea) (w 0x1d143638025057e 0x14dc358817f0e1e 0x96006818500b6 0x1efc02382f50aed))) (q (q (w 0x1ee012805b060a 0x12ac286417f81be 0x5fe0bf8174830b 0x16c0ba847100f5) (w 0x30c402f88a0830f 0x1ccc4688d6f1122 0x152401281870eca 0x5fc0ba807b05ee)) (q (w 0x1ee23f802580b6 0x1fcc3f185d10101 0x1ec02d801d004a 0x6e403f80b68103) (w 0x1fc40d8803d0d5e 0x1744033846b0752 0xdcc14b80810462 0x9a406887730f72)))) (q (q (q (w 0xc144ba86bb0fba 0x1b543f1823d0ff2 0x9403d87f308ce 0x1fac006805b003a) (w 0x146455e403d803a 0x1aec3ee87730f72 0x1fc0c8840480ff 0x1fe423386d5007a)) (q (w 0x7418287e312ea 0xe0201ec07b004a 0x2a4c2c7407f856e 0x98414d807e8103) (w 0x1b1c13480d1061a 0xa6448b407f8a6e 0xdf4245417f8472 0x119413480d100fe))) (q (q (w 0x21944018625049a 0x1c3c3a2872503f2 0xf429b86b102fe 0x61e02d886b10d2) (w 0xbdc0c38615046d 0x61e01e805b060a 0x61a022c045036d 0x61e012807b0ba2)) (q (w 0xdd4141817b01c1 0x2e4c13480d103ee 0x1ac423386d501b2 0x5cc29b86c70d2a) (w 0x1ec3878745057e 0x5ee01e8187004a 0xce15f81f90065 0x7dc40b8b950259))))) (q (q (q (q (w 0x4fc0a18cdb06ee 0x232411e897b0df6 0x1b1c35886250066 0x5cc3b287330a6e) (w 0x3843878745057e 0x5ec19283270656 0x940c380d900b6 0x2102019c07b007a)) (q (w 0xbd417988230bca 0xbdc01987bf008e 0xf4012805b060a 0x9600680250ba2) (w 0x5e2009c01301a9 0x174c0ba4033875e 0x174c0128856807b 0x14f43a784a4808f))) (q (q (w 0x16e048808b0a26 0x8cc023843700ed 0x10c026835c80f7 0x23440be839902c6) (w 0x207c45e88cb1ade 0x14dc4aa87330d62 0x176401e86250eca 0x1fd403d886d0e4e)) (q (w 0x13611980768087 0xe640b4407b886e 0xbdc3df82b31ade 0xf403d872710da) (w 0x1fd402185d9008e 0xf62e9800d0bba 0x10e3f08205007d 0x943f080211099)))) (q (q (q (w 0x940214047807a 0x164c0ae4043807a 0x11c00787f480f7 0xf40074047807a) (w 0x10e3fa80470086 0x2ada023c1290641 0xeac29f869b00d2 0x1a6387874500da)) (q (w 0x292c0be803d0a06 0x247a06ac04302ea 0xe6405880cb16ea 0x21b43fa889101aa) (w 0xf4021802510ae 0x32e01282048163 0x11e460683150c7d 0x5d406f8893092e))) (q (q (w 0x32e01e80b10196 0x32c058803d036d 0x6743fa40b182ea 0x2dd44f78bb310da) (w 0xf2401e80b10086 0x1a6c29f40b18162 0x2c206ac4970197 0x2dd44d840b1926e)) (q (w 0x14dc3fa89830792 0x10e02180b1007a 0x28608480a10641 0x2a3a021c00d0085) (w 0x2fd418d800b0056 0xcf400482e10086 0x943f080350212 0x943f0804108fe)))))) (q (q (q (q (q (w 0x1fe402184190fd6 0x166c1d4400b803a 0xb4491402b8086 0x2fd4005802b016e) (w 0x10401a8109067a 0x1fe402184190fd6 0x2e012801d0fc2 0x2c015c5d10085)) (q (w 0xdd422981848017 0x137429a87770532 0x1fe406882690a22 0xb623f87eb0fb6) (w 0x1fc45ba87eb0362 0xf43f387e30086 0x174400e800b130e 0xb43f8400b8086))) (q (q (w 0xf43f387e30086 0x6f43f581b1130e 0xac00581b9003a 0xb623f80428017) (w 0xddc26584c70225 0x1ab428883350672 0x1f6c3fc80c7082a 0x1fac22c829d0fda)) (q (w 0xf43b98bb30fce 0x31a01ac01d0fc6 0xb401a8419130e 0x7400587730086) (w 0xd60df85fe8017 0x1b7426e8453020d 0xd43f5852109f6 0xa7414c87730cde)))) (q (q (q (w 0x1ab438e83350672 0x1fe4021890904d2 0x1f8c1bc87ed0fb6 0x261c01e801d0fce) (w 0x2c3dc837904d2 0x3400e802d0fc6 0x213401082048017 0xf4012800f007e)) (q (w 0xb9455082a0801f 0x1b6434a825b0436 0x14dc08c82690d5a 0x21243e0813706f2) (w 0x9442287ff109e 0x10c20c857d007a 0x11a00ec00b001e 0x11a010c3451a86))) (q (q (w 0xd61a28c97021a 0xf401280791089 0x3c01a80430832 0x76021800b003a) (w 0x9b201ac1a90085 0xfe021848f0a06 0x21144248cf71221 0x1b02012c03d004a)) (q (w 0xd404b82bd08b6 0x242433a801d004a 0x53407a84c3076e 0x2c007802d007a) (w 0x53407a84bf007e 0x3e007803d005a 0xfb437d82e50ab1 0x58c0ee85ad025a))))) (q (q (q (q (w 0x1fcc4c989c3047a 0x10c07085cf04b2 0x1fb43ed87e30c4a 0x1d9439987f10fce) (w 0x11401e82871216 0x2c007802d007a 0x2e006802b0086 0x1c82007c3350925)) (q (w 0xd3c005401d845e 0xae018800a804b 0x15fc2878b9b1079 0x1562016c00b0716) (w 0xdfc04e841706fa 0x5f459482a505b6 0x232c46c87d511a2 0x119c36a8857103e))) (q (q (w 0x1952018c2871216 0x366c4af86a90602 0x5541c5857f0a1e 0xb401840358016) (w 0x16cc329402d846a 0x138c2bf850f1b36 0xf600581550716 0x2c02c8a4b0059)) (q (w 0x77c01a803c805b 0x2d2016ca4b005a 0x1484033837f098e 0x25f40be82db1652) (w 0x224446588d90faa 0x22bc42b881f117a 0x242c23387190daa 0x2c5a981df050e)))) (q (q (q (w 0xb6525802d0e4e 0xdc407680dd17c5 0x2a01ac00b1576 0xe14005403f8596) (w 0x11e1c1800a8087 0x2a03cc08d0015 0x564005408d8c0e 0x2d60ab800a8163)) (q (w 0x2a05bc3670015 0xda400540c786c6 0x4261b6800a820f 0x2a089c36f0015) (w 0xe2c005411986d6 0x4b61b8800a8253 0xb1209bc025048d 0xb5c005413f804a))) (q (q (w 0x16602c800a8287 0x2a054c0a90015 0xd84005414d85aa 0x55e1c4800a82ab) (w 0x2a0acc3870015 0x944ab415d86ca 0x5a633e800a82c7 0x2a0bac6850015)) (q (w 0x29c00540eb81d6 0x5e62dd800a814f 0x2a0bdc83b0015 0x2d8c00541858b92) (w 0x62630c800a830f 0x2a076c0ed0015 0x6b400540ef81de 0x6465a9800a8317))))))) (q (q (q (q (q (q (w 0x2a0c9c2b10015 0xc64005416b82d6 0x666194800a832f 0x2a0cecc650015) (w 0x941c0419f85de 0x6963bc800a8343 0x2a0d3c92f0015 0x47c00541ab881e)) (q (w 0x496092800a823f 0x2a04cc0990015 0xc040054127824e 0x6be106800a835b) (w 0x2a0dac4450015 0x1c14005416782ce 0x6fe01286688377 0x2a0e1c2270015))) (q (q (w 0x30e4005405780ae 0x4ee09d800a839b 0x2a0a3c1470015 0xc005415182a2) (w 0xbe017800a8007 0x2a0e8c9850015 0x138c00541d393a6 0x75e339800a83ab)) (q (w 0x2a0ecc025063d 0x9421941dd9286 0x2e02e800a83cb 0x15aa027c025009d) (w 0x94024405d804a 0x1fe012807e8093 0x1ca012c02500b5 0x16e09481d50a1e)))) (q (q (q (w 0x13b408c891d01ad 0x194407a895880e7 0x1cc098815d015a 0xd640c581d305be) (w 0x2742dc83e90316 0x232c3fa817d054a 0x1640168a4b046a 0x17e2039c00d02b6)) (q (w 0x3fc06080c304a6 0x1ecc4f3806c8183 0x215c0be871f01fa 0x4c43878745015a) (w 0x1c9c01a80b50162 0x1cc3fa819103be 0x2fb2016ca4b005a 0xd630a87bf02aa))) (q (q (w 0xb604c802d0055 0x1b61a180870369 0xc0a880e906b1 0xb2001c06d00b2) (w 0x2a8c467402d88fe 0x1f040bd80e680e7 0x23343ff884f1096 0x1b7c1b9812905b6)) (q (w 0x5c442440c38a6e 0x2242073c8531096 0x234446588a102e2 0xa1c4ed823500f2) (w 0x1f82074c727005a 0x254c5f64119949e 0x5ee0c3810702b7 0x3a446c81c30186))))) (q (q (q (q (w 0x1962061c02d1496 0x30c01540e984ba 0x272061c8af001a 0x1f1c2a581dd08e6) (w 0x8d43878745111e 0x1f1c0948109111a 0x7640308856830f 0x4e40c3817d11a2)) (q (w 0x292c4508141028a 0xa1c4ed85370d2a 0x3740ee87c68273 0x343401384bf09ee) (w 0x1a5409180f50f4a 0x7bc42440278a6e 0x76446840dd81fa 0x374013811b02fa))) (q (q (w 0x63406080171142 0x1a5452581390246 0x1d1414389db0a6e 0x1c9c0db87270e1e) (w 0x5e01680c30fea 0x9e25f86b3013d 0x1a54098812301ea 0x230204fc7f50a6e)) (q (w 0x27c3df80c7014a 0x1c9c52582f7002e 0x5e00680c3005a 0x2664278816302f1) (w 0x120c1d887150262 0x76447288970b22 0x320c08d80610296 0x1c444ed8727110e)))) (q (q (q (w 0x14dc48482870d2a 0x30c52582f7115a 0x5c44b87eb109a 0x5e23f800d005a) (w 0x262016c1030985 0x64200bc01708fe 0x16401a405b80b6 0x5641ac403588fe)) (q (w 0x13b2023c1ab008e 0x5a030c5030432 0x55441e409982ca 0x54423f8052813f) (w 0x77401840c3802e 0xc4313815a8063 0x292c061800908fe 0x1fa2004c059046a))) (q (q (w 0x1fc43f987e702e2 0x2402981ba8063 0x26015847f002e 0x22029c1190ff1) (w 0x29e40d6400988fe 0x20c28186510187 0x1c9c004815d002e 0x36c4a4410380f2)) (q (w 0x39e073885481b7 0xc0c06d81e30255 0x2fb4246883d03d2 0x2b4073816f01ea) (w 0xa1c4ed80310262 0x574393810308fe 0x5c11a807900b2 0xb6c42b40318012)))))) (q (q (q (q (q (w 0x3cc23386d506e6 0x19d400b80ad031a 0x5ec1b988cd1212 0x2409880170276) (w 0x11fc3938a4b0062 0x2423f802a8013 0x125c0314009801a 0x140c0be80688063)) (q (w 0x5c00487271496 0xfec30d406388fe 0xf7c28c863f00fa 0x14fc2a283ab07ba) (w 0x33c38683b90852 0x2409d86b30176 0x3b400b872700c6 0x6ec32d812c80d3))) (q (q (w 0x12bc504406980d2 0x1e639d869b0772 0x30545e4812707ad 0x62c056849f05be) (w 0x1acc07a80d30852 0x4c401380790186 0x2400b87270276 0x11fc03480631496)) (q (w 0x15140908768804f 0x224c23c803108ea 0x37c39380d5092e 0xc600b8009004e) (w 0x16d410b818500dd 0x1c9c23f80350b22 0x9c01880df1496 0x42201ac0170012)))) (q (q (q (w 0x1bc10b4063846a 0xd447885910b6a 0x1c9c52580df0062 0x5c004802708fe) (w 0x30dc2434009801a 0xdcc13483250676 0x18400b40278226 0x134a018c0990742)) (q (w 0xf3404383df008e 0x28408684c30642 0x9a4192833b090e 0xc409e810906e6) (w 0x5c296800d0742 0x50a018c7270012 0x9a201ac03f013e 0x21c0884047942e))) (q (q (w 0x2401a819d06b2 0xd605480591496 0x121c050810d11cd 0x42202cc3250676) (w 0x164134806186e6 0x4f40068027029a 0x14b40188035034e 0x9e0048727002e)) (q (w 0x64a001c0030011 0xc096803180ae 0x2400b802700da 0x33d42d2400388fe) (w 0x442013c31d0646 0x2dc0548009019a 0x76c01340358006 0x41c013c0f1039e))))) (q (q (q (q (w 0x2c405a8009006a 0x31c41e40598006 0x15c02c8069807e 0x245258003002e) (w 0x21c006804680b3 0x10c0948059069a 0xc034810706e6 0x2402b8a4b006a)) (q (w 0x51c0134059802e 0x50c0b581d111e2 0xd400182f700b2 0x11a001ca4b0012) (w 0x41c1b980430842 0x11fc001402780ae 0x1b400880268007 0x5c0048003006a))) (q (q (w 0xc03680170062 0x19fa001c9370012 0x7740a4876119fa 0xc345b9851c8013) (w 0x77a008c70f12a2 0x55409484950012 0x16bc41c400986e6 0x9bc41e40178012)) (q (w 0x2600b80091072 0x5e47e804f0319 0x3400480610929 0x9e15981128013) (w 0x5c018c5d91305 0x1fd440f89090cea 0x168c00188cb10ae 0x4041be818e806b)))) (q (q (q (w 0x54c134829b0182 0x5fc232807f01a2 0x1d0c4b0890b0882 0x23443b282870cae) (w 0x232c5ed803502fa 0x207c45e87f510ae 0x2600486250006 0xd615b83270619)) (q (w 0x173c004c00d0011 0x18342c6862e808f 0x145c5ca84cb0e52 0x16ac0bb805100ce) (w 0x16e406080fd0b52 0x9fc41c88fd031a 0x23241b982990506 0xcbc35d82db149e))) (q (q (w 0x32740fc81f703e2 0x1b544848675038e 0xa1c4ed84670eaa 0x13e001870f0e8a) (w 0x1c8449982c10a25 0x14640d88d51172 0x155c22085d31015 0x14432b835500b3)) (q (w 0x25843578917012e 0x1c3c4a88035050e 0xd542ab818e80a3 0x5c06081010536) (w 0x242433a88fd0e12 0x1c3c4a880350e8a 0x1cc23240618392 0x1ab4527825d118a))))))))) (q (q (q (q (q (q (q (w 0x724030828101a2 0x1d14143890b00a2 0x144c14640518e1e 0xb043908101031e) (w 0x24cc52782130622 0x233c4648c9b065e 0xd40288817116a 0xa1c4b080d9009e)) (q (w 0x13e001870f12a2 0xdcc356800f083d 0x2742dc84171072 0x3e23386d5054a) (w 0xee142827f0075 0x183435c81e50be9 0x7c0c780050962 0x1b5414088fd0182))) (q (q (w 0x1ffc387874508ce 0x162c2b98855047e 0x14dc427803b0ade 0x214c143890b04a6) (w 0x1425189d6800b 0x94c42d8855001e 0xc02787ff10a6 0xdcc11a8026800b)) (q (w 0x264c0fc800f061a 0x1fe43f98741119a 0x143ed87f10fc2 0x24023870f12a2) (w 0x16432b40058006 0x1abc04b847b1ad6 0x155c232402783f2 0x3442a58d6b02fe)))) (q (q (q (w 0x18404b828108f6 0x18940fc80270392 0x1d14143890b12c2 0x35143d740278e1e) (w 0x326c2e9888d0ac6 0x2e2a013c0d9004e 0x2740fd841707b2 0xa1c4b0828d054a)) (q (w 0x33641dd80ae808f 0xa64023827f0cae 0x128c05f801b0536 0x7cc301822d012e) (w 0x1ffc429825310aa 0xa1c4858625004e 0x1f8406c8a9e804f 0x1431285cf004e))) (q (q (w 0x5a002c0090006 0x258448486750172 0x7046784009850e 0x304080821d047e) (w 0x1d1447e87090d5e 0x242c0fc856f0e1e 0x60c1864017850e 0xc387895103f2)) (q (w 0x1b3c02a856e804f 0x152c00b404f83f2 0xa1c4b080b90012 0x87411c80808013) (w 0xbea00bc7090d5e 0x7c1ea821d0382 0x15632b83550516 0xa002c00d0009))))) (q (q (q (q (w 0xacc0ce4059812a 0x1402c88cb004e 0xf54038402790ae 0x1860fc870280b3) (w 0x1a614389610511 0xaba036c5cf004d 0x7c4097407181fe 0xa2c47e8239047e)) (q (w 0x1ce143896100d2 0x4d43e881b900e9 0x3d407e85170f5e 0x242433a88fd031a) (w 0x1c42894075902e 0x25c24040798506 0x22d440b82e300e6 0x4d40d082da80e7))) (q (q (w 0x63403a8517119e 0xa643c5807911fa 0x14c439086890536 0x22d43f888c900e6) (w 0x9c00282e3102e 0x119c36a89090cea 0xc036870f12a2 0x152c074813680e7)) (q (w 0x70435286f1009e 0x1c40488097032a 0x38402581c903f2 0x1444ba404b83ce) (w 0x44c159830d0096 0x1b540308709046a 0x2544143890b08ce 0x12e02181f90e1e)))) (q (q (q (w 0x16e414085d31355 0x3840c58009012e 0x260f380030c4a 0x1104160801f031d) (w 0x25d432b89330622 0x1f6c3f687f3153e 0x12c004829b00a2 0xb8c0f3807303f2)) (q (w 0x1c3c4a88027000a 0x13f2004c00300da 0x23f411f82390182 0xa1c4b080690516) (w 0x305a025c70f0e8a 0x213c171804b0ba6 0x12e42a87e110a6 0x66c27e801f0ae5))) (q (q (w 0x23f40c680c10036 0xa1c48589090cea 0x15ca027c70f0e8a 0x13c14182810882) (w 0x215402582990e42 0x213c42987e104a6 0xa1c48580090ffe 0xb8c001802700da)) (q (w 0x632002c00d000a 0x173c48486750062 0x2600281310006 0x2600485cf0fe9) (w 0x5f436780590add 0x7e4143890b103e 0x35ac02c8656804f 0x232a018c88f1016)))))) (q (q (q (q (q (w 0x195a025c88d0ba6 0x7e4018404f8882 0xc42e980268063 0x180c0c6808b0096) (w 0x14dc34a8131015a 0x9e001870f0e4a 0x293c068821f0301 0x35ac3a280190502)) (q (w 0x13c11c870f0e4a 0x14dc36381f9006a 0xb0400f819a8033 0x5c19789330622) (w 0xd400c828b0e42 0x8fc29b86c70d62 0x1c946b583d5009e 0x264c0fc86570e1e))) (q (q (w 0x1fc43ed87ed0fe6 0x240018005004e 0x5e2e988568013 0x1409886031092) (w 0x1600487e10006 0xc00280970445 0x12a2004c0050ba2 0x130c00183b70052)) (q (w 0x242437e88910033 0x1a540c6813101ea 0x174447e85dd0a6e 0xa6185828a804f) (w 0x1fd40028009004d 0x242e880048013 0x642002c0050bae 0x9cc1164009807a)))) (q (q (q (w 0x2a013c0970a6e 0x11245cb807714ea 0xc605383b30146 0xc4450847d0735) (w 0x3d407b80fb0262 0x22bc3d988fd0c06 0x22f440f89831122 0x142eb865d0aa2)) (q (w 0x288c22440318006 0xe6c25840358766 0xf605f81450382 0x5401e80351141) (w 0x23f430180ab0262 0x207c4c18891115e 0xc0028305117a 0x2a22018c5d70062))) (q (q (w 0xd0c53a81b50b3a 0x360402b8d58806b 0x28ec49a4035806a 0x1a6c24781a304ae) (w 0x24281853f0a82 0x6345ba8d188097 0x14dc33a89831362 0xd4001804b1212)) (q (w 0xc62eb80050062 0xd619a837d083d 0x1122018c0310fe9 0x12b4327404b9756) (w 0x14625d870d1292 0x43c07585830349 0x35c025807680b3 0x15dc6ac800b0066))))) (q (q (q (q (w 0xedc028400b83ae 0xce44886ff0952 0x4c4328826f0211 0x1a543ea818d0366) (w 0x2c45080331a46 0x2344448805900f6 0x2c7c0eb85771ab2 0x142a68003018a)) (q (w 0x22bc00189830062 0x3d437e80188017 0x2424301813111fa 0x19ea00cc8910006) (w 0x199c1318335098e 0x2ac00d801507b2 0x2fc290801902fa 0x1c743aa82990536))) (q (q (w 0x158420a88fd0c06 0x2c46c890908ce 0x260c44888af11a2 0xc00288bd103e) (w 0xb6449e400b8062 0x15dc6ac40198d2a 0xce58f805703ae 0x65c19283eb0919)) (q (w 0xcc47e80f500ae 0x140058983018a 0x15da005c0310006 0x2c3fa40318086) (w 0x1372019c5d10017 0x4cc00083f709f2 0x227c02d87d3026a 0x232420a80fb007a)))) (q (q (q (w 0x1bf445c88ad0f62 0x115c27d40439212 0x4cc000864909ba 0x227402d87d1026a) (w 0x1ebc20a80fb007a 0x9fc02a40019156 0x2fc2a5801b008e 0x12e29b86b10172)) (q (w 0x10c02588b50001 0x180c31283050042 0x1ac405c822d01ea 0xa6404b85cf0a6e) (w 0x140058033004e 0x2c00281a90006 0xfc64b82108003 0xc11680f509c2))) (q (q (w 0x40d48057005e 0x6019800b000a 0x72010c5cf0015 0x12a00ec60d0c16) (w 0x2354467851f0532 0x2e4301822d118a 0xbe29b86b1012e 0x5cc22a801d004d)) (q (w 0x3bc5f182b30906 0x10420a8521000e 0x1c3c3a289090e3a 0x14dc35880970172) (w 0x195a013c6030262 0x11c27e818f0776 0x6c01a82990536 0x22ac47287cb0a3e))))))) (q (q (q (q (q (q (w 0x2401388a7115a 0x1ac404b80b90dbe 0x8b430180bf0a6e 0x18b444e4027805e) (w 0x5cc28f801d007a 0x1c00a80ef0566 0xc1402084150a42 0x1c3c3a289090e3a)) (q (w 0x1ac404b80b9045a 0x1e30181310a6e 0x225c094806302e1 0x1c45688ab1332) (w 0x4c43b28733004e 0x107a003c02f0c06 0xc944a480b31396 0x239c0cc84bf0e0e))) (q (q (w 0x47c003808300ae 0x8b407a85370dbe 0x1e00186030262 0x7c2fa860d031d) (w 0x9fc09686570566 0xa6414d8047046a 0x147c09880bf0036 0x19d429b88fd031a)) (q (w 0x152c38787451212 0xa04141804e802b 0x18a401d8c208037 0xacc01f85f5001e) (w 0x3441b9881d024a 0x152c00a801b0d5a 0x22244058895111e 0x1c943a28007111a)))) (q (q (q (w 0x1401085370e1e 0x401980030016 0x42c15384128003 0x139422c82b30ee6) (w 0x1fac27886090fee 0x15c0e68157154a 0x173c07081e1017a 0x13bc032812c800f)) (q (w 0x1c005401597c6 0xcc00187e7000a 0x41449e40078002 0x140c35a83a70d12) (w 0x28fc09f80b109e2 0xacc24180c9002a 0x1f6c18284e50ce2 0x242438e89930fda))) (q (q (w 0x243dc80350fe2 0x263fc85370dbe 0x5629084150039 0x1f6c00a80830fd5) (w 0x242438e87f90fda 0x2c2db80090fce 0x401980070042 0x1faa00ac003000a)) (q (w 0x193c51384f109ba 0x1ab406883730c56 0x16dc0048609002a 0x1fe40198003000a) (w 0x2c0108001000e 0xb429f87ea8013 0x228c2788451076e 0x1fa40718447131e))))) (q (q (q (q (w 0x1fb43ed80050012 0x1bf43f980070ff2 0x1fc43f380211212 0x3082004c0010066) (w 0x13940078629050a 0x207409282b3007e 0x6c35680d106e6 0x1fb43ed800b0012)) (q (w 0x1fcc00387f9000a 0x8438787251326 0x401987f10006 0x2342003c5d90003) (w 0x6414c88cb0096 0x14dc31288fd031a 0x19c2004c9090cea 0x182401285f50192))) (q (q (w 0x344192863b05d6 0x23440be801b0d5a 0x207c00488bd1196 0xc1400185d30bba) (w 0x1c3c3a280070c4a 0x2003c0050002 0xfc41e40098bba 0xda005c057024a)) (q (w 0x11b40de806b0c02 0x2c00d8160801f 0x26c00787d50556 0x2344450878f0e3e) (w 0x14c445787911196 0xc40f811d117a 0x242ec804d0156 0x10dc0028001000e)))) (q (q (q (w 0x42e980050002 0x3400085d30fea 0x27bc4be80d08003 0x42e7802a800b) (w 0x26000802a800f 0x63407a813102cd 0x40d7800311c2 0x40d78003012e)) (q (w 0x3e11680028017 0x8143e080e51095 0x12429b4015822a 0x4022802a8033) (w 0x762e880088037 0x63a00fc00100bd 0x9a4357801105ce 0x1ebc3d88c6d0426))) (q (q (w 0x3fc07e81010f56 0x67c01580d9001e 0x4003801d05ee 0x6c08b8003012e) (w 0x37447e401b91c6 0x1e7c42682051096 0xc00080970036 0x3f400c401b91c6)) (q (w 0x6c3d28849111a 0x7447180030002 0x8601187968037 0x1a74008829900b9) (w 0x8407c8089133a 0x400e87f103f2 0x1fb43ed88e30006 0x1e5c3f0832d0fd6)))))) (q (q (q (q (q (w 0x1143fa401b8036 0x5bc00740218002 0x3e0008003002a 0xac2e880191119) (w 0x4007884902de 0x3e006801b0006 0x7e402e80f90621 0xa642e887f10022)) (q (w 0x3444ce86c70fea 0xc00085370112 0x1e5c19687ed0fb6 0x3e007800d0fc2) (w 0x262c3fc81b100cd 0x1fac00081430042 0x238c48486750016 0x23e40054011801e))) (q (q (w 0x1cac037841a8017 0x17445cc816908f2 0xac00081430ec6 0x4400780158002) (w 0x460008396801f 0xacc2fe84f50a39 0xc06c864f024a 0x2200cc3730002)) (q (w 0x2232004c00f0ba6 0x429b822d0092 0x14cc3bd400f8006 0x155c0e5805c8037) (w 0x860fc85c51266 0x1dc2011c32f1939 0x1e0c49c8d15038a 0x430a87ee804b)))) (q (q (q (w 0x259c1cf402785ee 0x1c00f8026805b 0x28c0b68716803f 0x208c218894b0b26) (w 0x1654230827702ae 0x400480310c2a 0x6da013c5d1000e 0x4e00085910026)) (q (w 0x1c00f802705ee 0x62406c8468805f 0x1c17b802f0002 0x174c0db4027804e) (w 0x23bc17b80130002 0x7e003801f004e 0x136a013c26b11c1 0x8e04b80270046))) (q (q (w 0xea418786430bd9 0x2ecc09882970b0e 0x136c23b802d11fe 0x8c6aa8c77112a) (w 0x1fbc30483bf0006 0xbdc00084790566 0x23c00084b9000e 0x8e00e8003003e)) (q (w 0x8c11980390119 0x24000849708f2 0x814003801d05ee 0x14bc53f40238002) (w 0x25c2d883ef087e 0x209c46a88a5112a 0xb6a013c0f5118a 0xc013832f0032))))) (q (q (q (q (w 0x405284670daa 0xb6c109805c8033 0x22cc644817f1266 0x204c45688ab174e) (w 0x3fc06c8019114e 0x119c36a800f011e 0xa1c4b0870f12a2 0xbdc000819f0006)) (q (w 0x3c2e9802a801f 0x7c00e80070002 0x24c01e400f8046 0x21240c688fd07de) (w 0x251c42787ff182e 0x212c42a8017050e 0x242433a800310a6 0x74003800f109a))) (q (q (w 0x84001400f8046 0x24ca00bc9510002 0x1fc40fc801702be 0xa6414d89510ba2) (w 0x1fd408c88cd0e1e 0x3c3f089750ff2 0x2c007c003003e 0x43426281748017)) (q (w 0x5e00081430012 0xd043fa81cd1791 0x241678c37014a 0x40d784390286) (w 0x1c007800b002e 0x421d400b801a 0x5e0a78008801f 0x424b85670195)))) (q (q (q (w 0x7600082168033 0x7a400185d10009 0x16005800f0012 0x4400e85030025) (w 0x1ffc427801a8023 0x6628180188027 0x3fc499829b037d 0x1dc4527803502fe)) (q (w 0x24e43ba87870f1a 0x43c9878b004a 0x1c3c4a884670daa 0x6e001828712c2) (w 0x21414e80291085 0x19d414389610036 0x6400980031212 0xbdc0088537077e))) (q (q (w 0x1c0008003000a 0x2c00b800903d2 0x3c17b8010800b 0x143b9829d00a6) (w 0x1c004800303d2 0x52001c00d0016 0xc00081af0872 0x16)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h79 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563691 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3984,(R u1 Z11 1),(R u1 Z11 1)⟩,Z941,Z1892,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z302,Z4097,Z302,Z302⟩,Z1132,Z2060,Z3424⟩,⟨Z529,(R u82 Z1332 82),Z2357,Z3691⟩,⟨Z721,(R Z1525 u62 62),Z2636,Z3906⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4010 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),(R u34 Z1923 34),(R u126 Z3004 126)⟩,⟨⟨Z342,(R Z4129 u56 56),Z342,Z342⟩,(R Z1205 u56 56),Z2117,Z3500⟩,⟨Z597,(R (R Z1392 u95 95) u123 123),(R u63 Z2385 63),Z3764⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1663 1) 34),Z2697,Z3924⟩⟩,⟨⟨⟨Z187,Z4031,Z187,Z187⟩,Z1043,(R Z1982 u55 55),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3575⟩,⟨Z631,Z1428,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3830⟩,⟨(R (R Z824 u79 79) u96 96),(R u107 Z1777 107),(R u126 Z2787 126),Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4055,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1087 18),Z2039,Z3318⟩,⟨Z460,Z1286,Z2307,Z3620⟩,⟨(R Z668 u79 79),Z1478,(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R u127 (R u119 Z2852 119) 127),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,(R Z1899 u97 97),Z2965⟩,⟨⟨Z310,Z4106,Z310,Z310⟩,(R (R Z1153 u31 31) u55 55),Z2083,Z3458⟩,⟨Z546,Z1344,Z2362,Z3733⟩,⟨Z735,(R u126 Z1535 126),Z2655,Z3911⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1007 82),(R u98 Z1938 98),Z3086⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,Z1227,(R u34 Z2132 34),Z3536⟩,⟨(R Z614 u108 108),Z1397,(R u63 Z2398 63),Z3793⟩,⟨(R u32 Z789 32),(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4038,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,(R u119 Z1987 119),(R u126 Z3223 126)⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,Z2236,Z3589⟩,⟨Z637,Z1440,Z2488,Z3840⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1790 107),Z2795,Z3951⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4059,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1103 82),Z2044,Z3324⟩,⟨Z486,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨Z695,(R (R Z1495 u95 95) u125 125),Z2598,Z3884⟩,⟨(R u82 Z912 82),Z1852,(R u119 Z2889 119),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,Z1905,(R Z2990 u62 62)⟩,⟨⟨Z317,(R Z4110 u56 56),Z317,Z317⟩,(R u119 Z1168 119),(R u107 Z2093 107),Z3464⟩,⟨(R u107 Z558 107),(R (R Z1366 u31 31) u59 59),(R u126 Z2367 126),Z3739⟩,⟨Z777,(R Z1547 u96 96),Z2678,Z3915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),(R u98 Z1948 98),(R Z3094 u59 59)⟩,⟨⟨Z401,Z4138,Z401,Z401⟩,(R Z1233 u96 96),(R u98 Z2152 98),Z3543⟩,⟨Z618,Z1404,Z2448,Z3800⟩,⟨(R u32 Z794 32),(R u98 Z1740 98),Z2733,Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4043,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,Z2011,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4158 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1267,Z2276,Z3602⟩,⟨Z652,Z1452,(R Z2538 u97 97),Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R u127 (R u119 Z2837 119) 127),Z3955⟩⟩,⟨⟨⟨Z282,Z4063,Z282,Z282⟩,(R u82 Z1113 82),Z2051,Z3333⟩,⟨(R Z509 u66 66),(R u18 Z1306 18),Z2329,Z3651⟩,⟨Z703,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨Z922,Z1867,Z2920,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),(R u34 Z1916 34),Z2995⟩,⟨⟨Z329,Z4125,Z329,Z329⟩,(R u32 Z1184 32),(R u107 Z2103 107),Z3489⟩,⟨Z585,Z1381,(R u126 Z2371 126),Z3758⟩,⟨Z781,(R u32 (R Z1628 u31 31) 32),Z2691,Z3920⟩⟩,⟨⟨⟨Z176,Z4027,Z176,Z176⟩,Z1027,Z1958,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z405,Z4143,Z405,Z405⟩,Z1242,(R u107 Z2211 107),Z3559⟩,⟨Z622,(R u32 Z1412 32),Z2459,Z3810⟩,⟨Z814,Z1752,Z2753,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4047,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,Z2020,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z449 65),(R Z4163 u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1277,(R Z2297 u61 61),Z3616⟩,⟨Z664,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),(R u127 (R u119 Z2846 119) 127),Z3959⟩⟩,⟨⟨⟨Z289,Z4087,Z289,Z289⟩,(R u82 Z1121 82),Z2055,Z3341⟩,⟨Z515,(R u82 Z1323 82),Z2342,Z3682⟩,⟨Z716,(R u32 Z1503 32),(R u119 Z2626 119),Z3900⟩,⟨Z935,Z1880,(R (R Z2938 u59 59) u61 61),(R Z3979 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3985,(R u1 Z16 1),(R u1 Z16 1)⟩,Z948,Z1893,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z305,Z4099,Z305,Z305⟩,Z1135,Z2064,Z3445⟩,⟨(R Z536 u43 43),(R u82 Z1334 82),(R u126 Z2358 126),Z3697⟩,⟨Z722,Z1532,(R u119 Z2639 119),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4011,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z998 82),(R u98 Z1932 98),Z3015⟩,⟨⟨(R Z347 u79 79),Z4130,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1211,(R u34 Z2119 34),Z3517⟩,⟨Z599,(R (R Z1393 u95 95) u123 123),(R u63 Z2390 63),Z3773⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),Z2700,Z3926⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4032,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1044,(R Z1983 u55 55),(R u126 Z3220 126)⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1254,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3577⟩,⟨Z632,Z1429,(R (R Z2485 u111 111) u128 128),Z3835⟩,⟨(R (R Z826 u79 79) u96 96),(R u107 Z1780 107),(R u126 Z2788 126),Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4056,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1088 18),Z2041,Z3319⟩,⟨Z472,Z1288,Z2309,Z3632⟩,⟨(R Z670 u79 79),Z1479,(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R u119 Z2855 119),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R Z1900 u97 97),Z2968⟩,⟨⟨Z314,Z4107,Z314,Z314⟩,(R (R Z1154 u31 31) u55 55),(R Z2086 u43 43),Z3460⟩,⟨(R u107 Z547 107),Z1349,(R u126 Z2363 126),Z3735⟩,⟨(R Z747 u31 31),(R u126 Z1536 126),Z2656,Z3912⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1008 82),(R u98 Z1942 98),Z3087⟩,⟨⟨Z363,Z4135,Z363,Z363⟩,(R Z1229 u96 96),(R u34 Z2134 34),Z3538⟩,⟨(R Z615 u108 108),(R u32 Z1399 32),(R u63 Z2402 63),Z3794⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3932⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4040,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,(R u119 Z1990 119),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4154 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1262,Z2240,Z3591⟩,⟨Z639,(R Z1441 u96 96),Z2499,Z3841⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1792 107),(R u126 Z2799 126),Z3952⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,(R u82 Z1107 82),Z2045,Z3325⟩,⟨Z489,(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z697,(R (R Z1496 u95 95) u125 125),Z2610,Z3885⟩,⟨(R u82 Z914 82),Z1854,Z2897,(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3999,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,(R u34 Z1906 34),(R Z2991 u62 62)⟩,⟨⟨Z318,Z4111,Z318,Z318⟩,(R u119 Z1171 119),(R u107 Z2094 107),Z3465⟩,⟨(R Z559 u79 79),(R (R Z1367 u31 31) u59 59),Z2368,Z3741⟩,⟨Z778,(R u32 Z1617 32),Z2681,Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),(R u98 Z1949 98),(R Z3096 u59 59)⟩,⟨⟨Z402,Z4139,Z402,Z402⟩,Z1235,(R u98 Z2160 98),Z3546⟩,⟨Z619,(R u32 Z1406 32),Z2450,Z3803⟩,⟨Z795,(R u98 Z1742 98),Z2736,(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4044,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,Z2013,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R u65 Z443 65),Z4159,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1268,Z2283,Z3613⟩,⟨Z653,Z1453,(R Z2539 u97 97),Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),(R u127 (R u119 Z2840 119) 127),Z3956⟩⟩,⟨⟨⟨Z283,Z4079,Z283,Z283⟩,(R u82 Z1114 82),Z2052,Z3335⟩,⟨(R Z510 u66 66),(R u82 Z1316 82),Z2330,Z3661⟩,⟨Z709,Z1500,(R (R Z2620 u55 55) u59 59),(R Z3897 u79 79)⟩,⟨Z924,Z1868,(R (R Z2933 u59 59) u61 61),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4007,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),(R u34 Z1917 34),(R u126 Z2997 126)⟩,⟨⟨Z330,Z4126,Z330,Z330⟩,(R u32 Z1187 32),(R u107 Z2106 107),Z3493⟩,⟨Z592,(R Z1388 u95 95),(R u126 Z2374 126),Z3760⟩,⟨Z782,(R u32 (R Z1629 u31 31) 32),Z2692,Z3921⟩⟩,⟨⟨⟨Z184,Z4028,Z184,Z184⟩,Z1032,Z1959,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z406,Z4144,Z406,Z406⟩,Z1245,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3560⟩,⟨Z625,(R u32 Z1413 32),Z2460,Z3813⟩,⟨Z816,Z1765,Z2763,Z3941⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4048,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),Z2026,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,(R Z2299 u61 61),Z3617⟩,⟨(R Z665 u79 79),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),(R u127 (R u119 Z2847 119) 127),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z293,Z4091,Z293,Z293⟩,Z1126,Z2056,Z3372⟩,⟨Z517,(R u82 Z1325 82),Z2344,Z3684⟩,⟨Z718,Z1506,(R u119 Z2627 119),Z3901⟩,⟨Z936,Z1882,Z2946,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,Z1894,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z308,Z4104,Z308,Z308⟩,Z1141,Z2070,Z3452⟩,⟨Z541,Z1341,Z2359,Z3703⟩,⟨Z723,(R u126 Z1533 126),(R Z2644 u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),(R u98 Z1936 98),Z3071⟩,⟨⟨(R Z350 u79 79),Z4131,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1214,(R u34 Z2125 34),Z3521⟩,⟨Z612,Z1394,(R u63 Z2392 63),Z3787⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1668 1) 34),Z2719,Z3928⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4034,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1046,(R Z1984 u55 55),(R u126 Z3221 126)⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1256,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3578⟩,⟨Z633,Z1430,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3837⟩,⟨(R (R Z827 u79 79) u96 96),(R u107 Z1781 107),(R u126 Z2793 126),Z3947⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4057,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),Z2042,Z3321⟩,⟨Z478,(R u18 Z1290 18),Z2311,Z3633⟩,⟨Z671,Z1481,Z2594,Z3882⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),(R u119 Z2886 119),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3994,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,(R Z1901 u97 97),Z2969⟩,⟨⟨Z315,Z4108,Z315,Z315⟩,(R (R Z1155 u31 31) u55 55),(R Z2088 u43 43),Z3462⟩,⟨(R u107 Z548 107),(R (R Z1363 u31 31) u59 59),Z2364,Z3737⟩,⟨(R Z748 u31 31),(R u126 Z1545 126),(R Z2670 u56 56),Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),(R u98 Z1943 98),(R Z3092 u59 59)⟩,⟨⟨Z379,Z4136,Z379,Z379⟩,(R Z1230 u96 96),(R u98 Z2148 98),Z3539⟩,⟨(R Z616 u108 108),(R u32 Z1400 32),Z2435,Z3795⟩,⟨Z792,(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4041,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R u119 Z2003 119),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4155,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1264,Z2241,Z3595⟩,⟨Z650,(R Z1446 u96 96),Z2513,Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),Z2802,Z3953⟩⟩,⟨⟨⟨Z276,(R Z4061 u56 56),Z276,Z276⟩,(R u82 Z1108 82),Z2046,Z3327⟩,⟨Z497,(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z700,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨(R u82 (R Z916 u66 66) 82),Z1855,(R Z2911 u128 128),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4000,Z88,Z88⟩,(R u18 Z971 18),(R u34 Z1910 34),(R u126 Z2992 126)⟩,⟨⟨Z319,Z4112,Z319,Z319⟩,(R Z1176 u95 95),Z2096,Z3467⟩,⟨Z565,Z1370,(R u126 Z2369 126),Z3745⟩,⟨Z779,(R u32 Z1618 32),Z2682,Z3918⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,Z1023,(R u98 Z1950 98),Z3112⟩,⟨⟨Z403,Z4141,Z403,Z403⟩,Z1236,(R u98 Z2163 98),Z3553⟩,⟨Z620,(R u32 Z1407 32),Z2456,Z3806⟩,⟨(R u32 Z796 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2739 119),Z3937⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4045,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,Z2015,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4160,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1273,Z2285,Z3614⟩,⟨Z654,Z1455,(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R u127 (R u119 Z2841 119) 127),(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,(R u82 Z1115 82),Z2053,Z3337⟩,⟨Z512,(R u82 Z1319 82),Z2331,Z3670⟩,⟨Z710,(R u32 Z1501 32),(R u119 Z2621 119),Z3898⟩,⟨Z926,Z1875,(R (R Z2934 u59 59) u61 61),(R (R Z3977 u56 56) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z983 18),(R u34 Z1918 34),(R u126 Z2998 126)⟩,⟨⟨Z332,Z4127,Z332,Z332⟩,(R u32 Z1190 32),Z2109,Z3495⟩,⟨Z593,(R (R Z1389 u95 95) u123 123),(R u126 Z2375 126),Z3762⟩,⟨(R u32 Z783 32),(R u32 (R Z1630 u31 31) 32),Z2693,Z3922⟩⟩,⟨⟨⟨Z185,Z4029,Z185,Z185⟩,Z1038,Z1962,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u1 Z415 1),(R Z4145 u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1247,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3572⟩,⟨Z628,Z1423,Z2476,Z3817⟩,⟨Z818,(R Z1768 u43 43),(R (R Z2779 u56 56) u62 62),Z3942⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4051,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),Z2029,(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z452 65),Z1282,(R Z2300 u61 61),Z3618⟩,⟨(R Z666 u79 79),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),(R u127 (R u119 Z2849 119) 127),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4093,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,Z2057,Z3397⟩,⟨Z518,(R u82 Z1328 82),(R Z2354 u62 62),Z3686⟩,⟨Z719,(R u32 Z1512 32),Z2630,Z3902⟩,⟨Z937,Z1886,Z2948,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3989,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,Z1898,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z309,Z4105,Z309,Z309⟩,(R (R Z1151 u31 31) u55 55),Z2074,Z3456⟩,⟨(R u107 Z542 107),Z1343,(R u126 Z2361 126),Z3706⟩,⟨Z726,Z1534,Z2647,Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z3085⟩,⟨⟨(R Z351 u79 79),Z4133,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1224,(R u34 Z2131 34),Z3524⟩,⟨(R Z613 u108 108),(R u32 Z1395 32),(R u63 Z2396 63),Z3789⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨Z194,Z4036,Z194,Z194⟩,Z1048,Z1985,(R u126 Z3222 126)⟩,⟨⟨(R u1 Z424 1),Z4150,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,Z2235,Z3579⟩,⟨Z634,Z1436,(R (R Z2487 u108 108) u128 128),Z3839⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z1789 107),(R u126 Z2794 126),Z3949⟩⟩,⟨⟨⟨Z244,Z4058,Z244,Z244⟩,(R u18 Z1094 18),Z2043,Z3323⟩,⟨(R Z483 u2 2),(R u18 Z1293 18),Z2320,Z3635⟩,⟨Z694,Z1490,Z2597,Z3883⟩,⟨(R u82 Z910 82),(R Z1850 u108 108),(R u119 Z2888 119),(R Z3969 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3997,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R Z1903 u97 97),Z2981⟩,⟨⟨Z316,Z4109,Z316,Z316⟩,(R u119 Z1159 119),(R u107 Z2091 107),Z3463⟩,⟨(R u107 Z554 107),(R (R Z1364 u31 31) u59 59),(R u126 Z2365 126),Z3738⟩,⟨(R Z749 u31 31),(R u126 Z1546 126),(R Z2673 u56 56),(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),(R u98 Z1944 98),(R Z3093 u59 59)⟩,⟨⟨Z400,(R Z4137 u56 56),Z400,Z400⟩,(R Z1232 u96 96),(R u98 Z2151 98),Z3540⟩,⟨(R Z617 u108 108),(R u32 Z1401 32),Z2446,Z3799⟩,⟨(R u32 Z793 32),(R u98 Z1739 98),(R u119 Z2730 119),Z3934⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4042,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,(R Z2006 u111 111),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1265,Z2242,Z3596⟩,⟨Z651,Z1447,(R Z2537 u97 97),Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R u127 (R u119 Z2834 119) 127),Z3954⟩⟩,⟨⟨⟨Z281,Z4062,Z281,Z281⟩,(R u82 Z1109 82),Z2047,Z3328⟩,⟨Z498,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z701,(R Z1498 u125 125),(R (R Z2616 u55 55) u59 59),Z3895⟩,⟨Z917,Z1866,Z2912,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u34 Z1911 34),Z2994⟩,⟨⟨Z320,Z4124,Z320,Z320⟩,Z1182,(R u107 Z2102 107),Z3488⟩,⟨Z581,Z1375,Z2370,Z3756⟩,⟨(R u32 Z780 32),(R u32 (R Z1627 u31 31) 32),Z2690,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z174,Z4026,Z174,Z174⟩,Z1025,Z1955,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z404,Z4142,Z404,Z404⟩,Z1239,(R Z2166 u108 108),Z3555⟩,⟨Z621,(R u32 Z1411 32),Z2458,Z3808⟩,⟨(R u32 Z797 32),Z1746,(R Z2751 u125 125),Z3938⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4046 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1072,Z2016,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z447 65),(R Z4162 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1274,Z2294,Z3615⟩,⟨Z663,Z1464,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R u18 Z894 18),(R u34 Z1810 34),(R u127 (R u119 Z2843 119) 127),Z3958⟩⟩,⟨⟨⟨Z288,Z4085,Z288,Z288⟩,(R u82 Z1120 82),Z2054,Z3339⟩,⟨Z513,(R u82 Z1322 82),Z2333,Z3680⟩,⟨Z715,(R u32 Z1502 32),Z2623,Z3899⟩,⟨Z934,Z1877,(R (R Z2935 u59 59) u61 61),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4009 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R u126 Z3003 126)⟩,⟨⟨Z333,Z4128,Z333,Z333⟩,(R u32 Z1199 32),(R Z2115 u97 97),Z3496⟩,⟨Z594,(R (R Z1390 u95 95) u123 123),Z2377,Z3763⟩,⟨Z784,(R u32 (R Z1631 u31 31) 32),Z2696,Z3923⟩⟩,⟨⟨⟨Z186,(R Z4030 u56 56),Z186,Z186⟩,Z1039,(R Z1979 u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),(R Z4146 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3574⟩,⟨Z630,Z1424,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3823⟩,⟨Z821,(R Z1770 u43 43),(R u126 Z2781 126),Z3943⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4053,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1083 18),(R Z2037 u56 56),Z3317⟩,⟨Z455,Z1285,(R Z2302 u61 61),Z3619⟩,⟨(R Z667 u79 79),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),(R u127 (R u119 Z2850 119) 127),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z300,(R Z4095 u56 56),Z300,Z300⟩,Z1130,Z2059,Z3417⟩,⟨Z524,(R u82 Z1329 82),Z2356,Z3688⟩,⟨Z720,(R u32 Z1514 32),(R u119 Z2633 119),Z3904⟩,⟨Z938,Z1887,Z2958,Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
