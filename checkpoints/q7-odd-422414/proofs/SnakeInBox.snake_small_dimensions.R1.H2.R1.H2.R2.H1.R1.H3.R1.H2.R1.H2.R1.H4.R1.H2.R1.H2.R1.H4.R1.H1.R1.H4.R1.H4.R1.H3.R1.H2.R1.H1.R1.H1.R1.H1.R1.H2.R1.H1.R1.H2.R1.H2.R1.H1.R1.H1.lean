import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2088249 : Store4 := (node (node (node (node (node (lf 155655) (lf 1941645) (lf 963886882651390098) (lf 3350935)) (node (lf 25840603750407) (lf 531454995955236886) (lf 136903761928345) (lf 123154966773776)) (node (lf 819738705199775878) (lf 1135012671898730652) (lf 61029942616135) (lf 835619)) (node (lf 35736342732817) (lf 129206509461643) (lf 133605898215603) (lf 1597542))) (node (node (lf 11208302727) (lf 96768768688270) (lf 16443449557) (lf 3211577)) (node (lf 2951695242168969052172) (lf 66524816023605) (lf 68725987057749) (lf 113259898847256)) (node (lf 119309428007049) (lf 811075) (lf 495455339820105770) (lf 133052584837166)) (node (lf 1008894837687255184) (lf 13758980237) (lf 138555110105330) (lf 138552290541646))) (node (node (lf 109961364504713) (lf 1450129) (lf 14430134423) (lf 3162451)) (node (lf 5570453523) (lf 32989308665898) (lf 1135030266232406172) (lf 13087506460)) (node (lf 102814874558603) (lf 116561924391106) (lf 139104127639757) (lf 105565599039546)) (node (lf 12215238823) (lf 13893197967) (lf 66528440164409) (lf 16241279077))) (node (node (lf 1207006483456303114) (lf 3825639475) (lf 66526963769369) (lf 3342709)) (node (lf 116558434312338) (lf 33539064504349) (lf 15101206689) (lf 13825064990)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 15839592656) (lf 123158187999296)) (node (lf 12550758539) (lf 123709085556881) (lf 68727262249052) (lf 12550758539)))) (node (node (node (lf 9518817198302440800262) (lf 61026184060971) (lf 5973385299) (lf 3277077)) (node (lf 113809185431691) (lf 101167352135846) (lf 6174687306) (lf 133050571571216)) (node (lf 963870385950048390) (lf 35738154893344) (lf 4353927054535982596166) (lf 16912449571)) (node (lf 53328528744465) (lf 5436448843) (lf 1099011914909499570) (lf 16241942642))) (node (node (lf 13355835527) (lf 35737416622121) (lf 16443416725) (lf 3178821)) (node (lf 114909770817679) (lf 66524279021593) (lf 68725987057693) (lf 10201382936)) (node (lf 7969822186296669536392) (lf 1859779) (lf 130307900137643) (lf 105565330604086)) (node (lf 319523) (lf 15906480269) (lf 8121147507) (lf 128657222615126))) (node (node (lf 2730307288387953983499) (lf 32439284424723) (lf 66526426882133) (lf 3244381)) (node (lf 14161191059) (lf 103916399648923) (lf 1761487) (lf 10469810204)) (node (lf 102264984453258) (lf 56630687948871) (lf 2072813) (lf 117660227125306)) (node (lf 3825541159) (lf 53331750412361) (lf 545000433883217976) (lf 16241279078))) (node (node (lf 13758472331) (lf 4094107701) (lf 123709622509769) (lf 83572547584016)) (node (lf 47830836387863) (lf 68723839311901) (lf 123709622460577) (lf 15704342558)) (node (lf 18144022470681) (lf 15638143177) (lf 129757943038128) (lf 133053792796736)) (node (lf 129205167055019) (lf 14027399313) (lf 139104664527069) (lf 129205167055019)))) (node (node (node (lf 1204363) (lf 216198623455920142) (lf 6241853525) (lf 3260709)) (node (lf 113811198697611) (lf 100617260679318) (lf 1810525) (lf 10200793112)) (node (lf 88520954929289) (lf 106115490054320) (lf 13282128667113555558440) (lf 11677491246)) (node (lf 106113677893785) (lf 7315529805) (lf 68727329415221) (lf 16913031292))) (node (node (lf 7305658333200028598407) (lf 12953460911) (lf 65426915254343) (lf 3293509)) (node (lf 6493974569610265067656) (lf 136901614297241) (lf 139103322218701) (lf 138548666662936)) (node (lf 32437673631771) (lf 696397) (lf 129758144315562) (lf 117659958689846)) (node (lf 1315106070263562274) (lf 495439944778072134) (lf 7986896999) (lf 15033213024))) (node (node (lf 11476787339) (lf 102816619585683) (lf 53332287348761) (lf 3211625)) (node (lf 12013756563) (lf 103366643826858) (lf 53332488683600) (lf 136349911810076)) (node (lf 88521223397525) (lf 963880284776317062) (lf 7449960527) (lf 128655343566906)) (node (lf 7046897705) (lf 12396576851988690042896) (lf 136905641107641) (lf 136355146301546))) (node (node (lf 1171471) (lf 7852236853) (lf 119311441666201) (lf 95667175669776)) (node (lf 47832447049751) (lf 139101174472891) (lf 106993846205060452603936802) (lf 11677319203)) (node (lf 18144022437905) (lf 5302231115) (lf 65428660052019) (lf 13826023502)) (node (lf 1548459) (lf 5839167571) (lf 139104060407996) (lf 1548459)))) (node (node (node (lf 2617319431) (lf 495421800352890894) (lf 14832804051) (lf 3244331)) (node (lf 927837190414786694) (lf 35737953558553) (lf 6510321693) (lf 102264782405656)) (node (lf 119307817394325) (lf 1597507) (lf 61030211084387) (lf 123156980039726)) (node (lf 123708011454621) (lf 7315496973) (lf 139104933028083) (lf 13825261646))) (node (node (lf 110511187370119) (lf 12953460911) (lf 531473140380385302) (lf 3162443)) (node (lf 7674638256168252850312) (lf 136351858475160) (lf 139103053652125) (lf 100066027552796)) (node (lf 2080595987) (lf 1745091) (lf 1639378441399468108) (lf 128655075131446)) (node (lf 30239724199943) (lf 14027448523) (lf 7986798647) (lf 136354475212896))) (node (node (lf 13624500363) (lf 102266796662930) (lf 66526963769429) (lf 3342701)) (node (lf 10182981059645553156114) (lf 1548349) (lf 15101305049) (lf 12482723870)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 7449731119) (lf 12885450816)) (node (lf 10994736874783047434250) (lf 114912858284177) (lf 136905573990584) (lf 138555109113976))) (node (node (lf 43432789811215) (lf 65424767508519) (lf 136903762026649) (lf 9664225296)) (node (lf 118207768879239) (lf 12953559197) (lf 827491) (lf 1597475)) (node (lf 53328528793617) (lf 7181262859) (lf 531487984525656114) (lf 15033983072)) (node (lf 1450125) (lf 7718199315) (lf 3162371) (lf 1450125))))) (node (node (node (node (lf 548871) (lf 1062952877965000844) (lf 1089987672217763986) (lf 3227913)) (node (lf 43432789794823) (lf 101717107957927) (lf 8265118743802991411352) (lf 9664503824)) (node (lf 963853893275631750) (lf 1581121) (lf 57731273252903) (lf 15704342563)) (node (lf 53328528777233) (lf 927853687049044106) (lf 134156727894226) (lf 15704342595))) (node (node (lf 13355786375) (lf 96768768655502) (lf 14564368533) (lf 3277117)) (node (lf 2951695242168969052168) (lf 35737953443865) (lf 53332555767837) (lf 117657945423896)) (node (lf 6789122479188201341064) (lf 1630403) (lf 495455339819909162) (lf 136351119769646)) (node (lf 1008911880453062808) (lf 14832771277) (lf 136355885498580) (lf 123159664394326))) (node (node (lf 1138699) (lf 12953460881) (lf 972895731106496662) (lf 3211609)) (node (lf 10134659219) (lf 32989308665882) (lf 1135028616360984732) (lf 113260167282716)) (node (lf 85772310036618) (lf 1630279) (lf 16980484331) (lf 12482797626)) (node (lf 11678310534) (lf 936862535504150670) (lf 66528305946681) (lf 16643981413))) (node (node (lf 86321394720907) (lf 4094074931) (lf 103972048106303450790821912) (lf 3252619)) (node (lf 116558702747794) (lf 68723570860061) (lf 123709890961617) (lf 14362001438)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 15839592624) (lf 12885729344)) (node (lf 15772115115) (lf 14027432081) (lf 68727262249020) (lf 15772115115)))) (node (node (node (lf 1138823) (lf 61026184060967) (lf 6241820755) (lf 3178789)) (node (lf 96216999387271) (lf 101167352135830) (lf 6174687258) (lf 136349106503696)) (node (lf 1253401) (lf 35738154827808) (lf 4353927054535982596134) (lf 100067235512366)) (node (lf 53330676293657) (lf 6241755211) (lf 133605831098546) (lf 16643981379))) (node (node (lf 11208417415) (lf 26941189333009) (lf 9003002018649834406036) (lf 3195205)) (node (lf 114909770817677) (lf 94300641405253634983526424) (lf 105181121531399715324264476) (lf 128653061865496)) (node (lf 7969822190145161576584) (lf 598083) (lf 129758144512202) (lf 12214362166)) (node (lf 352291) (lf 8707854109071898132620) (lf 8121147495) (lf 133055269191766))) (node (node (lf 9597722763) (lf 63225878470707) (lf 48934106603545) (lf 3318163)) (node (lf 10403111059) (lf 103916399583387) (lf 15034138830) (lf 10469818396)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 1941709) (lf 123157785346106)) (node (lf 2751782921) (lf 53331750412305) (lf 545000433077911608) (lf 16643981414))) (node (node (lf 10537279629) (lf 3825639445) (lf 136904298930391) (lf 85771570872336)) (node (lf 47832447000599) (lf 11658900734477227950108) (lf 1013430876934635680) (lf 16241279006)) (node (lf 18144022470673) (lf 14564270217) (lf 1990771) (lf 136352327729216)) (node (lf 129204361715851) (lf 15101206673) (lf 139104597410012) (lf 129204361715851)))) (node (node (node (lf 1597579) (lf 495422350444281894) (lf 7852466261) (lf 3309861)) (node (lf 113811198697607) (lf 1515577) (lf 6510321749) (lf 10200834072)) (node (lf 101715631349911) (lf 106115490054304) (lf 16712016073) (lf 13087653934)) (node (lf 123705863938201) (lf 5436448781) (lf 112434528969722038816768052) (lf 117661569302606))) (node (node (lf 13745036271623) (lf 11879702673) (lf 531473140380483654) (lf 3342661)) (node (lf 7674566190327676371080) (lf 136902151184537) (lf 123709890863261) (lf 10469228572)) (node (lf 2080612379) (lf 11953940565911115726914) (lf 129207784521898) (lf 123157516910646)) (node (lf 1368103) (lf 495439944778072078) (lf 7986896983) (lf 15033221216))) (node (node (lf 13624270987) (lf 133603213631667) (lf 66526426882121) (lf 3309929)) (node (lf 14161240211) (lf 103366643826842) (lf 53332488683552) (lf 138548935098396)) (node (lf 103914654638235) (lf 1646665) (lf 7449960495) (lf 133053390143546)) (node (lf 1400875) (lf 14027448525) (lf 136904835801273) (lf 138554169589866))) (node (node (lf 17043571204107) (lf 1499191) (lf 136903762043033) (lf 100065222246416)) (node (lf 100615582834835) (lf 12685107357) (lf 15705333954) (lf 12214255651)) (node (lf 35736342749209) (lf 7181295691) (lf 531488535422451794) (lf 14362001475)) (node (lf 1400973) (lf 7718215763) (lf 1139544861982818492) (lf 1400973)))) (node (node (node (lf 4764917767) (lf 792729753094504590) (lf 16443416787) (lf 3309867)) (node (lf 927837190347636870) (lf 66524816023607) (lf 8389369941) (lf 105563317338136)) (node (lf 119307280490633) (lf 581699) (lf 61030211084363) (lf 11677769774)) (node (lf 106113677861009) (lf 14027432139) (lf 136905641320661) (lf 128656685744206))) (node (node (lf 110511187435657) (lf 11879702673) (lf 531472590289027094) (lf 3342667)) (node (lf 7674638256168252833928) (lf 136352328261784) (lf 1135030266232471756) (lf 102265050841116)) (node (lf 2080595979) (lf 1679561) (lf 16980484331) (lf 133053121708086)) (node (lf 56628540203047) (lf 114912858300559) (lf 7986667575) (lf 138553498501216))) (node (node (lf 7453250302387237781643) (lf 133053390700723) (lf 53332287332377) (lf 3285391)) (node (lf 86321931657363) (lf 35738222026805) (lf 15101305041) (lf 12885426206)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 15906709713) (lf 13087801408)) (node (lf 12550791339) (lf 15101206735) (lf 136904768684216) (lf 12550791339))) (node (node (lf 43433863553039) (lf 252231819058266134) (lf 136904298930377) (lf 13087408144)) (node (lf 118209782161559) (lf 16980123837) (lf 860261) (lf 13825064995)) (node (lf 53330676293663) (lf 99740291179273090748661770) (lf 134706483716307) (lf 827459)) (node (lf 1941681) (lf 102158438002440724053245970) (lf 3187075) (lf 1941681))))) (node (node (node (node (lf 155659) (lf 1433647) (lf 1089988771729391762) (lf 3244301)) (node (lf 43433863667727) (lf 101717107957911) (lf 9150593986187708924056) (lf 9664512016)) (node (lf 963870386017198226) (lf 35738222010417) (lf 61029808365639) (lf 16241279011)) (node (lf 53330676293661) (lf 1053954476615417994) (lf 134156727894194) (lf 15705071722))) (node (node (lf 10134610055) (lf 96218677297294) (lf 16443482325) (lf 3309885)) (node (lf 97316511015053) (lf 66524816023593) (lf 68725987057741) (lf 123155503644696)) (node (lf 7969714099905612644488) (lf 1663171) (lf 495454789460115498) (lf 138550143057966)) (node (lf 1008911880453062800) (lf 15906611405) (lf 138554908754132) (lf 14362124374))) (node (node (lf 5033385995) (lf 1466419) (lf 1777753) (lf 3277145)) (node (lf 10403094675) (lf 32989308600346) (lf 1843415) (lf 117658213859356)) (node (lf 102265051635858) (lf 47834058006599) (lf 15906726093) (lf 13087752250)) (node (lf 12215181446) (lf 1712209) (lf 545000433883349080) (lf 16912449637))) (node (node (lf 9731940491) (lf 3557187605) (lf 136903762043093) (lf 3187075)) (node (lf 1237015) (lf 35738221977629) (lf 123709890961569) (lf 15033171998)) (node (lf 17044242358287) (lf 15638077641) (lf 15839396016) (lf 12885737536)) (node (lf 15771984011) (lf 15101206729) (lf 68727262117948) (lf 15771984011)))) (node (node (node (lf 1204359) (lf 61026049810471) (lf 7852433491) (lf 3195173)) (node (lf 113809185431687) (lf 828762948696850582) (lf 6174621722) (lf 138548129792016)) (node (lf 3246879176145877778452) (lf 35737886392352) (lf 4353927053985891008550) (lf 102266258800686)) (node (lf 53330676293649) (lf 7315497035) (lf 2007157) (lf 16644595832))) (node (node (lf 13355901063) (lf 35737416622097) (lf 1761367) (lf 3227973)) (node (lf 97317584773257) (lf 106115288719513) (lf 139103322218709) (lf 133051108442136)) (node (lf 7969822190145161560200) (lf 630851) (lf 129758144512170) (lf 13087719478)) (node (lf 417827) (lf 1695823) (lf 8121147479) (lf 136353804124246))) (node (node (lf 10403029131) (lf 92484965266054652776169490) (lf 53332287348809) (lf 3162467)) (node (lf 12013723795) (lf 102816351084699) (lf 1843297) (lf 128653330300956)) (node (lf 3394471143134332141588) (lf 98531217821732469624815622) (lf 16980484301) (lf 12483076154)) (node (lf 3825606697) (lf 53331750395921) (lf 136905641238745) (lf 16912449638))) (node (node (lf 112710479126669) (lf 7852204085) (lf 123709622509721) (lf 9663922192)) (node (lf 47830836371475) (lf 12953559227) (lf 1859683) (lf 16643981342)) (node (lf 35736342749213) (lf 15638012041) (lf 65428794531923) (lf 138551351017536)) (node (lf 129205167022219) (lf 8265082710607389065360) (lf 139104597409980) (lf 129205167022219)))) (node (node (node (lf 1597587) (lf 495422350444281870) (lf 7852433429) (lf 3326245)) (node (lf 927820697673220230) (lf 35737953558581) (lf 6510321741) (lf 95667712540696)) (node (lf 119307817394327) (lf 106115489988768) (lf 16644907208) (lf 113261375242286)) (node (lf 106113677893777) (lf 7315628109) (lf 112434676543674628493180980) (lf 123159127523406))) (node (node (lf 9740205152083657170950) (lf 1450159) (lf 396364601467912214) (lf 3162439)) (node (lf 7674638247921714299016) (lf 105565532897432) (lf 139103322218653) (lf 10469269532)) (node (lf 1946378259) (lf 1646787) (lf 1941613) (lf 12214640694)) (node (lf 30239724216359) (lf 495439944778039310) (lf 7986896951) (lf 128657893703776))) (node (node (lf 11476885643) (lf 133602945163411) (lf 48934106505241) (lf 3244397)) (node (lf 14161436819) (lf 103366643761306) (lf 53332488618016) (lf 11677319198)) (node (lf 121506840682651) (lf 5436416071) (lf 7449927759) (lf 136351925076026)) (node (lf 32438747488267) (lf 114912858316945) (lf 136905574121688) (lf 136355683172466))) (node (node (lf 17043571204103) (lf 31339772796951) (lf 136904298930389) (lf 102264245534736)) (node (lf 118207768879251) (lf 16980091067) (lf 16242204866) (lf 12482723875)) (node (lf 53328528793625) (lf 5302214667) (lf 531488535422451762) (lf 14362894422)) (node (lf 1941675) (lf 7718232147) (lf 974959) (lf 1941675)))) (node (node (node (lf 9597689991) (lf 96768768688294) (lf 14295916693) (lf 3162419)) (node (lf 1187857) (lf 66524279136281) (lf 8389369933) (lf 10201096216)) (node (lf 101715631349897) (lf 614467) (lf 59930564976683) (lf 11677777966)) (node (lf 123705863905425) (lf 14832738507) (lf 139104664576213) (lf 133054732320846))) (node (node (lf 109960827576454) (lf 12953460881) (lf 14564384979) (lf 3211601)) (node (lf 1204243) (lf 1531963) (lf 1008927826794610844) (lf 105563585773596)) (node (lf 3959676955) (lf 1745097) (lf 15906726093) (lf 136351656640566)) (node (lf 88859811120682653817520134) (lf 14027448463) (lf 2039929) (lf 835685))) (node (node (lf 1155085) (lf 133053122240658) (lf 66526963769417) (lf 3195253)) (node (lf 117108525703317) (lf 35738222026781) (lf 15101304993) (lf 548894)) (node (lf 8117414157133615939732) (lf 5973286921) (lf 15906513073) (lf 113262583201856)) (node (lf 11745452171) (lf 14027448465) (lf 2072701) (lf 11745452171))) (node (node (lf 25840603750411) (lf 531455546046693398) (lf 123709622395033) (lf 113259361976336)) (node (lf 118209782145171) (lf 139101174472861) (lf 893029) (lf 14362001443)) (node (lf 35736342732825) (lf 129206509478091) (lf 134706483716275) (lf 1597541)) (node (lf 1548429) (lf 133605092925651) (lf 3293443) (lf 1548429))))) (node (node (node (node (lf 548875) (lf 26941189349391) (lf 1744981) (lf 3326221)) (node (lf 96216999387275) (lf 100617327796375) (lf 6241804363) (lf 128652524994576)) (node (lf 963870386017198214) (lf 35738154893360) (lf 65427854647335) (lf 16643981347)) (node (lf 35736342700049) (lf 1679437) (lf 134156727763122) (lf 16241279043))) (node (node (lf 11208351879) (lf 1450033) (lf 14832803989) (lf 3350935)) (node (lf 114908697059465) (lf 66524816023577) (lf 53332555702301) (lf 10201374744)) (node (lf 7969822190145161576596) (lf 1728707) (lf 130307900334251) (lf 102266795671606)) (node (lf 1008911880453030032) (lf 14832738445) (lf 138555110105300) (lf 14362132566))) (node (node (lf 5033517067) (lf 32439284441139) (lf 53332287348821) (lf 3293529)) (node (lf 12013707411) (lf 32438948806682) (lf 1843407) (lf 123155772080156)) (node (lf 102265051635850) (lf 56630151028807) (lf 16980484301) (lf 113262180548666)) (node (lf 3288670247) (lf 53331750412365) (lf 545000433883349048) (lf 15704342630))) (node (node (lf 10537246859) (lf 7852171315) (lf 119311441764505) (lf 3219847)) (node (lf 30238650343447) (lf 68723839311925) (lf 123709890896033) (lf 835614)) (node (lf 1318945) (lf 14027399305) (lf 15570960560) (lf 128655746220096)) (node (lf 102816082649227) (lf 123709085524113) (lf 68726725247036) (lf 102816082649227)))) (node (node (node (lf 1597575) (lf 61026049810447) (lf 5704933397) (lf 3227941)) (node (lf 113811198713999) (lf 101167352037526) (lf 5503533082) (lf 85772107743256)) (node (lf 88520954929301) (lf 106115557171361) (lf 1908841) (lf 105564793733166)) (node (lf 88521223381137) (lf 6241787981) (lf 68727597867123) (lf 16912449603))) (node (node (lf 13356032135) (lf 35737416572945) (lf 65426915254355) (lf 3260741)) (node (lf 114909770817673) (lf 136902151184567) (lf 123709890928797) (lf 136349643374616)) (node (lf 1269787) (lf 630857) (lf 1062978719843958954) (lf 113261912113206)) (node (lf 811043) (lf 61028331806795) (lf 8121147447) (lf 138552827412566))) (node (node (lf 10403045515) (lf 92487031301390908245950482) (lf 66526963769431) (lf 3178857)) (node (lf 14161207443) (lf 846779546229620890) (lf 53332555800657) (lf 133051376877596)) (node (lf 3394471143134332141580) (lf 927851487757353094) (lf 7449960551) (lf 12483084346)) (node (lf 3825541129) (lf 53331750363153) (lf 136905641238713) (lf 133056611369066))) (node (node (lf 13758603405) (lf 4094074901) (lf 136903762043081) (lf 9663963152)) (node (lf 47830836371463) (lf 106115557187741) (lf 63229100089443) (lf 16912449566)) (node (lf 53328528793629) (lf 1663051) (lf 64329148424243) (lf 13825065027)) (node (lf 1450155) (lf 1728595) (lf 139104597278908) (lf 1450155)))) (node (node (node (lf 106662426919046) (lf 495422350444249102) (lf 14564368595) (lf 3211559)) (node (lf 927837190414786698) (lf 35737953558569) (lf 8389402717) (lf 100065759117336)) (node (lf 101715631349909) (lf 106115221553312) (lf 1925227) (lf 117659421818926)) (node (lf 123705863938193) (lf 6241755149) (lf 112434676557187076642734132) (lf 13825253454))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 531473140380483606) (lf 3211591)) (node (lf 7674638256168252850316) (lf 136352328261814) (lf 139103053717661) (lf 95667980976156)) (node (lf 3959660571) (lf 1679555) (lf 1639370194860933196) (lf 12214648886)) (node (lf 56628003282983) (lf 495439394686681102) (lf 7986798679) (lf 133055940280416))) (node (node (lf 13624369291) (lf 133603213598867) (lf 66526426882073) (lf 3309933)) (node (lf 15944596496403) (lf 102816283967642) (lf 53332220182560) (lf 12214255646)) (node (lf 121508719763613) (lf 5973286983) (lf 7449927727) (lf 138550948364346)) (node (lf 58827831894059) (lf 14027448521) (lf 136905574121656) (lf 138554706460786))) (node (node (lf 25840603766799) (lf 65424767508531) (lf 123709622493337) (lf 105562780467216)) (node (lf 100615582834823) (lf 139100906021021) (lf 133056612294850) (lf 548899)) (node (lf 35736342749201) (lf 58829174300683) (lf 531488535422320690) (lf 15033172035)) (node (lf 1548465) (lf 5839151123) (lf 966766) (lf 1548465)))) (node (node (node (lf 10134560903) (lf 792729753094504590) (lf 14832836821) (lf 3326259)) (node (lf 2951623176328392572936) (lf 35737953542169) (lf 8389369885) (lf 13087473688)) (node (lf 119309428072601) (lf 680003) (lf 61030076604459) (lf 128654538260526)) (node (lf 123708011454617) (lf 15906480331) (lf 139104933028053) (lf 136353267253326))) (node (node (lf 109961364447366) (lf 1581233) (lf 14564384919) (lf 3293521)) (node (lf 3422740499) (lf 33539064487979) (lf 1135030266232471708) (lf 10469531676)) (node (lf 102814874558611) (lf 1745101) (lf 1941739) (lf 138550679928886)) (node (lf 100617059360903) (lf 13893198023) (lf 66528440393817) (lf 15704342629))) (node (node (lf 15944059559947) (lf 133053390676114) (lf 53332287234073) (lf 3309941)) (node (lf 85772108734610) (lf 68723839311931) (lf 15101272273) (lf 1597470)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 15638077617) (lf 117660629778496)) (node (lf 15772016811) (lf 15101206733) (lf 68727329235005) (lf 15772016811))) (node (node (lf 43432789794827) (lf 531455546046595094) (lf 136904298930329) (lf 117657408552976)) (node (lf 118209782145159) (lf 16980091037) (lf 958565) (lf 15033172003)) (node (lf 53328528777241) (lf 113813212455051) (lf 134706483585203) (lf 835651)) (node (lf 1941693) (lf 133605092909203) (lf 3326211) (lf 1941693))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14223edc3630681 0x1dc10a47dd8b56 0x1f86116830c8fbf 0xc2a3f1c4610d51) (w 0x1f8c3d947e585ba 0x11c41a047e38f96 0x1f9e0bd84d688e3 0x14aa3f4c255002d)) (q (w 0xa2a3f5c3250652 0xe6c3ed47ed8526 0x1fc60f482248fdf 0x1fce07b81bf051d) (w 0x14aa3fac3c509ad 0x94c16847f78af6 0x1b540f486d88ff3 0x1ff6079828a8ff7))) (q (q (w 0x1ffe2d585ad0f4d 0x1ffc3e585b70f59 0x16b42dd873c8fff 0x1eb42d787309003) (w 0x16bc39b48039002 0x16e43e548058b56 0x852403c8050e7a 0x5dc340480983ae)) (q (w 0x95c00b480b82f6 0x1876332861c901b 0x203e0d8824f0c16 0x70a408c021007d) (w 0xf4c1a04813805e 0x14c240ac35f069e 0x14fc40bc22100a6 0x17b240cc1df046a)))) (q (q (q (w 0xc2240dc1f103ea 0x207e0bd881d85be 0x176a410c53b0ac1 0x16642c3482388e6) (w 0x209e29d852a904b 0x20a63b682ef0ead 0x1d02415c239062d 0x20a641482fd05ee)) (q (w 0x5a416c5130ba9 0xbdc3dd482f8eea 0x1e4400b48318e96 0x20d63ad80169067) (w 0x5a41bc779002d 0x7dc18b48398e8a 0x18ca41ec3131077 0x20fe30a83330c02))) (q (q (w 0x210625884ad0681 0x1d82233c46708e1 0x440a2447189aa 0x9141614145828e) (w 0x1ebc2d687d8828f 0x1e7c2d7872e9087 0x1d7c2dd8728908b 0x1b5c2dd86e2908f)) (q (w 0x212e39680169093 0xc52426c1dd0441 0xa6c3d6484f8462 0x1cfa428c75f0e62) (w 0x113c39e48538b76 0x176242ac7330e62 0xa6c3dc485788e6 0x183242cc7330ec2))))) (q (q (q (q (w 0x18860d886210cce 0x216e3d185ad0f71 0xc5242ec6290665 0x16b43aa485f85f6) (w 0x16b437648618e92 0x11fc40148638dc6 0x16bc376446d88da 0x180430a48658dae)) (q (w 0x13c11246018362 0x34414180170c2b 0x219e0ed82d505a2 0xb42434c5990bb1) (w 0x21ae176831103de 0x21b6169805505a1 0x21be38c81e7106d 0x1daa438c1e90a61))) (q (q (w 0x1da2439c7290b5e 0xc4243ac75f0b66 0x16642c248778472 0x21ee1fa848a90f3) (w 0xc5243ec5990ba9 0x220617d887f847e 0x220e156819f1079 0x221637385550dc1)) (q (w 0x1ba2443c3f50f91 0x1b4a444c6e10aa2 0x1b2a445c2df05ba 0x1d72446c74f05ba) (w 0x872447c70f0ab2 0x8d42b2889183ea 0xaae31082aa9127 0x185416a46218f86)))) (q (q (q (w 0x1c4c00b461583ce 0x1e4c2aa87a6912b 0x22663b88016912f 0x226e37584ef0dd1) (w 0x1b1a44ec4ef0f69 0x79c110489f8266 0xd9428a48a18122 0x1eaa451c5650ac6)) (q (w 0x1b2a452c5b70b62 0xa2a453c6e70262 0x159a454c0f304a2 0x13da455c36306d2) (w 0x13de00980570a62 0x22b638b844f0e45 0x22be38c85530f69 0x22c6363849f0f75))) (q (q (w 0x22ce0f881ff0a61 0xb1245ac2e90611 0x172245bc2e303ae 0x92c16148b988ae) (w 0x22f617485e49177 0x74c10c48bf8952 0xb4c0f882d69183 0x231633285f89187)) (q (w 0x231e0d880090c16 0xb4a464c58f0dd9 0x39c13f48cb85b2 0x232646486ee919b) (w 0x17e62fd85f90011 0x17ee11081d30589 0xc22467c2270615 0x234e16988d185b2)))))) (q (q (q (q (q (w 0x1aba46ac2270619 0x1c8a46bc2990536 0xd0246cc75503ae 0x6ec10c48db87ae) (w 0x237e29a85e691bb 0x14ca470c2e30bc9 0x14c2471c05500ae 0xd941f648e591be)) (q (w 0x14ca473c5630aca 0xc32474c05100a6 0x14ec29648eb8536 0x23be16e830891db) (w 0x17ba478c4250979 0x17aa479c58d05b2 0x6ec10b48f58a76 0x23e6073827c91ef))) (q (q (w 0x124447dc58d0bdd 0x7c40fb822091fb 0x240616c830a91ff 0x1902481c4250be1) (w 0x1722320c6290cca 0x199431c49058b1a 0x241e28785ca8c73 0xd02484c29d0ed5)) (q (w 0x14542b0490b883e 0x11ee23d8340921b 0x1d9a487c5350bc1 0x10641a049118a62) (w 0x24562d285d49227 0x15da48bc1bb0a15 0xa4c13e49198496 0x24760e182909237)))) (q (q (q (w 0x18a248fc69f002d 0x18a61998009118a 0x91e1238249118d 0xd02462c2b90625) (w 0x94c148492187ca 0x249612982d69247 0x6c2493c2ed05a9 0x16342f2483f907e)) (q (w 0x24ae21085ea9253 0x179a496c5990bd5 0xcfc260492f893e 0xf141d944bf897e) (w 0x24c621285828983 0x2d2499c45109a5 0x20fa49ac3a3074e 0xa8415284150732))) (q (q (w 0x5340a785e50bce 0x124426943998612 0x24e6129858a926f 0x17da49dc2df0585) (w 0x4cc1cc493d8b52 0xb121ccc16d05d2 0x644189493f8262 0x250e16f873e9283)) (q (w 0x18a24a2c13d0919 0xd02314c3f707e2 0x159a4a3c47d08ee 0xc342e582270a1e) (w 0x11ea4a5c2a71293 0xf7c490447b88ea 0xdcc099848c9243 0x253e0fd8560929b))))) (q (q (q (q (w 0xdcc29249518ace 0x25561e584d692a7 0x255e07484510871 0x2ec05b801d007d) (w 0x256e24b848c92b3 0x17da4aec44f0865 0x189c31d495f8ab2 0x2586004837b0bfe)) (q (w 0x16124b1c5ab0bed 0x9142c3496584a6 0x25a6121831692cf 0x259a4b5c0eb0871) (w 0xf2c1d949678b1a 0x110a4b7c07912db 0x3c421c497188ca 0x5e41ee867092e7))) (q (q (w 0x1264269497589ae 0x25e60f6892492ef 0x134a4bdc3c909ad 0x125c269497d88c2) (w 0x260625484d292ff 0x1c744c1c5550bed 0x18ce3198332930b 0xb7c4c3c18b0611)) (q (w 0x262e1e284d49313 0x13424c6c55b0ba9 0x7b4406498f892e 0x264e27685089323) (w 0xb0a4cac3490761 0x134a4cbc2e3026e 0x4f449d49998316 0x266e15885d89277)))) (q (q (q (w 0xa3a4cec19f0625 0xf0a016c02f005a 0x17da1a8c4c906a2 0x1114269499f8b6e) (w 0xa2c01581c29343 0x4f424549a38512 0x269e1588694934b 0x13524d4c3490865)) (q (w 0xc5438749ab82de 0x197a4d6c16702f6 0xccc2ca86310c96 0x26c645684d2935f) (w 0x1c2a4d9c0cf0515 0x269e2dd8451134e 0xb12316c62d0665 0x125c24449b5827a))) (q (q (w 0x26e6097848a936f 0x17da4ddc49709a9 0x174414549bd8b72 0x4f416349bf8b0e) (w 0x9144c8870d1383 0x1c4c1a78443137e 0x16e438586d50992 0x110a4c8c1d30e3a)) (q (w 0x94c49189bf005e 0xa2c157870e937f 0xb1c162824505be 0x26444df870d027a) (w 0x1c742dc870b0daa 0xac4147499183a6 0x18c63188332937f 0x15924e1c5a70b05))))))) (q (q (q (q (q (q (w 0x5d426949c587c6 0x27261ef890c938f 0x17b44e5c39d1165 0x15924e6c599125a) (w 0x274629889cf83de 0x1c4c1a0837d07a6 0xdbc4b749d38a7e 0x7bc12085310ce2)) (q (w 0x5e426a49d58aca 0x27541e283e30ce2 0xd044e68725092e 0x1c542aa853f0e26) (w 0x1c6436a871d13a6 0x274e2db8982939b 0x275626387170e2a 0x273638e89cd098a))) (q (q (w 0x16ac1e989830e29 0x14fc4e68723121a 0x273638983410e3a 0xcca4ebc0790769) (w 0x90c33846418c82 0x27660bd81790e1e 0x9f24edc30d0e1d 0x2c1c149dd81e2)) (q (w 0x25c44c8834f0a62 0x17dc2dc870b050a 0x176419f853f0e26 0x27342cd858708ca) (w 0x1c7426487150aaa 0x1c341b7894492e3 0x17b424882f51166 0x166c36a853f125a)))) (q (q (q (w 0x25c43924991939a 0x267c38b49719322 0x1a524c8c71d12e2 0x277e2228479138e) (w 0x26b44f0c98b0ac9 0x278e29888b303de 0x89c4ec823f13b5 0xa4c4f183b90aca)) (q (w 0x1c5436a89df0bb2 0x14fc24b89910aaa 0x26464e6859b0e3a 0x15544efc3490a11) (w 0x131c2ea87150a1e 0x1c4c4c8871908f6 0x166c2c184ed067e 0x25c438b85b7139a))) (q (q (w 0x4dc24649718e3a 0x22cc386836f1323 0x124425b86b705ea 0x25c4392892d0bda) (w 0x25c64e6859b0a7e 0x14b429580590705 0x278e25685ea939b 0x258c39149e58b3a)) (q (w 0x1c92391c71d0aaa 0x279e24884970bd6 0x25d24f4c7230e29 0x1c64456890d078a) (w 0x25c44f484c70daa 0x124426a49758a7e 0x25d426489e893d7 0x143c2b1497192e2))))) (q (q (q (q (w 0x27a642085ea92eb 0xed24f6c1330915 0xa6418649ef8686 0xa2c015828893e3) (w 0x27d615785d893e7 0x13d24eac9d50e39 0x31c07144f58652 0x1006193840093ef)) (q (w 0xe0a201c3270805 0xc9c2024383864a 0xd3e191834e880b 0x1fba1c2c3250709) (w 0x6ac0ec47ef864a 0x144627d851083b3 0xd322cac4ff0b29 0xc741bd434d8636))) (q (q (w 0x165e27f859686f7 0x93a2c9c4ff0b25 0x6b4126424f835a 0x14e627e8538849b) (w 0xfea29bc4fd0a6d 0x6a40de43fb863e 0xd2e18d834a837b 0x20520d7c1af09e1)) (q (w 0x6b440744f18646 0x18863838620901f 0x18a240ac31d12c1 0x16ec4b94629863e) (w 0x25ce2dd85f692c3 0x222fec5fd0011 0x182c0d840098bfe 0x182e30681b08bff)))) (q (q (q (w 0x6c2306c60f0361 0x184c0d8460f8c22 0x184631583328363 0x1932199c62f0665) (w 0x199431a46138cca 0x18be333865c8c57 0x1842305c6670c15 0x198c30146118cce)) (q (w 0x1836331860c8c07 0x183a316c6630c59 0x196c199460f8cb6 0x18d6325863e8667) (w 0x17f231fc64b0c8d 0x192c31845fd8c96 0x181e31386068c63 0x2230fc6270c3d))) (q (q (w 0xc840d740098c4e 0xca427941af89f2 0x189e19480168643 0x5a18cc319002d) (w 0x1b7c00b46478efa 0x19363c080168c97 0x5a32dc789002d 0x1e3400b465d8d82)) (q (w 0x19963c280168cc7 0x13da333c67b002d 0x5e44aa44f780aa 0xd041fe89d48cf7) (w 0x27223bec71312e2 0x1424222850f0baa 0x14fc2c284ed0866 0x16dc4b8877d07de)))))) (q (q (q (q (q (w 0x112431849558e3a 0x5941db444988a6 0xdbc0b2c48f0876 0x14fc4aa857b0a56) (w 0x3542db86d507de 0x25c43be833f0802 0x131c38a83490aaa 0x114e38e84c50e2e)) (q (w 0x1df62a783731329 0x7ec28ac5150acd 0xa1412c4955921a 0x272601081c2932b) (w 0x160c20080d50b09 0x27e62a785f693ab 0x12224fdc1370d6d 0xe942b249fd86e6))) (q (q (w 0x34067891c93ff 0xb4c02a81429403 0x281606988c29407 0xb0a503c2df0615) (w 0xdcc2474a09827a 0x11240d84a0b827a 0x28362a3890c8893 0x162a498c4191261)) (q (w 0x27e2507c5850836 0x1c7426287170b6e 0x17da229c4530e3e 0xa9c1844a118aa2) (w 0x24be171892e9427 0x253250ac2f90629 0x23542b24a17893e 0x286e2d785f69433)))) (q (q (q (w 0x17c250ec3ef0b0d 0x9143f64a1f8a9a 0x2886151880e8fdb 0x2252511c36f0765) (w 0x27b244ac0fd01fe 0x15bc24549ed87ea 0x289e2da85f6944b 0x28a62f385350ac9)) (q (w 0x277a515c1370915 0x28944cb4a2d8a9e 0x289609b82e30bca 0x15da517c53f0ac9) (w 0x3a421b4a31848a 0x9c00b4a3388ae 0x28de176887e946b 0x28e626389850e29))) (q (q (w 0x195a51dc49f13d9 0x26a251ec5370c62 0xdcc1d849a987ea 0xabc41e43b18aa2) (w 0x1c5c2d98a38947f 0x28e62298721098a 0x17da520c98d0bd5 0x14fc2b14a438b66)) (q (w 0x291e2c685d8948b 0x122a512c49f1449 0x2802524c133093e 0xe742954a0181aa) (w 0x293617f86b69497 0x151c527c2ff0be1 0x294e0c284d294a3 0xfea52ac1f70ac9))))) (q (q (q (q (w 0x78c29643fb8c82 0x293a52bc53f0c83 0x7442884a4f8a76 0x12dc25c834083a3) (w 0x296e1f7848894b3 0x24aa52ec6010cb1 0x154449e492b883e 0x29862c785e094bf)) (q (w 0x14da531c5370bc1 0xbe435b4a658caa 0x19545314a678e1e 0x90c18a46558c5a) (w 0x29a617e870e94c7 0xd7e1b0835f0ac1 0x29ae2b283650ac5 0x1652536c2430acd))) (q (q (w 0x160a2cac5cb04da 0x1712537c59d07fa 0xa940d845958b2a 0x17140e885c894e3) (w 0x93613a824c83a3 0x288a13ac17b0611 0xa4c1844a7380e2 0x29de1e2856094eb)) (q (w 0x1fde29d87f711e9 0xb5a53cc3ad0995 0xda44104a7b84ba 0xbd42f84a7d86c6) (w 0x50416a4a7f8a76 0x1792541c1ed1503 0x127c1cc45c38b86 0x281606a8a048733)))) (q (q (q (w 0xbb4542c1e305a9 0x14ec27a89cc950f 0x2a261298288939b 0x4ac09680c301c5) (w 0x2a2e1b983b28187 0x2862546c5ad0bed 0x18043304a8f8a76 0x183430c81d89523)) (q (w 0x2a4e2d885f68c33 0x159254ac2af0621 0x97c1484a978486 0x2a6e22285d89533) (w 0xd0254ec53d0a55 0x11941a04a9f8a26 0x11e41a04aa188de 0xacc18b4aa38902))) (q (q (w 0x107c1d187da954b 0x2a9e29e85608fb7 0x2aa62a188b30be1 0x972555c2b30bb5) (w 0xb44556c2d501a2 0xcf41b28914955f 0x2ac61288290922b 0x1c82559c18d09a9)) (q (w 0x2ad638e85551526 0x208251cc33d1471 0x293c35b4ab79242 0x26a255cc4910932) (w 0x248455349a98b62 0x11bc21e8970954f 0x1c8c38e85b70e2e 0x79444a4abb956a)))))))) (q (q (q (q (q (q (q (w 0x25c41b08442957b 0x4f40f1870c957f 0x2af455f83ef0916 0xf142b24abd8daa) (w 0x1c344bc88949583 0xfbc097813d157e 0x225636a8489091a 0x22541b78abd0a61)) (q (w 0x1c9424b853f112b 0x2aec38e85b90e16 0x16dc38b4abd956a 0xb4255ec71d157a) (w 0x1c3455fc25303c6 0x1c3c2f282d905be 0x16e438e4ac3855e 0x176c2c68ac30e16))) (q (q (w 0x1c8c24b8abd0baa 0x1c643928abb156a 0x1c344fd848a9577 0x279c1f782f50972) (w 0x15044b8892d0bda 0x16dc38b8aa108de 0x15062cc87130e3a 0x17542a18ab91129)) (q (w 0x1c2c2cc87190a82 0x1c742db85b90e2e 0x15063918ab51576 0x1c4c2798a5b0b05) (w 0x279e1208568912b 0x124424c8a4d0bdd 0x29362db871c93f7 0x256a55cc1ff0bdd)))) (q (q (q (w 0x1c3436a8abb827a 0x1c2c24b8a5b1272 0x1c4c279871d0b72 0x1c9438f8373156a) (w 0x1c7c1b988948e1b 0x1c8c55a870d0b32 0x2ad4386859913f6 0x15062a087190e46)) (q (w 0x2612386c25305a5 0x1ac05845418a82 0x261629f8560912b 0x24b24fdc5490bd9) (w 0xbb41884a5b9572 0x2af612989a29573 0x1c4c490851312a1 0x150455a84531472))) (q (q (w 0xfd421944538e46 0x1c8e3ed85ea8a83 0xdea51cc1c7107d 0x165a31cc85d0c72) (w 0x15ce2b9857904ce 0x276a55ac59f0681 0x17b24edc2930566 0x8bc3004ac38a86)) (q (w 0xa4c159870f061a 0x164431e85d907a2 0x195431986110b1a 0x164637887110e36) (w 0x195629f82410ac9 0x13542c883cd0ce2 0x1c722c8c51708a6 0x6c1a546f193f2))))) (q (q (q (q (w 0x2a7200dc4370866 0x163c2f2471b86fa 0x18de30886368e3b 0xb4254ec33d0979) (w 0x29a435b4ac585e2 0x18c432f859294d3 0x2b261ce890a958f 0x2b1a548ca910b25)) (q (w 0x160a138c2710826 0x1782565c3fd0b36 0x1c62138c5e704e2 0xf4c46d4acd89a6) (w 0x29f4495834091b7 0x10644b8492b8a76 0x13cc4984acf91ea 0x26341a0892d159e))) (q (q (w 0x1754289871307a6 0x8fc2b24acf8b32 0x15940ff831495a3 0x244a56ac23f15a7) (w 0x164434a4913873a 0x1114226844708a2 0x1c84264871709a6 0x262c22987150e4a)) (q (w 0x1bc438f45918e32 0x1c842d985910de3 0x114c38a84c90e2e 0x1644456897e8b23) (w 0x1c5426487250e32 0x299c4d6459188a6 0x1c7e4ec817b02de 0x164636a87190b22)))) (q (q (q (w 0x166c2bd871b0681 0x159411389db0bb2 0x261428989710a7e 0x114434a84d5078a) (w 0x1c5438984d3088a 0x2934378457b88a6 0x1c5426487170af6 0x26c438c859108a6)) (q (w 0x114c38a84c90e32 0x19c411e89ac8af7 0x16460bd870f02f2 0x1b5438c871f0af5) (w 0x1c6c55a85d88af7 0x144c11384f513b6 0x13541e288210aca 0x14ec22987150e26))) (q (q (w 0x11142288695115a 0x16cc378871709a6 0x1c5426487170e42 0x9142c2467188a6) (w 0x176411389da8de3 0x2b3c2cc86950aca 0x2b3422288ad08a2 0x1c5426487170a76)) (q (w 0x1c642bd867108a6 0x1c2c12289dc8e3f 0xa4c4d382b10b0a 0x11442ec869509e6) (w 0x1c4c2cc84d3088a 0x1c64338871f1362 0x1c5436a84c90e2e 0x1642279c57b08a6)))))) (q (q (q (q (q (w 0x13cc0bd816f14d2 0x13ce38c86d50af6 0x13cc38c84970e49 0x164620b84028af7) (w 0x17c2338c58d0aed 0x1c7e17f86958a92 0x15ec24c86b70922 0x1652279c71909e6)) (q (w 0x24322bdc6310cbe 0x16561a08547125a 0x17da32fc3f5086d 0x3a432f46b78ffe) (w 0x16cc2a049718b66 0x261612282888a83 0x13cc22984c70e29 0x13ce2a4856088a7))) (q (q (w 0x269e2f587db0ba9 0x21ea4d6c4990919 0x17342b049b1826e 0xc424ecc5470bd6) (w 0x10842d249db844e 0x299e0658102949b 0x5a534ca470bc9 0x1ae2067c02b019e)) (q (w 0xbdc35c4ab592ee 0x2b3624b84990e7e 0x135a567c1d30429 0x2b5e2fb83b50862) (w 0x135256cc2a70e79 0x7a416b4adb8932 0x2b7e230897e95bb 0x852570c45109ad)))) (q (q (q (w 0x116441f4ae3810a 0x2b9e467822095cb 0x2ba615082e70611 0xb9c184826d0bc9) (w 0x4e409d85fc95d7 0x12cc257834095db 0x294e24c8a5295df 0x2bc616d829f0611)) (q (w 0x1802579c2290361 0x253c4554af5854a 0x8824a7c36306d2 0x153c39b4af7846a) (w 0x7fc2b24af98e72 0x1ca41218ad295f7 0x59c0bc817b0ce6 0x1cbc2aa873695a7))) (q (q (w 0x160a57fc4c715fb 0x17c2210c421082e 0x8ec1104b0185ee 0x2c161168a069607) (w 0x1652583c4170801 0x281c35c873f0972 0x1ca4399880b14a6 0x89c11c823b098e)) (q (w 0x21c42b286d70e4e 0x1c6c1e9853d09ea 0x1cb439b85570e16 0x11144a7837d067e) (w 0x134c1e28ad28b2b 0x203a4a7c497131e 0x11144a7498f8182 0x1654396892b0e7e))))) (q (q (q (q (w 0x165626387330dae 0x253e11181ef0449 0x88a2cac59515f1 0x8d42b24ad38476) (w 0x16562ca8afc95f3 0x14cc296839f0705 0x2c2611e8a1495fb 0x2c2e0af80c502c5)) (q (w 0x256605d836d12b1 0x2c360fb81fb0be1 0x2c3e16a80d105a1 0x197a588c3a51219) (w 0x7f40ae465f8b66 0x4dc45b4b1382b6 0x2c561b9848c916f 0x148258bc1830d65))) (q (q (w 0x6cc10b452183ae 0x17429a83aa9633 0x2c7611a88a29637 0x5a58fc39b07d9) (w 0x9642c54b21819a 0x29ee0f38a7a9647 0x1a023f2c1810fc9 0x14aa592c22d07ba)) (q (w 0x2a62593c53303ea 0xe9425e4b298386 0x2cb62f785ed1657 0x2ae2597c50f0a15) (w 0x13bc2854b31847e 0x2cd60eb82c09667 0x2cde59480271531 0xc2a4c2c1b31309)))) (q (q (q (w 0x278c4ea4b39845a 0x17c46349e38b32 0x4d406b814c80bf 0x4d62cc896481af) (w 0x14ca463c5130ac1 0x19b259dc52d073e 0x19f259ec07b010a 0x2cf659e86e100ee)) (q (w 0x2cfe3ca897f0f41 0x2d0607885bb086d 0x19da5a1c2e90d8d 0x2d163b086db02f2) (w 0x2d1e37081310d85 0x9625a4c53f0a59 0x160c2c280d514ae 0x1d7404286da9697))) (q (q (w 0x8740278a34969b 0xb545878a358442 0x15da5a8c1db169f 0x10942d14b5387ea) (w 0x2d5e2f88b558bda 0x169a5acc2351469 0x2c725adc585141e 0xf2c26a4b5d83fe)) (q (w 0x2d860ff82d096bf 0x2d8e3b283490ebd 0xbd42a18b5514fd 0x2d9617a8aae96ab) (w 0x2c722d1c9030b45 0x23fc16a49038a92 0x168c2d04b6783b6 0x125c24c86d28b43))))))) (q (q (q (q (q (q (w 0x2da629f88a28b47 0x2dae36884610d1d 0x1aea5b6c9210acd 0xa425b7c74b0932) (w 0x125c2454b71837e 0x1a342c7868896e7 0x2dde2cc85ec96eb 0x14ca5bcc1e915f9)) (q (w 0x163450e4b7b83d2 0xcec19e84c2943b 0x22c62d188b08987 0xd025bec4c50801) (w 0x88a1f3c3e107ce 0xa2459080250056 0x210425e4b7f851e 0x2e062128a590746))) (q (q (w 0x2d225c1c54f0dcd 0x6401a4b8583be 0xcfc1f6401986ba 0x1bac5bb86ec806b) (w 0x13d25c3c5b10b56 0x2fc1264b898afa 0x144c2b440bf84c2 0x16ac5c386ed03ee)) (q (w 0x269a126c5490dce 0x16c437686eb0b32 0xd9437386df0b56 0x12f2126c549049a) (w 0x2e042f849a78746 0x61456d4b818bda 0x2e3636d8b8b8dca 0x2e325c7c5b10dcd)))) (q (q (q (w 0x1b7c1e2859d1242 0x2e444f48b8c9723 0xbec3598b8f0dd6 0x1b7c1e28b8105fe) (w 0x152452a4b8d8a92 0x1b9a5c6cb8d1723 0x9342a48b8d170e 0x8fc55986da849b)) (q (w 0x19b41f286e5078a 0x17c42488a6b07d2 0x7dc53543e58a92 0x1f921f2c54907ca) (w 0x19b417a86d9045a 0xbec36d82ff0d66 0x1b7c2a483e51702 0x24842cf8b1c9567))) (q (q (w 0xf9436f88410bd6 0x2ace2a48ab30daa 0x2aa4444c8890bed 0x2acc1f68b1f0746) (w 0x1b92126c3e5049a 0x60412683db15b6 0xbfc35983c50cda 0xf945c082fb0db6)) (q (w 0x2e2a126c6df0a92 0x1acc36d824d07d6 0xf945c082ff05f6 0x9362a486df078a) (w 0xd021f2c89b0ae9 0x265c359489b87d2 0x2e1e11380b49567 0x15925c5c4910be1))))) (q (q (q (q (w 0x15c0a4424d849a 0x2e4e1578ab8971b 0x2e5652c82ff0be5 0x1c625cbc18b13e1) (w 0x115c35248ad915a 0x11443dc4b99889e 0x1a8a5cdcb990d5e 0x97a5cec7a308c2)) (q (w 0x1eb25cfc57f01aa 0x28aa5cdcb9b173a 0xdcc3e94a2b8932 0x1a8422887929743) (w 0x2e965cf828a9747 0x1aaa5d3c36d0169 0xc425d4c7b508a2 0x8725d5c23105f6))) (q (q (w 0x33412f4bad80a2 0x205a5d7c28f0512 0x2eb4111481783d6 0x2ec62dc86e6975b) (w 0xfac59e4bb38dae 0x16ac3734bb587b6 0x2676159899c976f 0x202c336818d0dc9)) (q (w 0x2ee60b789769017 0xb0a5ddc8030bed 0x2efe1718bbd8262 0x20225e0c5530bed) (w 0xc9c06748098aa6 0x2d164058b44819f 0x2b225cccb991739 0x72c00c4ac9864a)))) (q (q (q (w 0x72e19389128033 0x2bda489c3d7118d 0x3fc5b84b9d83be 0xfee18f83fa96e3) (w 0x18e2563c4ff158d 0x6144c04639863a 0x273619a89cc9787 0x25e04b800b0131)) (q (w 0x266082800d020d 0x14ac29680590705 0x4162a9852080b3 0x254a083c01114f5) (w 0x16b451945218aa2 0x273619d89cc92a7 0xe12509c18b1425 0xf2c3464a3380ae))) (q (q (w 0xf2c3614a7b8f42 0xe6c1c14bc58cd6 0x97c00681c2978f 0x2f2e012828e9793) (w 0x28d25e6c0d30b15 0x24c44ea4bcf80aa 0x2f4e21480e097a3 0x26c2482c9050bd9)) (q (w 0x13d429649b18922 0xdbc1b9891097ab 0x2f5e32f87a29223 0x163c3d74bd98f6e) (w 0x9325eec7ab17b7 0x13842b2424d8a92 0x2f86065814297bf 0x2d725f1c2ed10ed)))))) (q (q (q (q (q (w 0xdb401f4b5d855e 0x2f9e14182d097cb 0xb4a5c9c23f1725 0xdbc2604be98196) (w 0x2fae11f83108983 0x50a5f6c0fb0515 0xb4c1688a0503c2 0x2fc61298b5a97df)) (q (w 0x2fbe1298bef0b0d 0xb425f9c54916ad 0x2f9c10d4bf583ea 0x2f9e00681428437) (w 0x188a5fbc4ef0af1 0x15c0a1460f8c1e 0xb52311cb0f05aa 0x21c5814bf985e6))) (q (q (w 0x2ff60ca831497f7 0xa2a167c13f059d 0x2ffe1298a890056 0xb42600cb9b09a5) (w 0xf943734c0385b2 0x301607b812887cb 0x2f2a603c5130bb5 0xd8c2ed4bcb804e)) (q (w 0x301c1a0436586ca 0x302623f8102980f 0x23fa605c2530b49 0x892606c2d7009e) (w 0x8d410e4c0f837e 0x303660682d09823 0xb5a609c1f71759 0x9441458c158196)))) (q (q (q (w 0x32e065828a982f 0x179260cc0fd0515 0x1b8250ec48b143a 0x113c2694c1b8692) (w 0x175c52685da983b 0x307e16c871c949b 0x73c1ae8447107d 0xc343f384d5072e)) (q (w 0x2c3a0e7c0a10146 0x2e042b2435d83b6 0x155c2a987c69843 0x16c42778a2c9847) (w 0x30962a98214945b 0x175a613c2fb17d5 0x154c2914c298b32 0xdcc3ca452383ae))) (q (q (w 0x30b624c89449857 0x2512617c5cf0bd9 0x173c4fd4c3186e6 0xbec11f8c270ac6) (w 0x16e43e44c338a92 0x3c407386a2986b 0x92c2da827c81cf 0x1d2c4be8698986f)) (q (w 0x197424c88369873 0x4dc09e86b28cbb 0x30ee09986ba826f 0x39c34b80e90e61) (w 0x1ce4545872e81cf 0x5c40ba8680987b 0x1cf40dd87ca987f 0x154c0eb87de9883))))) (q (q (q (q (w 0x1f3c34486eb0fbf 0x4c00a81489887 0x311e04283b6988b 0x312e2ab8c498692) (w 0x23b2626c0f104fd 0x74c1094c4f83c6 0xa640b9830898a3 0x3d407c801698a7)) (q (w 0x1564042821698ab 0xb14106827e98af 0x1b425d4c598bee 0x17da036c15d02b2) (w 0x31763d98c5b8aae 0x198248cc3f51231 0x99c12785930c3e 0x16d42dd87aa849f))) (q (q (w 0x134c2c68a9a8c3f 0x2ef43714c5f8bca 0xd9c053803c98c3 0xd241b987c6814f) (w 0x1e6a631c3b50766 0x1b9a632c5590aa6 0xc52633c6a902e6 0xa0c10e4c69846e)) (q (w 0xce44e14c6b85a2 0x161a636c329064e 0x15541da4c6f84a6 0x14ec54b4c718692) (w 0x1cc40738c3698e7 0x8040fd80b6986f 0x31de45a86c498eb 0x12843184c79831e)))) (q (q (q (w 0x31f644b85f698f7 0xc2263fc2e70c01 0x18ca640c2a105b6 0x2b1a250c4a50942) (w 0x16343784c838826 0x25ee22e897a8de3 0xc22252c4a518f5 0x11643184c7b90a2)) (q (w 0x30360f38c0c990b 0x1e9a643c13f105d 0x3dc0934c898b72 0x32360f582209917) (w 0x1b8a647c0910441 0x24c4a74c91827a 0xc242e184d29927 0x325616f89b48b87))) (q (q (w 0x176264bc227140d 0x18345324c9988fe 0x1b8c64a875e8c1b 0x131c63e4a6583a6) (w 0x32761f585649937 0x1592532ca650e91 0x178c63e853511b6 0xb7c3ba8a07044e)) (q (w 0xdbc55d4c9f82f6 0x9d464d87a29577 0x1d7c42882df0dc6 0x207c26387a29937) (w 0xdf4298481f912e 0x166c54f4ca18a7a 0x328455185d90bb6 0x207c14982990d46))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c2fb8775112e 0x1d7c3988c9b0f52 0x24ea40fc7311912 0x1cc43af87ab0496) (w 0x207e40f8c9b8dc6 0x1e8a651c54f0f4d 0x327e3d385b9193e 0x14d4652c92115f1)) (q (w 0x283c2c68c9f0bc6 0x1cc43ba83210b0a 0x1b8c28b875f05be 0x1d245328c9b103e) (w 0x299613b82c2903f 0x100264dca090dc5 0xb0a64fc58b141e 0xef45144ca7825e))) (q (q (w 0x1e8c11c84970bf6 0x17ee09e8897098e 0x1b8a654c35907f5 0x17ee40f87490bf6) (w 0xf34655ca3d04e1 0x13545cc845f08b6 0x64433f86a312fe 0x8e424b8315032a)) (q (w 0x225c2a784c70f46 0x2e663d287730f4e 0xb6417186c50ad6 0x17ee40f87490bf6) (w 0xd662048359158d 0x1cc2656c0270389 0x32c62fb8caf9912 0x27a50ac1911429)))) (q (q (q (w 0x17ec65840338066 0x17ee47f8314813f 0x21da658c2311429 0x1b146588c370526) (w 0x1b8c64d82d905c6 0x1d243d587310496 0x27e40f809f186f 0x5d43628cb10d45)) (q (w 0x22c0e24cb382de 0x5ac0f8867f043a 0xc5450a85fb0d8a 0xbe436245fb82ce) (w 0xc542fd86a302d2 0x27c37181670472 0x914504409f903e 0x1d243af82df013e))) (q (q (w 0x32cc5cc45fb8dc6 0x8dc5fe481f8dc6 0x282416c881e9733 0x15ac3718bbf0d8a) (w 0x207c64485f6903f 0x1d2404f82450e62 0x207e2fd8c370bf6 0x66442782d91411)) (q (w 0x17ec04f82450e92 0x17ee40f87a30dc6 0x1d242fd8bbf0d89 0x27e371809f048a) (w 0x15242f88a6b14b1 0xbfc40fc7750bf7 0x27c3d782351413 0x30de22c863297fb))))) (q (q (q (q (w 0x1592644ca9b09a5 0x2a8c29d88f50746 0x166443c85d90642 0xc243ba829310a2) (w 0x1b1416e809f0f5e 0x2ff411a875f0e92 0x32d62cc89fa90f3 0x27c6398822713e1)) (q (w 0x207c04f82ff0f5d 0x21e435189f10f5e 0x314a40fc09f0ebe 0x1a8c40f86c505ba) (w 0x1d7c398874910f2 0x10342cb481f8dc6 0x27c2a487ae8b2f 0x21e604f87af0be2))) (q (q (w 0x1cc43d5824b18c1 0x2ef24f8c75f05ba 0x1d7c5fe86c505ba 0x207c3d5824b0dc6) (w 0x1d7a5dec7490e62 0x166452d4c6198f6 0x1b144f88c6114b7 0x1d2404f87af17fa)) (q (w 0x31c100816093e3 0x15f45cf8b2301a2 0x1b1412d85ef0be2 0x2ef44f882d905ba) (w 0x1d7c04f87af0e92 0x92c40f87aa84b7 0x207e3988749048a 0x118a4f8c51316d9)))) (q (q (q (w 0x1eac24584d307e6 0x12040d8863f10d2 0xa4c428829b052e 0x42c39886fd0f4a) (w 0xfce3af813d06a6 0x764117837307a1 0x184430d81b10c7a 0x11c20483890c62)) (q (w 0x251424584d309aa 0x4f41f9830d058e 0x296425a83530f46 0x326c16e82db0d8a) (w 0x1dd437e87a50ee6 0x1244371875f040a 0x134c2048a38808f 0xc341c4848b04f6))) (q (q (w 0x4f44a284d515e2 0x296425a83530f46 0x1dd437e87a50ee6 0x1b120ecc2990922) (w 0xa640ec827b91de 0x96c02386a301ce 0x1ebc3988749103e 0x11e371875f013e)) (q (w 0x5dc33f82331411 0x27c3d7816d0d8a 0x11e3af86e3008e 0x17ba0ecc3e709d5) (w 0x2994184425b8b32 0x12442a489e086a7 0xfce56d86c487cf 0x11c43c82fb0f5d)))))) (q (q (q (q (q (w 0x32cc1f3461b813e 0x1ebc023861b0472 0xf9e37187a3013e 0x8e41f384dd10bd) (w 0x11c04f87af0c36 0x27e2dc8c5a808f 0x1c5c1f3c7310f4e 0x148e1b985228c37)) (q (w 0xd02023c0470c35 0x18fe2b288ab074a 0x1c5c40fc5570f4d 0x74c29f853090bf) (w 0xb8c09888ba90f3 0x6e40da82469413 0xfac51741b583aa 0x8fc5174a398cfe))) (q (q (w 0x2db6042821894cb 0x1b8a5dec3b90ac9 0x167c46d4bfd82f6 0x15d42cb857898c3) (w 0x18043098661035e 0x6be14b82950bfe 0x17f22cbcc5b0f4d 0x96203ec08100fa)) (q (w 0x16742f7408181aa 0x31ee29d85648c27 0x18fa64dc0e70dc5 0xc844ea463f883e) (w 0x125c09e8a1c9967 0x5ec24b85c2996f 0x1ebc16f87a30dc6 0x32da65cc7ad0e92)))) (q (q (q (w 0xd6265dc13d028e 0x17942f38aeb071a 0x251424584d309aa 0xb7c3b98497027a) (w 0x32e42de87490f5e 0xd663d1817b0ad6 0x88429883c514e5 0x8d429f81df0aca)) (q (w 0x32e60ef853094e7 0x32f6308864308c5 0x14c21acc3590dc5 0x2a7a65fc1ef03f6) (w 0x2a7e2b285670a96 0x2a7c44dc3e31135 0xf241e38c829983 0x13542698aeb0bca))) (q (q (w 0x74c55d88e49907 0xb7c3d18497192a 0x27e2472c7490f5e 0x23943d487a7114a) (w 0x17da1acc6e306b2 0x1ac05b48e5914a 0x330e47287a69577 0x2f021acc3590ebd)) (q (w 0x29c41864cc5914a 0x2dfe5d68b7e94e3 0x1594663ca6b1701 0x332e48183589993) (w 0x29ac2e78b9504f5 0xa4c11a85490ac6 0xfca13dc7490eea 0x29ac1e28b8105fe))))) (q (q (q (q (w 0x14ec11a83f398f6 0x9542004ccd8eea 0x161443485830842 0x15244ba4ccf8b32) (w 0x2ebc27781b30a16 0xc8466787ab114a 0x1ea402387a70a9e 0x332c13d8ccd046a)) (q (w 0x9ee1ac875f0f46 0x2962665c5a90f55 0x21a4614825b06d2 0x334652c84bc999b) (w 0x165c13dc27b0e2d 0x6cc62845978ffe 0x297652e853898a3 0x414292838d0a71))) (q (q (w 0x334e49e87aa8a73 0x2dda66ac9370be1 0x1e9c472853b1202 0x239411383f291cb) (w 0x1e9c2ab87750a76 0xe340db8a5c87e7 0x13bc08285250426 0xb6416d8cb50f56)) (q (w 0x177437e87a50616 0x6de3a481d70aae 0x33140238a75199d 0x1eac27785388427) (w 0xb6c3008cb50cb2 0x6dc114821305b2 0xfcc3d4832103ae 0x1bf43d287a70aae)))) (q (q (q (w 0x165c3d185dd0e92 0x2ff41ac875f04f6 0x21a20dbc75f0f46 0x131c0db4213888a) (w 0xd663ff8c7d04f7 0x131c44b8a730f25 0x288c298438d836e 0x2c141138a3887e7)) (q (w 0x1d243d781b7140e 0xe361c687170ebe 0x123c1618261131d 0x15ac5038309039a) (w 0xb7c02382730f4a 0x15441b98cc30e92 0x6dc2638c910f26 0x1ea43af87490f5e))) (q (q (w 0xc844f1438d871a 0x14e63ff8c7c8a4b 0x27942928513156d 0x14963ba859913d2) (w 0x20b22cbc0530705 0x19662f5884109b2 0x152432c859f1949 0xd641c681b70eea)) (q (w 0x85c0d98bae91cb 0x15942b082270b9e 0x149432c859f1242 0xd6440f80470eea) (w 0x239438b8085071a 0x6dc37184c70f26 0x14521acc38d0a92 0x14f4486438d8476))))))) (q (q (q (q (q (q (w 0x145440487a88a2b 0x11f41c68717010a 0x1e4c3ba847f128e 0x5cc351874904f6) (w 0x1b8c0bb867f07d6 0x9ee0db83590ebe 0x90423ec8df14d5 0x124425784b30682)) (q (w 0x19fc1f5827b09d6 0x1b8c0b681770d8a 0xd640b381b70eea 0x1d7c3a487af05be) (w 0x1ea4291871684f7 0x22ac4a3853d071a 0x14d43a4877508fe 0xe360db83eb0aca))) (q (q (w 0x12bc259847d0681 0xfac1c684eb0922 0x5cc362867f0d46 0x1b8c3c9816d02ee) (w 0xb7c13d8227098e 0x59c3a487750f5e 0x9ee3af81b706b2 0xfac2758a51128d)) (q (w 0x1b1433f86a3096a 0x1b8c0b6817702e6 0x6dc3af877504f6 0x1b8a0dbc35902ce) (w 0xd66362827b82da 0xc221c6cb09036d 0x1db439f847d8536 0x1f3c2a8879c8967)))) (q (q (q (w 0x16b42d987d48a2b 0x196624b87d88a4b 0x88238bc0210251 0x91446948ab83b6) (w 0x1bbc14d88d393ba 0x23964bf876d0e7e 0x20ca4c7c97f0fb1 0x4fc265809312fe)) (q (w 0x10b44c788e50282 0xb641ae48e59002 0x198c2b285350bce 0x22841de8093092e) (w 0xa5c0d849e38996 0x73a4f2c309052a 0x27941738601045e 0x129626a84a1094a))) (q (q (w 0x239422789e30fb1 0x6940b3842d1156 0x278e11688ea9157 0x263c4bf876d0e7e) (w 0xa5414b883e93cb 0x27a6252830d079a 0x1f64376822d00ee 0x1e2c3e187070ed6)) (q (w 0x113c226844710aa 0x10b4455845313ca 0x23ac39f48ab82ce 0x25fc51cc76d1447) (w 0x122a4c7c98f044e 0x18cc31480090272 0x1d424b84d5079a 0x1f6437689e900e6))))) (q (q (q (q (w 0x1e2c3e187070ed6 0x113c226844710aa 0x10b44558227131e 0x6fc5bf400982ce) (w 0x5045fc4073801e 0x15e2455c1e700eb 0x2fc00d85f70a0a 0x18741fa865f0a82)) (q (w 0x124c42e857b0c56 0xe3c2b3850f0b96 0x135c1e283cb079e 0x1f1442187d909a6) (w 0xaf4216897f0f1e 0x14160f38a80817f 0x7ec2fb8bd51845 0x7bc5fc454183de))) (q (q (w 0x114c5ff85408af3 0x18760a085788a83 0x25fc42185411066 0x2fc11a88a9085a) (w 0x1cc4558662817f 0x154c02286388a83 0xfd42fb84890916 0x159429a82710b66)) (q (w 0x125c26a83c5079a 0x113421684cb075a 0x113c3e1878b088e 0x113c2a08453008b) (w 0x18e61fa89b88a83 0x29465ff87d50af2 0x125c528861d0cc5 0x15062a0861d9152)))) (q (q (q (w 0x22a405f844f0fb2 0x260b381a50012 0x172418485df09a5 0x294645884d28bbf) (w 0x59c339829b0bbd 0x113c2d686770d1a 0x29ce0b3897e94bb 0x1a343458a81889e)) (q (w 0x313437640098012 0x88c0d985df0e7a 0x263c4f2845311ca 0x6c24c7c8010526) (w 0xf34117863115d6 0x129624b84a513d2 0x27a611181b31899 0x1e2c2524b7f8526))) (q (q (w 0x31f638384a58f86 0x22b2648c29311a9 0x1c4648807716fe 0x111c42a86ed18fa) (w 0x10b44c7844f089a 0x23944f448ad9002 0x113c64889e50e4a 0x22b43ec873f0dde)) (q (w 0x25fa392c8010526 0x1db43b588ad889e 0x59c0d2872511cb 0x297434547258012) (w 0x114a392c725131f 0xbcc63549e98fc2 0x27a414988d503b6 0x27a60d2829302ce)))))) (q (q (q (q (q (w 0x6fc11280930995 0x219e17981db10ce 0x29765fc81f302c1 0x27a44724b7f85e6) (w 0x26004872502ce 0x2434688ad0d15 0x2f0c35c400982ce 0x20042ef844f0536)) (q (w 0xf144a44725889e 0x1cfc14d894989ae 0x1c96400844f0e4a 0x28a24f4c08f0995) (w 0x12a40b384d5078a 0xba43ec818f0da2 0x63c39286d10fb2 0x20fa648c1670012))) (q (q (w 0x233c6484ca58726 0x1c9436887d905d2 0x1c960b38009031e 0x1dac35e844f1301) (w 0x59c39288cf8eda 0x2942392c009031e 0x21c5734981889e 0x1b4433182e903ce)) (q (w 0x22a43f989810fb2 0x23060d988c095cf 0xb52648c28905ae 0x333e0ff8cc583ea) (w 0x2b9c2298c5b0f95 0x2b9e0b3818f1302 0x149466bc2531185 0x94c50e4ae795ce)))) (q (q (q (w 0x28ec3ea4cd9825e 0x12a41748ae719b2 0x26043ec86d10dda 0x1c94467818f02ce) (w 0x1c96004818f02ce 0x113c2d682930bbd 0x25243b645df919e 0xa4c2d6844f0bbe)) (q (w 0x1f6445a86d08bbf 0x1c9414985df0ed6 0x260b38009031e 0x10b442d88d30dc9) (w 0x233e04982228e4b 0xc340d98453044e 0x20dc2658c4d13c6 0x21643928141027e))) (q (q (w 0x1ee4216885b0e66 0xb4a392c7610dca 0xe5422448d385e6 0x2d4a1cacae90bc6) (w 0x94c224c7b70b1e 0x10b442d88d3048a 0x91422449498f72 0x112607b828b17fe)) (q (w 0xa4c43387e10e31 0x4fc41b844915cf 0x59c39289490282 0x1ee43b0842d10b6) (w 0x2434087bb0ef2 0x252642c88b48893 0x1b1a224c4490349 0x25263dd87611292))))) (q (q (q (q (w 0x1712574c8af0bed 0x89c29a839512ea 0xc2c2f285e3054a 0x94c3db858f116a) (w 0x1bfc3d888c3072b 0x1d8436382e90eee 0x28743db4cd98f76 0x1eec458871d19b7)) (q (w 0x1bfc3d88395025e 0x1eec36382e90eee 0x11240c7894919b2 0x2442d87610f72) (w 0x10ea004c167085a 0x317a1cac31b063e 0xe4451e443b892e 0x336661185f68893))) (q (q (w 0x10ee00481670875 0x78c66eccd908a5 0xb54670c1db19bf 0x25fa21dc43b05b2) (w 0x28d42294ce3888a 0x114a672c227045a 0x76c673c1e31846 0x114a674c5f705a2)) (q (w 0x6cc113820b043a 0x13541c885e099d7 0x113422384a10c66 0x178427e883e99db) (w 0xe242268447158e 0x125c4ad84d309aa 0x15ac0d481c9052a 0x91412e828104fa)))) (q (q (q (w 0xe5409f85bd19d2 0xc32674c0f1025e 0x28f2117c297045e 0x111c27e8cef8a36) (w 0x13542f08389089a 0x33c624b895b09a6 0x33a60a9816719d1 0x122c2f083f119dd)) (q (w 0x17dc1e683cf12b6 0x1634679c49709aa 0x1cac3398ce30bb2 0x10ec0978ce90e6a) (w 0x10ee004818f02ce 0x2d64671c55708a5 0x1ba2674c6df0dce 0x76c0f184530aa6))) (q (q (w 0x4fc2fb8ce919eb 0x33de2a9845299d3 0x17dc1798cf505a9 0xc3221dc43b19d2) (w 0x212c0078ce999ca 0x91416689dd0ce6 0xfd45638cf099f3 0xf34245839515d6)) (q (w 0x111c22680f109aa 0x154c39c4cf1892e 0x33ee0ed81e308a6 0xc3410581db08a5) (w 0xb442fb8cfb189a 0x50409f815319f2 0x234452e4cf982ce 0x33a267cc16719f2)))))))) (q (q (q (q (q (q (q (w 0x1b7c09f85f719ea 0x33e433682f314ba 0x59c21d8293022e 0x10bc245443b831e) (w 0x16dc39b4a5d89a6 0x10ee21d8ce98b76 0xd2a307c60f05d5 0x183c185434b8c6e)) (q (w 0xb344ee8ce5052a 0x1c243e282bd048a 0x1cfc117800f0b76 0x114c2a987d28c6f) (w 0x33962fb81db03c6 0x1cfc2dd863705a2 0x50409f81531066 0x63c346814b02ce))) (q (q (w 0x33ac18546378dde 0xb642fb8ceb8502 0x91407885bb05aa 0x1bbc2dd816719ca) (w 0x10ec31b873f11a6 0x1f045638cf28877 0xfc41fa844d079a 0x122c26984d5063a)) (q (w 0x16f462f82e712b6 0x4bc1588637892e 0x16cc3e44ac784a6 0x94c5638cf98b6e) (w 0x111438b828e958f 0x2b1c3338a7301ee 0x2b1e15888a902ce 0x163449c8cf919e5)))) (q (q (q (w 0x199c18c86470c4e 0x45407b80cf0bb2 0x544563828b0512 0x63c0b3812f0282) (w 0x308a18cc2b11152 0x339c5fc464783c6 0x22842294ac78fe6 0x2dfa673c227045a)) (q (w 0x46615885d90232 0x2dfa679c4970bc9 0x234c08c8c0b01ba 0x10ec004831919fb) (w 0x33fe62d87cc8633 0x2ffc3f98cf908a6 0xac445481411066 0x2421d831919fa))) (q (q (w 0x4a42cd89f68633 0x1514298443b8bb2 0x16ec2d9873a8a8b 0x3406068814299fb) (w 0x2bc1a0890f0755 0x10ec2c6859b0076 0x59c4d080130bb2 0x34161748c5e9a07)) (q (w 0x4244588d0304b9 0x34040058057009a 0xc640d2842d01a2 0x22c462f4d018012) (w 0x3302681c2d105b2 0x161c2cd801503de 0x342643d86ce9a0f 0x34c6838c5f05d2))))) (q (q (q (q (w 0x15409788b10286 0x240b38d011a06 0xf42680c319034a 0xe2431ec6110c7a) (w 0x1f143c7848d1a07 0x9ac0e68ca49a0f 0x5341858309029e 0x4bc683426b85b2)) (q (w 0xeb42268447013a 0x22c426584d509a6 0x7dc6604ca5885a 0x3292686c2d11a17) (w 0xc640d281671a02 0x340645a86b8994b 0x9c40e3851b0c19 0x31341ca86b50bee))) (q (q (w 0x11344ad83890b76 0xc2426986c905ce 0x3c426a88b5061a 0x22c443d88b11a02) (w 0x1f32687c12f0b7a 0xb440ed84530376 0x914626830905b2 0x343c39f85bb13ba)) (q (w 0x240b38ca50526 0x1fec5814ca58632 0x153c22986e9011e 0x132c2fb86e70aae) (w 0x1b5c2dd82bd085a 0x1fee18c81a5194a 0x178427e860119d9 0x134c22285d90b1a)))) (q (q (q (w 0x33b616c8c5e994b 0x33dc3664d0f85aa 0x343c2fb81e303b6 0x343e4588d050b76) (w 0x2418c87fb02ce 0x1ae42548d049a23 0x240b38d111a27 0x16ec4ee4d118632)) (q (w 0x340468bc2451a2b 0x59c68882931186 0x1b9a680c7fb0632 0x23c5b34d118aae) (w 0x6946888453110a 0x1fec18c85bb0bee 0x2d7c339408f9a02 0x340404786d69a33))) (q (q (w 0xb542dd8ce4811f 0x11346834ce585b2 0x53424584d3081e 0x103e1d6813309aa) (w 0x1e842fb85550f99 0x69404e8ce5081e 0x1bbc2dd86d302ce 0x1fec047873f1162)) (q (w 0x22c426a408f8632 0x1fee33885d8881f 0xb6417487f91a11 0x22c40a1805518be) (w 0x339615888a9025e 0x11143fd4d0182ce 0x1b3c2d983f512fe 0xba4169824504a6)))))) (q (q (q (q (q (w 0x30123fdc2b105b2 0xce42148017006e 0xac445485d91816 0x22c43fd8c5e980b) (w 0x1fee68082b102ce 0x340604381e71605 0x18e612986390fad 0xb4407b80551065)) (q (w 0x3302683c8a90516 0x22c431c4d098482 0x101c226826a8c73 0x343445884d509a6) (w 0x3dc16588330026 0x22a40b3828b1a0e 0x1c243e2878f0562 0x1fec0d2812f0da6))) (q (q (w 0x1b4a135c7fb0c72 0x1bbc165c8b113da 0x1fec1358cd70fae 0x23e0048319011e) (w 0x1d9a135c1e30a89 0x14d428d8565197e 0xf141e783f504e2 0x122c269836f0712)) (q (w 0x125c2fb848d09aa 0x1d643b185bd025e 0x154c0f187668633 0x211c0ed84530bee) (w 0x19dc18c82d5085a 0x1db4676842d108e 0x1fee14989dc8c73 0x18e421688470e52)))) (q (q (q (w 0x1db424b86db048a 0x211c33b831911a6 0x59c0c7876d085a 0x9c231cc1a50633) (w 0xe2422689dd99de 0x123426983f107ea 0x4cc2fb84d51492 0x59c25487590ec6)) (q (w 0x1b6c3b686bd0b7a 0x2421688470632 0x19c408c4319811e 0x1da443a83f51372) (w 0x466216824504a6 0x3dc41a814116fd 0xac4454828b021e 0x1db424b8118821f))) (q (q (w 0xc6400481a5021e 0x27b43b4410f811e 0x1af425486db04a6 0x317a08cc76d031e) (w 0x3dc41a80551806 0x59c08c828b1186 0x1af425482b11152 0xc64087876d031e)) (q (w 0x1eca047c009011e 0x46638c810f8aae 0x6cc08c80930449 0x17dc41b84cb0502) (w 0x10b40a0813f059a 0x91437280f10b76 0x46608c85f68633 0x2a0c45743898b76))))) (q (q (q (q (w 0x22ac18585f705b2 0x24c5b3467199ce 0x95c33888370712 0x3172049c5bb02ce) (w 0xb6467543898b76 0x76c07885bb161e 0x25cc122873304ba 0x132c049838908a6)) (q (w 0x1b943408167085a 0x24e39983190e66 0xc663da854f0f65 0x19c6087845303d2) (w 0x54c38cc5f705a2 0x1d840d2809311a6 0x24e04787330b76 0x287452483f50f6d))) (q (q (w 0x179c28d87b482a7 0x17dc67581e9091a 0xba42dd88b1113e 0x114c07887bb0d8e) (w 0x54a455c1670712 0x1b1c3dd88b1113e 0x1b1c17488ab048a 0x24c0c786e50f76)) (q (w 0x24e04787610e66 0x94c3db85b318b9 0x50407b883682a7 0x22ae45488d30516) (w 0x1fcc41b886f00e9 0x23c455815308a6 0x24c00482b11152 0x340441b48ab834a)))) (q (q (q (w 0x22a40a984530fe6 0x22c42f249b98562 0xa2c08a85d90b1a 0x1b1c17482b11372) (w 0x26e63dd8761031e 0x24c004808f1156 0x23e1598b308013 0x1f64269823f0089)) (q (w 0x22c4269844f0d16 0x22ae42a84d28127 0x1f62049c09308a5 0x246c5f149ed983a) (w 0x24c455824501e2 0x6440b3842d1162 0x24e04788010336 0x246e37685a31839))) (q (q (w 0x6440b3808f0126 0x24c159886a8127 0x2d9e22787ca8127 0x22c42fb84d30aae) (w 0x27725bfc4531002 0x29241e6895b07ea 0x1f0c368868b0266 0x134c227844d088e)) (q (w 0x3c42fb839509aa 0x59c21688ab02ce 0x22c44f688b11002 0x59c049891b02ce) (w 0x249a049c19b0322 0x1e62455cab903de 0x27762ac891b8aae 0x2cc2165c2cb0fad))))))) (q (q (q (q (q (q (w 0x2404989ed855a 0x2ae465f88ae8127 0x17dc246836f17c6 0x1ccc2dd88b1113e) (w 0x9143fd8c038dca 0x1fee39985bb0dca 0x240c880931805 0x76c0f18ae89807)) (q (w 0x300c187871895d3 0x64439985bb0ff6 0x2d4a187c0090126 0x2e4c3dc858f0b66) (w 0x94c3db87bb048a 0x24c18782ad10d6 0x308c10a40098012 0x78c2298077045a))) (q (q (w 0x3382049c1d303b6 0x18e404986730b76 0x6940ab815505aa 0x31f43b540938012) (w 0x113c226844710aa 0x76c229807713ca 0x55416a8093085a 0x59c0d2800902ae)) (q (w 0x18e660e876a861f 0x1c66078829b04f9 0x20043b6873f0fb2 0x263c1228093061e) (w 0x63c25f40938126 0x24e0048093061f 0x55416a8cf50bed 0xc3c2dd81a502ae)))) (q (q (q (w 0x24e04986d70012 0xb4a187cc1d0dd9 0x12fc3fdc15702aa 0x24e0048093131f) (w 0x32224f2c4251815 0x279424881670562 0x2fa601c0090126 0x15043454c7d889e)) (q (w 0x63c5398541889e 0x1f62539c1670126 0x29cc63ec68d18fa 0x29ce0c7809302ce) (w 0x1f4403b822d1849 0x1a2c43381e308a6 0x30740e9842d0f1a 0xb540c7849102ce))) (q (q (w 0x29cc004815502ae 0x18e404982511806 0x300c004849102ce 0x244c78009097e) (w 0x59c601830e8127 0x263c00480930922 0x64425f40938012 0x24e0048093061f)) (q (w 0x55c0aa8ae905a9 0x18e600480930b76 0x18e631c84bf0011 0xb5422981bf10dd) (w 0x55c0aa8153051e 0x26e42ec81a5022a 0x1ccc12889e50562 0x45600480930c72))))) (q (q (q (q (w 0x2524392818f0d01 0x1ed231cc09302ce 0x2b1c28c88371506 0x216c2f085f70aea) (w 0x2b9c3dc858f085a 0x55c0c781550d02 0x1de42488167085a 0x9443db84bf0ec2)) (q (w 0x91408a863904a6 0x263c00480930f76 0x26004830f0012 0x175c20f83690905) (w 0x76c58140938bb2 0xc3e1b28ba6822b 0x163e46b8ad90d2d 0x18e646b89090d35))) (q (q (w 0x10b407380eb0d21 0x219e63285f68e4b 0x96c12e486f88a6 0x235e17b813f02aa) (w 0x1f3a484c1e319b1 0x263e40d81e30b32 0x7ec4dcc98b0169 0x2240268491023a)) (q (w 0x50c12d886916ee 0x34446b825d034a 0x279600481670592 0xb52539c1f50be1) (w 0x2417a89e519be 0xd4256ccce9088a 0x4c0448aa307aa 0x69431184810016)))) (q (q (q (w 0x34446b89e50286 0xb3600482cd0592 0x33524f2c59913a9 0x2cac5bb4ae783ea) (w 0x2b9c16a4ae984b6 0x2417a800902ce 0x1cca166cad9059a 0xbd457443898712)) (q (w 0x114c166838895b3 0x1fec53982d0859b 0xb42574c2f715cf 0x242617a84531212) (w 0x166417a881b05a1 0x24166890919fa 0x13542bc8ac0859b 0x1a5424881550bd2))) (q (q (w 0xac42ec82f702ce 0x24265a986ea8af3 0x114c0a984450af1 0x1a522bcc2cd0012) (w 0x2cae2698b038922 0x114c0a982f702ce 0x54e16680090af2 0xb362ec858d1211)) (q (w 0x2417b815315cd 0x150c311853082a7 0x15242b2457983c6 0xf745d3c2411213) (w 0x54e0a981a50012 0xd02601c2f510d9 0x167c2898a59143e 0x330260ec5d90bb6)))))) (q (q (q (q (q (w 0x9e410b4c25815a 0x155c47b4c898fc2 0x330614987e091ef 0x330a66fc8f70f4d) (w 0x126462f4ce184a6 0x29d436282e90f46 0x2b62673c6c505d2 0x17dc30f886908f2)) (q (w 0x2b662648731103e 0x207c67084c907cd 0x3386264815308a6 0x19fc116807719bd) (w 0x339c26486e3031e 0x337e264875f02ce 0x27cc4178ced10d9 0x337c39882b11152))) (q (q (w 0x114c0b387af092e 0x338426481530f46 0x17dc5bb861e99bf 0x1cc417a82d103ea) (w 0x187e2648453103e 0x22a44f98c03105d 0x338466f861f0562 0x1f2a0a9c4c902a6)) (q (w 0x187e2fb85570e32 0x17c40aa8cfb05a9 0xbdc2a987390a76 0x914229861f0bee) (w 0xf3c1a547199002 0x6e40dd83f1079a 0xa0421b843909ae 0x19dc394844f01e2)))) (q (q (q (w 0x1c643b187590ed6 0x91422983ad02ce 0x23f4269434b9002 0x278c33647198b92) (w 0x300e36b88fd8dda 0x59c0c7834b0db6 0xd2e22981530012 0x187e40082450c3d)) (q (w 0x337e15282a10361 0x187c670c8551569 0x113c4bb461f8992 0x187c3b586bd19cf) (w 0x1bb467386b28c3f 0x114c0b3834b0c3e 0x14ec3e8434b82a6 0x33ae2fb85530c3f))) (q (q (w 0x6a676c53b0d0d 0x19443158611063e 0x17140e884fb0c9e 0x124c1e785ef0b1a) (w 0x134c3f38491092a 0x113c2ab855319da 0x114c67585f70037 0x74617b8b570a4a)) (q (w 0x134c24888fb0aed 0x1da4308c44f07ea 0x1ba2327c5250ed6 0x1baa328c5530a76) (w 0x193c0e886ed0c22 0x14940b3818f05ee 0x18461c0853083a3 0x1b32327c2f516ad))))) (q (q (q (q (w 0x113c29d88fb92ee 0x154c327861f19d7 0x14942fb464f84a6 0x59c327825319df) (w 0x94c0e8800908a6 0x54c00482450696 0x113c47d41d1875a 0x193e2a98cea8697)) (q (w 0x193c50c829b1569 0xf742ab87cb089e 0x114c2ab876508a6 0x2ad61208c7a8c9f) (w 0x2fd2675c8010bed 0x7b43084cf585ea 0x340617a85788c23 0x1f4200dc01b0ca1))) (q (q (w 0x17da683c5531a02 0xbd455f4d0d94ba 0x297468385f69a37 0x1bb436884990266) (w 0x23ea683c45302ce 0x340422988fb8aa6 0x2ad268ec44f151a 0x34746834ab587ba)) (q (w 0x54c0e88ae902ce 0x82c2fb41d18012 0x1ccc42c8c4d061a 0x22ba574c76102ce) (w 0x94c5ab85f70a76 0x177415e883115ce 0x17dc68088ae9a0f 0x1b9442d8ae91a0e)))) (q (q (q (w 0x114c264800903a2 0x31e433f41d182a6 0x59c398885113c6 0x31e63d787ad0ebe) (w 0x15d42fb85191479 0x1eac5ee85a90bc2 0x1e943b9824504a6 0x2b3c16845198f5e)) (q (w 0x146440f85c305b2 0x135422c845d079a 0x125c116807709a6 0xba42e145198f5e) (w 0x19fc0c786c50aeb 0x1ebc24b8c790a32 0x31e63d6875f02ce 0x1d7c0b389e30cfd))) (q (q (w 0x2a3e1ee8a8e9a3b 0x1ea268fc5530f52 0x347c2fb4d21956a 0x1cc442888031a3a) (w 0x31e43d6875f02ce 0x54c0e887a30dc6 0x2b9a68ec4c908a6 0x207c49e87ab04a6)) (q (w 0x31e43d681a505ee 0x54c0e887a30dc6 0x2b9e68e84c908a6 0x347e26485531a41) (w 0x53c185805d170d 0xf14436808905b2 0x3dc07984d5105e 0x4cc24c81670222)))))))))) (w 0x1324371818f0d8a 0xbb 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,9298167922281287983191),(12,1188999232510689289),(13,23112637534517196755871640852505532949728380444704),(22,109413756493959),(25,24179697096512638378147847),(26,8265100726655300206736),(34,41210611564876286373579015477579218961),(35,117660227911766),(44,1062978719843991756),(46,281784874227060232943354207702393446645825),(47,16616688715103144019930474951534026758),(54,5111721881337825933207185560600721),(57,828762948562706567),(58,102815746990219),(62,122406174417886809864421391),(64,116010960470195),(71,136902151200921),(73,75264635291046463315312792),(75,113261375783055),(76,117659959230615),(79,6912663599),(83,114908562792582),(95,2810231486197280904762246968458401103623749649),(97,65289816507427531120648328),(101,828762948696760467),(103,116009685147786),(107,3394471143134332133395),(115,963870386016215063),(130,486447590205251631),(131,8929066404873044705419),(135,123152752181295),(138,102816082436238),(140,123156980220000),(154,9335174031210079281335),(155,10469466139),(162,12483526811),(163,98410317701146),(169,616561847047834636593772372121),(178,292187097941491954609080025119),(215,1382809557453466362643725646688045115176796194),(216,1819509228529057826),(218,2028404386284037923464322595741730),(219,117660630597718),(222,10847144912192706764806),(229,121510196502728),(231,9135466937891829281239810894720436752733215793166),(232,554659706595407413317702197335),(236,68010194893609404044935313),(265,1139547611231354969),(269,465521978879489530049099808910),(279,292764215100571665),(291,2028404386284037923460473700827142),(294,16979984414),(295,36272091640008663909163026),(301,1139547611231649980),(309,129206375235771),(312,20771621605574722358532351492748804162),(314,436884902009831455),(317,963817603619627037),(341,297135834677153679077911314456),(357,76171255868745400189640735),(358,616567287546028229015820976158),(359,6936818042713054355603),(391,616564566909531805778621612172),(396,128657893744736),(400,1917155),(409,14794739153262386675778),(421,70727916376600639638790176),(422,12027736550504451858438),(423,113263121064070),(424,62871780481844321750990982),(425,35967941480513217115717658),(428,963856087936147489),(430,103366643802259),(431,15839338695),(434,136903225057464),(445,12175328513094859710474),(449,113263389532298),(450,128656552321162),(452,1008906378532282415),(454,7896044221049846505558),(458,64877025058838),(460,2535600812171767983805587358212125),(472,58829241442374),(498,73148645694400096561938462),(499,117659958689839),(505,71335294092650179958792206),(509,282280555275775397087943393298),(512,117661972979858),(513,133055135768722),(514,133055269986450),(519,9298167905234562187296),(528,133605831155925),(541,5050921695457142097615672568889480),(548,32947139744648419097509954),(553,1425454),(563,977399330331181209),(566,1013429225385042039),(568,8265006086733238370336),(573,1121520016837673154),(574,544971293066715168),(592,123315045737123898500644930),(594,185587051221447132548140619073384823474506717842251790),(601,76169411005169252497326112),(607,138553499295900),(608,941363929933275150),(609,138553297805468),(632,116562259927174),(633,16980443344),(634,1982691),(635,1090000867430719627),(642,846779546028187787),(648,1621353597059530792),(650,1089999766509469807),(652,2810185207795359221198911067152149301948571665),(656,58830449401898),(657,486447588930183215),(658,136355683164247),(667,200118431989836),(668,136353804828758),(672,185596095010021515876628132090846514768539276278423584),(674,129206375235754),(697,921064870356481043704182374482),(698,37783396411922745173213213),(700,1139539910958997660),(701,168800160959828339726026707254448675684418),(711,1116992773347090489),(712,133055471313042),(713,13724918087124272185396),(714,119309226336310),(715,113263389532303),(720,1117027414004564156),(721,138548934877277),(737,37783396411922745173442592),(751,5111781296414971834888599043235872),(764,14351864145614343323654),(765,1139517370970538141),(766,14942159955973048975366),(767,1747451634491129890),(768,1842027226665910306),(769,3252489),(771,3350797),(773,1769969632627982370),(774,32947139744644019104579618),(775,307039355139028688265290203164),(776,1062978718568767627),(777,1139544311153205436),(778,846779546028261515),(780,262473513392659556898819031050),(781,117659959410774),(782,337591182422388934791243028955211733147735),(783,1139547061072363626),(784,74957828291419568188227608),(785,914334090999971996),(787,124804368777350),(788,247614305056154502556540813318),(789,3187015),(790,14647165200672710262850),(791,3219829),(792,14942313105852063088706),(793,15052993570294320398402),(794,3318097),(795,338961450332400091063295891071397800394769),(796,1116998270905163831),(798,247613398288011824690650169360),(799,995414828620726448),(800,129758144512187),(803,102815813722159),(805,80273610948638),(806,80273610948710),(807,2821381862119778462601391690276886006708494368),(808,1139541005302095902),(810,15772287121),(812,1135043453593067613),(813,1089951383434608754),(814,8264843986837359870045),(815,63227824889878),(817,1116972981198831736),(818,1053922586415644778),(819,657604719695413264),(824,1008909132344713312),(829,436897547668414481),(842,16980345020),(859,16644751470),(888,133605830336563),(902,1094478076094898330),(907,65288783413194361027068039),(908,626454483856567850596129243168),(909,129207784562893),(910,563016481593065532),(911,16980344989),(913,9335151509363047932098),(914,819738700904062999),(958,481941790816600143),(1005,121510599205058),(1006,4464607518978239905862),(1007,3947868970543292342289),(1008,292764765259038737),(1009,1117015863091576921),(1010,292766414593564689),(1011,436897547735801887),(1012,8965991418767879520390),(1013,15839617219),(1014,100615380738099),(1015,119311240405195),(1016,1058448728514674830),(1017,828762948495417479),(1018,114905475383328),(1019,9335147005213866090698),(1020,1094478076094898346),(1021,995398333932773533),(1022,828762948696744083),(1023,16644751479),(1024,136351656632407),(1025,136353804632183),(1026,12214804599),(1027,16644489335),(1028,481917598943272974),(1029,123154966519841),(1030,8965991420966902775942),(1031,34458075451054643992657938),(1032,109962371203209),(1033,13356089511),(1034,262466865186225991416331452422),(1035,1062978716488294539),(1036,15772016779),(1037,16980541611),(1038,562985691509096480),(1039,117655193960495),(1040,139103993397456),(1041,1121523864993988761),(1042,1139547611231568050),(1043,139103993348298),(1044,851266649557827642),(1045,106115221545120),(1046,136905573990601),(1047,963850593868234838),(1048,8264992611671437213754),(1049,1134987379708313724),(1050,864771402066083904),(1051,1008886590141939808),(1052,837749804301860922),(1053,106115557163168),(1054,12953518240),(1055,247613398103517356856889901090),(1056,1139534415615557826),(1057,1135043459901522039),(1058,1117005969500332110),(1059,963875885588340800),(1060,117659958960158),(1061,819735405792378934),(1062,96768768458891),(1063,106115489980576),(1064,9150548936445525671993),(1065,1135007169977966679),(1066,9150593984536427307062),(1067,1121530462063755417),(1068,9150593972441799458873),(1069,1117015867252465760),(1070,14315123807345938333762),(1071,117659422023766),(1072,1117010367815278650),(1073,136353804115998),(1074,136351656632350),(1075,128656685842479),(1076,1139547611231617208),(1077,106115422945458),(1078,103366643826827),(1079,128656686301302),(1080,1062978718233223343),(1081,1116998272918937664),(1082,1089988770453708864),(1083,106115490054319),(1084,15772237867),(1085,63228093325338),(1086,1139547611231748312),(1087,12953551008),(1088,16980123808),(1089,123708011634841),(1090,13825335326),(1091,133047752777811),(1092,128656685842462),(1093,1134992872366907451),(1094,837755299443515453),(1095,927847088032440384),(1096,130303940485286),(1097,13960077478),(1098,6493974576207536177288),(1099,117661569507414),(1100,927821796849270862),(1101,116562259886225),(1102,8634085096041432768608),(1103,1008892084880662555),(1104,932347939015483531),(1105,16644931760),(1106,133055269232743),(1107,85768752554011),(1108,842274297670213779),(1109,106115422945434),(1110,563016480385064992),(1111,1053965469784858720),(1112,138553498763357),(1113,15772238013),(1114,562985691307573277),(1115,563008781253206045),(1116,4464643554371254550553),(1117,517946946456313882),(1118,563013731270271005),(1119,563013731605815325),(1120,770207352883634190),(1121,12550815898),(1122,9150454358654328242328),(1123,136905037054153),(1124,1135043453391888414),(1125,102816283836477),(1126,4353683833213707083801),(1127,932341891634348167),(1128,103908211359776),(1129,102816283861146),(1130,97311141593120),(1131,626472922410575466881732550811),(1132,9150422825756194070571),(1133,116562259992770),(1134,4058747597217444741134),(1135,130300517253180),(1136,563013731270221853),(1137,129207784136843),(1138,76171477085526658552168480),(1139,8707872122370828664976),(1140,129207784038539),(1141,544971292731113504),(1142,139103993348266),(1143,292766415130460189),(1144,1103505068840812700),(1145,139102985822269),(1146,139104597401820),(1147,463901001410535438),(1148,4353683833214512390169),(1149,70727916331559694958452768),(1150,74958713771164452685873182),(1151,12685009038),(1152,103908211294240),(1153,16980574383),(1154,76473265800571344527228984),(1155,1049405241550372920),(1156,16980246704),(1157,995414828352340162),(1158,136355281240264),(1159,130300517449820),(1160,8707727987383154073664),(1161,136905037045961),(1162,9298280542512233455817),(1163,35667370430758769427669039),(1164,4353954082179986710583),(1165,113257147383855),(1166,824256600021844102),(1167,684627416971264024),(1168,123709286916290),(1169,1094477526070509718),(1170,1094477526070542490),(1171,106115422830746),(1172,134698563764284),(1173,1139539912905294018),(1174,1139547611231781084),(1175,68726724976669),(1176,133605831188693),(1177,436899747228549145),(1178,8154384215269987958920),(1179,121502545149984),(1180,1094498968359362743),(1181,562985691509047327),(1182,8121114734),(1183,270248416054075421),(1184,869298094524833945),(1185,9297978704020017471542),(1186,50582501416991),(1187,1013429226861772953),(1188,623996741465653901774352547872),(1189,62868607263499693699891225),(1190,481935742965375005),(1191,11745411214),(1192,1900752),(1193,544983389170819097),(1194,16644702408),(1195,4353868498392762802201),(1196,70427603630808318149271692),(1197,68725986902042),(1198,4464643543925894299718),(1199,7919493167),(1200,396364600662482975),(1201,8121073767),(1202,1099011914909311159),(1203,133604756594739),(1204,106115221422225),(1205,4353827965996116664345),(1206,4058720588815631785998),(1207,4058720588815631900689),(1208,517962341497954329),(1209,7382687799),(1210,15839133801),(1211,53332219789341),(1212,8966176068551893532811),(1213,544988886527975456),(1214,544988887400054809),(1215,68725987016736),(1216,76170591479694728719163424),(1217,7919689807),(1218,101167351095335),(1219,436884902009831449),(1220,4612122903329330626585),(1221,114905475416096),(1222,1121530463540412625),(1223,9335174000420062117994),(1224,50582501416989),(1225,8375353294700285845574),(1226,837771247530205330),(1227,68723436568605),(1228,436899747295928345),(1229,1121530462130856089),(1230,1121520015226929305),(1231,7382818903),(1232,119303521927200),(1233,101167352135854),(1234,50583038287903),(1235,1008927826794651804),(1236,517970587902730319),(1237,436899746758778909),(1238,53331280240666),(1239,2515308503280075497729613917339700),(1240,995358745406431261),(1241,950360688727310483),(1242,32989308600351),(1243,68725986967626),(1244,435798722628920782726720356384),(1245,68725986951200),(1246,7382818871),(1247,1121496923670519958),(1248,32438948806687),(1249,9298276039463033012434),(1250,129756130836625),(1251,436899747295649817),(1252,11678310537),(1253,129207449002173),(1254,1139543762403967177),(1255,15839396011),(1256,129758144364746),(1257,6912925775),(1258,1099011914909532372),(1259,4058644027621698166801),(1260,9335174018565091754189),(1261,106115490054193),(1262,13825335343),(1263,35667370430758769427931215),(1264,1062946275592994848),(1265,4464404830053214715921),(1266,9335174031210079502548),(1267,129757943038097),(1268,1008923976020402319),(1269,121502545084448),(1270,106115422937241),(1271,896276804355612686),(1272,9187491975185238081712),(1273,101167352135815),(1274,1121530462130938039),(1275,116560246309013),(1276,7919722599),(1277,16980541628),(1278,58830046773327),(1279,121509995192496),(1280,116010759078035),(1281,6936818042713121456274),(1282,14161502355),(1283,562985691509030944),(1284,4612203964823819771933),(1285,481930245407465503),(1286,1139547059126902984),(1287,133605831123122),(1288,7919722575),(1289,544988885588344857),(1290,106114684526745),(1291,563008782595252253),(1292,1062963865631260704),(1293,8121073719),(1294,8965919329282165276698),(1295,139102986543292),(1296,2312442302471295245170064052396050),(1297,76169041809077346893168672),(1298,68727194738717),(1299,7718420535),(1300,936845487905669180),(1301,53331817357341),(1302,4243233079294843084879),(1303,15772287152),(1304,806209212270927954),(1305,128656552321179),(1306,7158129430352400441490),(1307,12953542816),(1308,76169411005169252497227808),(1309,563013181178634269),(1310,32947139744648418761965634),(1311,136902151168160),(1312,9335174031759432679633),(1313,7718420567),(1314,15772483760),(1315,136903694680181),(1316,68724979916829),(1317,1062978719844114637),(1318,1135044011537268920),(1319,139103993299101),(1320,9298167905234562252832),(1321,53332220059677),(1322,15839396029),(1323,15772434619),(1324,1139532215182966941),(1325,139104933011676),(1326,4390761989290101833754),(1327,66528171876431),(1328,563016481593196636),(1329,106115489857681),(1330,15772287169),(1331,963855542610223238),(1332,9187451427390327849020),(1333,15839338672),(1334,127557309046929),(1335,1139544311555875029),(1336,1000292125438272181959240466464),(1337,139102986404011),(1338,101709188136992),(1339,15839592529),(1340,15034138703),(1341,9298086833846011830353),(1342,139103993274569),(1343,139103993299131),(1344,725148267604353111),(1345,1058449279075721355),(1346,129205234262170),(1347,129205569806490),(1348,1094477526137757862),(1349,495454788252196878),(1350,8121073751),(1351,76473228992664780610666528),(1352,297140974715023048830643142690),(1353,7718420583),(1354,1121502422705299632),(1355,129756332302481),(1356,8929061901822569136274),(1357,136905573728345),(1358,1008927826257715356),(1359,1121512869408030896),(1360,1121515618656944322),(1361,1121515617918664857),(1362,1121502421899804825),(1363,8671014673466326098114),(1364,139103993299146),(1365,1121523865061171353),(1366,8929070911221921112234),(1367,1089974476467519658),(1368,842273746773524627),(1369,702630265306365982),(1370,139103993192593),(1371,9335110974767915237570),(1372,106115422945456),(1373,7674638256169058181262),(1374,1094477526137757870),(1375,1094503914685292727),(1376,15839133777),(1377,139104597401788),(1378,1139516821147631786),(1379,463045192032649976546166104175),(1380,121510599155912),(1381,1121529913046393045),(1382,6973711533054597242934),(1383,770176012641493006),(1384,15839396033),(1385,96218408689806),(1386,13960224928),(1387,33249039099609755305639950),(1388,344407132089130845449788844657636570480687),(1389,53331682918429),(1390,1058448728716075162),(1391,563016480384614425),(1392,436896997979717657),(1393,4058639506978097152031),(1394,20106601917394486769792070005832351778),(1395,554659706595407413317702197392),(1396,41210611604507597184954543514593910815),(1397,563000535318700064),(1398,14942159955973921529862),(1399,1013431425616593053),(1400,292766414929133593),(1401,122105197422654854925770786),(1402,123617129618057371515781154),(1403,11745443982),(1404,15839396015),(1405,13960192176),(1406,1058470171071824010),(1407,123707272847414),(1408,1139540462862295197),(1409,16980082781),(1410,4611978784841914384401),(1411,119311374639250),(1412,106113610784913),(1413,8117414157133615882380),(1414,16980345009),(1415,103366643761299),(1416,1117014217583075528),(1417,990879889489084564),(1418,58830046748698),(1419,702614870398582801),(1420,752161614132011022),(1421,8117504253868194504717),(1422,16644931759),(1423,8265082710607321956496),(1424,873796744135131270),(1425,8966135548799832473746),(1426,67707557569739948162424879),(1427,15772434634),(1428,73146875099734884410867846),(1429,1139514066328027168),(1430,9335151502765642449052),(1431,8596714223584733315110),(1432,12953542840),(1433,35667554925223303713710118),(1434,481918149437308975),(1435,73146875099734884410867855),(1436,292766964282294289),(1437,129207784546474),(1438,113259361722383),(1439,9298167932721748885536),(1440,396364601467789343),(1441,8264843975289668640829),(1442,123158188392481),(1443,927827290380263451),(1444,15772434602),(1445,1099011915513610422),(1446,927847080649941007),(1447,7158183480145401471146),(1448,873801694353686703),(1449,531488535422361650),(1450,1139547061408850107),(1451,1139547061408858300),(1452,873794546387083410),(1453,1135043461848514738),(1454,869298644347969711),(1455,436899746691678225),(1456,130304678707370),(1457,963875878675734592),(1458,1139543759182545066),(1459,1116948789191188567),(1460,16644923568),(1461,9150287705671201398812),(1462,4058639506428005761055),(1463,1008908581582118970),(1464,968374537145409671),(1465,68725986967578),(1466,9298248963432396005392),(1467,1139547611231781052),(1468,8670987641421523443850),(1469,1058470170803527855),(1470,123709286932626),(1471,5111781306086267792425224929730592),(1472,9335115465721481019580),(1473,7449960478),(1474,15772434607),(1476,16443531443),(1477,139104060145757),(1478,111612913737874),(1479,7986896926),(1480,16980246717),(1481,136902151200951),(1482,9335151509361906958493),(1483,436884901674221593),(1484,869298093920854161),(1485,1117015867252736089),(1486,15772016782),(1487,134704335896755),(1488,1135035757279961163),(1489,7896134288640320413774),(1490,9039854957905986379926),(1491,16980246673),(1492,8634085116382599127127),(1493,139101174431919),(1494,96768768655499),(1495,1089973376754573478),(1496,7986405406),(1497,12214788126),(1498,123709084262415),(1499,8121147422),(1500,53332219781149),(1501,136353804632174),(1502,129756265275568),(1503,562982392370028573),(1504,7919722543),(1505,563003285641371677),(1506,7600761199081552486428),(1507,114912791191690),(1508,1089973376418955431),(1509,101167351849095),(1510,1094498966211616915),(1511,7158129430351393734795),(1512,1099011914909589718),(1513,134700376170642),(1514,133056746578090),(1515,8265105178570498179094),(1516,8929233055646141317142),(1517,9298122849998177460310),(1518,9298249001915302977622),(1519,129757473013921),(1520,85772310077578),(1521,106115422945455),(1522,128103306305670),(1523,85772309971079),(1524,846779546229465235),(1525,12953551032),(1526,968375087236792473),(1527,9003105586046356086940),(1528,9298276039463032807607),(1529,139104865894588),(1530,130304745889970),(1531,4353949574183386759218),(1532,102815746990234),(1533,96218677125259),(1534,963823652343128097),(1535,1094477526137757831),(1536,74961665921305920362217504),(1537,74960116079503922732204062),(1538,5111783779548679231942298262708362),(1539,9187451442788793073848),(1540,75263934283242612441890950),(1541,9298262511619103187123),(1542,102816284008587),(1543,824254950485901447),(1544,11745444006),(1545,103915594236043),(1546,842270998262898835),(1547,842274297670353043),(1548,968375087236792467),(1549,927798153926205470),(1550,76473745542058187414765725),(1551,851249057170874460),(1552,9335115460773275992240),(1553,15704383535),(1554,9187433418491792859273),(1555,16980123832),(1556,1139547611231748280),(1557,1008919573410086987),(1558,436889849744842781),(1559,9335174027362258354361),(1560,481935742965604383),(1561,16980582593),(1562,133048893849655),(1563,1010195645752699359689353789506),(1564,67706708771828323725033504),(1565,837755296490446875),(1566,70729761325729785745686542),(1567,1008885483583037465),(1568,1116992771199459367),(1569,73148645811492583603830831),(1570,13087752347),(1571,4058639521273291857951),(1572,33249260460538089729024031),(1573,3800421135787424604191),(1574,4353823445353052291103),(1575,139103993348283),(1576,770207352883642415),(1577,292766964819157017),(1578,968380582781444234),(1579,355810761995763743),(1580,292171985335611996830397841430),(1581,7919689775),(1582,123153221943343),(1583,75262421235833077150220320),(1584,9335174032308450222274),(1585,8633571670289206075406),(1586,128656685785135),(1587,83569729347617),(1588,869298093920878737),(1589,56826413437437686773571754),(1590,138555110088899),(1591,1099011913835569335),(1592,463918595744325646),(1593,1139539912301224081),(1594,1067467471634702478),(1595,64683287296530895010725920),(1596,343045836265086384242907286740087553253407),(1597,139103993200816),(1598,2810231486197280904762246968670090077991002144),(1599,123617277192009961460531234),(1600,544971292999589920),(1601,20771621605571397517321946642887704608),(1602,1002768005516987078039959044162),(1603,64684431138816591129526358),(1604,2413879109290265490894655634677774),(1605,65288783485255803557019783),(1606,1058442681200525451),(1607,932341891634380939),(1608,463045192032744552135454482446),(1609,113811198886023),(1610,562985691508981791),(1611,797205857883873312),(1612,1121530462734844057),(1613,963870386016665623),(1614,129757473013905),(1615,1094498968627724434),(1616,129206509478058),(1617,117655194132566),(1618,338951812232699151307181945202626301018144),(1619,85216178167858),(1620,2312442309725920209139147519655954),(1621,170161124192863173800939881911896922193986),(1622,12215181455),(1623,117659958960214),(1624,106114617417881),(1625,1099011915446403284),(1626,139104933011644),(1627,73448811145482246726049823),(1628,129758144315567),(1629,8965680623106604359711),(1630,2434136767347830231678982132613144),(1631,15772238001),(1632,833201668345823249),(1633,133055269158998),(1634,130304745889946),(1635,9335115465721078317232),(1636,1139540461117472944),(1637,1089988765688979542),(1638,76473745663655377353769117),(1639,15906332826),(1640,76472823227382396752560322),(1641,1089988765688905814),(1642,9335115454169695846432),(1643,133603213631642),(1644,15704440879),(1645,554650939411022695720722858010),(1646,15704899702),(1647,14905514202092173467682),(1648,614085967227473240032035651616),(1649,11677851751),(1650,23021427535663013201918734595952680014323531653152),(1651,544988887064510493),(1652,12214788183),(1653,136351656558679),(1654,1139541007517171728),(1655,136355683090519),(1656,11419319746991313078593361538881404898664299839505),(1657,68727262158908),(1658,139104127246514),(1659,11677851755),(1660,16241320023),(1661,842273197352935478),(1662,133053121749079),(1663,138546787565615),(1664,139103993028764),(1665,247613398288011824140894355472),(1666,616549754763944568014940405789),(1667,42041865958933331729057430102491447392),(1668,136903426326673),(1669,1121512868468465809),(1670,4058720595963329904666),(1671,23021427535663013222201143896339751760197153382432),(1672,7449468958),(1673,5050775608255603695123937374945312),(1674,391843957598208031),(1675,806192165813674015),(1676,55011437891658602491854880),(1677,1139544312159625399),(1678,554659706595407417716621189273),(1679,9334984826141941612591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088249,get4 s2088249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f449a80710431 0x1fe42ce81d303de 0x2fbc08e81b30be2 0xa2c49182f519ea) (w 0x24f43d5825300ba 0x3474573818f1a3e 0x1d7c37187ad18f2 0x114c0a981d10f46)) (q (w 0x7d4556405d8992 0x74617a8a8482a7 0x10b449ac05d0995 0x2ab617a8cc4950b) (w 0x2a7a573c4911341 0x27ec0f7859f198e 0x2e1e17a8aad05aa 0x19f25f7c2f50d29))) (q (q (w 0x1cbc63cc79f13c6 0x34763f08680998b 0x347e2b283c50fcd 0xb4c1298aad16ad) (w 0x26f43cc4aad85ea 0x26ec39f4d218e5e 0x26f44dd87cc9a47 0x1eca691cc651a46)) (q (w 0x349e3998d25937a 0x319454f83c51a46 0x15fc16881ef03c6 0x8c221841b0b4a) (w 0x4a41b6803d001e 0x132c23985d91046 0x34a624b8b5e9a47 0x20cc41b86671132)))) (q (q (q (w 0x5442658d2301f2 0x6941798141027e 0x4c61240f982ce 0x9740a1843b0b36) (w 0x17640c782d1161e 0x110c187834e82a3 0x50c0068a050136 0x54402a81ef03e6)) (q (w 0x5464118473031e 0x316062842901c5 0x7fc09480af0ac9 0x1764062815103ee) (w 0x34220a8c18f08e6 0xc3e2ec825d0b36 0xc3c43681f71371 0x50c0098065009e))) (q (q (w 0x59c0a880f50222 0x14ca088c473031e 0x2c3c311825d0afa 0x2b42b2415185a2) (w 0x50c07a8129015e 0x54445981ff00ae 0x2b60c780c503c6 0x1e54363894d0f69)) (q (w 0x176405681110dca 0x63c26588b108e6 0x2b602e845301f2 0x19f411688f70f31) (w 0x2be59e872f0eba 0x110a062c4970d19 0x16942bf8c5513de 0xf141f6833f066e))))) (q (q (q (q (w 0x2cf405785130aca 0x132c239845318ca 0x132c23988230bb2 0x7bc0f081f503c6) (w 0x17417982d505a6 0x27da07cc1a5015a 0x59c4c541118852 0x1b1a0a8c2410aca)) (q (w 0x5443dd8761117a 0x22c423985d90b1a 0x3e4667818f0996 0x19f2056c05d015a) (w 0x2a7a07cc75d0fc2 0x31fc0078633080e 0x199c1e283c9078e 0x19e433786830d1a))) (q (q (w 0xc2426a82270452 0x19da0a8c30d0fc2 0x50409f815116be 0xe8c1f6415188a6) (w 0x7cc0b08a6b0aca 0x54466782d503de 0x125c377415185e6 0xe2c3b18332861f)) (q (w 0x118c1d987e10c8a 0x19ec18d83570822 0xc3c1e5855913ae 0x16f407c8151018a) (w 0x1d820a8c453167a 0x59c08581511a3a 0xa4c2298a8500ba 0x45e0d280ad022e)))) (q (q (q (w 0x5463af8c770f5d 0x1e843ae88b50d85 0x14ce02781428877 0x80458789b9816a) (w 0x89c1e2856503ea 0xc2418684d505b2 0xdc41e48caa93af 0x256c26a84d30812)) (q (w 0x17dc2da894d1492 0x1db436d86bd0e52 0x4bc4eb87630eb2 0x2b024adc5590b7a) (w 0x275e18684d5044e 0x35400b81e100b5 0xd0c2218031064e 0x2a41d983b506de))) (q (q (w 0x15940e083c50156 0x275a055cccf0482 0x10ec4ad89d7999e 0x2aa4f7c16708a6) (w 0x256c46189ef169a 0x544458843b0ab2 0x1b1a055c45302ce 0x2ac3dd8761116a)) (q (w 0x44c08e8117031e 0x59c0568293023e 0x1592055ca8500ba 0x2b626a83c5121e) (w 0x17da089c2d91671 0x156408bc6d71762 0x47e1a78442823b 0x5463978c790eb9)))))) (q (q (q (q (q (w 0x1164173863115e5 0xa6c4bf827511d6 0x19e433786830d16 0x13541e583c9078e) (w 0x278c346443b9a32 0x300c21d87d90e7e 0x19e643985f68877 0x8b424b8a230fb1)) (q (w 0x156433c843b018a 0x16bc4af443b82a2 0x1ee43ca87330d07 0x22d221dc1670876) (w 0x1d743cf86c30536 0x320a439c7a10e5e 0x1b4417485f70b6a 0x156450d85590f16))) (q (q (w 0x1ae42ba873c92b7 0xf1c572495b92b6 0x1354269822905ca 0xa6c18684b312f6) (w 0x1c243ec873f0da6 0x12ce4ad878f0f8a 0x1bbc37685750d65 0x1564259867892b7)) (q (w 0x2524259c8b110e6 0x59c055843b031e 0x114a055c45300ba 0x16e434240af815e) (w 0x15645af843b8bee 0x15ca439cd1908a6 0x13e43e085b5090e 0x191432183330c5e)))) (q (q (q (w 0xe2c208835708c6 0xecc1da84d7063a 0xb52208c5590796 0x2fd2243c2f714e6) (w 0x12442f8848711ae 0x69417b80af10e6 0x2be055805d02ce 0x2d7c243ca1b0d15)) (q (w 0x54422985591a32 0x23ac30f457388a6 0xf2c11683b306e6 0x17c42ac84870ab2) (w 0x14ec61e462f8922 0x19cc1e586438ab2 0x19e424885f10c5e 0xbdc0a885730ab2))) (q (q (w 0x114c0b381a5167a 0x15ce4f187ac82a3 0x2ac02e80af02a1 0x17c40aa8b86815f) (w 0x69417b87790a92 0x1ee20a8c0ab015e 0x1ccc340815113c6 0x114c0b380af0ec2)) (q (w 0x54624c894c815f 0x18be2b283e30979 0x27ec2a482410b3e 0x30da33cc2f517de) (w 0x128c3194873878e 0x21cc26944a3894e 0x109431744a789aa 0x18be4fd854917de))))) (q (q (q (q (w 0x17c42f683e311e1 0x18ba439c53b18f6 0x6a410c462f8482 0xb9430048d78356) (w 0x1b5c23e86ec91e3 0x27be17a862e9293 0x2ae05580af031e 0x374057c7170385)) (q (w 0xac407d828f08e6 0x6942ec8c0b0e2f 0x1742658bed08e6 0x3072502c0ab0562) (w 0xbdc20184430646 0x3ec0d282530e2e 0x28142658bed08e6 0x2ac15888a900ba))) (q (q (w 0x4a401b81c2940b 0x1764511c28f0222 0x24d45f6847301f6 0x2ac1588a05031e) (w 0x18044bd84a6940b 0xc2c172830d054a 0x17dc2e0830c894f 0x8b44bf891b14e7)) (q (w 0x2b963cf867d0f42 0x2e1e3ec8d290d15 0xc3426985c10bed 0x1fe446089229763) (w 0x23045ba80ac9183 0x8b434685c305b2 0x2cf407d8bb1044e 0x135a056c4530ab2)))) (q (q (q (w 0x3141e5822d14e6 0x2e1c2298559015a 0x5a056c45315ca 0x2b960a08a73827e) (w 0x17dc5bac5ab0f65 0x1e543dc8559170f 0x2fb2056c453015a 0x24f4149879d04a6)) (q (w 0x19f4116891b061a 0x32f248dc4530f3e 0x135c1ab838b0926 0xf2c1da83b309aa) (w 0x1e2c3e187b90d16 0x15645d843578ab2 0x230607d88c09763 0x2ec4116893d0d11))) (q (q (w 0x2cf448d85591182 0x2c0e17b8b0308a6 0x341c46085a90f6d 0x246c2ac83571606) (w 0x59c08580ad05ee 0x2cf40d28a050156 0x2a14229805d126a 0xd5e0b389ba815b)) (q (w 0x33d4129893d0ed1 0x20a426a84910be2 0x19dc1e583570eda 0x1d843ae888f0ed6) (w 0xaf40b381a5015a 0x2b60558a0500ba 0x1e7c36185750f41 0x320a2bac8b10f2a))))))) (q (q (q (q (q (q (w 0x17dc52485e50ada 0x1ee43ec86d105d2 0x29d248dc8b10f16 0x94c4608bed05b2) (w 0x2c0e49e86ce950b 0x2ec62ac85c305d2 0x15645d8893d0fad 0x1c76174871c9763)) (q (w 0x2ec43db87bb0d8e 0x22c4042891b150a 0x256c3724a858ab2 0x15d64588575150a) (w 0x2c0a4adc2f51181 0x89c4394b038ab2 0x1e1c3e087cf094e 0x2c0c49e894d0e0a))) (q (q (w 0x2fba253c2f50ab2 0x256c25388738922 0x15d2253c559010a 0x114c02e816713de) (w 0x63c0558935140a 0x89c5174b03815a 0x85c3b383c51763 0x248c0d9894d09aa)) (q (w 0x2d3449e84990ed2 0x223c3b586bd0db6 0x63c58187610eba 0x281449a80fb015a) (w 0x59c02e80ab08a6 0x2ae64a868c80bb 0x2b603b820f0cea 0xb0c107c2df0f99)))) (q (q (q (w 0x155c122874f027a 0x32fc611493588a6 0x162c2cd8329153e 0xdbc1f783c50b0e) (w 0x4f4246848b09aa 0x114c2ab89350e9e 0x281624b87cc926b 0x24d62298557126a)) (q (w 0x1f5c09e8cf112fd 0x17d43a986890e76 0x155c4d2874e9607 0x92c0d787e097eb) (w 0x1f143ab87090e7e 0xfd45fa80c5092e 0x17d42de89351606 0x6be22985530aae))) (q (q (w 0x1eec3408b050e95 0x2c0e09e8d0c926b 0x1cfa582c9730e4d 0x2c14581849712e6) (w 0x59c49a81af1807 0x31ea49ac05d08a6 0xf141b78c23197e 0x307622984d5091a)) (q (w 0x307424888f51845 0xb1a60ec4530b32 0x3c41258281041a 0x293c39c420d8bea) (w 0xfd45fa8491041a 0x1d3c09e8c1d0f92 0x83622985570aa6 0x6dc1068ce90bed))))) (q (q (q (q (w 0x2fd647b87b2841b 0x1ccc340822d00ee 0x6942298167041a 0x24d602e81b7126a) (w 0x16ec60ecd110bed 0x114c49a8c258dae 0xc2a49ac05d036e 0x4f461bc2c50412)) (q (w 0x1d3c62ac88b187b 0x2c1263bc4530aae 0x22c41c48c771606 0x30da1c4c1b708a6) (w 0x31de09e8557111a 0x1ae263cc5570e9e 0x2c14581849912e6 0x2d02582c45318f2))) (q (q (w 0x31341f782930426 0x9140da85990b0e 0x22ec16182c50f6e 0x227c3a585bb05ba) (w 0x1bfc3bb87330d8e 0x114c1c48b050f62 0x24d40c78c25036e 0x1740db845302ce)) (q (w 0x1d544568756836b 0x1bb445686ee8427 0x1d544f186748713 0x155c3e549358e4e) (w 0xc341058c4c960b 0x2004582829b0417 0x23f647e88010bee 0x125424983cf107d)))) (q (q (q (w 0x134c3f382db054a 0x2154116830b0fc2 0x1cac36b86730e7a 0x23f647e87350de6) (w 0x24d447e8ae90dc9 0x6d4400845302ce 0x1ae2574c05d036e 0x339c35d4b4194a6)) (q (w 0x193c4454c4d8eaa 0x313409e85f7186e 0x3162327c80108a6 0x1d2c363889f05ba) (w 0x114c078864f10b2 0x21545a0464f9002 0x193e0db864f0e66 0x1b5c36c82dd08f9))) (q (q (w 0x132c32786b30dda 0x59c0da8ae9031e 0x155c3b241b580ba 0x2ba622985f70c9f) (w 0x1d3a0dac1b5108e 0x2d062fb88478aae 0x85c17381c91949 0x1dc1168b390fc2)) (q (w 0x16dc3a74c4d892e 0x114c0db8b4118b3 0x7241554b4180ba 0xc2c186821705ca) (w 0x30f616f8c3c98f3 0x114c0b385570f9a 0x1f242fa8b529907 0xc2c0d98211057e)))))) (q (q (q (q (q (w 0x1764434858d175e 0x1e125a9c5570562 0x27642f88aa30a76 0x1f9c26983c50922) (w 0x2d4c222830b05b2 0x320c342822d00ee 0x114c0b385570aa6 0x2d4e0628b0293b3)) (q (w 0x16dc3e64c8380ee 0xc2c16f85f7192b 0x32ae2298b53045a 0x333423c832913a9) (w 0x17c265ec8690b32 0x310c2488d078a76 0xb645218cbd1606 0x1a12621c2b10616))) (q (q (w 0x8b42fb8d198b6e 0x6944ec8cab1886 0x1740db845302ce 0x114a4eccb41036a) (w 0x267c3654c4398ee 0x310c63bcb030932 0x6dc0b389d9031e 0x268a4eccb4100ba)) (q (w 0x4c45a0c2c3048a 0x1b9a691c2b10d96 0x34442fb8d298b6e 0x17422981b713b2) (w 0x14d445885e693b3 0x8b43408565031e 0xb7c1858227164a 0x1eda695c1670f76)))) (q (q (q (w 0xc2c52182d9197a 0x59c34081a5045a 0x2c944844d2d8562 0x1b1c16e830b044e) (w 0x34ac0878d2d031e 0x6d40db845302ce 0x2c9602e89d90e96 0xc24695c2610555)) (q (w 0x63c36381310586 0xc2c11682290d02 0x9cc0b3810b05be 0x1eda696c6ff0f62) (w 0xc2c52182d9199a 0x59c34081a5045a 0x16dc6914ccd8ef2 0x63c36382dd0bee))) (q (q (w 0x156469687bb199a 0x6dc2298b250f2a 0x1d2c0da82b10b7a 0x2764372805d13b2) (w 0x12445278b6e836b 0x2a043ab89d989a6 0x114c0b385530ea2 0x12445274a81889e)) (q (w 0x1d5454085f6964b 0x6d402e81b710c2 0xa94249883e9503 0xf3c1e687e109a6) (w 0x1f64346844f039e 0xb6c3c787c50e12 0x8240554ccd85be 0x333418540ab845a))))) (q (q (q (q (w 0x2ae05680ab0413 0x59c055818f18a9 0x320c1168208815b 0x168c581420996a6) (w 0x59c0568209031e 0x1c0c3df883e815b 0xf3c2f8853b0f06 0x1f9c24884950926)) (q (w 0x2c1422782a509a6 0xb6416d86850fc2 0x114c2a985570616 0x33b42278d1e8413) (w 0x824113822d0d16 0x6d454080ad02ce 0x1742298553036e 0x1efe29d8cd48e07))) (q (q (w 0xb7436886cd089e 0x63c09e8c3705b2 0x2b40b385530e06 0x114c0db81b51502) (w 0x1f7c30f470380ba 0xb642f88a8d0d16 0x20fe58184910616 0x8b45a9ca8d0d15)) (q (w 0x2a34368483f907e 0x63c581849918ab 0x2a040568703107e 0x1740db845302ce) (w 0x30f42fb40ad836a 0x2b442d81188e07 0xf2c3f340ad836a 0xb7461b4a818cea)))) (q (q (q (w 0x13fc27d85c49907 0x114c4318c1c89f7 0x268a056c0ad036a 0x16dc3b241b58562) (w 0x114c32785f709ff 0x2b602e80ad036e 0x1d5c2e2c2ff04b5 0x2d7c24884970822)) (q (w 0xa3a60ec5bd0216 0x1c9c07d82b11632 0x8b42ac842d183a 0x1d4258cc4c90e8e) (w 0xdcc24884430fee 0x13543a9834306de 0x111449e83b50766 0x3ec1ab87571502))) (q (q (w 0x2c643aa86830e4e 0x1d1c33a85590796 0x6942648b3d02ce 0xd5e26489dc8687) (w 0x8b4341cc890bed 0x132459e872f0cfa 0x281c341873e8fef 0x17142084683845a)) (q (w 0x17742de8b5f0922 0x74c32183f28823 0x10443ef82150e72 0x42c11683cb0d06) (w 0xfcc21d867287e7 0x2cf421683570fee 0x204c22143f38992 0x2fb42ec828f173e)))))))) (q (q (q (q (q (q (q (w 0xfcc208c0fb0562 0x33121f9c45308e6 0x180c302443b8992 0x13541cb80610032) (w 0x75405180a1042e 0x8b41e582150cf6 0x121c33940198ab2 0x2cf421d85590032)) (q (w 0xa4c14740198992 0x85c3f080a18366 0x28418640a3845a 0xb7c65d40a1842e) (w 0x17dc2d58684872f 0x3ec1ab80a30d16 0x42c1a183f30032 0x114c2648b3d02ce))) (q (q (w 0x2b40d2814b00ba 0x1ccc0dd87b28033 0x28c07d89be8147 0x3ec05040a38366) (w 0x28c3dc88eb0e66 0x1a042ac822d042e 0x59c59e80190f2a 0x6605684c908a6)) (q (w 0x1d5a051c9bd0e9d 0xac41138d0518f6 0x16f4051872718f2 0xf143a686f50216) (w 0x9a457a40a389aa 0x31ec113830d0616 0x11641cc86330eae 0xf1c1e480a30eaa)))) (q (q (q (w 0x13542698751078a 0x15640428b6f129a 0x1d0c3a687470d76 0x81c16240a38dea) (w 0x2d1c36182dd0616 0x32a2103c4c9010a 0x102406083930ae2 0x53c16184d509a6)) (q (w 0xb7424c8a2b0bee 0x10b43cb8b470d86 0x288c5f643438992 0x1ae42dc86ca8727) (w 0x9dc39a880e8733 0x30411482650ae2 0xc2c18482c3029a 0xe6416e84991456))) (q (q (w 0xec01b834e84cb 0x4445cf81290886 0x3ec1588bed0bb2 0xd5c09e85f704ca) (w 0x99622984c908e6 0x13243618c830685 0x1ae42d786d08687 0xf1463d873887e7)) (q (w 0x13544a6822704ee 0x126418583090586 0x4f425983f305ba 0x321221dc5590bee) (w 0x25ec4a284d306e2 0x12ce2498630890f 0x121e4bd8487092a 0x1b442438c8115e5))))) (q (q (q (q (w 0x15c635f86c90d6a 0xb0c149824517d9 0xb74301c3090b8b 0x10ec07d80a10ae2) (w 0x99409e83430ab2 0x114c0b380a3040e 0x63c05684c900ba 0x2fb439940a38032)) (q (w 0x17dc184829304ee 0x13045d34207848a 0x13243ca85490a62 0xb7410382c284cb) (w 0x1e54363889f0ab2 0x640c780a30e96 0x132402e845302ce 0x23dc3734019815a))) (q (q (w 0x104436b40a3845a 0x28e22984730146 0x8b4103c5590141 0x1bb447586d701f6) (w 0x19b459e822d0146 0x114c26486e102ce 0x28e056805d0032 0x3ec15883930bb1)) (q (w 0x13243708473023a 0x9dc301894884ef 0x63c359813705ba 0x59c00c86d90146) (w 0x66056805d08a6 0x124424b8a4f0ed9 0xdcc3b383cb09aa 0x19dc0d283cb0766)))) (q (q (q (w 0x13243ae876102ce 0x118c2d587648147 0xf2420483330c8a 0x1d8c2fb84d509a6) (w 0x25141b884990eb2 0x63c35e84991456 0x1d744478b4d0146 0x643b087410db6)) (q (w 0x114c056842d0992 0x66085816700ba 0xa0418582451195 0x28e24b8ca480bb) (w 0x16f42698cf10f99 0x2814056c17b0bea 0x21cc24541a58f4e 0x207c65e87c907ea))) (q (q (w 0x1f841498557034a 0x155c39b817b08a6 0x155c34282d908a6 0x8b434241a588a6) (w 0x155c0bd81a50616 0x189417541a588a6 0x6e41ca8aed0146 0xaf4078805d0352)) (q (w 0xa4c117822d025e 0x1e9c0bd87e104d2 0xc2c22985570bea 0x176229822d02f6) (w 0x1a12051ccfb17f1 0x69409780a300ba 0x17622985570296 0x2ffc64f886d0c4d)))))) (q (q (q (q (q (w 0x155c3e640a384a6 0x122a13bc453034b 0x1f1c443853b1716 0x155c2fa863704ee) (w 0x5ec18582d90aa6 0x1e9c22982b1045a 0x5ec18582d90146 0x8b415888a90aae)) (q (w 0x2a0c326427788a6 0x154c2ab8ac70f8e 0xa0615888a908a6 0x4bc140817b1201) (w 0x174342822d04ee 0xaaa02ec4530aae 0x9e42fb42778e6a 0x6a40e4826904ee))) (q (q (w 0x5ec10b87e10616 0x42c03b822d0b7a 0x19fc4b986728503 0xc2a140c4530502) (w 0xbae11682ab82f6 0xd0e4528cf90f4d 0xb6405183938bee 0x104615888a905d6)) (q (w 0x28c21dccf90bed 0xbcc33f82b11152 0x114c02e82810822 0x113c678885480bb) (w 0x17d40bd849709a6 0x104651c87d88503 0x215422684470949 0x84426981a9089e)))) (q (q (q (w 0x125c03b822d02f6 0xa0409782d503a6 0x21543df87388353 0x1f0c383860e8503) (w 0x9a414089e3045e 0x52c15e87e10616 0x8b40d484110aa6 0x15cc398414b82f6)) (q (w 0x5ec089817b0296 0xbdc67685f08297 0x113c2698491018a 0x52c0d4c67f0d16) (w 0x18720a5c55302f6 0x134c22780451982 0x1160bd8453092e 0x1f9c287853f14ed))) (q (q (w 0x1f4c149844f0b96 0x17d40228c7d0fb2 0x1160bd84530aa6 0x1f2c227801b19a9) (w 0x155c2fa804505ee 0x155c3d3817b08a6 0x6a4229805d0296 0x1740bd84530aa6)) (q (w 0x2fc2a08c7c8037 0x5ec660817b1152 0x22a40518cee808b 0x11417b830d0526) (w 0x114c1168bbb02f6 0xa4c45480a2808b 0x24f417b87ab061a 0x8b402287ad0a32))))) (q (q (q (q (w 0x1162298bbb02f6 0x6c0228b530cfd 0x4bc687401b80ba 0x168c3e68d13015a) (w 0x155c0bd8cc102f6 0x7c0718126808b 0x30c1b6803d001a 0x7e2ed85d90b3e)) (q (w 0x25dc2488d070d99 0x1f8202ec4451342 0x44c02e40ad82f6 0x1140568293003e) (w 0x114c0bd80190aa6 0x18c422384d2808b 0x6c41e683cf0946 0xa5c02ec1cf0c02))) (q (q (w 0x2fe59c87e105ca 0x1cd43798c790d71 0x1dc022897302f6 0x6c229810b045a) (w 0x155c34240458b7a 0x19cc2dd85f70227 0x1eba022c453008a 0xc2c14982e915b2)) (q (w 0x19fc362822d0fc2 0x6c0bd8453008a 0x1cbc11680be808b 0x1e5c59e867d0d86) (w 0x5ec3c9876f0df6 0x1c1c02e86d0817f 0xa5c14a878b0f86 0x8b40bd80ad0536)))) (q (q (q (w 0x1760bd857300ee 0x19fc3458ce70cd5 0x2fc0228ce100ba 0x11600d817b08a6) (w 0x13f417486bf1479 0x1f342c685e10bca 0x113422383cd0bb2 0x168c26984d5088a)) (q (w 0x134c24c86ca80bb 0x154c02e801f088a 0xac40bd84530aae 0x1b3c3e08c7880bb) (w 0xb640518a430e0a 0x9cc085805d05d6 0x5ec2298077045a 0x17615888a90b7a))) (q (q (w 0x3414222801f0f5d 0x174362849909a6 0x1b4a00fc17b0562 0x1b4436688ad1a02) (w 0x134a02ec55302f6 0x17424c80ad96ce 0x315402ec17b0aae 0x1c1c63c40bf88a6)) (q (w 0x1264269844f0f86 0x9cc085805d017e 0x5ec2298077045a 0x18c466f87e080bb) (w 0x135422e8459079a 0x1eb4362849909a6 0x1743b987a50dfa 0x7e0bd8453003e))))))) (q (q (q (q (q (q (w 0x16644348b0718dd 0x4cc0898d0c80bb 0x7c33584990cfe 0x6c022817b08a6) (w 0x18d432b401b8032 0x17841c8853707a2 0x11622485e0803f 0x33d205fc64705a9)) (q (w 0x44e12d85f102a6 0x124424b87cd05ee 0x163400f84d48297 0x82a00fc17b0bb2) (w 0x1cdc0a9c5f502f6 0xb420d4c5570526 0x122c12e83f5131e 0x21a405f812f027e))) (q (q (w 0x113400f87cd05ee 0x52c4d081a909a6 0x5ec22985570aa6 0x90455d40bf813a) (w 0x2fc2fb414b87ba 0x2b3412d873e817f 0x12220d4c491092e 0x1134223842f1a06)) (q (w 0x6a40bd84d309aa 0x16ec67e87350e56 0x114c1f3809d017e 0x6a40998a5c817f) (w 0x6a62dd8cfd0d72 0x2684269844d003d 0x2740bd85a30f9a 0x7e22985530aae)))) (q (q (q (w 0xa4c00f8d011845 0x6a42fb845302a6 0x7e00d80bf02f6 0x114c0e7c5570e6d) (w 0x5ec0d4801f0bee 0x114c1f3801b017e 0x2fe0bd830c803f 0x6a60a9829b1609)) (q (w 0x17da105c4530bee 0x200c229820b039e 0x2ec43d441cf803e 0x17dc05f83dd0aa6) (w 0x6c22981cf10a2 0x7e265801f1006 0x52c0448bcb0c99 0xac445484530aae))) (q (q (w 0x2ffc3138c9e817f 0xbcc05141cf84a6 0x82e158843b1152 0x1ac55183d50165) (w 0xac401b80f70256 0x5040f08bf884bb 0x1dd412e882f0503 0xac445480710416)) (q (w 0x23412e420b817e 0x17dc67c8775105e 0xac44548141039e 0x3244129843a852b) (w 0xa0460242978562 0x1ebc24b84d3088a 0x82c14a8c91052e 0x2fc158817b08a6))))) (q (q (q (q (w 0x234007825c8417 0x2fe05f843a84bb 0x2fc41780890295 0x82c17b8cbd04ba) (w 0x1f3205fc2b11152 0x1f1a105c17b19ca 0x317a14ac2d503c6 0xa5416c82cb02f6)) (q (w 0xac42d1820b19ae 0x207c33c85530aae 0x6c00f80bf08a6 0x2404051420b8032) (w 0x5ec686429582f6 0x2da14bc12f0b46 0xa5614a82271316 0x1b3c165c1331a19))) (q (q (w 0xa5c66b82e59486 0x2fc2d1820b02f6 0xa5e00c801b003e 0xa5c3628d050f5d) (w 0x2fc158817b0b46 0xa5e00c801b003e 0x17dc2d984990d9d 0x330a172c17b05ca)) (q (w 0xb9415888a900ba 0x2fc105829700ba 0x6c00c82b11152 0x2afc611405d803e) (w 0x281405640bf85e6 0x50464340ad8aae 0xa5e66785648417 0x2b62ab80ad0f4d)))) (q (q (q (w 0x2b417b80bf17e5 0xc841798abe815b 0x2fe09f8253193e 0x33bc172ccd30f59) (w 0x94c46940bf817e 0x29c21e6ccef0723 0xf3417243d195e6 0x114c05680bf0722)) (q (w 0x31d430840ad82f6 0x50c3e8808907ba 0x2f9a05fc8a91302 0xf7432a43918016) (w 0x2fc2ef87d1079b 0x114c2a9817b0032 0x7c02e80ad0f4e 0x27bc22985570036))) (q (q (w 0x6c00f805d015a 0xa560bd8294817f 0xf9e14988d10ff1 0x168c0bd8d0d05c9) (w 0x22402682948823 0xf9a14ac8a90286 0x70c55843e780aa 0xa541f3814301e6)) (q (w 0x4bc0bd85a30822 0x2b405f89ef0722 0x6400d801f00ba 0xa566678640817f) (w 0x22a43318981105d 0x308c27a829487cf 0x7c22988c304a6 0x108c4fb4449817e)))))) (q (q (q (q (q (w 0x27cc231c12b0246 0xc82251c03701ee 0x22a41298c9f12f2 0xf9e0bd84a307ce) (w 0x4cc36289810da1 0xf9e0bd83e70822 0x11241f3829313ad 0x174056817b0b46)) (q (w 0x2fc00c801b003e 0x2b61a587d08037 0x17405f8aad0035 0x56200dc4cb003e) (w 0x7e17982d503e6 0x1761698a831019 0x27cc147802108c5 0x2c7c2b240bf81ee))) (q (q (w 0x29e400d434b94d6 0x6be0bd81ae8037 0xf9e005800d0291 0x6c0db817b1805) (w 0x159429f8c228823 0x114c26583dd0482 0x6be00d81b7035e 0xcdc1ce805b002d)) (q (w 0x5640af80dd0976 0x2dc01b81ef03ee 0x20ca224c06b0166 0x118e0bd88390e06) (w 0x8320d7c1af0821 0x6be0d7801b02f6 0x301a106c59f0bb1 0xf409644119546)))) (q (q (q (w 0x2a8c208833d01ba 0xeac5858b8c807b 0xd4602783508947 0xa3c2518b21073a) (w 0x2a7c0e181f71346 0xcfc1e9806f0a96 0x3114158803d0676 0x3443fe44a387ce)) (q (w 0x130621284ba894b 0x524027814b0945 0xac400d8019094a 0x37464544a3835e) (w 0xac45518411007a 0x1d5c6268674807b 0x308c65586f50e86 0xf4c54f81ef1942))) (q (q (w 0x5ec229803d067e 0x4f452e403d8562 0x20cc2318839092e 0x5ec0078013002a) (w 0xf6229803d0823 0xd041ec803b0175 0x56c0af80dd03ee 0x2a8c2ec84c100d6)) (q (w 0x2245e5801687b3 0x342c03644498892 0xcfc1ea844901b6 0x114c20882b107b2) (w 0x6dc00c84a3007a 0xf626581af0036 0xdb44d182870255 0x176c2ec859f0682))))) (q (q (q (q (w 0x287a036c2b11546 0x2eba1eac2ff0972 0xbfc1ea8cbd00da 0x2c9c66c43d98562) (w 0x32f4194832519f2 0xac422982ff07b2 0x6c0db8019007a 0x1264581403d835e)) (q (w 0x114c6218846835f 0x2dbc16543d982f6 0xf6463b817b0d76 0x6c0db803d02f6) (w 0xb2e0bd8212807b 0xf6614d87030fb1 0x10460bd87030e7d 0xb2c20883d902a5))) (q (q (w 0x6dc2fb817b08a6 0x2a3c3a841539006 0x1d5414d85f70aa6 0xf660bd89350e4e) (w 0x154c0d48ab50e71 0x6dc40183d911fa 0x17dc0bd845302a6 0x1f4a0a9c4cb1006)) (q (w 0x5ec38181a98caa 0xf662fa83dd0aa6 0x2aa208c17b186d 0x5ec22982cb07b2) (w 0x1d4422789d88157 0x2c1422942cb8eaa 0x8260bd820887b3 0x17e403e81d50421)))) (q (q (q (w 0xa3c2ff81b10366 0xb6c1868293054a 0x125431e407d82f6 0x10e4269840b06aa) (w 0x135c27d8395086e 0xc7c03e4211889e 0x125440a848f09f6 0xb1c26981ab03aa)) (q (w 0x3bc076828b048a 0xc34149821101ca 0x82404e813d0556 0x154c2fa83ad02f6) (w 0xb2c1ec844f08a6 0x54c22985530156 0x5ec00d81b7007a 0x2c14227871880fb))) (q (q (w 0x4f420882d9060a 0x154c05582cb00fa 0x6dc0bd84530bea 0x2c0a03ec01b007a) (w 0x2ae3ec809d892e 0x54e0bd8213151a 0x1f420eac8610bed 0xb6434a420991b2)) (q (w 0x2c0c24881530556 0xf74484421182f6 0x54c41f8211044e 0x1f40ea817b08a6) (w 0x132c00d803d036e 0xf64ee84528037 0x54e00d807d8992 0x75639785b90f31))))))))) (q (q (q (q (q (q (q (q (w 0x54c108c5f70992 0xa0444c42ab8036 0x22a42ec80210222 0xa3c145812b024e) (w 0x6415580fb0562 0x8600d84730992 0x5ec186827918ad 0x9dc0e48c5684f3)) (q (w 0x5ec08582e7061a 0xc2c2fb82790de6 0x1cda155c45302f6 0xf6639d82cb8b62) (w 0x1cfc186829310d2 0x102e239817b04f2 0x17da208c1bb18ad 0xaae22982ab0816))) (q (q (w 0x9c420489fd0c19 0x13541e383c90c66 0x9c2205c49709a6 0x159429a87bd0efe) (w 0x13541e283c70792 0x5ec2dc85b509a6 0x9c62fb8497044e 0x1bcc39a82cb0815)) (q (w 0x1cd43798c7f0e56 0x8a40bd82e704e2 0xa4c62f42718bee 0x5ec24b82710612) (w 0x1f1c63d87cc84e3 0x135424683c506e6 0x44e08987cc85cf 0xb9c1e2812f052d)))) (q (q (q (w 0x16e4089849109aa 0x27ec2cc83d88227 0x44e089873f07b3 0x16d43e688690f91) (w 0xbd439f440b8b72 0xb6453a84730816 0x5ec13885f70226 0x54c01082ab044e)) (q (w 0xd3a010c4530036 0x44e1c184430016 0xac414789c90255 0x11cc01080fb04e3) (w 0x17da010c01b0032 0x840a982ab900e 0x11260bd80a08817 0x18cc29a84130bc1))) (q (q (w 0xf141e383c90aca 0x125c63f84d509a6 0x1f542d887ca8827 0x1e7c04288c108c7) (w 0xbd448d44a38992 0x1e7c2fb84a305e6 0x54c205817b0992 0x8601084530036)) (q (w 0x102e3fc8c511245 0x1e62251c5fb0c5d 0x17dc26484a58b56 0x89c0bd84128983) (w 0x20142fb44138452 0x11f228cc1530042 0xf1c259447d82f6 0x25ec2e087e709a6))))) (q (q (q (q (w 0xa84579817b0bee 0x1e1c3e084128967 0x230422485f70b52 0x114c04280fb05b2) (w 0x16a45f987d68827 0x23042de84130bee 0x104e229808505b2 0x2304209893d0e09)) (q (w 0x104e229808505b2 0x14de26482f30ae9 0x1e1c3e084b30611 0x11242fb85a90e0a) (w 0x114c07d80851182 0x1a22224c17b0826 0xbdc253895b05d6 0x11242fb85a90a6e))) (q (q (w 0x104c04285bd02f6 0x8422984c10a32 0x1e72010c01b02a6 0x1e842fb85b5196a) (w 0x54e39782d905be 0x4f40a983530bed 0x5ec3a3879f0e5e 0x83c3a741538992)) (q (w 0x250c393420f8b72 0x1244173420f841e 0x4f43e485dd04b6 0x16e42da82270e9e) (w 0xb640bd845304f2 0x17dc10783d9041e 0x6c010807d02a6 0x6c03e82ab05b2)))) (q (q (q (w 0x1d3c09e835282a7 0x9da107c17b0b72 0x8a4161830904c2 0x1bcc393830b027a) (w 0x42c0a985f7041e 0x6c010807d02f6 0xbfc5bb415388a6 0x11cc138420f8a86)) (q (w 0x17ec3ec427181f6 0xb6416e82df0da2 0x98431042778f1a 0x8a413b83090586) (w 0x4f404280a1044e 0x3ec13887550f3e 0x42c03e815304e6 0x13240bd84530032))) (q (q (w 0x1e6203ec0210036 0x132439785af18b6 0x156450d872682a7 0x1cac24383d084ef) (w 0x17dc2d787350de6 0x54c2ac827705b6 0x11f4397415382f6 0x121c1308af284ef)) (q (w 0xc2c09e82c30612 0x1cd4379872b0e4e 0x9dc2ac85f70b5e 0x114c264817b02a6) (w 0x98617f85fa82a7 0x1d3a13bc95f08a5 0x13243a382770b56 0x114c1ab84c084ef)))))) (q (q (q (q (q (w 0x5ec2438af284f3 0xc6c18e83b685cf 0xbac46b82e685d7 0x2842fb85ab0f7a) (w 0xb6c13c8559010a 0x54c07d817b04ee 0x114c00d802100fa 0x4f42e282748143)) (q (w 0x1f40a980a104ee 0x1eca00dc01b0042 0x6c62e40218b6e 0x6c3d1802108a6) (w 0x21b44f9801680fb 0x50409f88368143 0x9b613685e282a7 0x9de14580f3193d))) (q (q (w 0x43c010c0210bed 0xb044c28218821f 0x80c29f87b484f3 0x1e52160c1d303ae) (w 0x2145fa42db92be 0x114c03e84c90f2a 0x80a173c01b0e66 0xd4e03581e30a7e)) (q (w 0x13243ca85591a49 0x6c399845300fa 0xf4617a84a286af 0x13243ca8085040d) (w 0x2fb2103c0fb08a6 0xac438b85d91816 0x2dd43dc43d988e6 0x5b436385f707b2)))) (q (q (q (w 0x13243ca8559040e 0x104e03e84530036 0x2d5c2a18a5f0f69 0xa3c3db82b10f72) (w 0x85c0e981b30ff2 0x20c40428559042a 0x1774103816d0d8e 0x114c26487950826)) (q (w 0x1f41ab80fb0e96 0x2fc0e142078036 0x3ec15883d9051e 0x1edc17988c0817f) (w 0x156454282db0b52 0x1d2c2648795010a 0x50404d42db8f72 0x2ec05b8ccf003a))) (q (q (w 0x283a1ecc06b0aca 0xd043db82530642 0xf641f183e914be 0x1b1c17983530f6a) (w 0x2fc3dc82db02da 0x1a0411384c90f2a 0x1de42298207045a 0x1d2c1ab807d0032)) (q (w 0x8b434083d10036 0x1de42298207044e 0x14c2103c01b0e96 0xf540f185430706) (w 0xbd45c042db8992 0xf465c387b886af 0x13243ca855904e2 0x1f400c82e708a6))))) (q (q (q (q (w 0x80445142e78036 0x228a160c2c50582 0x9c416083d983fe 0xb9c1138d250e66) (w 0x156400c87bb05be 0x4f422984c90f2a 0x81e00d807d040e 0x2e9a160ca1b0f71)) (q (w 0x89c3bc8549198e 0x1ed2209c22d0d02 0xf1413283b31856 0x1a042098ba703e2) (w 0x21410382e7045a 0x1f426487950ab2 0x1b5200dc4530036 0x1f62fb801b1a22))) (q (q (w 0x6c36a8c250dc5 0x6140c6866a840f 0xb9e5e086e884cb 0x16cc05082530dd5) (w 0xac445486e30dbe 0x974541864a8827 0x25fc5e1880b0d66 0x104c26582cd088a)) (q (w 0x28412982450dc6 0x1bbc15888a90dbe 0xb9a12ec41305ce 0x202a173c25d10c6) (w 0x1bbc265897f079a 0xb9c37186ed089e 0x332c3d6425d84ba 0xe942f742e78a4a)))) (q (q (q (w 0x2a8c2bb858d0bda 0x1bac12282cd07ea 0xac445480a104a6 0xb3637184130dbe) (w 0x154c16688630bed 0x19442fb43cd8dd2 0xb344318abf16ae 0x6c36a825d079a)) (q (w 0x6c10386d90032 0x132408e86e084bb 0x13244af86e0823b 0x16a420586ea859b) (w 0xb3405f86ed079b 0x1b8407d85590db2 0xf5403642cd8992 0x49c5f6828f0222))) (q (q (w 0x1b7c23982b10bb2 0xf344af406d81f6 0x1b64166806d0dda 0x3ec26486e10ab2) (w 0x6c36a825d023a 0x14f44e2406d8032 0xf362d98a10859b 0x17dc205cbb70dd9)) (q (w 0x47412680bf0827 0x132436c86e10ab2 0x1b54036822704ba 0x1e7a036c0190036) (w 0x1eba126c72f0536 0x33a4657425d90a6 0x1b5408e82068893 0xbcc359411d8036))))))) (q (q (q (q (q (q (w 0xc3c37685c3030a 0x2fe16c80bf0dde 0x2fc103cd290dc5 0x1b400d801905ea) (w 0x6c36c807d023a 0x2fe0c286c280db 0x14b208ec4970fa5 0x2042c2447d83e2)) (q (w 0x109466840818b06 0x121e2f685f114d6 0x6da251cb4509ad 0x1b415e801b1a52) (w 0x9c4205406d80fa 0x6403e806d1766 0xe742f8406d8036 0x1f623e80590a56))) (q (q (w 0x1b92253c5b317ed 0x1c3a00dc01b00da 0x6c3948765013e 0x1594120867680db) (w 0x1d7a04fc3c50796 0x2d3438744b384e2 0x1d7c2db8ae88983 0x1b400c82710a33)) (q (w 0x1d72138c01b0eca 0x16ac62d452594be 0x148c3fc87408a6f 0x27c29a81ff03ea) (w 0x1c3c2ab83730766 0x14943b484c10eba 0x1d9c138876b0ec2 0x9c600d806d0eca)))) (q (q (q (w 0x9c4264899f0ebd 0x6c38787650aae 0x312c1b78b2684e3 0x1c3c3ae86db0983) (w 0x1b400c84b30036 0x13d400d82710eca 0x149449e876a8a4b 0x1c3c3b285570ed2)) (q (w 0x15f42eb45258036 0x14240d9850f0512 0x155c26084ed0a1a 0x1b6c1a485b70562) (w 0x1c3c00c84b30eba 0x195200cc06d0036 0x14dc3b2406d878a 0x149400c876b0e1e))) (q (q (w 0x66138801b0eca 0x643b284c90a31 0x5bc35e40198036 0x9c60eb89c08037) (w 0x1af21a4c4990d79 0x152404f44b39772 0x1f62a1807c8983 0xb2a286cbbd1165)) (q (w 0x30d439d45198b6a 0x5bc35d45198a32 0x14de28c886e8a4b 0x25022a0c2fb17e5) (w 0x2aba2b8c1911076 0x21fa2b9c31503de 0x15922bac19105fa 0x8fc2a485f1134e))))) (q (q (q (q (w 0x219c4018a6f05f6 0x30cc29b84530aea 0xbec00c45378032 0x15941d184868aeb) (w 0x15d411f85490be2 0x14de00c85370652 0x15d64338adb07e5 0x15de0b781790cd5)) (q (w 0x1b422dec23f1549 0x1d543e887d9116e 0x21944d583f28b83 0x15941e288b110ce) (w 0x8fc18a82f903fe 0x14dc22980190b7a 0x15941e2840e87e7 0x8fc188840f83fe))) (q (q (w 0x6440b385370566 0x1c9a2dec01907e6 0x134c2d785bf11c2 0x29ec5e284a90b82) (w 0x66c2de857510ce 0x641f981670322 0x621f9c53708a6 0xacc55c44a9946e)) (q (w 0x319400c823f0556 0xb021f9c3f308a6 0x2022160c733154a 0x89c121868100f6) (w 0x122160c74b0582 0x6e402f824706ee 0x86417082490456 0x4c416282c7042a)))) (q (q (q (w 0x1b1c34086e5167a 0x1bfc3d881910336 0xb040eb87950eee 0x114c63280190e96) (w 0xfcc39987b50f2a 0x285c3dd41318952 0x64436386e50a6e 0xfcc3ca87b50262)) (q (w 0xf2c56d41318032 0x91e3cd86870d9a 0x1d22160c19b12d1 0x114c59a874715ae) (w 0x11cc057828e86ef 0xcfc4fb837701f6 0x159453583c507da 0x31940da824503fe))) (q (q (w 0xc4416c8247167a 0xb0418b81670322 0x114c00c8131055a 0x4c4156831107b2) (w 0x2c5c33640af8032 0x8fc05741b58aee 0x21436c40af8032 0x75c13c42478e8e)) (q (w 0x644f6813084f3 0x16c43e340af815e 0xb644ed880886ef 0xb04340807b04f2) (w 0x27b43a54279855a 0x1ed400c845304f2 0x319409880af0f2a 0x20f400c40af88a6)))))) (q (q (q (q (q (w 0x14fc1a588b28263 0x66c057823f0622 0x2da2098c0190262 0xacc0578279847e) (w 0x1b1a057c0190262 0xf7457d413182d6 0x59c0c8840e8697 0x2dfa1f9c019062e)) (q (w 0xfcc15982f9036a 0x132417d834b008e 0x26d21a5c019015e 0x1ed43a586e503ae) (w 0x7dc22982d90696 0xfce1e985648697 0x103e3c68549090e 0x103c22788fb0bed))) (q (q (w 0x200c18a81670322 0x114c11f84c91866 0x132400c834b008e 0xde40244487815e) (w 0x9240dc85fd00be 0x9c410c82e10362 0x1dc3ef82c50456 0x6440cd86c70d02)) (q (w 0x1b9444081d7027a 0x22bc3da87330e96 0x121c3d886ff0eee 0x21fa024c01908a6) (w 0x113c055405f8322 0x59c10984d30712 0x11c18883150566 0x17c458823f0992)))) (q (q (q (w 0x92c65d87ce8373 0x1f4c36682e3177e 0x154c37487390ea2 0xb120dcc05f0372) (w 0x4f402f86c705c6 0x1d2c37287bb03ae 0x114c02481b90f6a 0x1261a580af0032)) (q (w 0x8fc02fc53f0a19 0x2fac05780190092 0xacc13c41b98032 0x12600c80490372) (w 0x28da0dcc9730e65 0x30cc5dd42138322 0x8ae00c80af0992 0x1ba4366816f0159))) (q (q (w 0x30cc05784c90f52 0x8ac2a980490426 0x15e2056c01908a6 0x1ed2109c21305e2) (w 0x8ac2a98213015a 0x2b6024801908a6 0x23e00c808f0091 0x23c05784c91775)) (q (w 0x84e22485f6811f 0x155c51b80090f4d 0x1324056808f08a6 0x12605780190092) (w 0x28da047c2ed14c5 0xab461340098012 0x50a056c0490032 0x3432115c2d310da))))) (q (q (q (q (w 0x2d02124cb031876 0x9e6359813705c6 0xb8626483890dc5 0x1b8c00482790db1) (w 0x15c405686ef0992 0x2bc00c8049055a 0xd2e156857084f3 0x1ebc3a482e318bd)) (q (w 0x1ef402243798d8a 0x11142ec87cd0b1a 0x122c269831d07e2 0x4cc56d83cf091a) (w 0x155c2a986850d96 0x6d426483790492 0xd2c5c982ad0582 0xb8c1228cb686f3))) (q (q (w 0x1d241728389977e 0x92612486c50f5e 0x121e36988ad0da1 0x1f543ec83890ea9) (w 0x122c26983f5089e 0x1121c4c4870266 0x116422e8cb717ba 0xb8c4bf8adb048a)) (q (w 0x1e943a487ad177e 0xe2436287af0ee6 0x9260da82490aa6 0x94c05182d91439) (w 0xb942a980448147 0x134c20480a317ba 0x4cc56d83cf0916 0x1e943b987af0d8a)))) (q (q (q (w 0x22a4004867f0f5a 0xb040da83790492 0xd2c4588279055a 0x2b400c84c90092) (w 0x91466d40a3815e 0x9261718997144a 0x1e8c12480090e95 0x1b1c44f88b10992)) (q (w 0x12437287bb0696 0x2bc05684530146 0x5d434d40098032 0x62c348401982f6) (w 0x24c12d404982f6 0x20a438640a38b32 0x2974581812f0e82 0x124452d876a815b))) (q (q (w 0x17dc43a80ad0b5a 0x11444bb86bd0bba 0x1a6c00c864f0ebe 0x133410280090db6) (w 0xabc61340ad8992 0x9260ca8a62815f 0x245cd82fd1655 0x132405784cd040a)) (q (w 0xabc05186ea84b7 0x28e37188630b66 0x5e40ba823d0cd1 0x9e405185f684f3) (w 0xbf412d8167062a 0x132426682050012 0x96e4bb86d08147 0x96c2d689770d89)))))))) (q (q (q (q (q (q (w 0x81400480af1736 0x143c410425b899a 0xc4c11e81a084f3 0x96c2fb42c18622) (w 0x1a3a12dc4c90146 0x1aca172c17502de 0x5fe172869102fe 0x81400480a304b6)) (q (w 0x2e6c4bb40a3899a 0x132426682050012 0x2bc05185570d96 0x1334102800902fe) (w 0xb9617e8bea84b7 0x8fc2a48905081d 0x13340048b9b05fa 0x81417282930992))) (q (q (w 0x2bc12d80a30bea 0x96e0b3887e8147 0x1e7a051c0a30159 0x2b42056c6a108c2) (w 0x31cc33442e58c3e 0xf2c17284610d56 0x2b40a88adb078a 0x8140048b2b16d6)) (q (w 0x2be05782fb099a 0xabc376846112ed 0x2bc3598c270d22 0x5fc26682050012) (w 0x2be26682050012 0x9242a4823f11cd 0xb9626682fd07aa 0x2ba1a5c4610ea9)))) (q (q (q (w 0x118433440af85ca 0x135405683cb0d16 0x2a2c3b342e589a6 0x130426a8491149e) (w 0x133410280090032 0x1b6c5a6888f0eba 0xde610280a3015e 0x2400c84c115b5)) (q (w 0xde435e84cd040a 0x28c05786db0eba 0xf2c12480c48147 0x1d1a057c4d709a6) (w 0x13243d740c58992 0x2bc26984970f42 0x3160628748815f 0x17d42d680ab10c1))) (q (q (w 0x299408e40ab885a 0x135c2698553078a 0xb8405583798bee 0x1334057842d0996) (w 0x1ac423087d88157 0x125c12482e4815f 0x2ac5cd84c9015e 0xabc26682050012)) (q (w 0xb864978b6a8157 0x2a5a1a5c34b0d31 0xb9426a8535078a 0xd2c5cd84c905c2) (w 0x2bc26682050012 0x133445882050012 0x133405588b109a6 0x29ea055c25b055e))))) (q (q (q (q (w 0xb8626b84d3092e 0x2ba055c0ab17d5 0x1eba1c4c2e5092e 0xb821eac6b108a2) (w 0x2f944dc42e18712 0x7d41008391161e 0xf145368565199e 0x9242d184d50486)) (q (w 0x1334102800905c2 0x2ae5f582af0156 0x134c24b884306f1 0xabc05584c91736) (w 0x1334102800917d6 0x168c4f040ab84b6 0xbe40fb824983fe 0xbe40bf425b8156))) (q (q (w 0x1334102800904b6 0x62434840ab8156 0x5d4334418982f2 0x1aa20c4c1890cda) (w 0x25fc3b6425b88a2 0x81400486db0032 0x195433b4379899a 0x13543b383c50796)) (q (w 0x1d7409e8497162a 0xde4228875f0992 0x643b687410d36 0x133410280090db6) (w 0x1db21bcc0a30156 0x4bc58a4389892e 0x27c32a8ccf0ece 0x13541e283cb0cee)))) (q (q (q (w 0x24cc3af84c90eba 0x1a6c36d80190712 0x2ac26682050012 0x38204fc3790146) (w 0x28e0ac815f084e 0x248a055c2ed157d 0x6541c64379804a 0xe36181809e8713)) (q (w 0x2c22207c3a30975 0x16ac3aa4459832a 0x3fc313445d8e9e 0x16ac3e4446181fa) (w 0xf2c34444878b52 0x2efc36844a98f3a 0x1f4a260c7550fb2 0x118a286c75703ae))) (q (q (w 0x16c43ce4463890e 0xddc3e744878f32 0x14de17d8ac286ef 0x15c64d18bc9175d) (w 0x15d63e385b70f51 0xe061928381002d 0x1b122bbcba90f51 0x1d222bcc6cb0b6e)) (q (w 0x1b122dec69908a2 0x1b0a2e0c68f08a2 0x1f42291c6cd0a46 0xd9c01f45c38b56) (w 0x21fa1b3c0b1016e 0xe7451945c585f2 0x29e00e80a68baf 0x6da2efc2730e49)))))) (q (q (q (q (w 0x30cc2a043898712 0x17ee0668be88a83 0xb6a2fec5ad1171 0x9041a942db8502) (w 0x180e19e89f086a7 0x1f82302c1771671 0x16ac2e5460d82ee 0x15ee27d857a8c1f)) (q (w 0xd4a308c337154d 0xd8c48a435385e6 0x18762dd891886c7 0x2b6a301c3350c05) (w 0xcf401a462182de 0x189660d86e6806b 0x160a317c2e3127d 0x16cc3754635864e))) (q (q (w 0x3a45ec46378dc6 0x1e8c3728b9b0d4a 0x19061ca87728c7b 0x1fe4321c1ef0629) (w 0x94400b464585e2 0x1d24227874a8c8f 0x130626086ec8c9f 0x1f22328cb830dd1)) (q (w 0x1f3232bc7cf0a9e 0x1ea2331c7d30a9e 0x15543ca46799946 0x15543d0467b8f66) (w 0x1a0409886e48d07 0x113c3d74131836a 0xbe442746958f76 0x1d442a7874e8d93)))) (q (q (w 0x1b2c2a786cc8dab 0x1bd60b486c68de7 0x88237dc0d31469 0xbe443b46fd83be) (w 0x1c5e15683168e1f 0x203c30b80010379 0x412000c1ad0c16 0x71c00084f909fa)) (w 0x9c4162821904c6 0x4f42a981d71012 0x3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486142927112155422734),(4,15033811097),(12,864774697848676383),(13,7084252339176946802719),(15,842261101785858196),(16,123152685072471),(22,109413756493959),(25,24179697096512638378147847),(26,1008923428546789520),(30,13825851503),(34,2535588434585796994196948690468930),(35,117660227911766),(36,83569393803297),(44,1062978719843991756),(46,601709890642780653209114591366),(47,129206509346992),(54,15771770961),(57,828762948562706567),(58,102815746990219),(62,139103993348302),(64,1099011914909302966),(71,106115422748817),(73,75264635291046463315312792),(75,113261375783055),(76,117659959230615),(78,37782990583550374381355039),(79,100611824025647),(80,58639839069355527435075730),(81,56825417187140972361957516),(83,14026924169),(85,1094503915020837047),(86,9150512885652569923662),(87,9298275989428407902297),(95,7600761173241754034209),(97,65289816507427531120648328),(98,102260353384506),(101,828762948696760467),(103,116009685147786),(107,3394471143134332133395),(115,963870386016215063),(124,62266763908438938018504736),(131,8929066404873044705419),(135,123151745474607),(136,134702188167317),(137,534855084482648929719622893718),(138,102816082436238),(139,12214714398),(140,123156980220000),(142,1135035756072149085),(143,65289927305010855409795206),(152,123155772473377),(154,9335174031210079281335),(155,10469466139),(162,12483526811),(163,98410317701146),(165,932333094333194382),(168,481938491744444445),(169,8264983604474263158880),(178,292187097941491954609080025119),(191,85772108308513),(196,83572548182049),(210,138546787508271),(212,1135021465038454890),(215,33249039099598207279423517),(216,1819509228529057826),(218,85771571437601),(219,117660630597718),(220,1008906379471880279),(229,121510196502728),(231,73450139590326567721648266),(232,139103993028762),(234,113261912449102),(236,68010194893609404044935313),(259,14362271774),(260,9150639005139001606187),(261,7896048723000072126550),(262,1139547609419653304),(263,1139547611231772829),(264,118209714700366),(265,14362787950),(269,465521978879489530049099808910),(277,846779546229506194),(279,292764215100571665),(291,927843781712404495),(292,9298010290246680059936),(294,9150512902143969075257),(295,36272091640008663909163026),(301,684603224963620951),(302,1135024766056366199),(304,139101241475229),(306,702640713217089569),(309,129206375235771),(310,563009331076210741),(314,436884902009831455),(315,73450582433781526690152601),(316,139103993200745),(317,963817603619627037),(320,12550643851),(330,129207784399002),(331,114361760088218),(341,16644489326),(352,8265010643116403949720),(357,100063545024566),(358,129206375022737),(359,6936818042713054355603),(365,1139539912770936989),(368,76171477148607293730594848),(370,74961001559291691874877472),(371,136355683942519),(373,60478441676814),(391,138544975421470),(396,128657893744736),(400,1917155),(409,14794739153262386675778),(417,16242098295),(420,864776896872423488),(421,9150422813660022513722),(422,12027736550504451858438),(423,113263121064070),(424,515045625707268683784990580870),(425,129205166907537),(427,9335115465721481019579),(428,963856087936147489),(430,103366643802259),(431,15839338695),(433,1135044011537080521),(434,136903225057464),(435,53198639705774138227523718),(443,133056611410026),(444,8965959893569615552647),(445,12175328513094859710474),(448,1058459725509836934),(449,113263389532298),(450,128656552321162),(452,963872585375948886),(454,106115153797167),(456,10470252679),(457,16242098286),(458,64877025058838),(459,8965680623106939904031),(460,100066028085276),(472,58829241442374),(486,63229099958351),(488,136354475130976),(490,9298122867041077305433),(492,16644546736),(498,73148645694400096561938462),(499,12483518599),(505,129756265291952),(509,282280555275775397087943393298),(512,117661972979858),(513,133055135768722),(514,133055269986450),(517,16643973150),(519,1135030266232471761),(520,3800385093794521276447),(521,16643899422),(528,133605831155925),(541,16241246295),(548,14362787959),(553,1425454),(556,12953297041),(558,136351925067834),(560,1022435325195247754),(561,16644980855),(563,977399330331181209),(566,1013429225385042039),(568,8265006086733238370336),(573,1121520016837673154),(574,129758144512189),(579,133054732361806),(592,123315045737123898500644930),(593,8265006115321681739856),(594,113257818808398),(595,4243233078744013488178),(596,8929151952371149709393),(601,7084252339178557669407),(607,138553499295900),(608,9298276008122253246514),(609,138553297805468),(632,116562259927174),(633,16980443344),(634,1982691),(635,1090000867430719627),(637,66528373153880),(639,105561102934080),(642,846779546028187787),(646,9298212957725321977899),(648,1621353597059530792),(650,1089999766509469807),(652,16241836151),(656,58830449401898),(657,70729761208635094513082396),(658,6862891410292029530143),(665,85772310036623),(667,139104597401793),(668,136353804828758),(672,16980525249),(674,129206375235754),(696,1089973376754573486),(697,8929093429770149347488),(698,128657222721642),(699,8634085150470546735193),(700,117658214129692),(701,20605488398416545376658199142807961666),(711,1116992773347090489),(712,133055471313042),(713,13724918087124272185396),(714,119309226336310),(715,113263389532303),(720,1117027414004564156),(721,138548934877277),(734,7896044216647773003834),(736,7895909108658951888924),(737,1117021358435156071),(738,12953321629),(747,128657693171867),(751,83568722632727),(764,14351864145614343323654),(765,103366643605651),(766,544999332425170969),(767,1747451634491129890),(768,1842027226665910306),(769,136904298799280),(770,292766964282286097),(771,3350797),(774,292764765259030545),(775,544992736429408312),(776,1058473470882119885),(777,1139544311153205436),(778,846779546028261515),(780,262473513392659556898819031050),(781,117659959410774),(782,522480784532529207),(783,1139547061072363626),(784,53331682910237),(785,914334090999971996),(786,113255536713758),(787,124804368777350),(788,247614305056154502556540813318),(789,3187015),(790,14647165200672710262850),(791,562982391833157661),(792,14942313105852063088706),(793,15052993570294320398402),(794,134156727894211),(795,133055269232670),(796,1116998270905163831),(798,9150675054829426114656),(799,995414828620726448),(800,117655663566870),(801,106115489947808),(802,9335146982121907085472),(803,7158178974346951868550),(805,80273610948638),(806,80273610948710),(807,8265105217604838694970),(808,15704383518),(810,15772287121),(811,133056611369071),(812,1135043453593067613),(813,1089951383434608754),(814,8264843986837359870045),(815,63227824889878),(817,138554169589871),(818,1053922586415644778),(819,657604719695413264),(824,1008909132344713312),(828,128657222656086),(829,123159127646304),(833,1135020364117434471),(842,9298167937122211668057),(859,16644751470),(868,106114617442461),(874,128655343607866),(888,133605830336563),(889,128653330341916),(890,8264843959342521901081),(893,7785399794201909346459),(894,129204428857486),(897,37783285587324971690229791),(902,1094478076094898330),(903,106115221545117),(907,869295345208918169),(909,129207784562893),(910,4612231017210392879133),(911,16980344989),(913,9335151509363047932098),(958,481941790816600143),(1005,121510599205058),(1006,4464607518978239905862),(1008,292764765259038737),(1009,1117015863091576921),(1010,292766414593564689),(1011,436897547735801887),(1012,8965991418767879520390),(1013,15839617219),(1014,100615380738099),(1015,119311240405195),(1016,1058448728514674830),(1017,828762948495417479),(1018,114905475383328),(1020,1094478076094898346),(1021,995398333932773533),(1023,16644751479),(1024,136351656632407),(1025,136353804632183),(1027,16644489335),(1028,481917598943272974),(1031,34458075451054643992657938),(1032,109962371203209),(1033,13356089511),(1035,1062978716488294539),(1036,15772016779),(1037,16980541611),(1038,562985691509096480),(1040,139103993397456),(1041,1121523864993988761),(1042,1139547611231568050),(1043,139103993348298),(1045,106115221545120),(1046,136905573990601),(1049,1134987379708313724),(1050,864771402066083904),(1051,1008886590141939808),(1052,837749804301860922),(1054,12953518240),(1056,1139534415615557826),(1057,1135043459901522039),(1058,1117005969500332110),(1059,102262030942255),(1060,117659958960158),(1061,819735405792378934),(1062,96768768458891),(1067,1121530462063755417),(1068,9150593972441799458873),(1069,1117015867252465760),(1070,14315123807345938333762),(1071,117659422023766),(1073,136353804115998),(1076,1139547611231617208),(1077,106115422945458),(1080,1062978718233223343),(1083,106115490054319),(1084,15772237867),(1085,63228093325338),(1086,1139547611231748312),(1087,12953551008),(1088,16980123808),(1089,123708011634841),(1090,13825335326),(1092,128656685842462),(1093,1134992872366907451),(1094,837755299443515453),(1095,927847088032440384),(1096,130303940485286),(1097,13960077478),(1098,6493974576207536177288),(1099,117661569507414),(1100,927821796849270862),(1101,116562259886225),(1102,8634085096041432768608),(1104,932347939015483531),(1105,16644931760),(1107,85768752554011),(1109,106115422945434),(1112,138553498763357),(1113,15772238013),(1114,562985691307573277),(1117,517946946456313882),(1118,563013731270271005),(1119,563013731605815325),(1121,12550815898),(1122,9150454358654328242328),(1123,136905037054153),(1124,1135043453391888414),(1126,4353683833213707083801),(1127,932341891634348167),(1128,103908211359776),(1130,97311141593120),(1133,116562259992770),(1134,4058747597217444741134),(1135,130300517253180),(1137,129207784136843),(1138,76171477085526658552168480),(1140,129207784038539),(1141,544971292731113504),(1142,139103993348266),(1143,292766415130460189),(1144,123616354697178088592392221),(1145,139102985822269),(1146,139104597401820),(1147,463901001410535438),(1148,4353683833214512390169),(1151,12685009038),(1153,16980574383),(1155,1049405241550372920),(1156,16980246704),(1157,995414828352340162),(1158,136355281240264),(1159,130300517449820),(1160,8707727987383154073664),(1161,136905037045961),(1163,35667370430758769427669039),(1166,824256600021844102),(1167,684627416971264024),(1168,123709286916290),(1169,1094477526070509718),(1170,1094477526070542490),(1171,106115422830746),(1172,134698563764284),(1173,1139539912905294018),(1174,1139547611231781084),(1176,133605831188693),(1179,121502545149984),(1180,1094498968359362743),(1181,562985691509047327),(1182,8121114734),(1186,50582501416991),(1187,1013429226861772953),(1189,62868607263499693699891225),(1190,481935742965375005),(1191,11745411214),(1192,1900752),(1193,544983389170819097),(1194,16644702408),(1195,4353868498392762802201),(1196,70427603630808318149271692),(1198,4464643543925894299718),(1199,7919493167),(1200,396364600662482975),(1201,8121073767),(1202,1099011914909311159),(1203,133604756594739),(1205,4353827965996116664345),(1206,4058720588815631785998),(1207,4058720588815631900689),(1208,517962341497954329),(1209,7382687799),(1210,15839133801),(1214,544988887400054809),(1215,68725987016736),(1217,7919689807),(1219,436884902009831449),(1220,4612122903329330626585),(1221,114905475416096),(1222,1121530463540412625),(1224,50582501416989),(1225,8375353294700285845574),(1226,837771247530205330),(1228,436899747295928345),(1229,1121530462130856089),(1230,1121520015226929305),(1231,7382818903),(1233,101167352135854),(1234,50583038287903),(1236,517970587902730319),(1238,53331280240666),(1239,2515308503280075497729613917339700),(1240,995358745406431261),(1241,950360688727310483),(1243,68725986967626),(1245,68725986951200),(1246,7382818871),(1249,9298276039463033012434),(1251,436899747295649817),(1252,11678310537),(1253,129207449002173),(1254,1139543762403967177),(1255,15839396011),(1256,129758144364746),(1257,6912925775),(1258,1099011914909532372),(1262,13825335343),(1263,35667370430758769427931215),(1264,1062946275592994848),(1266,9335174031210079502548),(1267,129757943038097),(1268,1008923976020402319),(1269,121502545084448),(1273,101167352135815),(1274,1121530462130938039),(1276,7919722599),(1277,16980541628),(1278,58830046773327),(1279,121509995192496),(1280,116010759078035),(1281,6936818042713121456274),(1283,562985691509030944),(1284,4612203964823819771933),(1285,481930245407465503),(1286,1139547059126902984),(1287,133605831123122),(1288,7919722575),(1289,544988885588344857),(1290,106114684526745),(1292,1062963865631260704),(1294,8965919329282165276698),(1296,2312442302471295245170064052396050),(1299,7718420535),(1300,936845487905669180),(1301,53331817357341),(1302,4243233079294843084879),(1303,15772287152),(1304,806209212270927954),(1306,7158129430352400441490),(1307,12953542816),(1309,563013181178634269),(1311,136902151168160),(1312,9335174031759432679633),(1313,7718420567),(1314,15772483760),(1315,136903694680181),(1316,68724979916829),(1317,1062978719844114637),(1318,1135044011537268920),(1319,139103993299101),(1320,9298167905234562252832),(1321,53332220059677),(1322,15839396029),(1323,15772434619),(1324,1139532215182966941),(1325,139104933011676),(1328,563016481593196636),(1329,106115489857681),(1331,963855542610223238),(1332,9187451427390327849020),(1333,15839338672),(1335,1139544311555875029),(1337,7158178960051690094726),(1338,101709188136992),(1341,9298086833846011830353),(1342,139103993274569),(1343,139103993299131),(1345,1058449279075721355),(1347,129205569806490),(1348,1094477526137757862),(1350,8121073751),(1352,297140974715023048830643142690),(1353,7718420583),(1354,1121502422705299632),(1356,8929061901822569136274),(1357,136905573728345),(1358,1008927826257715356),(1359,1121512869408030896),(1360,1121515618656944322),(1361,1121515617918664857),(1362,1121502421899804825),(1364,139103993299146),(1365,1121523865061171353),(1366,1139547057717436570),(1367,1089974476467519658),(1369,702630265306365982),(1371,9335110974767915237570),(1374,1094477526137757870),(1375,1094503914685292727),(1376,15839133777),(1377,139104597401788),(1378,1139516821147631786),(1380,121510599155912),(1381,1121529913046393045),(1383,770176012641493006),(1385,96218408689806),(1386,13960224928),(1390,1058448728716075162),(1391,563016480384614425),(1392,436896997979717657),(1393,4058639506978097152031),(1394,873801142584434822),(1395,121510598287392),(1397,563000535318700064),(1399,1013431425616593053),(1400,292766414929133593),(1401,122105197422654854925770786),(1403,11745443982),(1404,15839396015),(1406,1058470171071824010),(1407,123707272847414),(1408,1139540462862295197),(1409,33249039122131600391012383),(1413,8117414157133615882380),(1414,16980345009),(1415,103366643761299),(1416,1117014217583075528),(1417,990879889489084564),(1418,58830046748698),(1421,8117504253868194504717),(1422,16644931759),(1423,8265082710607321956496),(1425,8966135548799832473746),(1426,139103992782941),(1427,15772434634),(1428,73146875099734884410867846),(1430,9335151502765642449052),(1431,8596714223584733315110),(1432,12953542840),(1433,35667554925223303713710118),(1434,481918149437308975),(1435,73146875099734884410867855),(1436,292766964282294289),(1437,129207784546474),(1438,113259361722383),(1439,9298167932721748885536),(1440,6789226073518462427162),(1441,8264843975289668640829),(1442,123158188392481),(1444,15772434602),(1445,1099011915513610422),(1447,7158183480145401471146),(1448,873801694353686703),(1450,1139547061408850107),(1452,873794546387083410),(1453,1135043461848514738),(1454,869298644347969711),(1455,436899746691678225),(1456,130304678707370),(1457,963875878675734592),(1458,1139543759182545066),(1460,16644923568),(1462,4058639506428005761055),(1463,1008908581582118970),(1464,968374537145409671),(1465,68725986967578),(1466,123153423458400),(1467,1139547611231781052),(1468,8670987641421523443850),(1469,1058470170803527855),(1470,123709286932626),(1472,9335115465721481019580),(1474,15772434607),(1475,123153423384672),(1476,16443531443),(1479,7986896926),(1480,16980246717),(1481,136902151200951),(1482,9335151509361906958493),(1483,436884901674221593),(1484,869298093920854161),(1485,1117015867252736089),(1486,15772016782),(1488,1135035757279961163),(1489,7896134288640320413774),(1490,9039854957905986379926),(1493,139101174431919),(1494,96768768655499),(1495,1089973376754573478),(1497,12214788126),(1498,123709084262415),(1500,53332219781149),(1501,136353804632174),(1503,562982392370028573),(1504,7919722543),(1505,563003285641371677),(1507,114912791191690),(1509,101167351849095),(1510,1094498966211616915),(1511,7158129430351393734795),(1512,1099011914909589718),(1513,134700376170642),(1514,133056746578090),(1515,8265105178570498179094),(1516,8929233055646141317142),(1517,9298122849998177460310),(1519,129757473013921),(1520,85772310077578),(1521,106115422945455),(1522,128103306305670),(1526,968375087236792473),(1527,16980345019),(1528,9298276039463032807607),(1529,139104865894588),(1532,102815746990234),(1533,96218677125259),(1534,963823652343128097),(1535,1094477526137757831),(1536,74961665921305920362217504),(1540,75263934283242612441890950),(1541,9298262511619103187123),(1542,102816284008587),(1543,824254950485901447),(1544,11745444006),(1545,103915594236043),(1546,842270998262898835),(1547,842274297670353043),(1548,968375087236792467),(1551,851249057170874460),(1552,9335115460773275992240),(1553,15704383535),(1555,16980123832),(1556,1139547611231748280),(1557,1008919573410086987),(1558,436889849744842781),(1559,9335174027362258354361),(1560,481935742965604383),(1561,16980582593),(1564,67706708771828323725033504),(1566,37783027332907939756507167),(1567,1008885483583037465),(1568,1116992771199459367),(1570,13087752347),(1571,4058639521273291857951),(1572,33249260460538089729024031),(1575,139103993348283),(1577,292766964819157017),(1580,102262568050746),(1581,7919689775),(1582,123153221943343),(1584,9335174032308450222274),(1585,8633571670289206075406),(1586,128656685785135),(1587,83569729347617),(1588,869298093920878737),(1589,56826413437437686773571754),(1590,138555110088899),(1591,1099011913835569335),(1592,463918595744325646),(1594,1067467471634702478),(1597,139103993200816),(1599,123617277192009961460531234),(1606,1058442681200525451),(1607,932341891634380939),(1609,113811198886023),(1610,138546787573847),(1611,797205857883873312),(1612,1121530462734844057),(1613,963870386016665623),(1614,129757473013905),(1615,1094498968627724434),(1619,85216178167858),(1622,12215181455),(1624,106114617417881),(1625,1099011915446403284),(1626,139104933011644),(1628,129758144315567),(1629,8965680623106604359711),(1631,15772238001),(1636,1139540461117472944),(1639,15906332826),(1643,133603213631642),(1644,15704440879),(1646,15704899702),(1649,11677851751),(1652,12214788183),(1653,136351656558679),(1657,68727262158908),(1658,139104127246514),(1659,11677851755),(1660,16241320023),(1663,138546787565615),(1664,139103993028764),(1668,136903426326673),(1674,391843957598208031),(1675,806192165813674015),(1676,79172823867408),(1677,1139544312159625399),(1678,67705158993093764248363040),(1680,113261912375374),(1683,123157517025376),(1685,297135834677153678528155500568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088249 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f32082c5510f31 0x193c3aa41ad8d06 0x71e40b8750837b 0x3232131c2551831) (w 0x12436d4271810e 0x18c0d144f98032 0x1a6227ec0b9016a 0x248a2a9c7410316)) (q (w 0x10942c3460b8386 0x78417a82d48c2f 0x1a0e56782d68c9f 0x327a38cc64705a5) (w 0xb644c3472584a6 0x36c0c781228e63 0x6e00d86da8e87 0x5623a4c3fd0b0d))) (q (q (w 0x5ec3594759831e 0x6e00d8797830a 0x1b823d2c17b0c95 0x1b9a3dfc75d02f6) (w 0x20d23efc76502f6 0xbdc38c47a58f4a 0x9b613683088e33 0x1bb23fbc1a306cd)) (q (w 0x153c3b347fd82f6 0x153c33248058eca 0x28341a0480b8c9a 0x20564bf8756901b) (w 0x1d1a40bc53f1639 0x26ca40fc74f0aaa 0x2804594482981aa 0x20c65b1875c905f)))) (q (q (q (w 0x2dca082c1050f8d 0x15543cd483b87ea 0x416082883f8a9e 0x2f32427c97f0cc5) (w 0xeec1c1485181a2 0x214e5fe875e8777 0x21563748b150dc1 0x99435e81830ced)) (q (w 0x14c41b783b68307 0x85410b81d30a0e 0xb0a132c0850aae 0x1f923f6c3090fda) (w 0x6fc6494861844e 0x219e0b986a090cb 0x1d22112c1db0449 0x8c442647498b3a))) (q (q (w 0x21b61ff858a909b 0xd841a7486f84aa 0x1b0c5df874690e7 0x177c64d48758dc2) (w 0x221e19089308bbf 0x176244fc58f0619 0x10942c448a5856a 0x5459148a98832)) (q (w 0x492456c329064e 0x14ec02c48af81c6 0x18e631c8728916f 0x22e63e98b150f41) (w 0x1aea460cb150d99 0x232e3a38751129a 0x30c43d048d38db2 0x2c5246bc6ef0fa6))))) (q (q (q (q (w 0x5b433548d9826e 0x16bc508466b82ee 0x1296252879e8b5f 0x1d92470c3ef1349) (w 0x103a473c7290b72 0x16e4508440f806a 0x23f64a286e491f7 0x1b92480c7b51856)) (q (w 0x6260c486a5187e 0x24162a8837312dd 0x1ba439c84110f8d 0x1efe3df87948823) (w 0x24563da817b0ecd 0x1ba248cc1730d49 0x5a436d491b922a 0x1a3a497c6bd0d36))) (q (q (w 0xcf425d493382e6 0x325c2b249358676 0x12ec1d1893f874a 0x24c449f84ba9283) (w 0x24fe2078b450642 0x1d7436d8c310ecd 0x1314248893f1287 0x281c1138a28927f)) (q (w 0x24c44a049498922 0x1ba24a0c4c50642 0x25044a1495b93fa 0x30c448a49418922) (w 0x8ec00449438922 0xe8c1d2856512d3 0x13e419089310976 0x1efc49f89430dca)))) (q (q (q (w 0x161a49fc4c51282 0x124446f4147828e 0xb7c207894891bf 0x5c0458b9c881f) (w 0x1064212858704aa 0x8ec16682710976 0x9044c58a2e84e3 0x103e20784910dca)) (q (w 0x12ec20c8425028d 0x131464b85650746 0x103c46f813d05be 0x51e16f84c5127e) (w 0x6cc2988597043d 0x159428583a303be 0x2d2c29a850f09da 0x33cc2c685e70baa))) (q (q (w 0x1b9424882711766 0x104c4b480090dce 0xb7c49f86e509f2 0x87e2628147168a) (w 0x1ccc207c2710011 0x17dc3d986a50b72 0x2d1410f817b02e6 0x51e262893f028e)) (q (w 0x1ca4138809f08a5 0x2d7c33b85f70b72 0x1d943b0875d0922 0x87e0a384c5127e) (w 0x142405e834707f5 0x161c276850f04b2 0x101c21289310baa 0x8ec13882cd0976)))))) (q (q (q (q (q (w 0x26941b883ef0012 0x15ac248842d128a 0x1ca205ec4c5057a 0x1dac05e85b9081e) (w 0x87c5a284f912c6 0x1d743b086db0eca 0x131449f81470ec6 0x9d41498a68817b)) (q (w 0x87e1d189fe828f 0x9c63ae85550ec9 0x2f4442867b072e 0x8fc10f40bd898a) (w 0x131419089310976 0x1712166c0bd04eb 0xe8c588434782ce 0x28bc22c803486e3))) (q (q (w 0x12fc11f821f0976 0x2f626282cd017a 0xe34166c81708a5 0xe7465f821e880f) (w 0x114a209c4bb081f 0x21dc22945098e1e 0x16e4339838d055e 0x17140ab81950d0a)) (q (w 0xd1e1a3849116be 0x165e00680cd023d 0x165c12c89f5080d 0x12ec20c84250b0e) (w 0x19ec2298239043e 0x101e49a810513ba 0x25623b1c3710975 0x90c0ca8569154a)))) (q (q (q (w 0xe9e1d383a50746 0x6a22b4c49111ad 0x15a428b84d5078a 0x1db40bd8b5f0d1a) (w 0x1e8426287bb0922 0x9622b4c0bd0dde 0x258c3e648d78b2e 0x15a420380bd0fb2)) (q (w 0x17da46fc2bd098a 0x131415e8569080e 0x13143dd84bf068e 0x237c2b480bd0f42) (w 0x161c4fa88d6817b 0x17921a3c419084a 0x962203c2c30de2 0xf241fd456987fe))) (q (q (w 0x1ce21fdc409078e 0x2652204c7c70b72 0xac45f646f1819a 0x160c2b4858491bf) (w 0x2304361456993ea 0x16e433948c185c6 0x24ce0b68932927f 0x23f24a0c4f909a5)) (q (w 0x1e543da83730922 0x1a844e386e091fb 0x1f6c11a863e9287 0x136449a84850012) (w 0x160a242c0bd083e 0x1f6c2b083210b9a 0x136425d83a5087a 0x121624280bd083e))))) (q (q (q (q (w 0x12143ed8cbf0c7d 0x2f426c89351592 0x12162dc873e817b 0x1f1a4a4c1370915) (w 0x5dc33e45c38b86 0x26424acc75d0dc2 0x25a63da86c71856 0x1d84363816d0dc9)) (q (w 0x30c42e149778036 0x26944ad49798816 0x1e542a887b492b7 0x2386470844292f7) (w 0x12924c0c1050bed 0x25e6248898112f2 0x29aa4c2c23b14d5 0x19ec5c349878a76))) (q (q (w 0x2a7233dc4c50f72 0x262c486498f8676 0x13344c784910a76 0x27741664995817a) (w 0x7ac22942cd8bee 0x1f8c1b7853104ca 0x201c07d8461128a 0x16411384d311c2)) (q (w 0x133429d898706be 0x124416684a50816 0x265425c84b70682 0x7ae05e89790cf6) (w 0x2612132c0870f49 0x19ec27c80090a76 0x25dc25c84b70682 0x25e40f584c5168a)))) (q (q (q (w 0x144c42041eb817a 0x296233dc5d5059b 0x1bc441247e38a26 0x7dc10f48258882) (w 0xc8453784bd165a 0x17543f184c50b32 0x238605e81eb0b32 0x22cc1ce81cb0225)) (q (w 0x13144c7853b16ee 0x175441288e10fc6 0xaf40f5859910d2 0x26943704113817a) (w 0x106446b87488397 0x2f415e8371097a 0x110a0f5c4c5131e 0x162c2f480cd06be))) (q (q (w 0x296419085831646 0xfbc4ad81ca819b 0x7ac05e8491019a 0x31a40c440cd857a) (w 0x8fc4c341cb82ce 0x7ac06687e394b2 0x12f2066c113017a 0x131411c821f110e)) (q (w 0x114c1c6890083d7 0x7ae262849103d6 0x2e02470c1370585 0x7ac29d890d05f6) (w 0x7ae262898f017a 0x44a4adc2ad1755 0x9820f5c0cd03d6 0x27c48049798472))))))) (q (q (q (q (q (q (w 0x114c26283030922 0x44c0f580cd12f2 0x44c05e87e3017a 0x14dc19040cd83d6) (w 0x44c06685990ad2 0x2102066c0bd057a 0xa6c50c411388d2 0x2fe05f875c83d7)) (q (w 0x12f41b8c98f06e1 0x2f4066841f0226 0x1d744cc86a088d3 0x250453e89008a6f) (w 0x296426c84450922 0x2f423484b908ce 0x44c4b44569819a 0x44e05e80cd0922))) (q (q (w 0x2f408984b511f9 0x23f6258892a8227 0x250649584b906e1 0x2f4066811311fa) (w 0x23f653181888227 0x111424884d302ce 0x44c06684cd05fa 0x119c2b480bd08d2)) (q (w 0x33423480bd0972 0x160c1f789488227 0x2f42cc84910642 0x11bc05e8a590226) (w 0x12f2234c0cd0226 0x166420f8b2d1396 0x44c23580bd08d2 0x44c2378a59019a)))) (q (q (q (w 0x12ea05ec0bd019a 0x33619b8339098a 0x17a42958b150f09 0x160c36f813d019a) (w 0xca419383250ee2 0x1b6205ec491017a 0x253436d4113929a 0xce63ae87670d7a)) (q (w 0x24cc348817d0d65 0x12440894469925e 0x2f435d87510e8e 0x15a626284be88df) (w 0xb5203dc07b11b9 0x5540ab892f83b6 0x227e113889e82af 0x14da30bc4190c2d))) (q (q (w 0x24ba29bc795015a 0xfec269493385e6 0x29ca1fdc4890766 0x25263fc870d00aa) (w 0x13143b1c9350ec5 0x87a4b4c3211262 0x24c426284bb046a 0x4e41fd49798642)) (q (w 0x1b64123817b162a 0x114c1b984c50e96 0x1d1c3a8874d0e82 0x2f42b58491085a) (w 0x1cca123c979020a 0xfee3da87b311f6 0x1d743978b970d41 0x69c00f474d8f2a))))) (q (q (q (q (w 0x1a0c12b824101c2 0x2ecc0428b15025e 0x4143a684111302 0x12440048565044e) (w 0x131425d83a50746 0xc844988569048e 0x2542208c97908a6 0x10444b28abd0b9e)) (q (w 0x91c26284bb0746 0xc84498896912f2 0x4fc313424784ea 0x1046220892284eb) (w 0x226213ac14104e9 0xae2341c141027e 0x11742fb474d8322 0x30e2498c0bd103e))) (q (q (w 0x21c22a9c74b0aa6 0x91a4a8c3a5073a 0x27741554969902e 0x31ba4b4c96908a6) (w 0x1d8c4bcc419084a 0x1d8e49884c512d2 0x24c62fb8ae31765 0x1c9a4a1c9430f29)) (q (w 0x25a640f874f137a 0x95c0ab8b59003d 0x106421384250b0e 0x55e0f489510976) (w 0x22924c2c9dd1a41 0x74c49848a5884a 0xe7410f8531044e 0x261445284bb074a)))) (q (q (q (w 0x9ac550493193ba 0x2422989311592 0x25a449a856902ae 0x2f41238763098a) (w 0x12ec550834682af 0x55c26289350ec6 0x19d403d845284d7 0x74c10f83a70472)) (q (w 0x9ac1d2839d0a62 0x1d1c40f874f0e4e 0x91c3b18569017a 0x5542e2407b82ae) (w 0x15a40ab807b150e 0x32fc4f0407b848e 0x110c1a7800b0706 0x10942ec8587050a))) (q (q (w 0x14fc20784bb0832 0x2f43a589350922 0x5542078aa082ab 0x91c3b186d902f6) (w 0x131405e874b00f6 0x104a0aac0bd0e82 0x91c262815512f2 0xe34284415580f6)) (q (w 0x2820abc2af0e96 0x98c0ab825305de 0x131403d8155055e 0x1ee2b480bd0ec6) (w 0x2863a888fb0e9d 0x1d2c35d818515cd 0x1c9c050874682ab 0x107c46b40a1817a)))))) (q (q (q (q (q (w 0xdc425e84190e92 0x55e262807b131e 0x5ec123c8d5130d 0xa6c0ab8a590db2) (w 0x1c9c050807b0e82 0x2f4262874b0eaa 0x9ae0bc8b5e84c7 0x1ec13187e302ad)) (q (w 0x23445bb41578142 0x61443482930a76 0x1d043a586bb02aa 0x2964550882c82ab) (w 0x16640aa81858972 0x131405081571866 0x1bb2050c07b017a 0x55636887d1129a))) (q (q (w 0x55e35e894d0ecd 0x98e1d183a51431 0xb642f681f5169d 0x10941868309044e) (w 0x319438a8263097a 0x1d7412688450bee 0x1314050807b12ee 0x98e14d8262849b)) (q (w 0x27ea1a3c3c50c41 0x10941b8c30905b2 0x55414d8263097a 0x25dc24883390922) (w 0x55612684c500f6 0x1ccc35c81510dad 0x13140aa872f0e72 0x1acc0c0866c82ab)))) (q (q (q (w 0xd5c486424d8cd6 0x28403d898f0a76 0x1e520aac4c502aa 0x1ff43dc40bf817e) (w 0x1ccc0bd86d684c7 0xd5e481807a8673 0x1f1c35581bb1199 0x201c50843a78dd2)) (q (w 0xe9e40383a70827 0x14dc1d384130e71 0xd5c22980090b1e 0x1ec0aa84b50922) (w 0x12448c86e486af 0x12ee29d8870874f 0x241d3889f130d 0xd5c54183830976))) (q (q (w 0xbdc52c84b50972 0xd5e03d81550142 0xb6c3ae84130ecd 0x1ec050815506ae) (w 0xbc45018ac482ab 0x1e54056894285b7 0x2b417283fa815b 0xbc415c82c0815b)) (q (w 0x1ec0508155098a 0xbc411c8b508583 0x2840aa82c10012 0x2b2160c4c500f6) (w 0x12444628167032a 0x55417882c1098a 0x22056c07b0142 0xb0405681910d92))))) (q (q (q (q (w 0xb02056c4c502aa 0x1ec0aa80ad0fc6 0x55620f88a4815b 0x16640aa82f51659) (w 0x7ec5a74155898a 0x2417a81db16ee 0x2b405084c502aa 0x1ec0568c3300f6)) (q (w 0x1ec0568599030a 0x154c48180088143 0x124423784b50eaa 0x1fe2056c07b017a) (w 0x203202ac70d00aa 0x263c25e83a312f2 0x2b44bc807b098a 0x2415d41558142))) (q (q (w 0xbdc4a48b7117fe 0x2b41298155096a 0x2432056c0a100f6 0x1aec36c853b068e) (w 0x1d2c056807b131e 0x110a0aac0bd098a 0x1a6407d8bed0b02 0xd7c02c8293054e)) (q (w 0x1ec29d82471282 0x1b640bd87550142 0x296405e84c50e96 0x2f43a081550972) (w 0x2820aac0ad00f6 0x2b40aa807b1a36 0x1a641a589c6815b 0xc0c04f845312b6)))) (q (q (q (w 0x1ec262874b0db2 0x124405e80a1015a 0xb6c190886e82ab 0x1fec322418584a6) (w 0x94c03d80ad030a 0x55405580a102aa 0x1d1a055c0a1015a 0xfbc4fe40ad8226)) (q (w 0x175441283610886 0x12e452c8aa110d2 0x12443a880ad0d76 0x1d1c03d80ab0b32) (w 0x1b431040ad817a 0x83c262874b0d76 0x2f436c807b0156 0x1d2c3cb8b5f0cea))) (q (q (w 0x1d04056820f098a 0x2ac05e84910e8e 0x346c190406d80f6 0x30cc03640ad826a) (w 0x1ec05080ab015a 0x16bc295878480db 0x212c2f485990f1a 0x1d1406689390b06)) (q (w 0x4c00a83250ee2 0x1b4194800f064e 0x15443e9406d817a 0xebc26a407b8f42) (w 0x9460740a1891a 0x2b660986148157 0x188205ec5b113f1 0x1b2c37380cd9582)))))))) (q (q (q (q (q (q (q (w 0x1bec16b41138f66 0x1eda09ac2531272 0x2f436786eb019a 0xc8409a81ff0226) (w 0x2f65a782f30a2e 0x180c089c1fb118d 0x5560cc85c4826b 0x18d20c2c22508a5)) (q (w 0x177c36b42478652 0xca449040e781ce 0xb5e29f80588583 0x123a16dc53f13a1) (w 0x31c06f42e5827a 0x210217bc42b0b12 0x12b44ea82c1026a 0x19ea09ac599048e))) (q (q (w 0x1664123813508d6 0x1b2c171874e826b 0xd5e68a86de868f 0x1b8437488d90db1) (w 0x1b84317874686bf 0x1621b0c7a10d86 0xb121d3c3df0ab6 0x32b411043af826e)) (q (w 0x104e0ef83fb843a 0x158c1ed84f5074d 0x318c3d443a78aca 0x9cc28c441f86e6) (w 0x116c22f863288df 0x142640e87528977 0x2c6a29bc4c50685 0x12340a785e706de)))) (q (q (q (w 0x18020a7c133093e 0x106c20145538546 0x106e1f8824e8807 0x15a605a806b0345) (w 0x1f04186829f0aa5 0x125426a45818e0a 0x18cc2d7c3c70b13 0x1ab4264879d0b02)) (q (w 0xe343b4817b0012 0x1cec3c387c1040a 0x1bac29b87b708de 0x30c22c0ccf90f56) (w 0x12644c545c5892e 0x1c3c0ff86cf0aca 0xabc54a831702ce 0xe34229823908c6))) (q (q (w 0x1edc237873b0ed2 0x11942cb45df8a6e 0x132404a8d09067a 0x179e14580111052) (w 0x1e2414a80bd0f9d 0x97c29b846f0e76 0x13d414585e7146a 0x1cec1a18221037e)) (q (w 0x56a05ec78908de 0x12642ec86cf17a6 0x135c26a84450922 0x24402584a9034e) (w 0x3f400b8a3517f6 0x1bac0bd80bd01f6 0x177c18185370f6e 0x8840df87890686))))) (q (q (q (q (w 0x165a05ec46f0e76 0x2efc3eb44a98992 0x17340b085f30d9e 0x91437584a90fb6) (w 0x306441480d1018e 0x15942b18753002e 0x7cc0f881dd14d6 0x6fc05e81f503b6)) (q (w 0x1e24237873b0686 0x165e07e865a817b 0x88c5d6828f1796 0x11bc39d8343017a) (w 0x88e2648342817b 0x2f22cbc0ff0b2d 0x152466440bd846a 0x1ab43988789046a))) (q (q (w 0xa4c237873b0562 0x177c29b87b7017a 0x180e0ee8af68bcf 0xc2436782d90145) (w 0x1edc356818b116a 0x12c0d385df0a6e 0x443018087009e 0x2f415882930606)) (q (w 0x177c29b846f0e76 0xb3a025c5e70fae 0x9c10e42cf84a2 0xb640ed82cf0cb6) (w 0xc2411386cf0ea6 0xa4c18688b5103a 0x2f415886ad0316 0x14dc3db846f0e76)))) (q (q (q (w 0x12c2f387d70bbe 0x14dc39887b68097 0xac435682930bbe 0xb3e237873b017a) (w 0x2074113821b0ea5 0x1ab40c58293061a 0x11bc39d80bd0562 0x1f5c2ef85370f6e)) (q (w 0x12e167804b0bce 0x1f5c02581db0a11 0x1ab40c582930bce 0x11bc39d80bd0562) (w 0x12e2ef85370f6e 0x1cec07d84f90619 0xc0c29b87b708de 0x5ec37540bd8bbe))) (q (q (w 0x12e02584628317 0xf141ee83b50f39 0x1f2428381f50aca 0x86410a822d0d12) (w 0x12c39085df0bea 0x1e7210dc1ef03a6 0x12c39080850446 0x1eda10dc21b0dd6)) (q (w 0xb3e2ef85370316 0x1edc22f845b0b01 0x142602587210a6e 0x2bca2f3c4c90f39) (w 0x134a137c10d04de 0xb3c29b87b70926 0xa7c15181b08c07 0x2f413783088363)))))) (q (q (q (q (q (w 0x177c38287c10362 0x3ec356804b0e42 0x394237873b0686 0xf242f340bd859e) (w 0xe3c30180bd0c62 0x1e1c3e084d709a6 0xb3c1a185370f6e 0x1f5c25085e4817b)) (q (w 0x16341c383410b3e 0x176430086310a26 0xa7c0d883050bb6 0x1e1c3e087890526) (w 0x116c22f84450e0a 0x177c11485370f6e 0x3ec35680bd0a12 0x1c84237873b0686))) (q (q (w 0x13f20d8c4630096 0x1e74044856717ca 0x14dc3db83c5078e 0x1edc2c485df0606) (w 0xb3c07f85970a6e 0x1ab405e8509044e 0x11bc39d834301f6 0x152403282028113)) (q (w 0x22425d8c7f0fae 0x8a40d8830905b2 0x1ab405e8509044e 0x1f041a1859701f6) (w 0x11bc39d87050f0e 0x1c842ef85370f6e 0x22610d82cf0096 0x134c1e784930c65)))) (q (q (q (w 0x3ec356850909ae 0x1edc237873b0f0e 0x72413486010a6e 0x8b4382860d042e) (w 0x1f042ef86050bea 0x1c84044868900ee 0xd0c37582cf0096 0xcbc1988580817b)) (q (w 0x224344822d017a 0x22602587210bbe 0x2f629b84d70f6d 0x12843008c7f04d9) (w 0x1f0429a85490fae 0x14dc3db87050f0e 0x1c8411485650bbe 0x1edc26985df0096))) (q (q (w 0xf241e282270a6e 0x14dc3db80bd0f3a 0x152424b87d68363 0x1ab20e4c5370f6e) (w 0x31fc151821b8012 0x12c29b87050f82 0x12842ef830d0616 0xc2c16c85f10fae)) (q (w 0x14dc3db87870f82 0xf240e484910bbe 0x14dc3db80bd0f3a 0x14dc3db84d30362) (w 0x13243d540bd8446 0x15a405c41b199f2 0x7240278cce8393 0x110c06a882f0cb6))))) (q (q (q (q (w 0x1cec1a78be5123a 0x2242ef830308de 0x88e02585370012 0x19540978b150f9d) (w 0x1e740448b37199e 0x1edc2a487d7092e 0x144c111800d0a6e 0x8b434485650ace)) (q (w 0x89c2ef804b0e42 0x6c4231846f0e76 0x2f42228cf90f56 0x2a640978bf88453) (w 0x1f3c40881a3162a 0x19540fa81c918ea 0x177c181846f0e76 0x240d8879d0112))) (q (q (w 0x34114804b0a6e 0x144c3eb84970446 0x1a242b285670a92 0x14dc3db8227045a) (w 0x1eac02587210bbe 0x111423181b119f2 0x142410d41b1817a 0x12c29b81b10437)) (q (w 0x14dc10d41b1817a 0x26ec3db421b8096 0x188436742238a6e 0x1e242cf898d172a) (w 0x8a61e285370f6e 0x118c11482230fad 0x8b434483e91136 0x11140d883c50436)))) (q (q (q (w 0x177c3c486eb017a 0x177c0c5804b0e42 0x17dc05ec5370f6e 0x4943ed80ba8317) (w 0x86e29887ce8363 0x2c02111c011179d 0x251c27542298a76 0xe6c1dd419d833a)) (q (w 0x254427b838284d3 0x29fc62781d110e2 0xfbc637426d8a86 0x79c0488af684df) (w 0xa7e1288c148123 0x2872167c2831819 0x1af43b68303893e 0xa2c0df8646860b))) (q (q (w 0x1634137432f851e 0x27e04f876084df 0x2202ecae500b9 0xfd4515433187f6) (w 0x7dc0fe80ba8777 0xf260f78562878f 0xe0a1e7c4db1721 0x163c31c446f873a)) (q (w 0x13f616e88ba8943 0x2eba284c0790765 0x441c145378b9e 0x16063f587848ad3) (w 0x162600980150ccd 0x1e022c7c5130acd 0x2d1418645978efa 0xa4c2e785f31082))))))) (q (q (q (q (q (q (w 0x14642fb45df8a26 0x8d428cc4531846 0x7bc5bb84f511da 0x179e2a48b910aca) (w 0x2242d8888d0615 0xb5412f828d0bee 0x29644208b4506a2 0x173c1a0837f0756)) (q (w 0x2266118b770b3e 0x179c04485df0bb1 0x70c0fc8241044e 0x13d4476823508a6) (w 0x5c2b281ef16ee 0x13cc28985491722 0x2fbc2eb83508113 0x1dc404874105aa))) (q (q (w 0x22436d86770ece 0x13cc289801708a6 0x23b411a8241044e 0x7bc5c88b7709ea) (w 0x17b2044c5490aca 0x70c5878b770a6e 0x13cc11a80890a32 0x2e445bb84f511da)) (q (w 0x2262a4856503de 0xa365c88c2f13e5 0xb542f88a590721 0x342f3828d04be) (w 0x2e440f78b770112 0x13cc28985490aca 0x3c40585f68113 0x1e042db80150026)))) (q (q (q (w 0xa3429d87ea851b 0x22604484c90eea 0x153c264899f0ee9 0x2a4c3c4428d8b02) (w 0x14ec2ad880b10fa 0x4c00a8781051a 0xc24238428d801e 0xf741ed8b45078a)) (q (w 0x236a1a8c2d90112 0xa341a88293041a 0x23bc363420d8112 0x2e021a8c7610e96) (w 0x83414683d70a92 0x314c352420d8112 0x29021bfc7610e66 0x834248828d18c2))) (q (q (w 0x1fac5c040898112 0xe6c02c420d8a76 0x5f41b8428d8a56 0xac45ca86a10d86) (w 0x17542ec85130526 0x1c521b8c5490ee2 0xeae08289dd170a 0x17da1ebc23516a1)) (q (w 0x166427a83ab090e 0xdc6044875d06e2 0x262a238c0891a42 0x2e543ca8b91017e) (w 0x24b42898491026a 0x13d443e859916ee 0x11c4082853b0ee2 0x22423883ab0112))))) (q (q (q (q (w 0x48457784ea817f 0x48603580bb0076 0x11ba238c16d0619 0x32fc53f81d100ae) (w 0x4fe09f8c9e89e7 0x21d412282bf1439 0x127c3708747027a 0x5b436142bf8d86)) (q (w 0x94c06581ce8a33 0x73e20f83b28197 0x2d3a20fc3dd0ac9 0x2e229bc23905da) (w 0x2d422cfc08b006e 0x15940ff823b0eea 0x1c5c02345d78476 0x23c42945df836e))) (q (q (w 0x177c2eb83eb0f46 0x1b8a2ebc23b02ce 0x23c3af45df82e6 0x175c35181670bbe) (w 0x298c5ae83168baf 0x8ec2eb81b7008e 0x5a437145d782ce 0x1b1418b82ad0d46)) (q (w 0x6dc02383890486 0x59c047424382ce 0x177c3af45e78486 0xfac09045df8bce) (w 0x175c0b387750012 0x1d7c1ac85df0d46 0x9ec3af41218bce 0x2bbc0ce427b8bce)))) (q (q (q (w 0x2dc05c83a90076 0x179e1058cce86b3 0x2ec09583a9128d 0xd642f38037004a) (w 0x1b1400483eb0aca 0x177c351812104f6 0x90c2eb81670eea 0x8fc50a41218482)) (q (w 0x19fc37181770ebe 0x5ac37142438242 0x48433f82430d8a 0x1a8c0b886e28487) (w 0x486090867f0486 0x38a121c1ef05a9 0x2dbc46540e3884e 0xd660ed853684f7))) (q (q (w 0x22213c0090905 0x2a8c4344483833e 0x175e090830c8a6f 0x7bc0fd8b77155d) (w 0x179e0ed83fa8bbf 0x17da023c235008e 0x11c30d45f38cf2 0x162c4288400808f)) (q (w 0x8d42f342d385a6 0x114a301c4530803 0x1134319461587ae 0x15441d94447888e) (w 0x18a4219444d86e6 0x33c19089388867 0x186e0f381e91512 0x18a63aa829b0e81)))))) (q (q (q (q (q (w 0x1aea317c1330d99 0x1b4231ac6b3128a 0x2a3431cc76b02da 0x643b046458242) (w 0x199e68a86e48033 0x31aa335c5491145 0x2f8c11881db05da 0x1bee22b896a8cf7)) (q (w 0x2f2382c92b017d 0xfbc24747158b62 0x31ec4c3820c8e2f 0x14ce0688532841b) (w 0x48c093836b1215 0x14e02982688247 0x18fa093c4c70011 0x1c542fb42698fb6))) (q (q (w 0x14ec2c0436b8c9a 0x18fe326880b0a9e 0x202c2ab8b7b0e25 0x189c129864d06d6) (w 0x1c4e1288017064a 0x1cc621f8c09084d 0x1c4c03981ef0155 0x5cc00c4073850a)) (q (w 0x6627c86a50dca 0x1c4c07f834319b1 0x22743d940ab84a6 0x13d452b80aa8e27) (w 0x1ce039845304a6 0x121a055c65f0ebd 0xd0c1bb8b150992 0x17c409784910bee)))) (q (q (q (w 0x94c2a482f50c9e 0x2b42298c2300e6 0x23b2327c28700e6 0x94c32781ed09ea) (w 0x2a8c08141ed80e6 0xcfc398464f9542 0x4c00582510c9e 0x29342898287015a)) (q (w 0x1cc142825303da 0x1cc626283928c9f 0x22fc36547499846 0x1c543b287cd0f66) (w 0x2e4c229874919b2 0x17642c684f51692 0x7b40f0864f00ea 0x1cc14280ad04a6))) (q (q (w 0x5443654075850e 0x54638a83770dce 0x17620f6c1e10405 0x1eca1bbc5910806) (w 0x1b920a8c71502a2 0x2d0c3b0430f861e 0x59c0588b448807 0x5060a088b08163)) (q (w 0x1a121f2c3e50dd5 0x16463b286e70c0a 0x196005806506cd 0x3362327c1c3051d) (w 0x78427a83431692 0x114c26482530e93 0xc2404f40918122 0x333c234856507d6))))) (q (q (q (q (w 0xac414982810482 0x2c32782af08a6 0xb64048809700ea 0x146028804f05aa) (w 0x1cc43b1c30d013d 0x13dc4718c650f0f 0x89c0fb81fb05aa 0xe4a27bc46903c2)) (q (w 0x158c29f878d820a 0x136c202842b0b9e 0xf7c490847b098a 0xb240f644058026) (w 0x2c7c2a5806900b6 0x10140d1806507da 0x784028836309ee 0xabc229828101be))) (q (q (w 0xac412880910526 0x94c03a800b0c9e 0x19f458a868680b7 0x27c3b18141045a) (w 0x13143a44065825e 0x333c10080b500ca 0x2c2b3856517ca 0xac415784690526)) (q (w 0x1960f084f51692 0x277403282270f0d 0x144140846900b6 0xa4c15882af08a6) (w 0x24400580750c9e 0x5442fb405184a6 0x17642228b3f00b7 0x94c4bb80351816)))) (q (q (q (w 0x4142b28731020a 0x2d6411a8819199e 0x2b414082831662 0x94c02881e717f6) (w 0x146048801304a2 0x1963af84c5013d 0x114c004838d0c79 0x1a633d82531726)) (q (w 0x1edc3ca85a912bd 0x1324229838d0f72 0xabc33d825300d2 0x7a429640699662) (w 0xabc034886a8123 0x37e0fa88a2815b 0x2b417682d103de 0x1324036406980d2))) (q (q (w 0x2e6c0e584d280db 0x16845d582ad00da 0xbec2f685f10922 0x132460040ad8a92) (w 0x6443458b5f0f3e 0x125c3648167032a 0x93a0a0c0ad0fb2 0x1794060840d0ade)) (q (w 0x130417184971456 0x1f640a086d104e6 0x3060348755015a 0xab418b82370369) (w 0x59c364817f02ce 0x71a0a8c4530283 0x23fc33a8095120a 0xc4436c819b03fe))))))))) (q (q (q (q (q (q (q (q (w 0xab43f984c9062e 0x113c1a581bd018a 0x134c03482310182 0x2b40a88757092e) (w 0x882062c06908a6 0x194206fc23101be 0x22141de83c105b6 0x19e42648104832b)) (q (w 0xdbc1e2844f05b6 0x6544a284d509a6 0x37e06f80c10bee 0x159429a85e10f99) (w 0x135426983c50b7e 0x30406f85ab0462 0x210c4834195815a 0xb841e284c90ace))) (q (q (w 0x64414980af09ae 0x125c458870f08b2 0x8c406080ad032a 0x12c50e87cc815f) (w 0x8742d485ab0506 0x4dc16c81f101be 0x1b2418b83150b46 0x54411880c5015e)) (q (w 0x12e22980c1015a 0x12a056c3bd0ac9 0x1c3c124404b840a 0x2a541578bab0282) (w 0x1e8a025c04b0462 0x1e540d08c7111be 0x1c41e283bd0152 0x1ecc5df82450aca)))) (q (q (q (w 0x23fc3dd86c70dca 0x2eac387831703fe 0x1d2c11882af152a 0x228a054c0690096) (w 0x1ed2057c0a90462 0x14fc060c7b313f2 0x1ee45ba804b015e 0x1d2a025c04b0152)) (q (w 0x2efc37240a991c2 0xbe436389a3048a 0x8fc61383110f76 0xabc02580690e96) (w 0x2be0258453071a 0x1ee45ba804b0231 0x12c229838d015e 0x2be1fa84a68097))) (q (q (w 0x2a42062c5970f09 0x53445e8aeb082a 0x1c0437387bd0266 0xba445a830b039a) (w 0x127c2d685b70b66 0x4fa06fc5b70eca 0xbcc55f870d0642 0x33e4129842d0af2)) (q (w 0x3164216844901be 0xac423f85da8233 0x506157882a827f 0x15e41a384e9029d) (w 0x11ec0a084e50332 0x1ffc2db87810892 0x127c2bc4141885a 0xc5c16c81990bca))))) (q (q (q (q (w 0x27d4118858d152a 0x11243ff82af0282 0x106c2f24141885a 0x127c06b8bbf1492) (w 0x10b415e8579068e 0x16b42db85b30b76 0xc4c16c8b4081af 0x1aa40a080d70332)) (q (w 0x112415e82af1106 0x17d404e87b3027a 0x35e21687ff0b6e 0x147421a834506f5) (w 0x164c31985e308aa 0x2694247849b093a 0x18ec330800507ee 0x2bc40e68601101e))) (q (q (w 0x16ec074881d140e 0xb7c09e85ad0b66 0x281c0e68d2a800b 0x1c042d685bb103a) (w 0xb1400285b70f7a 0x4f43de877f0e02 0x16dc06b876505be 0x1d9416f813d0586)) (q (w 0x16dc37385b701ae 0x2f02002c5b70f9a 0x33436140d78b6e 0x1e720a0c1ff019b) (w 0x1e4c1b0887b057e 0x1b843a3813d098a 0x131c36187a1093e 0x53602581550096)))) (q (q (q (w 0x8fc0a68c330cd5 0x53e03a828e829b 0x1e4c0aa8a3b0d85 0x1e84370879d098a) (w 0x53403484c70a82 0x1fe40fa856482a3 0x28dc11f82ed09c2 0x1a60a6815100d2)) (q (w 0x17ea0a6c02706f1 0x1b820a8c29f03e2 0xc24182415590ce 0x189c19389388323) (w 0x1a6a0cac5fb002e 0x666184876b0bfa 0x6520a7c14f0511 0x5ac33b419580aa))) (q (q (w 0x66e12686bd0db6 0x160a0dac33f0c21 0x30cc05f41c78b32 0x72e0368bd0817f) (w 0x311a0f3c0130445 0x3c31f41ed8ab2 0x8b62ab88dc8447 0x12a20d5c1ab0c31)) (q (w 0x30cc38240d581aa 0x9260fb85de846f 0x882126c8a905a5 0x4c111424f83d2) (w 0xa2604284528447 0x662156c39f0709 0xbd42f741998942 0x12c26286b6855f)))))) (q (q (q (q (q (w 0x114c40b87c6857f 0xafc2a885550ab2 0x1bf4229406980d2 0x142215fc071010a) (w 0x142a164c3ad1856 0xb4e3db87150e26 0x2f7a170ca3f00d1 0x8fc0348a9503fe)) (q (w 0x1d12025c04b05c2 0x11ec070815b194e 0x13a423a847f09c6 0x1dd406b878480d3) (w 0x2d2449084c50f02 0x1a42ec8b890b36 0x7f40f882d907be 0x7fc0fb8565048a))) (q (q (w 0x2cd43c240698602 0x268c122874501af 0x181436c42e188a6 0x56c09782c30cea) (w 0x244d18245034e 0x87c229804b013e 0x384170889b0682 0x2e242cd8b490012)) (q (w 0x15940fe81f105b2 0x1a418081ff03ee 0x268c2b8845304aa 0x10f421342e18096) (w 0x1eca182c5830842 0x277c3ca431389ae 0x277418985b709ae 0x56c02b8bc68627)))) (q (q (q (w 0x108c1c4831302ce 0xee43f78b1f08ca 0xc1427683210a62 0x1f6c2228453078a) (w 0x159428781fd03e2 0x1a418081ff03ee 0x268c2b8845304aa 0x144c17085d90096)) (q (w 0x1d1429780d680d3 0x114c0348329064a 0x268c12281f105b2 0xb4c3d9406983fe) (w 0xf540a383e481af 0x1764221858d0686 0x22c41bb84d1088a 0x27c1288075048a))) (q (q (w 0x6cc61180d70096 0xb640048453029e 0x53c40982f3157a 0x53e262878c828f) (w 0x295c0a382d387b6 0xf140348abd09ea 0x268c0ff81f70aca 0x7fc0fb85630a1e)) (q (w 0x24b4123826880d3 0xbd42b8859910d2 0x1a60ff81f700d2 0x81c3b287e70f65) (w 0x26040a3c04b0b6e 0xc842c1843d036e 0x7c402587ef0a62 0x158c2e68445078a))))) (q (q (q (q (w 0x7fc0fb856509be 0x161c04387e885c3 0xef41708417006a 0x17342b2824709be) (w 0xb860ff81f70ac6 0xc063268c711131 0x1e5437282c90d01 0x6fc17042c98f6a)) (q (w 0x1a40f88af7043a 0x226c04a42e183ee 0xa1c2c54305802a 0xc043ba83138886) (w 0xc9429883270642 0xf140388305002e 0x6fc2ec859b09e2 0xc4c2208ba48603))) (q (q (w 0x143a743058bb2 0xed43cc43138b6e 0x17dc2db81470862 0x4141828147836e) (w 0x4c40c89210642 0x166c27880ad0602 0x6fc02582e10bb2 0x7c457b8071043a)) (q (w 0x7fc0348565078a 0x33c49c40ad83ee 0x305c1458c0d0c4e 0x8740df80ad04a6) (w 0x2b603481f703e2 0x33e60b880b06d5 0x202c32d87151665 0x33a170c64d0cca)))) (q (q (q (w 0x1d4606821d037e 0x1a404881f703e2 0x1d605684f503fe 0xa2c128805105c1) (w 0x6cc17a809100ea 0x143c0f8821d037e 0x7fc0fb80690ac6 0x25203ac0ad09ea)) (q (w 0x35455083e307a6 0x29ac57b85f70686 0x8740df81ff0aca 0x5403481f703e2) (w 0x1d4145825f0022 0xef40824091815a 0x7c457b8091019f 0x7fc0fb80690aca))) (q (q (w 0x13d429680ce8123 0x3cc27c40cf8aca 0x35602584d70f4a 0x35c06a8bfb0945) (w 0x143c0df81b30096 0x87406783c50ac6 0x159427a852d0122 0x7fc0348af7015a)) (q (w 0x35622281f703e2 0x3541ed846b0f19 0x159405684f50a5a 0x3560f881f703fe) (w 0x169417f805b06e1 0x35416985d9006a 0x2b427a852d019e 0x7fc025856515ee))))))) (q (q (q (q (q (q (w 0xd603481f703e2 0x21c1b58c19028d 0xf1403882d3006a 0x87414380cf037e) (w 0x159427a852d0122 0x2b40f88af700ea 0x12c0ff81f700d2 0x7fc57b8565077a)) (q (w 0xd60fb81f100d2 0x1ed202dc99f0b21 0x14340eb8407023a 0x312436c4069858a) (w 0x27740db874f0e8e 0x6dc4ee805a80eb 0x142fb405b87d6 0xd9c0d1820f0123))) (q (q (w 0x16c1f680750162 0x159419f833d036e 0x16e2b18be513ba 0xff422186f10b0d) (w 0x174c2e7836f00b6 0x2c1a780530ac6 0xcf42988565178e 0x16c27a847c80b7)) (q (w 0xd415881fd05b2 0x7c40ff81f70096 0x1d627a8a5680b7 0x2f1c02b805b124a) (w 0x7dc2b281f10a62 0x7c429883b903fe 0x114c0ff81f70aca 0x14c42b2805315ee)))) (q (q (q (w 0x14e0ff81f103ee 0x16e07f80fd002d 0x4f403484610fd9 0x22c4469888b06be) (w 0x10b403284c50992 0xc8403440cf8096 0x234c445835f027a 0x10b403284c51162)) (q (w 0x1a6264804b08a6 0x21a43e882a70d55 0xc2421f81d70526 0x10b403287ed058a) (w 0x14d429140d58096 0x35416c82dd0be2 0x1b4264827b027a 0x10b403284c512ee))) (q (q (w 0xdcc4d640d58096 0x1ba435986d9026e 0x1a206bc6e10dca 0x131422980d701aa) (w 0x230465d40698992 0x4f445889011172 0x5fc37a86a481ab 0x22c406a88d281af)) (q (w 0x1bb206ac8b106be 0x126452d86e512fa 0x1bb2079c6e50d66 0x25fc37240fd95be) (w 0x166c17b40ff898a 0x1954684832107fa 0x13541e283cb0cda 0x1b8436f80ff088a))))) (q (q (q (q (w 0x3cc37780fd0932 0x1acc264817f00da 0x3ce34884c50dca 0x3f605085510c5d) (w 0x159407fcbc70a61 0x14fc0ef8819046a 0x156422984c9028f 0x5bc36486cc83af)) (q (w 0x2d42107c167122a 0x3f409e875105e6 0x8d42a887850142 0x1b32050c55908a6) (w 0x28408e849904c2 0x15642298235041e 0x75c4bd85510f0a 0x2862648885098a))) (q (q (w 0x1dc413085490199 0x259c2f040cd846a 0xfbc28f851b058e 0x125c09e89a5128a) (w 0x2d44179814081fb 0x1d1a0a0c2350ee2 0x33403d814101fa 0x2214632879b08a6)) (q (w 0x131426480a10f2a 0x273a03dc4c9028e 0x28659d853d051a 0x1ee264807b0079) (w 0x33619f84c905ad 0x3f626a83c512a9 0x506565807b0555 0x1eec3a5893b0ec1)))) (q (q (q (w 0x17143e641d78dca 0x125c07e420f8b56 0x170c22e820f0fb2 0x17dc27c840b094a) (w 0xa4017894e81fb 0x2407d8443069e 0x12c12981d701fa 0x1ec26284c90282)) (q (w 0x9145658421067a 0x29bc06683fd141e 0x51402681628053 0x1734221402f8292) (w 0xbcc0b040cd8b06 0x45422940fd80d6 0x19dc503868c822b 0x262c5c841418cea))) (q (q (w 0x1ccc042822c828b 0x83e37287950f66 0x14aa116c93f0d09 0x2db2128c3a90742) (w 0x193444c864b0376 0x95c2c541bb9096 0x28416b427b87fe 0x104449c42d38992)) (q (w 0x228c448800885af 0x58406a42e18576 0x8740a481f103e6 0x2c4c06742f7975a) (w 0x1b42628b45034e 0x174422140cf8096 0xc061938323048e 0x1a458988d1005d)))))) (q (q (q (q (q (w 0xc046848b45034e 0x38417b8453013e 0x1b426482e10562 0x21bc26282d30052) (w 0xa3c14982d70096 0x69c0b1806885c3 0x8d40fc81f70482 0x384025806d098a)) (q (w 0x1a626282350012 0xb8217bc04f0291 0x21bc169802900d2 0x34240d342e185ae) (w 0x12c0b08163188a 0x69c0a48b128603 0xc02182c06b00ce 0x1b42628305015a))) (q (q (w 0x21bc07082d70096 0x11044e1858b050a 0x2b617080fb0052 0x35626284c901a9) (w 0x2b616982d7015a 0xa1e14384410b15 0x1f4a06ac2d301a9 0x1e8437787571416)) (q (w 0x2844172840a85af 0x12942fb42e186e6 0x2844170845c8603 0xe5c3b342e18602) (w 0xb5c17086e90ea2 0xa0c1f7885703ae 0x13242c28583048a 0x131402582d300f6)))) (q (q (q (w 0x21cc22141d7815a 0x237c23988230afe 0x6fc0eb85a70562 0xa426284c90012) (w 0x23fa0ebc0ad050e 0xa0e0b18b1305ee 0x8840b081dd0291 0xe5c41c42d791fe)) (q (w 0x20dc419864b106a 0x8cc16b42e1810e 0xa0c0d382e1060a 0xa0e0258305037e) (w 0x3c1f38d09019d 0xa0c22981c30016 0x2b426282d300da 0xa40eb80e101aa))) (q (q (w 0x7dc1ec40cf90de 0xa0c0e183e702c2 0x384067804b060a 0x1b426280d503ae) (w 0x33e056886f0052 0xbcc3fc81f50791 0xe4460681c281ab 0xa2c2e780d50286)) (q (w 0x25941298cd70b4e 0x21bc0568287019e 0x23fc1eb40ad8052 0x1024482822c819f) (w 0x3562fb81d51766 0x342454f83c50592 0x33c04085a7046a 0x7040e2800f004e))))) (q (q (q (q (w 0xa403d84c50992 0x352067c0ad05a6 0x13142648d271a12 0x169c45682d300f6) (w 0x35601480ad0102 0x70e00680110129 0x71607080c710d9 0x3f60d380fd0345)) (q (w 0x6ec0d0800f1a11 0x78415c845302c2 0x22ac0e981db03e6 0x132407e892705da) (w 0x2b403d806d098a 0xa40e280d504f6 0x249c176864281fb 0x7bc4f0820e8347))) (q (q (w 0x24bc16a845303a6 0xdfa0ddc0d71162 0xb640fb8ac109aa 0x3cc06b81a30376) (w 0x333c07e801f1162 0x35405684c50992 0x102200fc029038a 0x8441d985f706e6)) (q (w 0x1c459e818481fb 0x6140428114830b 0x404066411580e2 0x3c19383230ace) (w 0x201c1168d090482 0xf1413d83cb0bee 0x3484262807b1a4e 0x2152066c07b0992)))) (q (q (q (w 0x4546904101861e 0x4bc08080cd01fa 0x1ec26284c9003e 0x33c05682d30052) (w 0x1004004401f81aa 0x131406a801f019b 0x12143e6401f815a 0x622067c5f7015b)) (q (w 0x2c3433540d58012 0x7c03680810b32 0x1a449688a281fb 0x7c014806d0a92) (w 0x25da014c0fd10de 0x1daa034c16702be 0x18a439340fd84c6 0x7c03e80288203))) (q (q (w 0x1b400f8bef0992 0x3840d38162803f 0xe0c19d890c8053 0x7ec65f8057178e) (w 0xc845b482d50992 0xca41eb4115803e 0x19540144185803e 0x15141cd83a10c46)) (q (w 0xad42ec8aa108ca 0x1345e34029898a 0x68e10185650a62 0xe0a0ddc23f0a7e) (w 0x80402685310742 0x13240dd8028809b 0xb5412982570652 0x6142628009022a)))))))) (q (q (q (q (q (q (w 0xc84036801f0afa 0x78c1904029803e 0xa600f8029022b 0x15920c2c321003d) (w 0x228c2ec84650fde 0x22cc2098009056a 0xbb40fb81ff030a 0x13142be82530052)) (q (w 0x2f1c2b24029803e 0x7dc0ff88b300ae 0x230c26481e305a2 0xa600f83210052) (w 0x18ac03080330699 0x104c19040338c0e 0x186025801f0462 0x6ee39385b90e9d))) (q (q (w 0x8b417184590731 0x12c24b826b143a 0x17dc0dd80ad027a 0x131408b804b1a4e) (w 0x1324690804b00f6 0x2b6025802900f6 0x59c22c86c901a9 0xdbc43c82c681ab)) (q (w 0x4f426288b1128a 0x1a640dd88f8822f 0xfa08bc1170e4e 0x2f1c1c180b50676) (w 0x3418881fd1166 0x20f40d0823d0022 0x26c19081170526 0x131426480610012)))) (q (q (q (w 0x440068245003e 0x12c01480ad04b2 0x1bbc55986d8807f 0x2b41228029007e) (w 0xe0c2988320807f 0x5840f9820100de 0x344063803f05f2 0x132405682590022)) (q (w 0x12c014801f00da 0x17c42a18320807f 0x7c036803f05f6 0x1d1c1cb875c807f) (w 0x612030c7950f42 0x13142648009028e 0x1a4414c898880df 0x1b5c37786d90db6))) (q (q (w 0xb7c629409b8dca 0x6ec1cb88e6815b 0x26c69380cf0bee 0xfc037802900f6) (w 0x7dc335406f898a 0xc842a185f10137 0x1bc00f806d14b6 0x2d652d83d080df)) (q (w 0x293c1b78c2d0d95 0x2d42d583211552 0x31e262806d00f6 0x293c1b78c2d0da1) (w 0x296c06383211552 0x1314036807b016a 0x2d60368a5b08ba 0x1b405a871f01e5))))) (q (q (q (q (w 0x1b403d85f680db 0x1a641cb86b080db 0x1a3205ac6a50d36 0x21403c84530466) (w 0xf140d48a7a818f 0x89c50380c70766 0x31c50387ba818f 0x25bc0a040c7844e)) (q (w 0x1943b084530466 0x89c65f836f018e 0x51c22940c78a2e 0x85a032c065019f) (w 0x116c283863115e6 0xf1426b83b508be 0x51c29f856508a6 0xe5c38487c50f9a))) (q (q (w 0xafc57882eb0b5e 0x268c10281aa81e7 0x73423082450086 0x1fb416282c30526) (w 0x1eec16f8a07103a 0x19457880f30f62 0x145c03d842d018e 0x640368321016a)) (q (w 0x18409e84c9098a 0x18626484c500da 0xf141e586550ce9 0x1d1c3ab849709aa) (w 0x1b419080610e96 0x17dc26484c50032 0x1954336406180f6 0xc3c26a83c50796)))) (q (q (q (w 0xc8403086e10dca 0x1b426280190992 0x240a3832080c3 0xfc03084c9098a) (w 0x7e00f806f0052 0x1d82014c0f50e85 0x29d42ec403f815a 0x1aec174875680c3)) (q (w 0xbc0ae40659116 0x14ac1ce8058805f 0x23d43b6405989d6 0x11a036c491092e) (w 0x1a02037c1b70096 0x60c36387610302 0x150c4598b7680f7 0x2d60e98520815b))) (q (q (w 0x31e04580371129 0x1b6a079c8bd0db5 0x243208bc04b0e3a 0x139c0a0ca610a6a) (w 0x210437686ef0922 0xc520c0c6eb0dbe 0x23da0c1c6ed183e 0x8e40a08453176a)) (q (w 0x12440c08183044e 0x1bb442086ef0dce 0x50636f86d70dd6 0x12440a080f30d65) (w 0x210446486ef15de 0x1bb408b86eb0dbe 0x1acc42086ef0922 0x3ce37586df15de)))))) (q (q (q (q (w 0x1b6c17484911251 0x21043778aef0d66 0xac464c41178dbe 0x11a426c80608283) (w 0xba407981170282 0x2bbc359804b0db6 0x18636f88410dde 0x1b9c38a86510bed)) (q (w 0x4dc45d40f380ea 0x3cc36c82e3022f 0x2bbc35988410dde 0x18436b86eb0dbe) (w 0x2214312899280c3 0x6d4263852b0a1e 0xcfc1d2839d1966 0x81c37180610dce))) (q (q (w 0x143c4c940f3898a 0x175444286250396 0x1b9c079847b098e 0x81c37180610dbe) (w 0x21fc36d4061898a 0x16342f282d905d2 0x1bbc24884dd00c2 0x1b7c4208aef0d66)) (q (w 0x3ce44285f680c3 0x18626380610816 0x22dc27a8135102d 0x12c44ee810508a6) (w 0x13143ba4181898e 0x1e0451680be8307 0x143c3c487850306 0x7dc0fd8b77059a)))) (q (q (q (w 0x2ddc0f78bd5161a 0x86a0c2c1f703f6 0x2aba0d0c36f06e6 0x5f418641a984e6) (w 0x6a439d813f0d5a 0x12c5b241a98ed2 0x7bc11381a903de 0xa4c0fb81fb16ee)) (q (w 0x6a44c887528353 0x131c2ed879d0342 0x12d424881ef0d9e 0x7ec5bb8185161a) (w 0x269435941a183ee 0x2c3425a849107ea 0x6a658681a11362 0x4bc09982d50db1))) (q (q (w 0x12440f783f50916 0x28c20d5c1f7161a 0x6ac35d82d107ea 0x17b42c684b503de) (w 0x7ec5bb8cf9161a 0x6860d081a903ee 0x11c02585d70ebd 0x6ae58a87a88353)) (q (w 0x6842ed82930351 0x6162628185044e 0x30a0d0c5491939 0x6d618681a98526) (w 0x33e40dbc9cd1111 0x30c3fc82b68377 0xf1c0f98b77038b 0xe6c0bb0402))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671486142927112155422734),(2,1134972532878172192),(4,15033811097),(12,123158188458017),(13,105563586043937),(15,1990871),(16,123152685072471),(20,64986551913254707258335368),(22,109413756493959),(23,66497856892333821558685842),(25,306085668766202401425500242850561369081992971129307146),(26,136901882740919),(30,13825851503),(31,554655170651310261786093281305),(34,2535588434585796994196948690468930),(35,14362787926),(36,83569393803297),(37,1581239),(38,1058459173539504269),(40,9298280512273448853643),(41,1121525514127253687),(42,1094478076094898315),(44,584378731273543599210492444832),(45,968380584794710154),(46,73450914385105060206190726),(47,129206509346992),(48,123709890822174),(50,1135009371148263485),(52,67707963330606158870315041),(54,9003069559442319843392),(55,14362820694),(57,842273747645948042),(58,16242270395),(61,1008911880117420065),(62,139103993348302),(64,1099011914909302966),(68,1139547609419604160),(71,106115422748817),(72,1134967585075847200),(73,75264635291046463315312792),(75,113261375783055),(76,117659959230615),(77,16980574397),(78,37782990583550374381355039),(79,1008911881928704047),(80,129207784554701),(81,56825417187140972361957516),(83,14026924169),(84,8264979100320919945266),(85,7896071217903967928342),(86,1139547611231772874),(87,517972787932618802),(88,67706930240855147390500897),(90,94015425626191),(94,16241320050),(95,139104932790350),(96,128657893802080),(97,65289816507427531120648328),(98,1053949521027530831),(99,53199193144131744341041287),(101,73450139590326567721721994),(102,123157853159577),(103,15772270638),(106,123158255607841),(107,1008892088638775327),(111,7084112739684669718557),(113,121506505072786),(115,117659959230487),(121,13825392670),(124,62266763908438938018504736),(126,1117015865776078881),(127,8707921663616131350666),(128,9150449853955188408377),(130,15705161839),(131,8929066404873044705419),(135,123151745474607),(136,134702188167317),(137,136903157948593),(138,15235244203),(139,702624767815409719),(140,7084112739684669931552),(142,1135035756072149085),(143,65289927305010855409795206),(144,14362001441),(145,547231159739103878495264227476),(147,13892960409),(152,123155772473377),(154,1139547611231690973),(155,10469466139),(159,1121523865665069209),(160,1121530462734835865),(162,1139514616083873824),(163,15772270767),(165,932333094333194382),(166,1094477526070321287),(167,133056612278478),(168,102816619356307),(169,8264983604474263158880),(170,927825091357057057),(171,70729244699792235894931487),(178,292187097941491954609080025119),(191,85772108308513),(192,139103322218607),(193,15101091926),(194,1139547610023657649),(196,123155504037921),(197,16241279086),(200,5111768917014320726635280261709850),(202,8965964399369407094918),(204,614076294640189572301501988896),(205,105563586428961),(206,68010194857576208979402897),(208,139103321850001),(209,71335294254822653940809883),(210,138546787508271),(212,65289816399338940839034937),(213,8634040047399634329626),(214,138552290541679),(215,33249039099598207279423517),(216,36723858606824665919647665611294736520),(218,4381525409328206670670842015645728),(219,9335142485670044287006),(220,1008906379471880279),(221,9335142485670044033054),(222,9150593984536695742522),(225,113259563843727),(226,2765623194971900654191419687415384558185685128),(227,1139547611231699154),(228,554660008826812765283393061000),(229,134156727894237),(230,23112704474875717645603218768493039498539339751560),(231,8634040057294836326414),(232,139103993028762),(236,68010194893609404044935313),(243,96768768565387),(245,8707800018038217433120),(246,355825057190502431),(259,14362271774),(260,9150639005139001606187),(261,7896048723000072126550),(262,139103993036976),(265,14362787950),(271,14832738480),(273,139101308338287),(274,102816082608270),(276,1139539913106481309),(277,846779546229506194),(279,292764215100571665),(283,9335174026810556432462),(289,103366643818650),(291,16376553667),(292,1139547607473242289),(294,73450582465323217091780786),(295,1058448728581857422),(296,129207784546445),(301,684603224963620951),(302,1135024766056366199),(304,139101241475229),(306,475421870977296535680889659425),(308,121510599082160),(310,9335142501613298999471),(311,1094477526070108243),(312,113262583472192),(314,1022419930287661190),(315,73450582433781526690152601),(316,139103993200745),(320,12550643851),(324,95662813470735),(326,1062978719844016334),(330,129207784399002),(331,114361760088218),(335,842273747041968275),(341,16644489326),(342,130307833028746),(343,139104597278907),(352,124809670983889),(357,100063545024566),(359,6899915550115495207051),(365,15772287178),(370,45084943278111),(371,136355683942519),(385,8965919329280017539098),(393,1135009368665415712),(396,128657893744736),(400,1917155),(407,58639802162356030840946826),(408,1008906383901671577),(409,14794739153262386675778),(412,1008906376451637281),(417,16242098295),(420,864776896872423488),(422,12027736550504451858438),(424,67706930285898837292154912),(425,129205166907537),(427,878249759851601970),(428,106665581437103),(430,103366643802259),(434,136903225057464),(443,1121529362283692178),(447,67706930267882239759450143),(448,1058459725509836934),(449,113263389532298),(450,128656552321162),(456,10470252679),(457,16242098286),(458,64877025058838),(459,8965680623106939904031),(467,1090000867968164016),(469,124258639274062),(471,85765933981738),(472,58829241442374),(477,517967289300508701),(483,936852637080494216),(486,63229099958351),(487,139103322218685),(488,136354475130976),(490,9298122867041077305433),(491,106665245892783),(499,12483518599),(505,129756265291952),(509,100067370721450),(512,12550848687),(513,8265006121920630620221),(519,15772393677),(521,129204831518895),(527,129756265054353),(531,8265118743802991411374),(537,19608141396691618147406492293270683654),(541,16241246295),(547,123314123386405015691821122),(548,14362787959),(550,58829241442318),(553,1425454),(556,12953297041),(561,16644980855),(563,977399330331181209),(564,105563586494497),(566,1013429225385042039),(567,121509860958346),(568,292764765326139421),(573,1121520016837673154),(574,129758144512189),(577,106114550341785),(579,133054732361806),(592,1116998272919207993),(601,7084252339178557669407),(605,123314123386405014953541657),(607,138553499295900),(609,138553297805468),(633,1139539912166957233),(634,1982691),(636,105563317608481),(637,66528373153880),(638,4243043903368260198426),(639,105561102934080),(642,846779546028187787),(648,1621353597059530792),(650,1089999766509469807),(652,7600761162795520892959),(658,6862891410292029530143),(665,98416760938639),(667,76473745663660875314561177),(668,136353804828758),(672,16980525249),(674,129206375235754),(681,123616354697175890374443033),(692,113263389532307),(697,8929093429770149347488),(698,128657222721642),(699,8634085150470546735193),(700,117658214129692),(701,20605488398416545376658199142807961666),(704,15839289450),(708,107212048482320),(711,136903157948592),(714,119309226336310),(719,62870636662092568835793031),(727,53331616178208),(734,7896044216647773003834),(736,7895909108658951888924),(755,102816552452271),(761,128657222713430),(764,14351864145614343323654),(765,103366643605651),(766,544999332425170969),(767,1747451634491129890),(768,1842027226665910306),(769,12550848558),(773,8965959893570152480902),(774,292764765259030545),(775,544992736429408312),(777,1139544311153205436),(778,106665245892654),(779,133605495578802),(781,73449143452635238231269527),(782,522480784532529207),(783,1139547061072363626),(784,53331682910237),(789,3187015),(790,14647165200672710262850),(792,14942313105852063088706),(793,15052993570294320398402),(794,837755298772500508),(795,133055269232670),(796,9150449837458353037343),(800,117655663566870),(801,106115489947808),(802,74961296887347454264221727),(803,7158178974346951868550),(808,15704383518),(810,15772287121),(811,133056611369071),(812,1135043453593067613),(814,8264843986837359870045),(815,63227824889878),(817,138554169589871),(818,1053922586415644778),(819,8264573738418621046834),(824,1008909132344713312),(828,128657222656086),(833,7600900817820719300686),(842,9298167937122211668057),(859,16644751470),(868,106114617442461),(874,128655343607866),(889,128653330341916),(893,4464643538427195088921),(897,37783285587324971690229791),(907,14160576538),(908,626456299680560257235109888134),(909,129207784562893),(911,16980344989),(913,9335151509363047932098),(914,8966135550998922846354),(920,16242188398),(934,9150454357005060808861),(940,56825306493165181198278796),(958,481941790816600143),(978,7084207325725359611937),(991,1008919579114192929),(1005,121510599205058),(1006,4464607518978239905862),(1007,105559962165281),(1008,292764765259038737),(1010,292766414593564689),(1011,436897547735801887),(1013,15839617219),(1016,1058448728514674830),(1017,828762948495417479),(1018,114905475383328),(1019,4543735173391551892811294102880390),(1020,1094478076094898346),(1023,16644751479),(1024,136351656632407),(1025,136353804632183),(1026,128655746261056),(1029,1053922586415644783),(1034,9297996736012524929056),(1037,16980541611),(1038,562985691509096480),(1040,139103993397456),(1041,1121523864993988761),(1043,139103993348298),(1044,116010826260627),(1048,963883582840430656),(1049,1134987379708313724),(1050,864771402066083904),(1051,1008886590141939808),(1052,837749804301860922),(1053,563013181850181658),(1055,128656685785191),(1056,1139534415615557826),(1059,102262030942255),(1060,117659958960158),(1061,819735405792378934),(1062,106114617294987),(1063,9298212916491824332832),(1064,133605830647955),(1068,9150593972441799458873),(1069,1117015867252465760),(1070,14315123807345938333762),(1071,117659422023766),(1072,797172872132141073),(1073,136353804115998),(1074,113811735830663),(1076,1139547611231617208),(1081,128106930692230),(1083,106115490054319),(1085,63228093325338),(1086,1139547611231748312),(1088,16980123808),(1090,13825335326),(1091,133606368059605),(1095,927847088032440384),(1097,13960077478),(1099,117661569507414),(1104,932347939015483531),(1105,16644931760),(1107,85768752554011),(1110,133603750527158),(1111,534854175943384603354314457224),(1112,138553498763357),(1113,15772238013),(1115,1139539913509290188),(1117,517946946456313882),(1121,12550815898),(1122,9150454358654328242328),(1124,1135043453391888414),(1125,70729761343769473827946527),(1127,932341891634348167),(1128,103908211359776),(1130,97311141593120),(1133,116562259992770),(1137,129207784136843),(1138,76171477085526658552168480),(1140,129207784038539),(1141,544971292731113504),(1142,139103993348266),(1143,292766415130460189),(1144,123616354697178088592392221),(1145,139102985822269),(1150,8265010643114793304097),(1151,12685009038),(1153,16980574383),(1155,1049405241550372920),(1156,16980246704),(1159,130300517449820),(1160,8707727987383154073664),(1161,136905037045961),(1163,35667370430758769427669039),(1165,1053965470992777249),(1166,824256600021844102),(1167,684627416971264024),(1168,123709286916290),(1169,1094477526070509718),(1170,1094477526070542490),(1174,1139547611231781084),(1177,102816082534554),(1179,121502545149984),(1180,1094498968359362743),(1181,562985691509047327),(1182,8121114734),(1188,73449401725068868234485894),(1189,62868607263499693699891225),(1191,11745411214),(1193,544983389170819097),(1195,4353868498392762802201),(1196,927847086018904097),(1198,4464643543925894299718),(1199,7919493167),(1200,396364600662482975),(1201,8121073767),(1206,4058720588815631785998),(1208,517962341497954329),(1209,7382687799),(1210,15839133801),(1211,123158188490785),(1215,68725987016736),(1216,15705161846),(1217,7919689807),(1223,123160135016604),(1229,1121530462130856089),(1230,1121520015226929305),(1231,7382818903),(1233,101167352135854),(1234,50583038287903),(1236,517970587902730319),(1239,2515308503280075497729613917339700),(1243,68725986967626),(1245,68725986951200),(1252,11678310537),(1254,1139543762403967177),(1255,15839396011),(1257,6912925775),(1258,1099011914909532372),(1262,13825335343),(1266,9335174031210079502548),(1267,129757943038097),(1268,1008923976020402319),(1269,121502545084448),(1273,101167352135815),(1276,7919722599),(1277,16980541628),(1284,4612203964823819771933),(1287,133605831123122),(1288,7919722575),(1289,544988885588344857),(1292,1062963865631260704),(1294,8965919329282165276698),(1296,2312442302471295245170064052396050),(1299,7718420535),(1301,53331817357341),(1307,12953542816),(1313,7718420567),(1314,15772483760),(1315,136903694680181),(1317,1062978719844114637),(1320,9298167905234562252832),(1321,53332220059677),(1322,15839396029),(1323,15772434619),(1324,1139532215182966941),(1325,139104933011676),(1329,106115489857681),(1331,963855542610223238),(1350,8121073751),(1353,7718420583),(1356,8929061901822569136274),(1357,136905573728345),(1359,1121512869408030896),(1360,1121515618656944322),(1361,1121515617918664857),(1362,1121502421899804825),(1365,1121523865061171353),(1366,1139547057717436570),(1367,1089974476467519658),(1371,9335110974767915237570),(1375,1094503914685292727),(1376,15839133777),(1377,139104597401788),(1380,121510599155912),(1385,96218408689806),(1386,13960224928),(1390,1058448728716075162),(1392,436896997979717657),(1399,1013431425616593053),(1400,292766414929133593),(1403,11745443982),(1404,15839396015),(1406,1058470171071824010),(1407,123707272847414),(1409,33249039122131600391012383),(1413,8117414157133615882380),(1415,103366643761299),(1417,990879889489084564),(1418,58830046748698),(1422,16644931759),(1426,139103992782941),(1427,15772434634),(1431,8596714223584733315110),(1432,12953542840),(1436,292766964282294289),(1438,113259361722383),(1442,123158188392481),(1448,873801694353686703),(1450,1139547061408850107),(1453,1135043461848514738),(1455,436899746691678225),(1456,130304678707370),(1457,963875878675734592),(1458,1139543759182545066),(1467,1139547611231781052),(1468,8670987641421523443850),(1470,123709286932626),(1474,15772434607),(1479,7986896926),(1480,16980246717),(1484,869298093920854161),(1485,1117015867252736089),(1486,15772016782),(1488,1135035757279961163),(1489,7896134288640320413774),(1500,53332219781149),(1501,136353804632174),(1505,563003285641371677),(1509,101167351849095),(1515,8265105178570498179094),(1516,8929233055646141317142),(1517,9298122849998177460310),(1519,129757473013921),(1520,85772310077578),(1527,16980345019),(1528,9298276039463032807607),(1529,139104865894588),(1532,102815746990234),(1535,1094477526137757831),(1544,11745444006),(1552,9335115460773275992240),(1553,15704383535),(1555,16980123832),(1556,1139547611231748280),(1561,16980582593),(1566,37783027332907939756507167),(1568,1116992771199459367),(1575,139103993348283),(1581,7919689775),(1582,123153221943343),(1586,128656685785135),(1587,83569729347617),(1590,138555110088899),(1591,1099011913835569335),(1594,1067467471634702478),(1607,932341891634380939),(1610,138546787573847),(1614,129757473013905),(1615,1094498968627724434),(1624,106114617417881),(1626,139104933011644),(1628,129758144315567),(1629,8965680623106604359711),(1631,15772238001),(1636,1139540461117472944),(1639,15906332826),(1643,133603213631642),(1644,15704440879),(1646,15704899702),(1649,11677851751),(1652,12214788183),(1653,136351656558679),(1658,139104127246514),(1659,11677851755),(1660,16241320023),(1663,138546787565615),(1664,139103993028764),(1668,136903426326673),(1674,391843957598208031),(1675,806192165813674015),(1676,79172823867408),(1677,1139544312159625399),(1678,67705158993093764248363040),(1683,123157517025376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088249 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6140fb81ef0389 0x7562fd822a838b 0x131c0dd81c50399 0x137426d84ad096a) (w 0x18426286e309b2 0xc1c11381a08377 0x1b6416e80c30526 0x12d435986db0376)) (q (w 0x6ee26c84dd095a 0x6820e2c9110919 0xbd412140a5814a 0x4bc09981370d76) (w 0xb5429982d08343 0x32fc1b78634839b 0x2c5436681ef039a 0x1b0c35e830705b2))) (q (q (w 0x68411382930922 0x1d740fd81c4839b 0x6840e681ef08e2 0x131c05280bb044e) (w 0x137426d84b50922 0x2e2052c2930376 0x136c05280b303f2 0x12b425a80c309ba)) (q (w 0x1e12052c4d909ba 0x1dc4059cb15116e 0x19fa05cc1330652 0x1f743b541a19a32) (w 0x143c0c087651062 0x22dc55b813509da 0x131c3ae8157139a 0x12c42568491098a)))) (q (q (q (w 0x11c20abc841096a 0x131c05c81570352 0x137425884ad0922 0x6a611384b509b2) (w 0x12b40d481b50d79 0x12d40cd84d909ba 0x1b620d4c0a5044e 0x6d636d86b30fca)) (q (w 0x7541428249056d 0x7bc58741bb85ea 0x30c17a81bb115e 0x89c0d4866d036a) (w 0x136426e84ad096a 0x136c48440a5814a 0x232a052c0a50187 0x4dc35d41a9956e))) (q (q (w 0x1b0442041b58266 0x1d1442041bb896a 0x7141b681a8838b 0x124426387450db2) (w 0x6a605284ad096a 0x208411387e50d99 0x17da0e2cb150ace 0x7140d081cd8302)) (q (w 0x4dc26d8491098a 0x29401d836d096a 0x19f443085668343 0x12d426381a10d86) (w 0x29401d836d09b6 0x2e442041a18352 0x1842588491098e 0x4dc05940b98376))))) (q (q (q (q (w 0x131c42087710652 0x68425a84b10922 0x55c36d40b38352 0x30a059c0b30eb6) (w 0x5c17a8b0f03de 0x2cc05c83350072 0x1fe45f940c3814a 0x48c2ed8109026f)) (q (w 0xbd4071836d09b2 0xcd401c801103c2 0x12d426284b109ba 0xe605280b30172) (w 0x2cc17a82b1026d 0x2d9443e82b681c7 0x30c0f0803901c6 0x2e41b680b309b2))) (q (q (w 0xe626e8881014a 0xbec18a81851189 0xe426c84dd0096 0x1bc67c81cc814b) (w 0x9b428a40b3898a 0x1e744af84530bee 0x28440e886cc8173 0x122c09781330d86)) (q (w 0x2e667c80b907ea 0x2cc05c88970725 0x12d424884c5098e 0x18431b81b68167) (w 0x2ce26284c70166 0x7440f184f30345 0x2e617a84c70a86 0x24e44f285511775)))) (q (q (q (w 0xca419387710f0a 0xbd44af86148187 0x38c50c875c81c7 0x27942f482531006) (w 0x11a426d89d5049a 0xbd405c80c3096a 0x12b401c80a50166 0x32a061c4c7098a)) (q (w 0x30a071caad00aa 0x128205cc0b90642 0xbd4149886901c6 0x29401c84d90172) (w 0x82201cc0b3098a 0x2cf46328215151a 0x89c11a824108a6 0x131c09a85490aca))) (q (q (w 0x131403780b309b6 0x2ddc35b40398072 0xe42a18181079e 0x17da01cc4c50166) (w 0x10ec03740a584e2 0x13d403e40b3898a 0x1f605984c7020a 0x2ce360816d0eb5)) (q (w 0x228a05cc3eb0339 0x15242f8892d03ee 0x187203ec03900fa 0x1c7a061c8bb11e6) (w 0x5dc33940e38072 0x2fbc03e41238e52 0x5543ae40398072 0x7f40f987f880fb)))))) (q (q (q (q (q (w 0x118c00f87fe826b 0xd0446d858e826f 0x55e25b861282ab 0xeda0c0c6670e65) (w 0x292c45b418596c6 0x11ec049419d8a76 0x6862cc853710d2 0x2b4a091c1230dad)) (q (w 0x12c00c41a3837e 0x12c263809e8353 0x12c4328834836f 0x6ec0db84528377) (w 0x1b2c11487cc836f 0x134c2488499092e 0x6ee3e587b3089e 0x1a1a0e2c04b1689))) (q (q (w 0x1e9a057c685015e 0x6ee2ab8c230376 0x1f8433f80af0d11 0x91446a88cf08a6) (w 0xa3c14889230526 0x714005800d036e 0x1c941a140af898e 0x2bc0df832119ba)) (q (w 0x283c1a140af801a 0x159446d8cd90642 0xbcc16881ef03ea 0x894461845317c2) (w 0x2bc012802b00e6 0x50a015c00b001e 0x94c55f88c305e6 0xac006800b00ea)))) (q (q (q (w 0x1abc4b886ec8057 0x1bb2039c7ad0faa 0x6ea03ac6af02e6 0x1adc2ab87b30fbe) (w 0x68c26384530096 0x1762057c02b011a 0x4ac094818f0222 0x120423c84268223)) (q (w 0xac01b811108fe 0xa2c007800b065e 0x44605782b101ee 0xf0a094c4c70391) (w 0xcfc1c281290046 0xf746848a570482 0x3c025825309ea 0xac088808d0016))) (q (q (w 0x7d45b04023815e 0xac0118241083e 0xae0df894e8047 0x22c403284d30151) (w 0x308c048806e80cb 0x2464cf874e811b 0x15941208b45011a 0xd02046cc2300de)) (q (w 0x2a61b285d90852 0x1ba057c8650011 0x232048c2c30122 0x2a6c032408d855a) (w 0x7e41a080a30b36 0x19542b28913034e 0x3c046837d0a7e 0x2c00681b70096))))) (q (q (q (q (w 0x2bc0d4886508a6 0x91401183e7098e 0xd465a803513e6 0x27cc011800d04be) (w 0xb60168bcb0786 0x1b9a032c31300dd 0x2362ab8cff0e06 0x6dc03285f7108e)) (q (w 0x114c011800b001a 0x131c05781a910ca 0x15242e985608223 0xb402581110112) (w 0x1f84334402d8992 0xf1468e84d708a2 0x340db802d07ba 0x114c011806f0016))) (q (q (w 0x132405781a910ca 0x316c3544111898e 0xd0c62e806f08a2 0x4a622285d90b36) (w 0xa4c09484d7021d 0x114c0d488db0222 0x8c0378865015e 0x3c01683c50992)) (q (w 0x34c66b402d898e 0x2be1298939193e 0x3e2087c1f107f5 0x3e60828b3d039e) (w 0x4460df81db1821 0x11c2da801f0179 0x1eca05ec2730b76 0x153c693412984b6)))) (q (q (q (w 0x26ec0a1c7b50f66 0xf14087864302ce 0x12c1fd81f50aca 0x1c842ab87c8831f) (w 0x62c32b8b850316 0x125442e418b89ea 0x12435241a38926 0x69e65d818a8093)) (q (w 0xd5a0dbc2f116a1 0xa4c0ed82d1048a 0xc440db804b0e5a 0x8e4178804b008e) (w 0xae20dbc0390012 0x12c0db8c271866 0x6ee01c8732836f 0x71635280eb17b1))) (q (q (w 0x62a0e4cb5b0315 0x1d3444041cd8b16 0x73e619804b184e 0x18720eac6170315) (w 0x12444d241d7948e 0x62a061c3f50186 0x39c32f41e1803e 0x806040818a83fb)) (q (w 0x8162fb84c704e1 0x16dc3b2816d0af1 0x1314261812100c2 0x59c23f84eb0072) (w 0x66c4bb83eb08d2 0x4842d686388413 0x25dc10484c510c6 0x83e28c875c8413))))))) (q (q (q (q (q (q (w 0x131c44282090bed 0x221c684421192ee 0xfac23f84eb0caa 0x8542628644842b) (w 0x59c10880b308d2 0x1b2a059c9770336 0x131c10780b30aaa 0x8144bb821102da)) (q (w 0x812059c9770412 0x1d7c01c876d01be 0x13fc3af4209803e 0x83c40285f6841f) (w 0xef416d4211803e 0x9c410acb9d0782 0x12cc228869b0012 0x85e00f87610ebe))) (q (q (w 0x84410b820f0bed 0x7c05986bd0412 0x13fc10242098db6 0x8462638980840b) (w 0x1e8436180df0f25 0x37c24f81aa842f 0x32543d741ab8266 0xe400f81ab0437)) (q (w 0x131c01c8211042e 0x8442bc80b3003e 0x37c2fb41ab803e 0x1acc37188850dde) (w 0x7c05981ab01bf 0x37a0d5c039098e 0xe4263801f0166 0x33e4ee80ce81bf)))) (q (q (q (w 0x85e0d584c70bee 0x6ac067801f0425 0x335c0da4225898e 0x37e11280df025e) (w 0x7a43fc82d90321 0x37c0d580390166 0x37e149822504a6 0x32c0ca80571165)) (q (w 0x15e129801f0516 0x37c1588a670c15 0x19466b839100ae 0x2cc11282170ffe) (w 0x15e0d58039003e 0x257c3d087030e8d 0x68400482b48197 0x17b40fd854d16a2))) (q (q (w 0x30cc19482f5055e 0x1a6a00fc039003e 0x3540bf40df8092 0x27a400440d5899a) (w 0x9415881088357 0x70c0538125025a 0x496263814e8213 0x166c0a081050425)) (q (w 0x49626384c5024a 0x27742cd81410425 0x51c29f8453074e 0x49626384c5024a) (w 0x131c27a828d01f1 0x58c0cd83c5098a 0x136c22981f903ee 0x176c149855d09c2))))) (q (q (q (q (w 0x42457b84df0abe 0x2aac2ea859b0852 0x131c092855f03de 0x3e626f84e1098a) (w 0xa343c0877d0cc9 0x4c00a81830ee2 0x2484160855d001e 0x312084c3c5098e)) (q (w 0x60c092c7710fd6 0x131c09f89210ab6 0x492096c0f9078a 0xf1426389210ab6) (w 0x2c9c41f85f6824b 0x248416083250f02 0x4b42628449098e 0x84a07cc3eb01f2))) (q (q (w 0x7940a4412d93ba 0x53e585820302be 0x53c0f9806701fd 0x12c0298057157e) (w 0x51c29f8453025a 0x138426d84c70abe 0x248426f84c50baa 0x4245224053848e)) (q (w 0x14e02985cf0b36 0x131415a8321015d 0x138451b805301f2 0x12c456892080cf) (w 0x166c190808081ff 0x19c029804b01fe 0x4bc16c80908103 0x95420e8b13005e)))) (q (q (q (w 0x4145078583048a 0x136c263859b0642 0x1314033805309c2 0x3e404082b500ae) (w 0x24840628770805f 0x14c01783c5098e 0xbe262806700de 0x13140378cf90421)) (q (w 0x14fc1464053805e 0xbc26384f500a6 0x1b84306867c80a7 0x252033c88f0ab2) (w 0x8d457b821d059e 0x2060ed84c70222 0x20422980670e61 0x3e42638053056a))) (q (q (w 0x15ca029c02f0526 0x190a033c04b05da 0x2824361408183e2 0x1b843d0872f0e8e) (w 0x257c1fd84528123 0x8fc18a82f90122 0x62c26380670102 0x11c67c84e10072)) (q (w 0xbc26280530096 0xe9c108402f87d6 0x11c092859b00a7 0x157c2ad85d9098a) (w 0x19e01784df0bb6 0x5740f9804d1301 0x138426d84c702c6 0x2a400a80e0809b)))))) (q (q (q (q (q (w 0x3e401a804d0852 0x137c01783df0bb2 0x4940c1403580ce 0x137c01785db1242) (w 0xd402b8052809b 0x176c2af83170ab6 0xd626f802f09c2 0x13401a859b0685)) (q (w 0x137c01785d9098a 0x19b40b98668805f 0x61c0bb8690806b 0x51c0824035806a) (w 0x114c029c4c7009b 0x14c01e40678ab2 0xbc35b803d898e 0x27742fb402f898a))) (q (q (w 0x254c13785fc80a7 0x131c07940818316 0x25626288630123 0x2a603780af008d) (w 0x62a062c1770d09 0x15f40c540e18b0e 0x3e62cc818a81e7 0x62a07fc59d0315)) (q (w 0x166c0c5410984a6 0x49612a818a8223 0x62a096c56b09e9 0x15ac54c414f9246) (w 0x41e2b5810682bb 0x62a0b1c56b16a9 0x15ac5f9417797e2 0x61e5ff818a8307)))) (q (q (q (w 0x62a0cdc7f90315 0x31b40c541c396ee 0x7ce637818a83cb 0x62a0fccc290315) (w 0x21a40c541fb957e 0x87650e818a842f 0x2aba112c56b05cd 0x15ac1a142298ad6)) (q (w 0x8b613b818a8457 0x1502121c56b090d 0x21440c542478ad6 0x15602a818a8493) (w 0x62a126c9490315 0x22b40c542539a36 0x95e492818a84ab 0x62a02ec05d0315))) (q (q (w 0x186c0c541c7838e 0x72e0e5818a84b7 0x62a131c56b06ed 0x335c0c5426b8606) (w 0x6560ca818a84db 0x62a0c8c1910315 0x296c0c5414d829a 0x2b6056818a84df)) (q (w 0x62a09ac1350315 0x55c0c54277872e 0x6860d0818a82af 0x97a039c56b00e5) (w 0x2bc0c5425f8ad6 0x7162b581c4815f 0x62a059c0b30315 0x15c0c542098412))))) (q (q (q (q (w 0x7e00f818a80af 0x1ee2054c0a90315 0x1c5c0e6418b8932 0xa0e4bf86b084f7) (w 0x526585814902bd 0x57e39e85951279 0x290a142c16f0dad 0x57c23580470b2a)) (q (w 0x1b5c0b781ba82bf 0xbf45cc8008850f 0xa3601c83390e52 0xa1e14682870d71) (w 0x1a5c36b81750375 0x5e40dd4175850e 0x5d60ba86730dae 0x13ac2ca846d0bed))) (q (q (w 0x5ac34b867307c2 0x1ae40b386d702d2 0x5e4142873282f3 0x2e433941798d72) (w 0x5bc0b586970e66 0x1cb40bc86d702d2 0x5d425f40b98d72 0xfac33940b98172)) (q (w 0x8f4552416f82d6 0x1ce20bcc5f71006 0x1cbc0bc85510caa 0x19cc0b784c5098e) (w 0x2e40b4869702d6 0x2e636b86b902ce 0x2e4394816d0dad 0xce439440b98d72)))) (q (q (q (w 0x34606880e082d3 0x2bbc06e811b03b1 0x1b24394411b8076 0x59c09384c70672) (w 0x59c36441278172 0x240b4816b8172 0x26742ac8bba82d3 0x48c0b582f90e16)) (q (w 0x1314093872f0172 0x34c5be412382d2 0x5b61208122824f 0x169c425812701a1) (w 0x13c0af847708fe 0x46c577815b09d6 0x2ec05b803b006e 0xbc091816d00d6))) (q (q (w 0x5d40b3872d02d2 0x116439440378172 0x1a5c05c86d702e6 0x5c436b40b9806e) (w 0xdc34b80b90ce6 0x2bfc2628212806f 0x34603285f68173 0x111c185822f11e1)) (q (w 0x1c1c368876b0d16 0x134c227878b0f86 0x17da03dc4cd00f6 0xfa44f3411b817a) (w 0xeb42e680be8247 0x60a093c1050ac6 0xbfc4bb415b85fe 0x90420f84ca82bf)))))))) (q (q (q (q (q (q (q (w 0x22045a285490072 0x57a0b4c1670072 0x7820afc03905f6 0x5a60b4815f0306) (w 0x5b60b48c3312ed 0x1ac3b880b50405 0x13bc2c48241083e 0x1de43ad8781031a)) (q (w 0x70c619800f0b02 0x144c091400f8a92 0x2d452c871e816b 0x3c5a280b58a92) (w 0x5a40af8c3302da 0x6744c0400f8072 0x15240e180bd025a 0x2fc1d6871f05fe))) (q (q (w 0x5411185f68247 0x134c3bc415f8fb6 0x11c26981c482d3 0x11140b48aa11546) (w 0x1c7c24884b90246 0x152413981c301c6 0x56c071c2ff001e 0x38c4818cdc8247)) (q (w 0x8d4229415b817a 0x29647580a482d3 0x5b647589170ec9 0x5b42ab81eb0ec9) (w 0x29446d85610a1e 0x2cbc2b040a589da 0x155c5af879f11b6 0x1f2c3dc868b1882)))) (q (q (q (w 0x114c47684ed014a 0x89c120823503de 0x56c28b820d0b02 0x38c00780bd04e6) (w 0x17c425a849102ae 0x73c2a482ff0246 0x159427384bc814b 0x263c61040e3866e)) (q (w 0x38c61382b9033e 0x15242f885ed084a 0xbec440823f1866 0x1d82071c0a504e6) (w 0x323a091c30d00f6 0x308c30a415783ba 0x1d3c3c08c4f05ea 0x2e142f386d482b7))) (q (q (w 0x56c2ab8453046a 0x56e09682730236 0x49c2b28723017d 0x114c11a8b1d170a) (w 0x153c2aa85570b02 0x13f43b241278a92 0x29409388a70d96 0x46c0ad812d01c6)) (q (w 0x49e14d85c68237 0x9541348983017d 0x62c26a415b84de 0x13520b6c3c50da2) (w 0x2f40b681270692 0x143c07180a5001e 0x15242b283c50ac6 0x1ee4093876082db))))) (q (q (q (q (w 0x15242b1850f02da 0x70a0b6c0e3017a 0x9620b7c5491722 0xc840ea80ad0ad2) (w 0x2fc10084bd075a 0x3e40b7815f0746 0x2f4139816d04de 0x2b615e811b014a)) (q (w 0x8d400780090331 0x70c0f0804701c6 0x152405681f70236 0x25d409340ad84e6) (w 0x2fbc2f8875503ee 0x25d20b6c0bd0a92 0x1d54080812711aa 0x49c3e8410184e6))) (q (q (w 0x15842fb850f19ee 0x12f419b83a307ae 0x40417a85ed084a 0x29400780bd0a92) (w 0x406056816d01c6 0x12f407f809b1585 0x2940b68101081e 0x11a04dc0ad0236)) (q (w 0xe1c03dc1e100f6 0x10941138241097a 0xbd42f885ed1992 0x1d6c3a087610692) (w 0x2942a482730136 0x26e056811b01c6 0xbd40fb815b0e9d 0x9cc056809b0386)))) (q (q (q (w 0x26e08d80bd0a92 0x15941e2800f13d5 0x15242f589fb03ee 0x602056c09b0b1a) (w 0x78402380ad10b2 0x12f420c80e1048a 0x2940fb85650746 0x16344fd85490bd6)) (q (w 0x9cc071811b0136 0xd441498216815b 0x15242f5816f02be 0x2b40a289fb05ea) (w 0x16342f589fb0922 0x3c05e85490136 0xe408d80e3014a 0x9cc03d88588137))) (q (q (w 0x89c1c3849101c6 0x12f41d185650482 0x17c401c85ed084a 0x26c16c81c3014a) (w 0x11a03dc11b0a92 0x124413981e10246 0x1594113824100f6 0xe425e83870746)) (q (w 0x17c42f681c3084a 0x38c08d809b05b2 0x3e2a4800f014a 0x197a03dc54707e5) (w 0xc8420b81c7088a 0x2a843d380e902aa 0x1aa4373878100f6 0x4143c0807b1546)))))) (q (q (q (q (q (w 0x8d43e38551017e 0x2ea04dc7c719ee 0x23f2056c24100d6 0x5fc37240bb85fa) (w 0x32606481cc817b 0x1ee2070cba30f29 0xb943a540e38cb2 0x40634a87d881ff)) (q (w 0x50a050c71b0141 0x3e44fd411b8096 0x1b6436f83588247 0x1dcc0788640824f) (w 0x3c607883948287 0x16d42dd81e10ee5 0x5563b78a11028b 0xc7418d81ed0db9))) (q (q (w 0x16ec264877282b7 0x13240a186dc82bf 0x3c20a1c15502be 0x3c62648773028a) (w 0x50c0a2c1470f05 0x7b4388414381e2 0xc6c078876f0286 0x125c4d240f1863a)) (q (w 0x3c607886dc8287 0x55618f831d136d 0x57e18f831b12b9 0x1b720adc15b0edd) (w 0xc7c18e831b02ca 0x5b629f8cb882cb 0x1afa0aac1550eed 0x125c24c878f0e3e)))) (q (q (q (w 0xc7c18e84890922 0x16dc0af416f8eee 0x11444cd869c82bf 0x10cc078872b088a) (w 0xc6c0af878b01f2 0xc37b877b065a 0x1dfc2db832b000e 0xe01c87770ee6)) (q (w 0x131c3b7855502c9 0x1e3c0aa877f0b6e 0xe0f087730006 0x1c440b784c702b5) (w 0x1dbc1e68144800f 0x5bc26284c70ee6 0x582001c0070006 0x11f409282490192))) (q (q (w 0x11bc294801704a2 0x2c9c57e83250706 0x5e0928016800f 0x1db42bd80f90ed5) (w 0x14041f8849500da 0x10dc269897f06aa 0x114421c80ab09ae 0x201413884c90ebe)) (q (w 0x1b600187650bee 0x83c0f085b10ec9 0x3260f084ca8157 0xc52078c2f30335) (w 0x43e0258239021e 0x51611c853f17bd 0x1b6a02fc1f700bd 0xd434d867702e2))))) (q (q (q (q (w 0x39414780e6806b 0x1408c8c9482ab 0x56e33185f6800b 0xc24a8493135d) (w 0x58611a841282bf 0x15120b2c17d11dd 0x68419083691592 0x72c0fc82171036)) (q (w 0x9320b7c0f904de 0x27e4094417185e6 0x133419085770152 0x14fc57c40a983c2) (w 0x1e9a0bac55708a6 0xee40b641298252 0x155c0ba8ba308a6 0x2a409485f70aaa))) (q (q (w 0x2bda054c4cd03c2 0x77c0a3816d0782 0x2de4471810682db 0xdcc56083b2820f) (w 0x7bc66782950f8e 0xa220bac12d17f2 0x1b2c5fc817503b6 0x1b9c09e81330e9e)) (q (w 0x2720bac12f0bea 0x57a0bcc17b187a 0x1724269897f04ce 0x258426b8d1506aa) (w 0xd6c0af417b8b76 0x172c269897f04ce 0x57e26b827d0b92 0xcca0bec0030c59)))) (q (q (q (w 0xc318417f8006 0x62e001885c8307 0x17e20c6c0030c65 0xc2bd41998006) (w 0x1160018044833b 0x68a0d0c0030975 0x70401840038006 0x68e105806e8063)) (q (w 0x2f204fc04b013d 0x16b437d40bd81ae 0x6ee0f0822c81af 0x1f9c26a84950341) (w 0x1db459c868c8343 0x71611585f68383 0x159a0e3ca27006d 0x73e1e281cd920e))) (q (q (w 0x7563c8818702e1 0x75415881150391 0x5cc05986b101e2 0x456025876d0212) (w 0x5de3ab832102ed 0x1f342ab89630fb1 0xb64097819083ab 0x7a41688add01e2)) (q (w 0x42402581d508a6 0x5de0bb82930eae 0x70420f8c9d0191 0x114c02581ff03ee) (w 0x654145419185b2 0x17da0cac109030e 0x1543c8805b0436 0x6440fd87d319ee))))))) (q (q (q (q (q (q (w 0x131c0b887f680ab 0x1dc3d0868d005a 0x6cc10c8071010a 0x1f4c67b8055029e) (w 0xac40f7813503f6 0x66c0e9819502ee 0xaf43c884530322 0x2ee436940558096)) (q (w 0x5dc15883d502e2 0x132401182bd0f22 0x16e3d084c70f76 0x13243d780050bed) (w 0x9ea002c04b0f42 0x89c12783211742 0x4bc419804f0616 0x96c16c8257053e))) (q (q (w 0x4240c3828b032a 0x13e02a804b0eda 0xa4c0ed88d105a1 0x12c3b68109009e) (w 0xe04459404f80aa 0x654331825b053e 0x16c00281870516 0x42402a804f0f42)) (q (w 0x45437740058dde 0x267c3d74005800a 0x131c0d687cd098a 0x2b44498096809f) (w 0x131c01782bb0326 0x57402b8bcb003a 0x12c0068025004e 0x16e01a80d080ab)))) (q (q (q (w 0x1ac0cb83c70145 0x1314017805b00e3 0x16e26381050072 0xac403bc1370bed) (w 0xf9c263810500b6 0x57402b8bcb003a 0x12c0068025004e 0x1c40b6809680b7)) (q (w 0xbc02d80550562 0x2f2c00e83e7098e 0x94013815d00ae 0x14a00ec04b001a) (w 0x114a012c4c7026e 0x9600e80250056 0x272402b81930255 0x27cc14787f304be))) (q (q (w 0x12c15880f708fe 0x114a012c025001a 0x7401584c700a6 0x16dc6338064803b) (w 0x131401c801d00de 0x274c3b2401d804a 0x7410240258eba 0x76262804b00de)) (q (w 0x9e19081c5015d 0x27740e2402b93ba 0x3c429389ce80a7 0xac02980af00ae) (w 0x74262802f0096 0x9c00e402b898e 0x9e2638105098a 0x2de43f8812d0299))))) (q (q (q (q (w 0xac22981bf004e 0x2e00584c7003a 0x114c11c82b9062d 0x62422c80bc803b) (w 0x1334015c019004f 0x22c13240538216 0x167c03187a480ab 0x6c27c8167016e)) (q (w 0x6e2668b4500aa 0x13242628b8f0191 0x15626488850bee 0x132402dc0cf0209) (w 0x7bc0fb82d480e3 0x25e1e2894a8117 0x17da051c2430bed 0x8d413040ad80e2))) (q (q (w 0x1c405180c8816f 0x662051c4c50992 0x1c7c36540cf8272 0x131426480c90b62) (w 0x132406485b10f9a 0x25fc2488499098a 0x62a07bc0ad09a6 0x16bc0d083750066)) (q (w 0x1e4310896d076a 0x1c402a842d0796 0x132406485b10146 0x1314056804b0156) (w 0xce07b845f08b6 0x4b43e688270f8d 0xec4085c36f00f3 0x1fc0cc83f9091e)))) (q (q (q (w 0xed422f8003092e 0x1fc09d80ce80ff 0x117c001862b069a 0xecc226810a8007) (w 0x2b42d880030106 0x32402a80710146 0x125c21684c50992 0x2d4383400381ee)) (q (w 0x1be4384866f0d6a 0x16a424b84990006 0x132406480ad0066 0x1e2001c4d5098a) (w 0x12342b6836f008a 0x16c40ba848b162a 0x116c22f8003099e 0x32405180ad01ee))) (q (q (w 0x16d416584c50992 0x131426480c9015a 0x2b42d887bc8007 0x131426480c90006) (w 0xce54986a88007 0x21cc221882904c5 0xac43f9882308e6 0x324019800901f6)) (q (w 0xc03884c50992 0x1140388076808b 0x1565138696808b 0x126439f871f0d71) (w 0x3242da8491092e 0x2b426a84c50992 0x7d41984079808a 0x24339823b0aca)))))) (q (q (q (q (q (w 0x1c4001804500aa 0xf1426284c90192 0x289c05180790796 0x1c426284c90192) (w 0x1162d887b28007 0x131400184c90192 0x17da001c0710bee 0x13240648071008a)) (q (w 0x8c45a24045898a 0xd7400440558466 0x8cc0634071898a 0x59c4bb8b450f4a) (w 0x190c11440798012 0x3240b380790096 0x131402280030992 0x23c098407180e2))) (q (q (w 0x59c038850512ee 0x1c626280090006 0x1560b380550629 0x2402a823b1689) (w 0x25da03fc003098a 0x2402a8b4500d6 0x47a035c4c50006 0x34c00684c908ce)) (q (w 0x3d40d8803b0eb2 0x5245a280db00fe 0x540b3807100d6 0x2402a897700f2) (w 0x87c2628003008a 0x25dc0b3806b0292 0x1c4262800900aa 0xd02006c07f0006)))) (q (q (q (w 0x1a41d1803b01ba 0x79c00d80b102b2 0x4c0088063010e 0x25dc5a2807f001a) (w 0x114001816700aa 0x23fa006c4c50012 0x240018b45010e 0x2132008c00d098a)) (q (w 0x4417c8131010e 0x3426280090006 0x45c29286d88023 0x59c16c8a3705f2) (w 0x4e004804b02d6 0x23fc0ff80a714a9 0x4400480790052 0x340098b4512ee))) (q (q (w 0x131426480c9008a 0x51c48d40118006 0x24f400ac7bf0aa2 0x24064800d0026) (w 0x13242628003008a 0x3f415881c68037 0x4c00880150036 0x13240648009001a)) (q (w 0x360228003098a 0xc26280d50031 0x1daa001c00d008a 0x131c082400d80ea) (w 0x4e26a86a48023 0x111426583ad017d 0xc1ea80031736 0x7d40cd40158d4a))))) (q (q (q (q (w 0x72c17a85ed003e 0x7e02886468037 0x4c1e2808b052d 0x122c4d285bd025e) (w 0x1a9424b86a307ea 0x4e3488003002a 0x4c014c0d501bd 0x4642fb40138d4a)) (q (w 0x1a8c348809d0096 0x25cc34b403b8006 0x5435286a30076 0x155c0b440158006) (w 0x2e6c46d8129153e 0xad42ec81110006 0x542fa80a88077 0x4a2009c0130d4a))) (q (q (w 0x4a00ac4530aae 0x1a92009c6a50052 0x68c68040298052 0x116001806f03a2) (w 0x11c0d182810e31 0x146001877500de 0x1562fb80030455 0x18e13780f90035)) (q (w 0x9aa034c00300de 0xb40b885c105d2 0x12c3af87750996 0x11c08488c3025e) (w 0x2e6c03483d500de 0x1a600984510006 0xa8c40e406b80aa 0x9bc0c687bb0c02)))) (q (q (q (w 0x3fc248838b15e2 0x17dc09e842f0916 0x112c22a87b10dfe 0x12c3b086e50e96) (w 0x2e6c00980550f46 0x1e8c0dc806b0006 0x70a038c00300d6 0x1e8a03ac2f519ea)) (q (w 0x1eec02582bd0232 0x154038810900ea 0x17dc03580031736 0xc03587a30372) (w 0x48a03ac1a900e3 0x25cc01b407985fe 0x1c43d18075006f 0x19e2035c00300d6))) (q (q (w 0x11c44b802d008a 0x2c9c33c40458006 0xb4447f83c1025a 0xc037889703b6) (w 0xb4022801f10be 0x11c0378775112e 0x4c0018b9b08a2 0x594255407180d6)) (q (w 0x180432482a3103a 0xe2c0c6817d15e2 0x1d8400c82e5134a 0x1d637287b10dfe) (w 0x1e8c0c0829303ad 0x12c399824b0006 0x11545cd844500ea 0x1e8c00983f50896))))))))) (q (q (q (q (q (q (q (w 0x2e6a03fc00300e2 0x20e2228003017e 0x4bc0a988b10915 0xb4041801f1186) (w 0xeb41fa87791736 0x1d2c00187a30996 0xdfa041c07100fe 0x19c411482d905da)) (q (w 0x1fc3a5806b0dca 0x4a2038c08300e2 0x1ac00180e10aaa 0x1e4149835080ff) (w 0x288449d4079842e 0xfdc03c87bb103a 0x12c3b0807515e2 0xc3d187b104e6))) (q (q (w 0x1eea03ac6e50e96 0xfe3a58079007e 0x5408d82310825 0x1b9403a8733007e) (w 0x1a43d184550896 0x2e6c222801300d6 0x4e01580710006 0x4bc45884030439)) (q (w 0x12c084825701e2 0x1de401d40158f76 0x18c0358671002a 0x2e6c0348013088a) (w 0xae001807f00e2 0x2cc416882931a2d 0x54399802b05da 0x1b943d1806b0ce2)))) (q (q (q (w 0x1c4009806300d2 0x17da009c0031736 0xeaa00ac003044a 0x4c2638067025a) (w 0x5c402b402b80aa 0x1bc3ba804b0016 0x34201dc003008e 0xfe00980390006)) (q (w 0x230a034c8490bed 0x424057805704ea 0x1ae001804b0016 0x17dc0358ce90075) (w 0xae0158013007e 0xc3518a8d0d5d 0x1ae01e8012807f 0x115c006804b19d5))) (q (q (w 0xc035802b0242 0x17dc02584fe801b 0xac0b980030242 0xac090803700d6) (w 0xd201bc00300d6 0x1b7c006804b1a12 0x13ac01b8061067a 0xbc035802b02ce)) (q (w 0xdc0348013088a 0x1aa2006c00300d6 0xac00181210b6e 0x1ac2fb800d00d6) (w 0x4e5ed85c8801b 0x8c5dc80510d89 0x1e8c03784cb0dc6 0x1d7c15380130006))))) (q (q (q (q (w 0x8943d680030096 0xc03940138006 0xf1450c402b801a 0x197a01acae10a76) (w 0x340098037801a 0x4b41dc882680a3 0x1722034c53b1432 0xa9c32880691192)) (q (w 0x132c02880e90db6 0x4c0258003044a 0x4e015800d002a 0x560738037008d) (w 0x52015c00d03f9 0x2f5a009c0030026 0x48402986e501d2 0x4e00680030026))) (q (q (w 0x5629d87f51431 0x182406c85530219 0xfdc1c7817f031a 0x10dc57884d307e2) (w 0x1d544ab84d706aa 0x12c3b587070f86 0x14637680e91772 0x8c034c27504d9)) (q (w 0x2ee43688051015e 0xc3d680c90dda 0x3a403640518bea 0xc037804b0db6) (w 0x1c604b8ae080d7 0xc037800d0bea 0xd6153803480e7 0x1442fa807300d5)))) (q (q (q (w 0x1ae006801300ee 0x122c2c683ef03e5 0x1ce24c81330b92 0x1b1412682d91425) (w 0x1d7c37182a700e6 0x1ce05783290096 0x194203ac2a70101 0x1aca01ac075006a)) (q (w 0x284c5e182d9049a 0xca403a80350dde 0x3240118073015e 0x2012011c0030bea) (w 0x82422980f103d2 0x12c0358023013e 0x34009807700a2 0x172a01ac3d10047))) (q (q (w 0x1b9407484390a02 0x3400187a30f66 0x1ee4153800310b6 0x8c01a804b0ec2) (w 0xaac011c04b0032 0x25fc00787d8806b 0x1c4011800d0e7a 0x3400180471002)) (q (w 0x187c2f8400f8046 0x134c24880e305fa 0x1bb428b8bb90da2 0x140428840518ed6) (w 0x12540c1819d0ca6 0x10dc269897f07e2 0x1b5c4ab84d706aa 0x1ae14e82a90e6a)))))) (q (q (q (q (q (w 0x255c39b85010c1d 0x57a038c06b0dae 0x1c4035807389f6 0xc00680e7008e) (w 0x2004009800d00a2 0xd40018023008e 0x15240714051801e 0x135c1e284d30aca)) (q (w 0x1dac3e88cf70472 0x135c11c81ce80e3 0x1cc394873919ee 0x1c4001804700d6) (w 0x2004009800d01ce 0xd40018023008e 0x172a007c051001e 0x35c3d9827f0a06))) (q (q (w 0xa74001804701d6 0x3400787b90e66 0xc01180471002 0x72009c053001f) (w 0x59c00c87b30aae 0x200400780130bee 0x3e0018023008e 0x4e26380030a71)) (q (w 0x8e3cf89d30f95 0x131c39789d30e6d 0x12c4a58024806b 0x131c017800d006a) (w 0x131c00187ff0046 0x252a01ac00f0026 0x1462dd802f001a 0x277422982390399)))) (q (q (q (w 0xa7402880250bee 0x4c01a85bb0046 0x3c263802f001a 0x944e98c668027) (w 0x484025802380fa 0x3c26380030026 0x8e2638022804b 0x7201ac0030242)) (q (w 0x9401a85f713ba 0xc00981670ffe 0x1a8a007c00f098e 0x3400180138cbe) (w 0x9e40ce401d801e 0x10dc26983f1092a 0x10e426b8355078a 0x74012c5dd0b5a))) (q (q (w 0x3400186a30d5e 0x3c0068283001e 0x122c592868e803b 0xfd434c813d1456) (w 0x58c001800f0d46 0x17fa01ac00f0d22 0x1aa2028c6930d4e 0x10c48f81bf19c6)) (q (w 0x4942fb80510332 0xa9415081550516 0x1abc2d686930526 0x3bc07680e701ca) (w 0xc00786a30d22 0x1a6c0068035002a 0x12400e8283001e 0x3c34d800d0d4a))))) (q (q (q (q (w 0x764e986a8802b 0x1a8c00a84c70d42 0x9200ac00f0006 0x1a44073813d0186) (w 0x1a5c35786a3001a 0x1a6401c86a50096 0x3c0018015036e 0x59c05d80bc804b)) (q (w 0x9600a8039004a 0x76001801d0d45 0xac3514035801e 0x3c00a804b0006) (w 0xbbc0d386988057 0x59c0c48a6305b2 0x2ee4347802b12fe 0x1a8426386a50d22))) (q (q (w 0x5401286b1006a 0xfa00ac00f001a 0x153c3544025801e 0x3c00a86ab004a) (w 0x68c5e186c4801f 0xb43d1801f1186 0x11c007800d098e 0xc3d7877500de)) (q (w 0xb40b886c4802b 0xec3d184cb1772 0x1bc023800f001a 0x9602a80030eea) (w 0x24c14988d10245 0x3c00180f904de 0xd608888da8057 0xc055802b00c9)))) (q (q (q (w 0xe4032403b80aa 0x1201dc0030076 0x3c01280630232 0x1602a803b057a) (w 0x9ba01dc09d0231 0x97407c82b50126 0x16ec00187330076 0x16ec00280b9001e)) (q (w 0x2ba002c02500aa 0x142fb402580d2 0x114c065888e800b 0x3a401b403b8bea) (w 0x1b5201bc00300de 0x5b40ad403f82da 0x25fc269849104de 0x10e2fa800f001a))) (q (q (w 0x10c024c16d0631 0xac0bc8cfe8087 0x27c2ab87b30e9e 0x1bc2fa804308a6) (w 0x13401d402b8006 0xac021c039098e 0x1d82015c005006e 0x20543a5403780da)) (q (w 0x104c4278318809b 0x114a028c00d046a 0x5bc0268051011a 0xad412a80e9006e) (w 0xc037802b12e2 0x3c00680050bea 0x40a015c0050086 0x5201bc00302a2))))))) (q (q (q (q (q (q (w 0xc3af800f008a 0x3400184cb12e2 0x51c48e4015800a 0xdc3b8801f020a) (w 0xe4263800b00ce 0xac002800f002a 0x27740838452803f 0x542638011025a)) (q (w 0x560158005003e 0x5c41298a510091 0x2bc01683290642 0xc265800f001a) (w 0x5401580050802 0xefc04c8030803f 0x7ec02e80410782 0x78c1a989130a62))) (q (q (w 0x2ee4365853f00be 0x308c2ab87810f66 0xc265801f08a6 0x540158005001a) (w 0x16002803d001e 0x19442ab8b8508a5 0x1409686e700aa 0x3449b826e802b)) (q (w 0x274c370401f801e 0xc00286e30dce 0x25fc00f86ee8057 0x5426386e5001a) (w 0x64002c0050056 0x1400181210046 0x5617d8122800b 0x1402580030425)))) (q (q (q (w 0x104c0c786628033 0x7e11f8c330096 0x155c0d2897f0f65 0x34619801f08a6) (w 0x7e00780050032 0x27742298145021d 0x131c00c80050022 0x9c0024011803e)) (q (w 0xbc56a40198022 0x440b38019003f 0x460198005800a 0x28424b82370d61) (w 0x442a786ab09a6 0x26a4352869f001e 0x4b400680030d46 0x4600280df0d52))) (q (q (w 0x124400d8b030d31 0xc35180f904de 0x4400280df0d4a 0x1a940068283001e) (w 0x1aaa00cc00501be 0x155c2a78453042a 0x4434880c90032 0x4a008c0050d52)) (q (w 0x34008804b01ce 0x1ac2009c0050006 0x1a94006897f002a 0x3c00980050022) (w 0x1a82006c0050052 0x1400684c7003a 0x22cc1e088fe800b 0x145c28008801b))))) (q (q (q (q (w 0x8ac4c0400f825a 0x4e00780118006 0x240a00ac11d1349 0x17dc0a187cd0136) (w 0x2437383f50e9e 0x1bc007822b000a 0x1ec55140198006 0xfd400a89030112)) (q (w 0x153c01f86510f0a 0x2411a801900aa 0xc037800f000a 0xc6452140138026) (w 0x3c001806f0026 0x5600185f28027 0x4bc1ae883b1065 0x159466781ff0a92))) (q (q (w 0x76c4508221077a 0x444328015046a 0xc11580050012 0xc11580130182) (w 0x334002400f801e 0x152007c00f0026 0x3c008c4c700b6 0x140cf801e801f)) (q (w 0x22c443d80468027 0x32c402581b5048e 0x56001800f000a 0x5417681db0451) (w 0x3c009800f0096 0x3c2418ad4802b 0x1400a8009005e 0x228c1598876802b)))) (q (q (q (w 0x12c19881f503e2 0x6600280090472 0x32c436c83bb0d65 0x3c02580470dca) (w 0x1400480150006 0x2400a81268037 0x3c00d82bd000a 0x6bc35c400f8022)) (q (w 0x16ec2fa87330e4e 0x5c0e4401180de 0xc8443281e502ae 0x3c0b68903046a) (w 0x20da00ac0050012 0x20e432e880b1606 0xc840ab81bb024a 0x24007816d046a))) (q (q (w 0xb4001806f000a 0x5e00280150562 0xeba00dc1610da9 0x104c0e986f305ba) (w 0x8d400280090662 0x5c00885f70036 0x32400180050012 0x322008c00f0412)) (q (w 0x267a00ac00f002a 0x1bc004874f007e 0x34200bc003000a 0x1bc581849104de) (w 0x3c00a80170006 0x5e001806f0042 0x55c0dd81251015 0x140b682350642)))))) (q (q (q (q (q (w 0xb400b801b801e 0x1400480150562 0x205200ac00f0192 0x1d2c39381bd014a) (w 0x5e00880150006 0x1f6200ec2770201 0x7200fc00f04ee 0x5ea00ec00f0006)) (q (w 0x25fc39f87c50536 0x1bc007801d003e 0xc03788e50006 0x9540028009016e) (w 0x2dc3dd401d801e 0x743b08859103a 0x9540028009002e 0x460078011002a))) (q (q (w 0xc8457c80350401 0x8d4198841303ea 0x3c12a80050012 0x32400a8011002f) (w 0x52c0644011801e 0x6ac00780b302ce 0x440028003168a 0x1b6c52986b28023)) (q (w 0x5637286ed089e 0x544bf80b70ddd 0x113c36f80050012 0x1b94001806f0dda) (w 0x6ac0a540158022 0x540b380b3168a 0x3c0648003000a 0xb400d85f6802b)))) (q (q (q (w 0x32400182070562 0x5c00780050012 0x3c00a80110192 0x3419040118032) (w 0x3c00180af0336 0x24008840103b6 0x2600780c9000a 0x17da006c9730171)) (q (w 0x194263816d0076 0x4600480390006 0x19400880910011 0x4600480390006) (w 0xe400180650421 0x22008c0110012 0x4600880138026 0x3c001800b0049))) (q (q (w 0x3402340158012 0x15c0088003002a 0x5e009800f0012 0x15c00a89dd0c05) (w 0x131c00780170026 0x312008c0110012 0xdbc63a818513a6 0x1c593805911d2)) (q (w 0x114c4d1808501e6 0x59c263802f02da 0x11fc02b80110242 0x504005800f0006) (w 0x1e00280090562 0xe457c890f009d 0xbc23f84eb0922 0x5042c6801102ce))))) (q (q (q (w 0x2e03b8009000a 0x16dc2ba80010e9d 0xc0088121001e 0x2c22980850bee) (w 0x603b8273000e 0x43b8851315dd 0x3c02b84c7027e 0x1403b847f09d6)) (q (w 0x440b38009005e 0x131c02d80030426 0x5400640018012 0x2400780570002) (w 0xe00180110242 0x156422980150801 0x8ec2cf8682800f 0x1463284531266))) (q (q (w 0x131c0088167005e 0x1c4ac83530012 0x4426380010006 0x6007800900ae) (w 0x2a7a001c009012a 0x15c25786df0226 0x11fc2758061001e 0x59c01780050006)) (q (w 0x4c00480010022 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h45 h61 h64 h79 h84 h86 h90 h95 h109 h115 h119 h120 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2088249 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u86 (R u82 Z1121 82) 86),(R Z2112 u109 109),Z3328⟩,⟨Z317,(R (R Z1367 u31 31) u155 155),Z2269,Z3909⟩,⟨(R Z559 u79 79),(R Z1549 u90 90),Z2600,(R Z4005 u115 115)⟩,⟨Z791,Z1894,Z2958,(R Z4092 u115 115)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3582⟩,⟨(R Z377 u136 136),Z1407,Z2341,Z3928⟩,⟨Z611,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u61 61) u181 181),Z4031⟩,⟨(R Z825 u79 79),(R u98 Z1938 98),(R (R Z3013 u90 90) u114 114),Z4113⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R u120 (R u86 Z1224 86) 120),(R u111 Z2209 111),Z3697⟩,⟨(R u1 Z426 1),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2379 u109 109),Z3948⟩,⟨Z652,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2787,Z4050⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R u111 Z1999 111),Z3081,Z4147⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),(R u18 Z1290 18),Z2242,Z3849⟩,⟨(R (R Z509 u66 66) u90 90),Z1506,(R u111 Z2470 111),(R Z3969 u79 79)⟩,⟨Z722,(R u98 Z1828 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4070⟩,⟨(R u86 Z1057 86),Z2052,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u86 Z1057 86)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1133,(R u34 Z2119 34),Z3417⟩,⟨Z330,(R (R Z1389 u95 95) u123 123),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3915⟩,⟨(R Z564 u79 79),(R (R (R Z1629 u31 31) u64 64) u160 160),(R Z2615 u179 179),Z4015⟩,⟨Z795,(R u34 Z1906 34),(R Z2962 u123 123),Z4098⟩⟩,⟨⟨(R u65 Z127 65),Z1187,(R u98 Z2163 98),Z3632⟩,⟨Z388,Z1414,Z2345,(R Z3934 u115 115)⟩,⟨Z615,(R u98 (R u65 Z1695 65) 98),Z2736,Z4035⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),(R u63 Z3019 63),Z4119⟩⟩,⟨⟨(R Z218 u133 133),Z1247,Z2226,Z3745⟩,⟨(R u65 Z441 65),Z1479,(R u127 (R u111 Z2425 111) 127),Z3953⟩,⟨(R (R Z670 u79 79) u109 109),Z1763,(R u120 (R u86 Z2794 86) 120),Z4054⟩,⟨(R u18 Z972 18),Z2016,(R (R Z3094 u64 64) u188 188),(R Z4155 u115 115)⟩⟩,⟨⟨(R u86 Z283 86),(R u18 Z1299 18),Z2254,Z3895⟩,⟨Z519,Z1516,Z2479,(R Z3976 u79 79)⟩,⟨Z778,(R u98 Z1839 98),(R (R u120 Z2911 120) u128 128),Z4076⟩,⟨Z1064,(R u120 Z2056 120),Z3220,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1150 u31 31) u151 151),(R u34 Z2128 34),Z3493⟩,⟨Z342,(R (R Z1393 u95 95) u123 123),Z2329,(R Z3919 u79 79)⟩,⟨Z596,(R (R Z1654 u95 95) u128 128),(R Z2670 u56 56),Z4020⟩,⟨Z815,(R u34 Z1917 34),Z2972,Z4102⟩⟩,⟨⟨Z139,(R u86 Z1210 86),Z2178,Z3639⟩,⟨Z400,Z1430,Z2369,Z3939⟩,⟨Z621,(R u34 Z1723 34),(R (R Z2750 u119 119) u125 125),Z4039⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R Z1979 u47 47) u167 167),(R u63 Z3029 63),Z4133⟩⟩,⟨⟨(R u65 Z232 65),Z1273,Z2230,Z3794⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3959⟩,⟨Z698,(R Z1796 u115 115),(R u63 Z2820 63),Z4060⟩,⟨(R u18 Z985 18),(R Z2034 u56 56),Z3113,Z4160⟩⟩,⟨⟨Z300,(R u18 Z1306 18),Z2258,Z3900⟩,⟨Z531,Z1530,Z2511,Z3981⟩,⟨Z782,(R u45 Z1854 45),Z2928,Z4080⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u45 Z2065 45),(R (R Z3227 u125 125) u128 128),(R u86 (R u82 Z1107 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1155 u31 31) u151 151),(R u98 Z2148 98),Z3521⟩,⟨(R Z351 u79 79),Z1400,(R u45 Z2333 45),Z3924⟩,⟨Z604,Z1659,Z2701,Z4025⟩,⟨Z819,(R u34 Z1924 34),Z2992,(R Z4108 u115 115)⟩⟩,⟨⟨Z176,(R u120 Z1217 120),(R (R Z2195 u47 47) u171 171),Z3661⟩,⟨Z404,(R (R Z1444 u84 84) u90 90),Z2375,Z3944⟩,⟨(R u45 Z631 45),(R u98 Z1732 98),(R (R Z2779 u22 22) u56 56),Z4045⟩,⟨Z934,(R u111 Z1986 111),(R u63 Z3036 63),Z4139⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1282 u81 81) u90 90),Z2235,Z3817⟩,⟨(R Z484 u2 2),Z1500,(R u111 Z2462 111),(R Z3965 u79 79)⟩,⟨Z718,(R u34 Z1810 34),(R u63 Z2826 63),Z4065⟩,⟨(R Z1046 u22 22),Z2044,(R (R Z3120 u123 123) u128 128),Z4167⟩⟩,⟨⟨Z309,Z1350,Z2265,Z3904⟩,⟨Z547,(R u86 Z1540 86),(R u34 (R u18 Z2551 18) 34),Z3990⟩,⟨Z786,(R u45 Z1872 45),(R (R Z2938 u61 61) u185 185),Z4086⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u45 Z2083 45),Z3317,(R u86 (R u82 Z1114 82) 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u86 Z1126 86),(R Z2115 u109 109),Z3353⟩,⟨Z318,Z1369,Z2271,Z3910⟩,⟨(R Z560 u79 79),Z1606,Z2604,Z4007⟩,⟨Z792,(R Z1900 u109 109),(R (R Z2959 u123 123) u125 125),Z4093⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3602⟩,⟨(R Z378 u136 136),Z1411,Z2342,Z3929⟩,⟨Z612,(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u61 61) u181 181),Z4032⟩,⟨(R Z826 u79 79),(R u98 Z1942 98),(R (R Z3015 u90 90) u114 114),Z4115⟩⟩,⟨⟨Z194,(R u120 Z1228 120),(R Z2220 u123 123),Z3726⟩,⟨(R u65 Z434 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2380 u109 109),Z3949⟩,⟨(R (R Z666 u79 79) u109 109),Z1746,(R u86 Z2788 86),Z4051⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R Z2007 u119 119),Z3087,Z4149⟩⟩,⟨⟨Z275,(R u18 Z1293 18),Z2247,Z3854⟩,⟨(R (R Z510 u66 66) u90 90),Z1510,Z2472,(R Z3970 u79 79)⟩,⟨Z723,(R u98 Z1836 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4071⟩,⟨(R u86 Z1058 86),(R u120 Z2053 120),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u86 Z1058 86)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1136,(R u34 Z2122 34),Z3488⟩,⟨Z332,(R (R Z1390 u95 95) u123 123),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3916⟩,⟨Z565,(R (R (R Z1630 u31 31) u64 64) u160 160),(R Z2616 u179 179),Z4017⟩,⟨Z796,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4099⟩⟩,⟨⟨(R u65 Z128 65),Z1188,Z2166,Z3633⟩,⟨Z394,Z1418,Z2355,Z3935⟩,⟨Z616,(R u34 Z1714 34),(R (R Z2747 u119 119) u125 125),Z4036⟩,⟨(R u18 (R u1 Z836 1) 18),Z1955,(R u63 Z3023 63),Z4121⟩⟩,⟨⟨(R u65 Z221 65),Z1248,Z2227,Z3756⟩,⟨(R u65 Z443 65),Z1481,(R u111 (R (R Z2430 u79 79) u109 109) 111),(R Z3955 u115 115)⟩,⟨Z671,Z1769,(R u120 (R u86 Z2795 86) 120),Z4056⟩,⟨(R u18 Z973 18),Z2020,(R (R Z3096 u64 64) u188 188),(R Z4156 u115 115)⟩⟩,⟨⟨(R u86 Z287 86),(R u18 Z1302 18),Z2255,Z3896⟩,⟨Z522,(R Z1525 u22 22),(R Z2487 u128 128),(R Z3978 u79 79)⟩,⟨Z779,(R u98 Z1840 98),Z2912,Z4077⟩,⟨Z1065,(R u120 Z2057 120),(R (R Z3224 u125 125) u128 128),Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1151 u31 31) u151 151),(R u34 Z2131 34),Z3495⟩,⟨Z345,Z1394,(R u45 Z2330 45),Z3920⟩,⟨Z597,(R (R Z1655 u95 95) u128 128),(R u120 Z2690 120),Z4021⟩,⟨Z816,(R u34 Z1918 34),Z2989,Z4103⟩⟩,⟨⟨Z146,(R u86 Z1211 86),(R (R Z2191 u47 47) u171 171),Z3641⟩,⟨Z401,Z1439,Z2370,(R Z3940 u79 79)⟩,⟨(R u45 Z622 45),(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z4041⟩,⟨Z917,(R (R Z1982 u47 47) u167 167),(R u63 Z3030 63),(R Z4135 u115 115)⟩⟩,⟨⟨(R u65 Z233 65),Z1274,Z2231,Z3799⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3960⟩,⟨Z700,Z1799,(R u63 Z2821 63),Z4062⟩,⟨Z1023,(R u120 Z2040 120),Z3117,Z4161⟩⟩,⟨⟨Z302,Z1341,Z2259,Z3901⟩,⟨Z541,(R u86 Z1534 86),(R (R (R Z2537 u81 81) u114 114) u115 115),Z3983⟩,⟨Z783,(R u45 Z1866 45),(R (R Z2933 u61 61) u185 185),Z4081⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u45 Z2070 45),(R Z3229 u128 128),(R u86 (R u82 Z1108 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1176 u95 95),(R u98 Z2151 98),Z3524⟩,⟨(R Z352 u79 79),Z1401,(R u45 Z2335 45),Z3925⟩,⟨Z606,(R u34 (R u1 Z1663 1) 34),Z2703,Z4026⟩,⟨Z820,(R u98 Z1932 98),Z2994,Z4109⟩⟩,⟨⟨Z185,(R u120 Z1218 120),(R (R Z2196 u47 47) u171 171),Z3670⟩,⟨Z405,(R (R Z1446 u84 84) u90 90),(R Z2376 u109 109),Z3945⟩,⟨(R u45 Z633 45),(R u98 Z1735 98),(R u120 Z2781 120),Z4047⟩,⟨Z935,Z1988,(R u63 Z3037 63),Z4140⟩⟩,⟨⟨Z244,(R (R Z1283 u81 81) u90 90),Z2236,Z3823⟩,⟨Z486,Z1501,(R u111 Z2463 111),(R Z3966 u79 79)⟩,⟨Z719,(R u34 Z1811 34),(R u120 Z2897 120),Z4066⟩,⟨(R u86 Z1051 86),(R u120 Z2045 120),(R (R Z3122 u123 123) u128 128),(R u86 Z1051 86)⟩⟩,⟨⟨Z310,(R (R Z1362 u31 31) u155 155),Z2266,Z3905⟩,⟨Z548,(R u86 Z1541 86),(R u34 (R u18 Z2557 18) 34),Z3993⟩,⟨Z787,Z1875,Z2946,Z4087⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2088,Z3318,(R u86 (R u82 Z1115 82) 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1129,(R Z2116 u109 109),Z3375⟩,⟨Z320,Z1370,Z2275,(R Z3912 u115 115)⟩,⟨(R Z561 u79 79),Z1617,Z2606,Z4011⟩,⟨Z793,(R Z1903 u109 109),(R (R Z2960 u123 123) u125 125),Z4094⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3603⟩,⟨Z382,Z1412,Z2343,Z3931⟩,⟨Z613,(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u61 61) u181 181),Z4033⟩,⟨(R Z827 u79 79),(R u98 Z1948 98),(R (R Z3016 u90 90) u114 114),Z4116⟩⟩,⟨⟨(R u1 Z212 1),Z1235,Z2223,Z3729⟩,⟨(R u65 Z437 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u127 (R u111 Z2414 111) 127),Z3950⟩,⟨(R (R Z667 u79 79) u109 109),Z1751,(R u86 Z2789 86),Z4052⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),Z2011,(R (R Z3092 u64 64) u188 188),Z4151⟩⟩,⟨⟨(R u86 Z276 86),(R u18 Z1296 18),Z2252,Z3866⟩,⟨Z512,Z1512,Z2474,(R Z3972 u79 79)⟩,⟨Z735,(R u98 Z1837 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z4073 u115 115)⟩,⟨(R u86 Z1059 86),(R u120 Z2054 120),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u86 Z1059 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1142,(R u34 Z2125 34),Z3489⟩,⟨Z333,(R Z1391 u123 123),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3917⟩,⟨(R Z588 u140 140),(R (R (R Z1631 u31 31) u64 64) u160 160),(R Z2620 u179 179),Z4018⟩,⟨Z797,(R u34 Z1911 34),Z2965,Z4100⟩⟩,⟨⟨(R u65 Z129 65),Z1190,Z2170,Z3635⟩,⟨Z396,Z1426,Z2367,Z3937⟩,⟨Z617,(R u34 Z1715 34),(R (R Z2748 u119 119) u125 125),Z4037⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,(R u63 Z3024 63),Z4122⟩⟩,⟨⟨(R u65 Z225 65),Z1256,Z2228,Z3765⟩,⟨(R u65 Z446 65),Z1490,Z2435,Z3956⟩,⟨(R Z694 u142 142),Z1770,(R u86 Z2799 86),Z4057⟩,⟨(R u18 Z981 18),Z2026,Z3111,(R Z4157 u115 115)⟩⟩,⟨⟨Z288,(R u18 Z1303 18),Z2256,(R Z3897 u79 79)⟩,⟨Z525,(R u86 Z1528 86),Z2488,(R Z3979 u79 79)⟩,⟨Z780,(R u98 Z1841 98),Z2915,Z4078⟩,⟨Z1069,Z2059,(R (R Z3225 u125 125) u128 128),Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1153 u31 31) u151 151),(R u34 Z2137 34),Z3496⟩,⟨(R Z348 u79 79),Z1395,(R u45 Z2331 45),Z3922⟩,⟨Z598,(R (R Z1656 u95 95) u128 128),(R (R (R Z2697 u84 84) u114 114) u115 115),Z4022⟩,⟨Z817,(R u34 Z1922 34),Z2990,Z4105⟩⟩,⟨⟨(R Z165 u2 2),(R u120 (R u86 Z1212 86) 120),(R (R Z2192 u47 47) u171 171),Z3642⟩,⟨Z402,(R (R Z1441 u84 84) u90 90),Z2371,Z3941⟩,⟨(R u45 Z625 45),(R u98 Z1730 98),Z2753,Z4042⟩,⟨Z922,(R (R Z1983 u47 47) u167 167),(R u63 Z3031 63),Z4136⟩⟩,⟨⟨(R u65 Z237 65),Z1277,Z2232,Z3813⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3963 u79 79)⟩,⟨Z701,(R u34 Z1800 34),(R u63 Z2823 63),Z4063⟩,⟨Z1037,Z2041,(R (R Z3118 u123 123) u128 128),Z4165⟩⟩,⟨⟨Z305,Z1344,Z2261,Z3902⟩,⟨Z542,(R u86 Z1535 86),(R (R (R Z2538 u81 81) u114 114) u115 115),Z3985⟩,⟨Z784,(R u45 Z1867 45),(R (R Z2934 u61 61) u185 185),Z4082⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u45 Z2076 45),(R u63 Z3241 63),(R u86 (R u82 Z1109 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3553⟩,⟨Z353,Z1404,(R u45 Z2337 45),Z3926⟩,⟨Z608,(R u34 (R u1 Z1666 1) 34),Z2710,(R Z4028 u115 115)⟩,⟨Z821,(R u98 Z1936 98),Z2997,Z4111⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u86 Z1222 86),(R u111 Z2197 111),Z3690⟩,⟨Z406,Z1447,(R Z2377 u109 109),Z3946⟩,⟨(R u45 Z634 45),(R u98 Z1736 98),(R u120 Z2782 120),Z4048⟩,⟨Z941,(R u111 Z1993 111),Z3071,(R Z4141 u115 115)⟩⟩,⟨⟨Z247,(R (R Z1285 u81 81) u90 90),Z2240,Z3843⟩,⟨Z498,Z1503,(R u111 Z2465 111),(R Z3967 u79 79)⟩,⟨Z720,(R u34 Z1814 34),(R u120 Z2901 120),Z4067⟩,⟨(R u86 Z1052 86),(R u120 Z2047 120),Z3177,(R u86 Z1052 86)⟩⟩,⟨⟨Z314,(R (R Z1364 u31 31) u155 155),Z2267,Z3906⟩,⟨Z554,Z1542,(R u34 (R u18 Z2560 18) 34),Z3995⟩,⟨Z789,Z1881,Z2947,Z4089⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2093,Z3325,(R u86 (R u82 Z1119 82) 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1132,Z2117,Z3380⟩,⟨Z329,Z1381,(R u45 Z2281 45),Z3913⟩,⟨(R Z563 u79 79),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2614,Z4013⟩,⟨Z794,Z1905,(R (R Z2961 u123 123) u125 125),Z4097⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u98 Z2161 98),Z3613⟩,⟨Z386,Z1413,Z2344,Z3932⟩,⟨Z614,(R u98 (R u65 Z1694 65) 98),Z2733,Z4034⟩,⟨(R Z828 u79 79),(R u98 Z1949 98),(R (R Z3017 u90 90) u114 114),(R Z4118 u115 115)⟩⟩,⟨⟨(R u1 Z213 1),Z1236,Z2224,Z3730⟩,⟨(R u65 Z440 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u127 (R u111 Z2416 111) 127),Z3952⟩,⟨(R (R Z668 u79 79) u109 109),Z1752,(R u120 Z2793 120),Z4053⟩,⟨(R u18 Z971 18),Z2013,(R (R Z3093 u64 64) u188 188),(R Z4153 u115 115)⟩⟩,⟨⟨(R u86 Z281 86),(R u18 Z1297 18),Z2253,Z3868⟩,⟨Z518,Z1513,Z2476,(R (R Z3975 u79 79) u115 115)⟩,⟨Z777,(R u98 Z1838 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4074⟩,⟨Z1063,Z2055,(R (R (R Z3201 u61 61) u64 64) u190 190),Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1145,(R u34 Z2126 34),Z3491⟩,⟨Z336,(R (R Z1392 u95 95) u123 123),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3918⟩,⟨Z592,Z1644,Z2647,Z4019⟩,⟨Z814,(R u34 Z1916 34),Z2966,Z4101⟩⟩,⟨⟨(R u65 Z130 65),Z1199,Z2173,Z3637⟩,⟨Z397,Z1427,Z2368,Z3938⟩,⟨Z618,(R u34 Z1719 34),(R Z2749 u119 119),Z4038⟩,⟨(R u18 (R u1 Z840 1) 18),Z1961,(R u63 Z3025 63),Z4123⟩⟩,⟨⟨(R u65 Z231 65),Z1259,Z2229,Z3793⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),Z2446,Z3958⟩,⟨(R Z695 u142 142),(R Z1795 u115 115),(R u63 Z2817 63),(R Z4059 u115 115)⟩,⟨(R u18 Z984 18),Z2029,Z3112,Z4159⟩⟩,⟨⟨(R u86 Z293 86),(R u18 Z1305 18),Z2257,Z3898⟩,⟨Z530,Z1529,Z2499,(R Z3980 u79 79)⟩,⟨Z781,Z1852,Z2922,Z4079⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2064,(R (R Z3226 u125 125) u128 128),(R u86 (R u82 Z1103 82) 86)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1154 u31 31) u151 151),(R u98 Z2145 98),Z3500⟩,⟨(R Z350 u79 79),Z1399,(R u45 Z2332 45),Z3923⟩,⟨Z603,(R (R Z1657 u95 95) u128 128),Z2700,Z4023⟩,⟨Z818,(R u34 Z1923 34),Z2991,Z4106⟩⟩,⟨⟨Z172,Z1216,(R (R Z2193 u47 47) u171 171),Z3644⟩,⟨Z403,(R (R Z1442 u84 84) u90 90),Z2374,Z3943⟩,⟨(R u45 Z628 45),(R u98 Z1731 98),(R (R Z2776 u22 22) u56 56),(R Z4044 u115 115)⟩,⟨Z924,(R (R Z1984 u47 47) u167 167),(R u63 Z3035 63),Z4138⟩⟩,⟨⟨(R u65 Z238 65),Z1280,Z2233,Z3816⟩,⟨Z460,(R (R Z1499 u95 95) u125 125),(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z3964 u79 79)⟩,⟨Z713,(R u34 Z1801 34),(R u63 Z2824 63),Z4064⟩,⟨Z1038,(R u120 Z2043 120),(R (R Z3119 u123 123) u128 128),Z4166⟩⟩,⟨⟨Z308,Z1345,Z2262,Z3903⟩,⟨Z546,Z1536,(R (R Z2539 u81 81) u114 114),Z3989⟩,⟨Z785,Z1868,(R (R Z2935 u61 61) u185 185),Z4085⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u45 Z2077 45),(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u61 61) 63) u64 64) u191 191),(R u86 (R u82 Z1113 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1178 u119 119),(R u98 Z2154 98),Z3561⟩,⟨(R Z375 u136 136),Z1406,(R u45 Z2339 45),Z3927⟩,⟨Z610,(R u34 (R u1 Z1668 1) 34),Z2716,Z4029⟩,⟨Z822,(R u98 Z1937 98),Z3003,Z4112⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u120 (R u86 Z1223 86) 120),(R u111 Z2203 111),Z3694⟩,⟨(R u1 Z420 1),Z1452,(R Z2378 u109 109),Z3947⟩,⟨Z650,(R u98 Z1739 98),(R u120 (R u86 Z2783 86) 120),Z4049⟩,⟨Z960,(R u111 Z1995 111),Z3074,Z4143⟩⟩,⟨⟨Z249,(R (R Z1286 u81 81) u90 90),Z2241,Z3848⟩,⟨(R (R Z506 u66 66) u90 90),Z1504,(R u111 Z2466 111),(R Z3968 u79 79)⟩,⟨Z721,(R u98 Z1826 98),(R u120 Z2904 120),Z4068⟩,⟨(R u86 Z1053 86),(R u120 Z2051 120),Z3196,(R u86 Z1053 86)⟩⟩,⟨⟨Z315,(R (R Z1366 u31 31) u155 155),Z2268,Z3907⟩,⟨Z558,(R u86 Z1546 86),(R u34 (R u18 Z2561 18) 34),Z3999⟩,⟨Z790,Z1882,Z2948,(R Z4091 u115 115)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2106,Z3327,(R u86 (R u82 Z1120 82) 86)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
