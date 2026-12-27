import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 65426915254295) (lf 13087719478) (lf 9518817198302440800262)) (node (lf 7969822190145161576584) (lf 4353927054535982596134) (lf 131956831289446) (lf 7969822190145161576584)) (node (lf 101167352037526) (lf 7986896983) (lf 101167352037526) (lf 101167352037526)) (node (lf 927853687049044106) (lf 13087408144) (lf 927853687049044106) (lf 927853687049044106))) (node (node (lf 109961364447366) (lf 53332287234073) (lf 827450) (lf 109961364447366)) (node (lf 827433) (lf 131957033582792) (lf 827433) (lf 827433)) (node (lf 8590467128) (lf 8255332459) (lf 8590467128) (lf 8590467128)) (node (lf 114912858300559) (lf 113259898847256) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 113811198697611) (lf 1810525) (lf 13826023502) (lf 113811198697611)) (node (lf 61026184060943) (lf 7449960495) (lf 61026184060943) (lf 61026184060943)) (node (lf 1745097) (lf 8658034753) (lf 1745097) (lf 1745097)) (node (lf 132506252353741) (lf 14362001436) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 3691192343) (lf 70375254458448) (lf 123159664394326) (lf 3691192343)) (node (lf 133602945163411) (lf 134156727894226) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564270279) (lf 3342663) (lf 14564270279) (lf 14564270279)) (node (lf 963886882651390098) (lf 11677417518) (lf 963886882651390098) (lf 963886882651390098)))) (node (node (node (lf 1204363) (lf 531472590289027094) (lf 12214640694) (lf 1204363)) (node (lf 221203) (lf 127558852821158) (lf 133056611369066) (lf 221203)) (node (lf 35737953558569) (lf 7986667575) (lf 35737953558569) (lf 35737953558569)) (node (lf 5436448781) (lf 126453501706256) (lf 5436448781) (lf 5436448781))) (node (node (lf 5033287691) (lf 136904298930389) (lf 16241279034) (lf 5033287691)) (node (lf 30239724216359) (lf 61030076604459) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 8255266875) (lf 614467) (lf 614467)) (node (lf 1712209) (lf 126454038577176) (lf 1712209) (lf 1712209))) (node (node (lf 936836693155233928) (lf 6241820701) (lf 15705071722) (lf 936836693155233928)) (node (lf 1433742) (lf 1974385) (lf 1433742) (lf 1433742)) (node (lf 56630687948871) (lf 3162371) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709085524113) (lf 15704342556) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 5838659591) (lf 1013430876934635680) (lf 131955757547606) (lf 5838659591)) (node (lf 1499191) (lf 2007157) (lf 1499191) (lf 1499191)) (node (lf 14027399305) (lf 3162467) (lf 14027399305) (lf 14027399305)) (node (lf 6241820755) (lf 113261375242286) (lf 6241820755) (lf 6241820755)))) (node (node (node (lf 4764852231) (lf 53332287348821) (lf 133053121708086) (lf 4764852231)) (node (lf 50579481247764) (lf 66528037642343) (lf 50579481247764) (lf 50579481247764)) (node (lf 66524816023593) (lf 4722911483302723125304) (lf 66524816023593) (lf 66524816023593)) (node (lf 1695823) (lf 136349106503696) (lf 1695823) (lf 1695823))) (node (node (lf 5301739535) (lf 136903761928345) (lf 14362001472) (lf 5301739535)) (node (lf 127005875364007) (lf 15772434634) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 1056887) (lf 1663171) (lf 1663171)) (node (lf 62127843434513) (lf 136349643374616) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 5570224147) (lf 1843415) (lf 117661569302606) (lf 5570224147)) (node (lf 62126769446959) (lf 1974480) (lf 62126769446959) (lf 62126769446959)) (node (lf 127007486173319) (lf 3178789) (lf 127007486173319) (lf 127007486173319)) (node (lf 1728595) (lf 11677319203) (lf 1728595) (lf 1728595))) (node (node (lf 118209782161559) (lf 106994141370980030466244642) (lf 128657893703776) (lf 118209782161559)) (node (lf 531455546046693414) (lf 16443662549) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 1663051) (lf 3342709) (lf 1663051) (lf 1663051)) (node (lf 14832804051) (lf 126455514972206) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 11208351879) (lf 53332287348761) (lf 1597498) (lf 11208351879)) (node (lf 180238) (lf 132506789404873) (lf 180238) (lf 180238)) (node (lf 67074169126954) (lf 136905574121688) (lf 67074169126954) (lf 67074169126954)) (node (lf 495439944778072134) (lf 100065759117336) (lf 495439944778072134) (lf 495439944778072134))) (node (node (lf 3154239495) (lf 67076383981642) (lf 16107044928) (lf 3154239495)) (node (lf 32438747488267) (lf 7584211023) (lf 32438747488267) (lf 32438747488267)) (node (lf 827469) (lf 974959) (lf 827469) (lf 827469)) (node (lf 132505178595533) (lf 475164) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 14228299922) (lf 1843297) (lf 128656685744206) (lf 14228299922)) (node (lf 32439284441139) (lf 4501537042520553046066) (lf 32439284441139) (lf 32439284441139)) (node (lf 1646665) (lf 3260741) (lf 1646665) (lf 1646665)) (node (lf 5839151123) (lf 15435874339) (lf 5839151123) (lf 5839151123))) (node (node (lf 48932092846103) (lf 133056612294850) (lf 15435874405) (lf 48932092846103)) (node (lf 101717107957911) (lf 8121147495) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181262859) (lf 95667175669776) (lf 7181262859) (lf 7181262859)) (node (lf 16443482325) (lf 136351119769646) (lf 16443482325) (lf 16443482325))))) (node (node (node (node (lf 1138823) (lf 65426780905495) (lf 113261912113206) (lf 1138823)) (node (lf 3959660571) (lf 128108608643271) (lf 133056342933606) (lf 3959660571)) (node (lf 100617260679318) (lf 7986896951) (lf 100617260679318) (lf 100617260679318)) (node (lf 1679437) (lf 113259361976336) (lf 1679437) (lf 1679437))) (node (node (lf 1138699) (lf 66526963769369) (lf 15435874362) (lf 1138699)) (node (lf 827445) (lf 136355080093896) (lf 827445) (lf 827445)) (node (lf 8590467120) (lf 1007731) (lf 8590467120) (lf 8590467120)) (node (lf 14027448463) (lf 117657945423896) (lf 14027448463) (lf 14027448463))) (node (node (lf 927820697673220230) (lf 6510321749) (lf 14362001475) (lf 927820697673220230)) (node (lf 495422350444281894) (lf 7449927759) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 1745101) (lf 8657969249) (lf 1745101) (lf 1745101)) (node (lf 123709085556881) (lf 15033171996) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 5838675991) (lf 15101305049) (lf 14362124374) (lf 5838675991)) (node (lf 12215279762) (lf 134156727894194) (lf 12215279762) (lf 12215279762)) (node (lf 15638012103) (lf 3342667) (lf 15638012103) (lf 15638012103)) (node (lf 1089987672217763986) (lf 11677466670) (lf 1089987672217763986) (lf 1089987672217763986)))) (node (node (node (lf 1597579) (lf 14430134423) (lf 126456051843126) (lf 1597579)) (node (lf 221195) (lf 127558852591782) (lf 133057014022256) (lf 221195)) (node (lf 35737953558553) (lf 2039929) (lf 35737953558553) (lf 35737953558553)) (node (lf 14027432139) (lf 128652524994576) (lf 14027432139) (lf 14027432139))) (node (node (lf 13624270987) (lf 136903762026649) (lf 16643981370) (lf 13624270987)) (node (lf 30239724199943) (lf 15772434634) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 1007675) (lf 680003) (lf 680003)) (node (lf 53331750412365) (lf 128653061865496) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 114359947894926) (lf 15101305045) (lf 16107044931) (lf 114359947894926)) (node (lf 11745411214) (lf 62129856716849) (lf 11745411214) (lf 11745411214)) (node (lf 47834057990151) (lf 3187075) (lf 47834057990151) (lf 47834057990151)) (node (lf 132505178546321) (lf 16107044892) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 5838921751) (lf 1859683) (lf 133055269191766) (lf 5838921751)) (node (lf 31339772796967) (lf 13724918087123332661300) (lf 31339772796967) (lf 31339772796967)) (node (lf 15638143177) (lf 3309923) (lf 15638143177) (lf 15638143177)) (node (lf 7852433491) (lf 117659421818926) (lf 7852433491) (lf 7852433491)))) (node (node (node (lf 4764917767) (lf 66526426882133) (lf 136351656640566) (lf 4764917767)) (node (lf 50579481247756) (lf 62129454243913) (lf 50579481247756) (lf 50579481247756)) (node (lf 66524816023577) (lf 136905641238745) (lf 66524816023577) (lf 66524816023577)) (node (lf 44535523139599) (lf 10200776728) (lf 44535523139599) (lf 44535523139599))) (node (node (lf 43433863553039) (lf 8265118743802991411352) (lf 15033172032) (lf 43433863553039)) (node (lf 127005875298439) (lf 15772434634) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728707) (lf 1056879) (lf 1728707) (lf 1728707)) (node (lf 62128917192781) (lf 286748) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 12013723795) (lf 1843407) (lf 123159127523406) (lf 12013723795)) (node (lf 62125695688721) (lf 16175136976) (lf 62125695688721) (lf 62125695688721)) (node (lf 7896134315035445444742) (lf 3326245) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 5839167571) (lf 475171) (lf 5839167571) (lf 5839167571))) (node (node (lf 118209782145171) (lf 133606435250403) (lf 131956428636256) (lf 118209782145171)) (node (lf 531455546046693398) (lf 16712114389) (lf 531455546046693398) (lf 531455546046693398)) (node (lf 5302231115) (lf 3187075) (lf 5302231115) (lf 5302231115)) (node (lf 16443416787) (lf 128654538260526) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 11208417415) (lf 66526426882121) (lf 13825065018) (lf 11208417415)) (node (lf 123705863905425) (lf 136904835915977) (lf 123705863905425) (lf 123705863905425)) (node (lf 67074169126938) (lf 136905574121656) (lf 67074169126938) (lf 67074169126938)) (node (lf 495439944778072078) (lf 10201022488) (lf 495439944778072078) (lf 495439944778072078))) (node (node (lf 5301723143) (lf 67076383981594) (lf 16241279040) (lf 5301723143)) (node (lf 58827831894059) (lf 7584210991) (lf 58827831894059) (lf 58827831894059)) (node (lf 827477) (lf 70376932425838) (lf 827477) (lf 827477)) (node (lf 132505178595529) (lf 524316) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 1237015) (lf 576514084792107088) (lf 131955220676686) (lf 1237015)) (node (lf 63225878454323) (lf 4501537042520552914994) (lf 63225878454323) (lf 63225878454323)) (node (lf 5436416071) (lf 3293509) (lf 5436416071) (lf 5436416071)) (node (lf 7718199315) (lf 16107044899) (lf 7718199315) (lf 7718199315))) (node (node (lf 48932092846089) (lf 827491) (lf 16107044965) (lf 48932092846089)) (node (lf 101717107859607) (lf 8121147479) (lf 101717107859607) (lf 101717107859607)) (node (lf 99740291179273090748661770) (lf 100065222246416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443416725) (lf 12214288438) (lf 16443416725) (lf 16443416725))))) (node (node (node (node (lf 1204359) (lf 531473140380483654) (lf 117659958689846) (lf 1204359)) (node (lf 237595) (lf 128108608643239) (lf 136354877866086) (lf 237595)) (node (lf 1515577) (lf 7986798679) (lf 1515577) (lf 1515577)) (node (lf 5436448843) (lf 117657408552976) (lf 5436448843) (lf 5436448843))) (node (node (lf 1812062219) (lf 136904298930391) (lf 15704342586) (lf 1812062219)) (node (lf 1315106070263562274) (lf 136355549880520) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 70373106712624) (lf 8255332411) (lf 70373106712624) (lf 70373106712624)) (node (lf 13893197967) (lf 123155503644696) (lf 13893197967) (lf 13893197967))) (node (node (lf 360314359609671688) (lf 6510321741) (lf 14362894422) (lf 360314359609671688)) (node (lf 495422350444281870) (lf 7449927727) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 116561924391106) (lf 8657969217) (lf 116561924391106) (lf 116561924391106)) (node (lf 132505178579089) (lf 827420) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 47832447000599) (lf 15101305041) (lf 126458199326806) (lf 47832447000599)) (node (lf 16241811602) (lf 134156727763122) (lf 16241811602) (lf 16241811602)) (node (lf 14564335817) (lf 3162451) (lf 14564335817) (lf 14564335817)) (node (lf 1744981) (lf 11677491246) (lf 1744981) (lf 1744981)))) (node (node (node (lf 1597587) (lf 972895731106496662) (lf 128655075131446) (lf 1597587)) (node (lf 483355) (lf 127008761233574) (lf 136355548954736) (lf 483355)) (node (lf 66524816023607) (lf 4722911483303528562776) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832738507) (lf 131951059927056) (lf 14832738507) (lf 14832738507))) (node (node (lf 1171471) (lf 136904298930377) (lf 1597504) (lf 1171471)) (node (lf 56628540203047) (lf 1925346) (lf 56628540203047) (lf 56628540203047)) (node (lf 811075) (lf 1999068) (lf 811075) (lf 811075)) (node (lf 62128917192783) (lf 131951596797976) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 114359947894920) (lf 15101305037) (lf 16107724912) (lf 114359947894920)) (node (lf 11745411214) (lf 16175136976) (lf 11745411214) (lf 11745411214)) (node (lf 98531217785703672605851654) (lf 3326211) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506252353681) (lf 16241279004) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 100615582834835) (lf 63229100089443) (lf 136353804124246) (lf 100615582834835)) (node (lf 65424767508503) (lf 16712114419) (lf 65424767508503) (lf 65424767508503)) (node (lf 15638012041) (lf 3285391) (lf 15638012041) (lf 15638012041)) (node (lf 5973385237) (lf 123156980039726) (lf 5973385237) (lf 5973385237)))) (node (node (node (lf 9597689991) (lf 53332287348809) (lf 524346) (lf 9597689991)) (node (lf 213014) (lf 62129454243881) (lf 213014) (lf 213014)) (node (lf 136901614297241) (lf 136905641238713) (lf 136901614297241) (lf 136901614297241)) (node (lf 43435743043599) (lf 10200834072) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 3154239499) (lf 6241804315) (lf 15435874368) (lf 3154239499)) (node (lf 126455515504774) (lf 7584211051) (lf 126455515504774) (lf 126455515504774)) (node (lf 1859779) (lf 1007735) (lf 1859779) (lf 1859779)) (node (lf 62128917192777) (lf 11677319196) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 14161207443) (lf 1761487) (lf 13825253454) (lf 14161207443)) (node (lf 62126769446929) (lf 1990771) (lf 62126769446929) (lf 62126769446929)) (node (lf 8486430125394151096454) (lf 3350935) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7718215763) (lf 13825064995) (lf 7718215763) (lf 7718215763))) (node (node (lf 118209782145159) (lf 128658297348290) (lf 133055940280416) (lf 118209782145159)) (node (lf 531455546046595094) (lf 136355885498580) (lf 531455546046595094) (lf 531455546046595094)) (node (lf 7181295691) (lf 83572547584016) (lf 7181295691) (lf 7181295691)) (node (lf 14832836821) (lf 131953073193006) (lf 14832836821) (lf 14832836821)))) (node (node (node (lf 110511187435657) (lf 66526426882073) (lf 14362001466) (lf 110511187435657)) (node (lf 15033704600) (lf 136905372803273) (lf 15033704600) (lf 15033704600)) (node (lf 67074169061402) (lf 136905573990584) (lf 67074169061402) (lf 67074169061402)) (node (lf 495439944778039310) (lf 10201071640) (lf 495439944778039310) (lf 495439944778039310))) (node (node (lf 5301985295) (lf 67076383916058) (lf 16643981376) (lf 5301985295)) (node (lf 1433647) (lf 7449960551) (lf 1433647) (lf 1433647)) (node (lf 11953940565911115726914) (lf 8658034801) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 132506252353743) (lf 1597468) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 1677910035) (lf 70375254491224) (lf 133054732320846) (lf 1677910035)) (node (lf 32439284424723) (lf 4501537041969656250418) (lf 32439284424723) (lf 32439284424723)) (node (lf 5973286983) (lf 3342661) (lf 5973286983) (lf 5973286983)) (node (lf 102158438002440724053245970) (lf 16643981347) (lf 102158438002440724053245970) (lf 102158438002440724053245970))) (node (node (lf 7969714099905612644488) (lf 958565) (lf 16643981413) (lf 7969714099905612644488)) (node (lf 101167352135846) (lf 8121147447) (lf 101167352135846) (lf 101167352135846)) (node (lf 129206509478091) (lf 9664151568) (lf 129206509478091) (lf 129206509478091)) (node (lf 1761367) (lf 12214337590) (lf 1761367) (lf 1761367))))) (node (node (node (node (lf 1597575) (lf 531473140380483606) (lf 123157516910646) (lf 1597575)) (node (lf 3959660571) (lf 127558852821190) (lf 131957099724906) (lf 3959660571)) (node (lf 35737953558581) (lf 7986798647) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755211) (lf 123154966773776) (lf 6241755211) (lf 6241755211))) (node (node (lf 2885804043) (lf 136903762043033) (lf 16107044922) (lf 2885804043)) (node (lf 1368103) (lf 1925227) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 1007723) (lf 581699) (lf 581699)) (node (lf 13893165199) (lf 10201374744) (lf 13893165199) (lf 13893165199))) (node (node (lf 87970662170760) (lf 6510321693) (lf 15033983072) (lf 87970662170760)) (node (lf 1433766) (lf 7449731119) (lf 1433766) (lf 1433766)) (node (lf 1630279) (lf 8657838145) (lf 1630279) (lf 1630279)) (node (lf 132506252353737) (lf 15435874332) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 5838659603) (lf 15101304993) (lf 128657222615126) (lf 5838659603)) (node (lf 7852171315) (lf 133605831098546) (lf 7852171315) (lf 7852171315)) (node (lf 15638077641) (lf 3318163) (lf 15638077641) (lf 15638077641)) (node (lf 5973385299) (lf 13087653934) (lf 5973385299) (lf 5973385299)))) (node (node (node (lf 106662426919046) (lf 1777753) (lf 131953610063926) (lf 106662426919046)) (node (lf 3959644171) (lf 1908841) (lf 136355683172466) (lf 3959644171)) (node (lf 66524816023605) (lf 4722911483303528562744) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832771277) (lf 133050571571216) (lf 14832771277) (lf 14832771277))) (node (node (lf 3154255887) (lf 136904298930329) (lf 13825065024) (lf 3154255887)) (node (lf 100617059360903) (lf 1925322) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 1056891) (lf 1630403) (lf 1630403)) (node (lf 53331750412305) (lf 133051108442136) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 1543675923) (lf 123160135106764) (lf 16241942642) (lf 1543675923)) (node (lf 35737416622097) (lf 1974504) (lf 35737416622097) (lf 35737416622097)) (node (lf 98531217821732469624815622) (lf 3350935) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8265082710607389065360) (lf 16643981340) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 100615582834823) (lf 106993846205060452603936802) (lf 126458870415456) (lf 100615582834823)) (node (lf 65424633258023) (lf 136905641320661) (lf 65424633258023) (lf 65424633258023)) (node (lf 8560262142083443769480) (lf 3277173) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 14564368595) (lf 11677769774) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 10134610055) (lf 66526963769431) (lf 548922) (lf 10134610055)) (node (lf 213006) (lf 136905372803303) (lf 213006) (lf 213006)) (node (lf 12416630936) (lf 136904835801273) (lf 12416630936) (lf 12416630936)) (node (lf 61028197556239) (lf 95667712540696) (lf 61028197556239) (lf 61028197556239))) (node (node (lf 5301723147) (lf 8255070235) (lf 15704342592) (lf 5301723147)) (node (lf 126456052375686) (lf 7584211047) (lf 126456052375686) (lf 126456052375686)) (node (lf 827465) (lf 1007727) (lf 827465) (lf 827465)) (node (lf 62128917192721) (lf 12214255644) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 14161436819) (lf 15034138830) (lf 126457662455886) (lf 14161436819)) (node (lf 1466419) (lf 4501537042520553046098) (lf 1466419) (lf 1466419)) (node (lf 8486466157489704943750) (lf 3178821) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7718232147) (lf 14362001443) (lf 7718232147) (lf 7718232147))) (node (node (lf 1253401) (lf 133056343859394) (lf 136354475212896) (lf 1253401)) (node (lf 101717107957927) (lf 8121147507) (lf 101717107957927) (lf 101717107957927)) (node (lf 5302214667) (lf 9663905808) (lf 5302214667) (lf 5302214667)) (node (lf 16443449557) (lf 133052584837166) (lf 16443449557) (lf 16443449557)))) (node (node (node (lf 83572548509830) (lf 53332287332377) (lf 15033172026) (lf 83572548509830)) (node (lf 811043) (lf 136355549880550) (lf 811043) (lf 811043)) (node (lf 70373106712624) (lf 136904768684216) (lf 70373106712624) (lf 70373106712624)) (node (lf 14027448523) (lf 13087473688) (lf 14027448523) (lf 14027448523))) (node (node (lf 113811198713999) (lf 67075712827418) (lf 13825065027) (lf 113811198713999)) (node (lf 26941189349415) (lf 7449960527) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679561) (lf 8658034785) (lf 1679561) (lf 1679561)) (node (lf 132505178595473) (lf 13825064988) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 1677910023) (lf 70375254491216) (lf 136353267253326) (lf 1677910023)) (node (lf 63225878470707) (lf 134706483716307) (lf 63225878470707) (lf 63225878470707)) (node (lf 5973352521) (lf 3162439) (lf 5973352521) (lf 5973352521)) (node (lf 133605092925651) (lf 100067235512366) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 7969822190145161576596) (lf 4353927054535982596166) (lf 128658296356966) (lf 7969822190145161576596)) (node (lf 101167352135830) (lf 7986896999) (lf 101167352135830) (lf 101167352135830)) (node (lf 129206509461643) (lf 9664200720) (lf 129206509461643) (lf 129206509461643)) (node (lf 48934106587159) (lf 12214362166) (lf 48934106587159) (lf 48934106587159))))))
set_option maxRecDepth 65536 in
private def p2083891 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e06980d507c5 0x34c1bc80d106fd 0x6b415c819881a7 0xadc15c845681ab) (w 0x124e0b281448923 0xfc224ac2f904fd 0xfd224bc4810576 0x125e24b82b7058a)) (q (w 0x492062c02f0189 0x23404a4499819e 0xa1a24ec42b0937 0xcac19d449f84e6) (w 0x128e05382808943 0x4c4252c1350555 0x12a608280fe894f 0x12ae03780af0201))) (q (q (w 0xf2a256c0d10249 0x1ac24d44af848e 0x12ce02d80fe8963 0x12d617c82fb08c9) (w 0x12de15a82bd0901 0x12d4242830508d9 0x12e60468096896b 0x12ee1fc82fb07d5)) (q (w 0x12f617d83090825 0x12fe064802b055d 0xb92260c227063d 0x111400744c385da) (w 0x10541a3841e898b 0x1326223800e898f 0xd72265c419001d 0x13361a9813d069e)))) (q (q (q (w 0x934267c24b0289 0x134e05880c689a3 0x1356218830907f9 0x10c4202810d08d9) (w 0x101410b841289af 0x43423b44d9880e 0x11da26dc4070866 0x4f226ec46105f6)) (q (w 0xd3c1a944df86ae 0xbb418e434f814a 0x138617682e286a7 0xc62271c2730559) (w 0xd1421e44e585da 0xcfc21e44e7867a 0xd0423b44e98866 0xfd2274c4e9068e))) (q (q (w 0x1092275c3f1052e 0xa32276c3270656 0x11c2277c12f026a 0x59c15144f184da) (w 0x121a279c2d1059e 0x11aa27ac2bd056e 0xf1a27bc30505fe 0x5ac16944f98106)) (q (w 0xfd227ec16509f7 0xfca27fc4870582 0x13fe27f82bb056a 0x14061f5821707f1) (w 0xd22281c0df0235 0x41a8850586e6 0xd240004507814a 0x6ec0a243498696))))) (q (q (q (q (w 0xd2e06f80f08377 0xd961ab837306c9 0x34c1fa80cf0719 0x14260fa814481a7) (w 0x512151c2a30599 0x7c40a2450b845a 0x143e15083188a1b 0x3a081c0b50205)) (q (w 0x14141ab4511873e 0x141a1abc13d0002 0x51206cc0d901ba 0x133405240dd838e) (w 0x14160fb832c899b 0x252283c1f905c1 0x5dc1ab451380c6 0xa5c169417382e6))) (q (q (w 0x1456046823c82ef 0x44c188828f05a5 0x8a6114850a8a2f 0x8f206ec1c101b9) (w 0x142e1938175010a 0x25228cc031012d 0x54010451b8106 0x8fa00ac04d0096)) (q (w 0xd541b1451d82e2 0x5ee000817b069a 0x8fa1b1c2f90675 0x21404a451f811a) (w 0x148e03580948a43 0xcea292c24104b9 0xd7409e45278586 0x125c148849486bb)))) (q (q (q (w 0x9ac24a452987ea 0x14a629483f08a57 0xc1419d452d84d6 0x14c60a481988a5f) (w 0x14ce294814907d1 0x3f407f801b0169 0x14de046823a8a6b 0x97229cc115072d)) (q (w 0x15407f453b8a02 0x86429c83de8a7b 0xa5c18c45398612 0x1506176832c8a7f) (w 0xf9c1a183ed09a2 0x15160c682ae8a87 0x151e1f381450a82 0x12521adc35b0279))) (q (q (w 0xcf418644958292 0xf82186c29105f2 0x152e19d85498656 0xfd424b82f9067a) (w 0xaba24bc3f907e2 0x151c24b454d82fa 0x153e0e082a2892f 0x25c2a8c08d07c1)) (q (w 0xcfc12d45538062 0xde62a983788aab 0xa8c0dc81c507d2 0x125c1f381450a8e) (w 0x151e107825c892f 0x3ca1b2c3650279 0xcac28a40f380d6 0xcac043823c8a2b)))))) (q (q (q (q (q (w 0xed415783e102e2 0xcb22a9c5410482 0x156617885578496 0xb822adc33f07da) (w 0x14b61f881490a5a 0x15542aec2410659 0x140429682a30352 0xfe41f4855707da)) (q (w 0x1494196452d87d6 0x94c1f685010ab6 0x125c2a983f90a5a 0x97a292c49705e2) (w 0x6b4296c32d0482 0x14b22aac55b07ea 0x156c2aa82a30352 0xfb41f482f107f2))) (q (q (w 0x154c292825104aa 0xa3c1674497892e 0x14b6268832c8a4b 0x125a2a9c2ed07f1) (w 0x21411d449789c6 0x156e04285188aab 0x157e07f801b01f9 0x150e2a1833d07f1)) (q (w 0x78213bc13504ed 0x4bc0ab41e18266 0x54e097815282af 0x6020f1c13303c5) (w 0x4bc0aa41818262 0x5561a38260825f 0xbaa0a7c127029d 0x4ac0ee427d84fa)))) (q (q (q (w 0x49e093814c83bb 0x9c20a6c09f04dd 0x4a40bd409f813e 0x5ce094817282f7) (w 0x96a137c34704b9 0xd34000425b8686 0x2961a880a48003 0xda209ec3590279)) (q (w 0xdcc1af427186e6 0x4f61b6813c85d7 0x21a6c36706b5 0x4b40a6400186aa) (w 0x27e096809e829b 0x27a096c27b0299 0x4d413a409f84f6 0x9ee09a800e829b))) (q (q (w 0x3a1a8c3bd001d 0x7cc29643558702 0xd661f38497028a 0xc641fc854f0a51) (w 0x81413f820f051e 0xd640e882e304d6 0xd6e1f88305092e 0x84e10d82130699)) (q (w 0x9441f582530a65 0xdac04f435f87e2 0xfd4186821306be 0x9441f583e507de) (w 0xbb415183f907e2 0xba416f82ab0316 0x60c15382d506b6 0xd640a181e100ae))))) (q (q (q (q (w 0xfa40a482c3092e 0xfc412883eb04a6 0xf7c0358208813f 0x27e271809e8307) (w 0x84e15e81750a61 0x38a153c2bd0675 0xc9c19d40f981f2 0x1402a810285bf)) (q (w 0xc36046811a80ab 0xfd21acc175047d 0x148a1adc1c10a86 0xa8c1fa435f810a) (w 0xda60f8850686cf 0x9441f58305054d 0x27c1f9832707e2 0x7442a8823e854f))) (q (q (w 0x9d40a282f105c2 0x94c1f4817507ce 0xdb604f83f3064e 0x154c185833d06cd) (w 0x27c1f3827505c2 0xa9e153836d06b6 0x78402b80550305 0xdb40a182a703a2)) (q (w 0xfac1f483050292 0x1561f8825104a6 0xcea0c1c2bf05bd 0x12ec19d42a7857e) (w 0xd9e17d833a85bf 0x4821b6c1470331 0x87428b43738226 0xf9c2ac81448703)))) (q (q (q (w 0x141e02b81e0877b 0x14a606b81d105c9 0xb7a298c0850a25 0xafc19382df84a2) (w 0x94c1f4809f07e6 0x27e1de824d0a82 0xf8a254c0d70951 0x150e04f85338682)) (q (w 0x27c2a7c34507c5 0x154c0bb83f48aa7 0xd6c02a854307f2 0x5ca04fc09f077a) (w 0xc0c19d435b83b6 0x150e12883ea877b 0x8ea267c3e7099d 0x18c1034553810e))) (q (q (w 0x5cc10d82048ac3 0x25c0338069032a 0x2520cac23f012a 0xae419d421b80b6) (w 0x12ce06b84b28ac7 0xf441f785510329 0xbdc1f3814503ca 0xfa41f581d70646)) (q (w 0xfdc1fc825304a2 0x26c1bc41e5813e 0xcea2b2c39706f3 0x158c1fa4567864a) (w 0x15a6179832c8ac7 0x15a22b5c0630131 0xf9c0a281e5099e 0x133e180833a83cb))))))) (q (q (q (q (q (q (w 0x15a60008361024d 0xfca2b6c2ff0675 0x15541da456f854e 0x654124823a8aab) (w 0xfac0eb83b5010a 0xfa41e883ef04a2 0xfdc1fc82f70646 0xbd41964195813e)) (q (w 0xbd60d682608493 0x53a0eec36503b9 0xae40cd80d50022 0xc8c1534365835a) (w 0x440008360854f 0x66c1b281db004a 0xc8c11c823d01aa 0x6a4168419b835a))) (q (q (w 0x8f21b2c25f06c3 0x74411c45718aa2 0x15ce0d6825e8473 0x12e2282c1f50a09) (w 0x91c1da45758062 0x15e62b983f48aef 0x59c167436586ca 0x9cc155416785a2)) (q (w 0xd962bb83648af7 0x15f617881df05c1 0x15fe14681630511 0xb34156829904ed) (w 0xbdc0e3856f0b03 0xc8c0c8819507f2 0x158c1fb836507da 0xfdc19183f905ee)))) (q (q (q (w 0xfc414c82cc832b 0x52c29542998586 0x5cc155828f07e2 0x7640b882cd09c6) (w 0x8ec11e83f303a6 0x9041da80850a16 0xfac0ac83d107de 0x27c0e3829904a2)) (q (w 0x52c27d82688297 0x65404f81c707f2 0xfc20a5c36507da 0x138c147826b092a) (w 0xc9c1f982cd055a 0xfe40e382990296 0x9441f58195013e 0xfb20a5c36507da))) (q (q (w 0xfd415c836505be 0x15920a5c5490296 0x52c1fc83e30702 0xfac0ca809f038e) (w 0xd941f682510976 0x94425d41738ac6 0x5ce1b283ed02e6 0x52c1b2837907d9)) (q (w 0x81c11b85128297 0x18c1fc821d066a 0x150c0b9814b072e 0x4820a5c36507da) (w 0xbfc2934173820a 0x83c130419587e2 0x8c4115814483a7 0x7d40c7849283b3))))) (q (q (q (q (w 0xa6614b82ce846f 0xd7216fc2bf0ad9 0xc8c26741e983d2 0xde614c814a86cb) (w 0xfd40d6857704bd 0xc8c0ca83ed06f2 0x50c0f2419587ee 0xae427541e58282)) (q (w 0x9ac15643798586 0xcb41c0c2e905ae 0xc621f7c3e709a2 0xc8c1f7829b0702) (w 0x75c180814b032a 0x21c28e438187ee 0xc8c1da83e10562 0xfdc1c0827703ae))) (q (q (w 0xfda158c1950a86 0xa9e15883f3054e 0x35412d815d0335 0x15dc0d68175057e) (w 0xbfc1f8829707ea 0xf441f282a70602 0xfb415883f307ee 0x6a41b640d58296)) (q (w 0xfb20aec2cd050e 0x5742bc419b8aee 0x5d415f83e704f2 0x3541f682b107e6) (w 0xb7c1f840d58336 0xfcc1fb832301aa 0xc042a140d58562 0x35606a83f7054e)))) (q (q (q (w 0x15820aec1d506b5 0xc041178397041e 0x65411283eb03ae 0x3561fb80d50296) (w 0xaba0cac3350ae1 0x15dc0ca819b82e2 0x8e4170419587da 0x15742a383ec83ab)) (q (w 0x8e60a580d505da 0xfd414b827503a9 0x5d419a83e70ae6 0x354176831907e6) (w 0xfb411c85770296 0xc641bc854b032a 0x52c06a823905da 0xb8428382e2832b))) (q (q (w 0xc1413f826b03ab 0x79412883eb0292 0xa6c1f88379051e 0x27c11682ed0632) (w 0x3560a580d5032a 0x8120a5c2e90635 0x8dc196419583ae 0x8e6136827e83cb)) (q (w 0x96e0a082f30a1d 0xb5c16e80e704f9 0xd341b7836b025a 0x4c09340e7827a) (w 0x93a009c207040a 0x63428441278282 0x81612e83ec827b 0x5120ddc1b90375)))))) (q (q (q (q (q (w 0x1432153c4fd0a0a 0xc8c2aa42b1831a 0x9541fb83eb03ae 0x93a16fc0d507d2) (w 0xabc271817d04b6 0x97410785010a82 0xb7c06a83e904aa 0x14e419d417d87da)) (q (w 0x83c28082ed063a 0xfcc27f832704ba 0xfa412a83eb02fa 0x5f61f682df01aa) (w 0x141407081e1092d 0x45418e80ff09fa 0x2541ef839700b6 0xbb42a885230a26))) (q (q (w 0x954102850107d6 0xfb416f80d507d2 0x35c079420582fa 0x14e408a82e307be) (w 0xc741cb8275020a 0x97410782190a7e 0x81429d83e705da 0xfac1f682df02fa)) (q (w 0x3ce06a83e904aa 0x54605981510515 0x39a0bec1ef03c5 0xba416d40e78602) (w 0xfb42bb80f2840b 0x9d60eb820681e7 0xb6e180828b80c6 0x3cc06a825307d1)))) (q (q (q (w 0xfb41a383e281ab 0xcb418982cc81e7 0xe5c14583f685bf 0xcc4116822f013e) (w 0x3cc12883eb041e 0x14cc1fc409f81aa 0x27e06a809f01e7 0xfca116c54f01a9)) (q (w 0x5241fb82ad0472 0xa741f8805504ee 0xccc198828f052e 0x9441f5825307d2) (w 0xfd41f1834707da 0xb4a02ac0d5045a 0x15418c82f301ba 0xfd41f1834707da))) (q (q (w 0x27c06a83e7045a 0x97a02ac0d501e6 0x864130409f848e 0x3ce01e809681ab) (w 0x9ba116c0d10245 0xbfc2b34239848e 0xae4166840e84df 0x39a0b2c16b02ca)) (q (w 0x75c12182450616 0xffc12a84050492 0x90420183370812 0x127c20882b5056e) (w 0xadc15a840b081a 0x5640a084fd081e 0x39e0b2816102d6 0x39e07383330a8d))))) (q (q (q (q (w 0x100c0738253080d 0x69406440e782ca 0x596168840e82c3 0x7be0fb81ef05c1) (w 0x974124c247076d 0x83c1998253080e 0xb4420782b90806 0xdec2ba83fa869b)) (q (w 0xae4207834d038a 0x7dc0f2834c86b7 0x1004073835b028a 0x39c129840281cf) (w 0x6a419981d281cf 0x39e1a680e7080e 0x9820e9c1b905a1 0x5b400a41f7835e))) (q (q (w 0xc0413a4015809a 0xd360ba823c84eb 0x73a1adc085012d 0x14c007436b8316) (w 0xb9e07182e686db 0xe1a1b7c0b10201 0x3440678473037e 0xe06136828086f3)) (q (w 0xb621cbc0bb0231 0x15c07143b584da 0xbb41e8c2e305c2 0xf8628c837c87bf) (w 0xbc1c143e58836 0xd0c17a43e7807a 0xfb601e809885eb 0x10ba1f7c083077d)))) (q (q (q (w 0x15fc0a943f1807a 0x6bc0db845a82a7 0x107c12383b887e7 0x70c0e4814487eb) (w 0x5c00d80ca8393 0x5e08080fd06da 0x38400dc2770559 0xa860b582a086db)) (q (w 0x154a1fcc31b063a 0xd1c09043ff8656 0x72e0e581448803 0xcea13fc2ff04fd) (w 0x8741d244938576 0x86423b421d842e 0xe8a10ec21d0762 0x87423684610446))) (q (q (w 0x125612383fe843b 0x125e1d0821908a1 0x40407e805301c9 0x127e05884f281fb) (w 0x225dc083012d 0x9e2267c35d006a 0x4c409e4279826a 0xac609982b0827b)) (q (w 0x15ca0cac3010329 0x4ac0ee44eb8686 0xcfe19f837283bb 0x12b21b9c3410a2d) (w 0x62c0c044ad868a 0x39400280b489f7 0xa242bf82a4816b 0xa961b481d48513)))))))) (q (q (q (q (q (q (q (w 0xa321b4c2970635 0x2c4144415382a6 0xe3c0d8845c8513 0x13f613682dc8363) (w 0x95a27fc05f0001 0x85c12e4501841a 0x80e10180988a0b 0xc6a0a5c28f0295)) (q (w 0x5d4229450785da 0x140e19285028a13 0xb3a14ec29d0a59 0x1841d1450d862a) (w 0x91c264406180d6 0xc0c1a5435186a2 0x132604283b88697 0x1841cc80630809))) (q (q (w 0xee4017835a80c3 0xb0405d80c48a2f 0x3d603580f4818b 0xf0a28ec10b0241) (w 0xc24235452786b6 0xd04246452b8606 0x3dc063448d868a 0x14b6195823c81ef)) (q (w 0x48a299c0610129 0x25a29cc461068e 0x12e229dc08d005e 0x94c2284543805a) (w 0x152e16a80fc8a93 0xc722a7c0410191 0x14741d14551845e 0x154e0e682d08a3b)))) (q (q (q (w 0x155604b802d0191 0xd5a076c0ed0241 0x69c146435782be 0x20c2aa41a78196) (w 0x2da146c41d0782 0x7ac13e40198032 0x37c192830c816f 0x9f6202846b03d7)) (q (w 0xcea04fc09f0781 0x1576183830d858a 0x15261f582c70a91 0x2e405580a901b1) (w 0x11841a3855c8173 0xfac20e832b080a 0xb422aec431051a 0x9cc1558561833e))) (q (q (w 0xb1c234846708a2 0xa341f582bb0582 0x100620084608ac7 0x46408e808f01b1) (w 0x118c221811f017e 0x11841a3841d07ae 0xfac20280a90156 0x2fc08f408f851a)) (q (w 0x10c426b84008153 0x34414c84688157 0x9cc23380bb0186 0x119a05dc46507be) (w 0x23c075839709c6 0x11942b180bb080a 0x23e20e828d07d6 0x4b416c80b705b9))))) (q (q (q (q (w 0x2941a7827106e2 0x3c205bc109020e 0xe5c08c80b70152 0x23c235852b01be) (w 0x101420e83d708c6 0x11841a3828d07d6 0x9cc1ef408f8616 0xca4192846708d6)) (q (w 0x157423280ab011e 0xe12047c431083a 0x34406784690aa6 0x10c426b8341023e) (w 0xa341f5808f08da 0xa3c14080ba8153 0x1474176822f0632 0x2e408e40ab880a))) (q (q (w 0xf5c23184430156 0x1384135808d080a 0x3bc05d40ab81ae 0x2ae20280ab060e) (w 0x1114117829d0631 0xd14234853305da 0x23408d808d0156 0x10742a4827d0862)) (q (w 0x2a4047828d07d6 0x72a047c41d0656 0x2ae16880a9838a 0x11a4047849f018d) (w 0x2e61a38172816f 0xdb4041821b01fd 0x5c05784c50782 0x107422284d3097e)))) (q (q (q (w 0x78200bc0b9011e 0xd4c17081ef01c2 0xa0205dc2ed05c6 0x3f413680a70a4a) (w 0x53405d846b09ee 0x23c2698465057a 0x11a405c801708ce 0x5e2188461016e)) (q (w 0x23c15b84d308c9 0x12d4250841c816f 0x2de05b8461068e 0x2da05cc2f708d5) (w 0x5c218808f09a6 0x6940c040b787d6 0x1504064818d097e 0x134c13b40bb855e))) (q (q (w 0x2ee04782ad0176 0x2fe1a982a10a0d 0x11aa061c0f709c1 0xad404780c304de) (w 0x11940a6841d068e 0x30e04784d308ce 0x98412e81b303d1 0xc7c06d820f069e)) (q (w 0xa4c14a82d905ae 0xfe414082e9051e 0x118c22180fd014e 0x11ac04782c907ae) (w 0x9b420e846509ee 0x118423280bf08d6 0xad420e83290592 0x2ec23380c309a6)))))) (q (q (q (q (q (w 0x23c1f58017016e 0x5e2188461068e 0x27a05bc0d10a71 0x11841a382d10352) (w 0x27c05b8468813f 0xc7a00bc0170862 0x27e08a829b0462 0x114414680f307d5)) (q (w 0x5c20e8253011a 0x12dc27a847e802f 0x122415f845c816f 0xbec180848e8177) (w 0x30e29183b6817f 0x103a06cc35f0785 0xe3206dc40b052e 0x3ae1f98383035a))) (q (q (w 0xc6c0fa816b0465 0x7fc11d40ef863a 0xc8c193848881e3 0x41e0df82d081ef) (w 0x79c0c28039099d 0x8ec11e835b03b6 0x91c12f825d02be 0xff2084c323010a)) (q (w 0x3c404a411986be 0x8d410340f184ba 0x97a08fc25d012a 0x9042a340eb81d6) (w 0xb1c15d845a825b 0x71601e835a8367 0x72e1f8835b0775 0x8320edc0850795)))) (q (q (q (w 0xa6422b41e1825e 0x3c20f4c2c50366 0xee20f7c08d0656 0x30a103c3fb06be) (w 0x81c0f7808d048e 0x36420340c3868e 0x25a061c0170186 0x12c41fe40c18182)) (q (w 0x30e0618017082a 0xbcc0cf84a50375 0x36614b8369059a 0x75409a854d03b1) (w 0x10a41a982ed0456 0x214078810909da 0xf4c08a801707ea 0x95c1dc8421082e))) (q (q (w 0xe2a078c0c300aa 0x14ec1c6838901b2 0x15415d82c50582 0xbb41b440d9822a) (w 0xc141808389071e 0xcac09180d30676 0x12e408a8055005e 0x3c4061801701b2)) (q (w 0x234060812281a7 0xf1a06cc0550183 0xf2c0df81770a5e 0x7bc123812301a2) (w 0x15406980d90656 0x34e12b80f1002e 0x34406cc2d108e5 0x34c02a812306f2))))) (q (q (q (q (w 0xf425d83c281e3 0x154078810988a6 0x972069c0d3083e 0x5c215821707ea) (w 0x15406080f181a6 0x91c1b383ce8183 0x3c4060832b03de 0xe1a060c0d3002e)) (q (w 0xde416840f18a76 0x15415d84730246 0x137420f832b0676 0x30612b80d30182) (w 0x131c02a810701e1 0x95c1a3834508e6 0x14ec1bf40c18182 0xeec12381ee81a7))) (q (q (w 0x30420a8433002e 0x15408380d281e3 0x10cc1a18439082a 0x30612b80f10182) (w 0xabc168816706d5 0x3c61f384b881a7 0xee2083c109083d 0x7a2084c41b038a)) (q (w 0x6241ab41c5858e 0x97c12e81ed009e 0x91c04880930936 0xf5422a83ef077e) (w 0xe401e8035087e 0x42425c834704aa 0x41c060825500aa 0x72c060825500aa)))) (q (q (q (w 0xe602a80c104aa 0x91412f81850479 0x246179831c809f 0x4ba049c51706f9) (w 0x3060c0820d0006 0x9d2083c2f708b9 0x12cc08d4109841e 0xd8c2374185812a)) (q (w 0x2fc05c846c8313 0x8f40ae823a8173 0x57610b8310817f 0x756201810d08bd) (w 0x120a0f4c24709d5 0x7b627b84650602 0xf6c23d844b0999 0x8ae18084fc840f))) (q (q (w 0xb42118c32b0829 0x91c1dd4233846e 0x9be29083ba846b 0xc9c0458179047d) (w 0x9c62b082ae82f3 0xee213ec03d0835 0x117a146c4b906b6 0x1b4007429385f6)) (q (w 0x10a2007c0ff0abe 0xe6a14ac3230656 0xcac1fd429b8656 0x864031811e853b) (w 0x10c4031826e823f 0x2f401c839d04df 0x15aa05ec25504b2 0x88c22f42a1807a))))))) (q (q (q (q (q (q (w 0xf414642c18742 0xb66193834c859b 0x106a05ec0bd0395 0xb8e20e82dd84aa) (w 0x1142185c0630935 0x126c20d42938526 0x1cc03a827a8623 0xbdc17c848280e7)) (q (w 0x121417f848e80eb 0x41c22f407580ea 0x115c17f845c820f 0xbe6195841a84f7) (w 0x3f218dc32b084d 0x11a205ac535016a 0x82192c3ad0432 0x86023804b02d2))) (q (q (w 0x8aa023c30901e9 0xc8c05f404b8642 0xe1417d8390817f 0x5a624d841e81eb) (w 0x107a115c13305c1 0x116a190c41d042e 0xc8e24884810586 0xc9e23782c308a5)) (q (w 0xca621282bd0845 0xd3608d852907fd 0x108a1a7c2bf08ad 0xadc21143578656) (w 0xc8421542b7884e 0xd9e13584a286c7 0xb921b5c32b0995 0xb2c09241df83be)))) (q (q (q (w 0x10ba092c33b04c2 0x10aa165c43706b2 0x15c29e43598656 0xd3e1a7847e80af) (w 0xd3c15e82c308b1 0x6860d08180869f 0x77a1b6c1130931 0x7c0b741df85e2)) (q (w 0x58e0b1812e803f 0x12620b7c26d04fd 0x29c1a5410b8216 0xbc608b831e84ff) (w 0xb9a1a5c44d0289 0x4ce09a8133001a 0x60a02cc05900f9 0xc1c0c1407d85fa))) (q (q (w 0x11c4284851485cf 0xdc60c782d0860f 0x782151c18f0545 0xe420f0c00500a6) (w 0x14c07c437d8a32 0x560c7801480a7 0x3e618c828305c1 0xa0e273848d0871)) (q (w 0x146a1c1c4ed0a6d 0x11541df81dd00a2 0x1440c984b880a3 0x13c0af805183ce) (w 0xe0c11e825f04ba 0x64e04684ed060e 0x77622982bf08e1 0x13a416a82410325))))) (q (q (q (q (w 0xdba0c9c25103fa 0xc9c0c441e782e6 0x944274847709c6 0x49a0c4c1930656) (w 0x14411e4127827e 0x97c027815f0476 0x7f4195808d04ba 0x96427482d50482)) (q (w 0x4fe195853680a3 0x10e2028c0510311 0xd320afc343068e 0x64e1e18189811a) (w 0x14e10580530985 0xa1408b80c70071 0x832105c25107a2 0x5407540f981f2))) (q (q (w 0x27407c81f1049e 0x64c0af820b022a 0xbb418c8241052e 0x944276835300a6) (w 0x15f41b8824e802b 0x49c00a814d0a1e 0x56028825105da 0xabc0c682b10181)) (q (w 0x306128812709c6 0x1441a98053002a 0x117c19e845a802b 0x3ae0f080e280a7) (w 0x3e609384e30545 0xe0a0c9c225060d 0x5dc0a682e103a2 0x93c0c782ed0482)))) (q (q (q (w 0x54028822503ea 0x7440af825c83a3 0x540288193041e 0xcac0c441938482) (w 0x7d42a2824e8313 0x64c00a8051044a 0xaac16c844880a3 0x4d40988441011a)) (q (w 0x106c120850a8263 0x64e02883b9084a 0x106c212807d07f5 0x13ac213407d8856) (w 0x1f6263807c83a3 0x78621282e70845 0x742096c12d083d 0x107c120812d0a7e))) (q (q (w 0x1f40f082ed098e 0x9441fd841b098e 0x3e40e8407d80a2 0x14420f841b0482) (w 0x77c0fa80ea81f3 0x138c07c824f03e2 0x1f603e8251024e 0xd4a075c27d06b5)) (q (w 0x131c20a812d02e6 0x1f6028825100fa 0x15f4127818d0555 0x3ae075805481f3) (w 0x90427184f303a1 0x94420f841b0326 0x1cc060412d80a2 0x1f416884bf046e)))))) (q (q (q (q (q (w 0xee4075825101f2 0x4f4157407380a2 0x138c039850f00fb 0xbb40c98251024e) (w 0x1460288419025a 0x1ce17e8303091d 0x1cc20882f70825 0x306064805480e7)) (q (w 0x8aa075c35b0799 0x5c40cc40f9826a 0x16c04c412d8666 0x7e0ab801e826b) (w 0x6606380190191 0x4f604a849b0991 0xcc41e680ed0a35 0xd72076c43b0852))) (q (q (w 0x9820abc21f0442 0xf406041938662 0x7040bb4199805a 0xbcc06e817683a3) (w 0x113c0e882290a7e 0x77e12881ec83a3 0x134c02a41d183a2 0x6c4101819c83c3)) (q (w 0xf40e8848b0672 0xeba0d8c25308ba 0x11740d8809b0542 0x9a20e8c46b04a6) (w 0x7ec0e48145049a 0x15441f6805b00fe 0xebc04f8115045e 0x3b4208844f0542)))) (q (q (q (w 0x744235825308ba 0x1fe128846b0362 0x15407684d30821 0x78a03fc1df00fe) (w 0x12b41fb40ed83e6 0x1fc12880b88363 0x726046842880ff 0x10a20e8c201012a)) (q (w 0x20efc0c90a86 0x64c23a41e380ba 0x11aa03fc36100fe 0x1fe03f81d104aa) (w 0x3aa0c9c2f30a7d 0xfdc03f845d007a 0xcc4116407f83be 0xfdc03f848b0876))) (q (q (w 0x124c245407f83be 0x74603f833a81d7 0x6820efc07f0925 0x2f4219418b8316) (w 0x37c1da84368343 0x2a40dd843b01a6 0xcbc17482f305da 0x57c21684e90662)) (q (w 0x6401c40df8866 0xcb411b831d022e 0x105421680e901be 0x10cc0af8299086a) (w 0x4bc28040df89d2 0x31c0d180af01f6 0x9540e540fb8192 0x3ec02a85310862))))) (q (q (q (q (w 0xc740f88115073a 0xcb40c78237028a 0x57c14c8167085a 0xff41dd84e90866) (w 0xe0421b40fb81be 0x10ec07e80d3014e 0xbb418a80a90376 0x37c1fe80fb05e6)) (q (w 0xa641678435051e 0x10cc0af83330662 0x57c16884e9085a 0xd1406c40df8866) (w 0x31206cc0df068e 0x324238805506f2 0x6fc0d182af070e 0x4b415740c5833e))) (q (q (w 0x6a42298149060e 0x3141a3846f08c2 0x13a41278193098e 0x8dc0c7834508e6) (w 0x36406f8347088e 0x11c41098452818b 0x9dc17982ad0376 0x11bc0628541065a)) (q (w 0x11cc23081a90532 0xd1c22384e9068a 0x11c2062c0d901be 0x34c147814902de) (w 0x114c14c82cf08de 0x11d417980a90376 0x3141208541065a 0x11cc22384e90666)))) (q (q (q (w 0xd1c23080d9068a 0xc429340c581be 0x2a40dd838708a6 0xd14239844705e6) (w 0x37c1a384e901b2 0x9dc15683068063 0x131c0628255002a 0xcb414c8241046e)) (q (w 0x111c23980d90062 0x13a406f8347068a 0xc604283ba802b 0xdfa054c5310739) (w 0x5b40428519009a 0x134413382650776 0x54129842f085a 0xb2c0cd823e818b))) (q (q (w 0xc4069c43b03ae 0xcbc14180c50a82 0x54128843104a6 0x73428c837e818b) (w 0x94c217803105a2 0x31606280d9802a 0x1ac1ce811507f9 0x944218809500c6)) (q (w 0x36414140df802a 0x8bc05440df81be 0x37c06c8283063e 0x5412884310776) (w 0x152018c031018a 0x7341be40a981e6 0x214129845f05a2 0xd52062c341079e))))))))) (q (q (q (q (q (q (q (q (w 0x2c00684410ab6 0xcb41798145000e 0x9940e681c1038e 0xc4062825305a2) (w 0x15d41bb40c5802a 0xefc16881cd0772 0x31600a8253018a 0x26c00e81150101)) (q (w 0x16c1d6840f071a 0x254298835f0a32 0x26c0e182688103 0xeb41c684d10696) (w 0x113429885190102 0x9ac15584868103 0x8fc16b817102ea 0x122c0eb8331065e))) (q (q (w 0x20204dc2e905da 0x26c196824b04c6 0xf2c141845b08d2 0x94c12880c503b6) (w 0x560188345002a 0x602018c18d0301 0x129c22440818012 0x31600a833a8137)) (q (w 0x1c0d4835104bd 0x6f4223800d0016 0xbc02a4007802a 0xeec1bf80c906b6) (w 0x68c0df80150242 0x6ec179831d020a 0x5409084328017 0xb44003800a805f)))) (q (q (q (w 0x2e15e8470800f 0xd3a06cc1730639 0x159c20d40df855a 0x9dc06f845d04f6) (w 0x5421780d905da 0xcea06cc299000e 0x14c128829305f2 0x754217405384a6)) (q (w 0x944258845081bf 0x94c20d840304a6 0x6cc19183e909a6 0xe82029c25300a6) (w 0x100a079c1150a26 0xc42079c0f30a46 0x8142a840fb84a6 0x18c07f83a101ae))) (q (q (w 0xbe402980fb00b6 0x114422e81d70602 0x3ea07ec25304a2 0x114407e840300d6) (w 0x1144079825304a2 0x106c046805304a2 0x3cc22840fb84a6 0x106c046805304a2)) (q (w 0x144c22840f384a6 0x94c20d808d04a2 0xe84176855081fb 0x3cc07d805301fa) (w 0x7641a9405384a6 0x84410a835c81e7 0x10ac086841481f7 0x4b615380d881fb))))) (q (q (q (q (w 0xaca097c2ff00fd 0xac0c5414582fe 0x57e14a833a8293 0x1fa0b7c4f108dd) (w 0xc9423941718602 0x57e0b8815e82e7 0x3b60be80ed0639 0x1420bac0030041)) (q (w 0x6b424b405184aa 0xc2c230417d82e6 0x12e0eb804a8303 0x4920c5c0510549) (w 0x540914125868e 0x4bc0b782808247 0x8ca097c46f08ea 0xbb41a9854101f2))) (q (q (w 0x2d614c80b501f3 0x4bc130820f0121 0x5402181cd0156 0x6a4167828f0532) (w 0x83c003409185a2 0x2440de812f04c2 0x29c0648299002a 0xb3c14780c7015e)) (q (w 0x3405a82d10352 0x3e407f80e50012 0x340d1834e801b 0x2d416880c90532) (w 0x2460a482ae801b 0xb404881350019 0x3605a82d10192 0x155c0e7809d0041)))) (q (q (q (w 0xc5416881430282 0x13ec0018149059e 0x3408a82af05a2 0x341678317000e) (w 0xb4427d82ae8043 0xb3402a4091897e 0x2ae046841a813b 0xe82049c0f10125)) (q (w 0x684229845f067e 0x95401c8055013a 0xb4146409d84a2 0x140048042816b) (w 0x27405a80c8800b 0xfea004c0510a82 0x2414a404381fa 0x276035840a80a3))) (q (q (w 0x11a05ac2af09d9 0xa7400c8055015a 0x5c0798105022a 0x108c0c684190012) (w 0xbb40c584ed04e6 0xf9200cc295016a 0xee40b68085009a 0x99c13184d109ca)) (q (w 0xa5420c825304ca 0x45c010825a808f 0xbb40778273049e 0x840fa824e8043) (w 0x6342768019008e 0x24176818b016a 0xa542a0832b052a 0x1092010c3590033)))))) (q (q (q (q (q (w 0x1172023c427056a 0xb4024404d84a6 0x126146826704ca 0xd6c0eb819708b9) (w 0x2b6042823b047a 0xdea063c2bf0791 0xc2407a8389013e 0x24a04fc385060a)) (q (w 0x30602480c104a6 0xb4002813500b1 0x92c12980490182 0xee2002c26304ce) (w 0x1342024c085011a 0x10642684059885a 0x21400e83e08183 0x94c1dc841b0182))) (q (q (w 0x65c19d40c1800a 0x146404f84b90a5a 0xcac00a824104a2 0x76002801d011a) (w 0x99400e82d300a5 0x16060800502da 0x904129813109a1 0x2fa002c0c1000a)) (q (w 0x1344042805f02b2 0xf5c228846b0746 0x94c22283c108c6 0x4f4002824104a2) (w 0xae42c083ac803b 0x13440c1833b0756 0x5c4031839f0742 0x994129813d003a)))) (q (q (q (w 0x7614a8015000a 0xe72042c26505a1 0x5404a80630242 0x944002809f802e) (w 0x5d400f40bf8092 0xc4015829f0006 0x9cc26882af05a2 0x99412982ad094e)) (q (w 0x4141a9825104ce 0x2fc002801d04c6 0xe4c28583aa8007 0x214029809500c6) (w 0x94400b80490006 0xefa001c0050482 0x144c00b4005818e 0x18200ec04904a2))) (q (q (w 0x27c08d805b0952 0x7414d839b012a 0x5a00ec04904a2 0x7e00a825102be) (w 0x5ea015c1050309 0x1a403380270552 0xa3408e823f030e 0xf5414a80ad027a)) (q (w 0x9e22e81d7077e 0x9a00dc01b069d 0x124128801704a6 0x79c0378152804f) (w 0x2ec281840d0162 0x5400d809104f2 0x134c281840e8037 0x15400d83230916))))) (q (q (q (q (w 0x9c16382bf0572 0x74024825104a6 0x244213401b803e 0xafc15c8055084a) (w 0x7c00d841b058e 0x94c14a80d304a6 0x6e0248251002e 0x7602981990519)) (q (w 0x4cc049849f00a9 0x154c27980dd09de 0x742a0855905a2 0xe00182530036) (w 0x12d200dc171002d 0x32a00ec0750012 0xc34241401f893e 0xa6c2558038804f))) (q (q (w 0xc601081050226 0x107a029c27109d9 0x5441ab406f8656 0x14c18d828f0522) (w 0x57400b40538042 0x94c004803100de 0xa54010823100a6 0x40a018c335002a)) (q (w 0x13b4139803102c2 0xc41b580b501c2 0x14e14a84ed055a 0xe403ac11f0535) (w 0x5c129806f066a 0x153c042c2950012 0x332029c01500a6 0xcdc020814506ce)))) (q (q (q (w 0x1d2020c291066a 0x104036c36b00da 0x840298031066a 0x21414a8009002e) (w 0x54276825300de 0xcd400a806c8043 0xc6a020c01700de 0x641ab802109e6)) (q (w 0x15ec0bf80408043 0x94c00480530062 0x8614a84ed0042 0x3a41848009011d) (w 0x6c2018c30300fe 0x742020c43b0226 0x77c1fb4053802a 0xb1c029406d802a))) (q (q (w 0x123a03ac3f700df 0x10ec03f837302ee 0xfdc03f81bf004e 0x1fc0758295002a) (w 0x9e14a801507ee 0x123c03680d90915 0x644013820f0446 0x1172013c295075e)) (q (w 0xa541fb802700de 0x10400c848e804f 0x4b200cc3af00da 0xdb424781770372) (w 0xfdc22782c50906 0xe3c21d83af002a 0x117400c848b004e 0x8408584108033))))))) (q (q (q (q (q (q (w 0x5422e801900a6 0x10ec013838f075e 0x1ec022401987ee 0x6bc06781f70932) (w 0x10ec00a83f70066 0xebc0138019071e 0xa5403a804c8033 0x6600c8475004f)) (q (w 0x6600c80270071 0x9e06481a50565 0x660e485550031 0xf8a019c1e302ad) (w 0x21c1dd404189a6 0x1360048018808b 0x14e0fc81f105c9 0x1b6121824509bd))) (q (q (w 0x10d2037c083079d 0xc1403ac1a10082 0x97203dc43109aa 0x1fe2198015046a) (w 0x10f41ce811506a5 0x1fc10782170432 0xc00484330862 0x2421883bb0232)) (q (w 0x1fe2a180ca8013 0x62041c0150779 0xb5413c408584e6 0x24e00a8260810f) (w 0x6204fc01504b9 0x5418740ad85da 0x2ee00a825e816b 0x6205fc2ef0031)))) (q (q (q (w 0x5409040c181c2 0x33616a8276818f 0x62067c5070031 0x540f740d386a6) (w 0x13e00a804e81bb 0x47a05cc2d50171 0xb540f640e1802a 0x3ae1e8801881cb)) (q (w 0x41a078c2d504f5 0x540f340f385aa 0x1ce16a807281eb 0x6207cc1890031) (w 0x541b240fd8266 0x35600a80d48207 0x6200ac0150a09 0xb5414a41078316))) (q (q (w 0x3b616a80ec8217 0x6a07bc2d501ed 0x150400c401b85aa 0x14e02980188233) (w 0x312004c0090031 0x91c23b401985fe 0x4761a780c48237 0x109208fc1a90175)) (q (w 0x312090c41b057e 0xad4207412d8216 0xfd404f412f881a 0x91c04f4131883e) (w 0x4d61db820f0267 0x4d609a8251080d 0x4d404780e70205 0x16123800481cf))))) (q (q (q (q (w 0xb3c0c8831301b1 0x2ec2234135869e 0x4f612081a9046e 0x4c621583210261) (w 0x50608580310189 0xca20a1c0c70829 0x5160668141055a 0x4d416881e501b1)) (q (w 0xb0c04d84f3055a 0x13e4281409b857a 0x5040a280cd0136 0x31c02c802e8137) (w 0x43402c84da805f 0x3a412080bb005e 0x2d40868044805f 0x1bc017832d05d2))) (q (q (w 0xb3c0b381a9051e 0x26c14c82d10a06 0x10c0a140458062 0x3a404d8299008a) (w 0x16608680b4808b 0x1be120811f05a1 0x46c05d409b8232 0x2ea05ac1a9079e)) (q (w 0xc405a8059046a 0xb440d482cf051e 0x11dc02c8432816b 0xc4167828f016a) (w 0xabc04080e28063 0x93c0c8814d00a6 0x4f40c780d901d6 0xa6408c80ad05a2)))) (q (q (q (w 0xc602280e90062 0x107c04d8043018d 0x1bc1964043882a 0x11da029c03105d2) (w 0xb440d48053005e 0xc4174832d024e 0x10c07c83c2805f 0xbc04d832d0482)) (q (w 0x114074803105d2 0x6a4049402f8006 0x4e0eb80128063 0xf2a021c2b9084d) (w 0x68402040458572 0x2e005846e8083 0xcac09581290a3d 0x3341564053882e))) (q (q (w 0xc0c026807a80b3 0xff417f807480df 0x1be03d806f009a 0x1d601b808b012d) (w 0x176029805d09fd 0x5a2026c04d04ad 0x214013407b813e 0x16c0808060804f)) (q (w 0x22400885688103 0x2541048215004a 0x75c18082750132 0x1ac13a401180a6) (w 0x5340b5807c804b 0x46408380cf01a6 0x584157407d815a 0x31a04dc091010b)))))) (q (q (q (q (q (w 0x234211402b8056 0x2de05b80c4816b 0x2066c4af013d 0x14c1a4400180a6) (w 0x34e0298156819f 0x1b2071c05301f5 0x14c019406d80a6 0x14e17f83808067)) (q (w 0x55405d824501a5 0x66085801881d3 0x252075c0e50189 0xb1402a40f983b6) (w 0x40617b80c481f7 0xd3a021c04305c5 0x47c0bb410780b2 0x954128804d020e))) (q (q (w 0xb425c8042820f 0x41c0d980550192 0x12083c25503fa 0x160e280550122) (w 0x141238045077d 0x152002c255020e 0xae416384730122 0x14022c1dd08a6)) (q (w 0x112002c25104aa 0xefa022c25104aa 0xb0405e82c70472 0x41e02a8039058e) (w 0x7a086c4d30645 0x114083810d0a86 0x7e12a8251000a 0x95412881eb0099)))) (q (q (q (w 0x103c048840c821b 0x7c15c82bf021a 0x9440028045020e 0x9fc065410d84aa) (w 0x100c06f8097005a 0x41c00f808d021a 0x141288255009a 0x7e16e8005808a)) (q (w 0x15402180910241 0x9540fe801f058e 0x1440624005800a 0x134c201401f800a) (w 0x95402680f10606 0x116a021c01f04a2 0x6a409180d102ee 0xf5422a805d01d2))) (q (q (w 0x31405e80f301e2 0x14400280390742 0x94412a8453009a 0x2540218055006a) (w 0x106c25c82550156 0x224067403584aa 0xf3c0bb83c68087 0x95402682f705fe)) (q (w 0x27c12380cd04a2 0xbd404981a9003e 0x1e40634045806a 0xcc04a40798132) (w 0x2d405d82450067 0x15406580b107b2 0xb401e80370076 0xb617f81ad00f2))))) (q (q (q (q (w 0x67412280370065 0xcc04580428067 0x88403682eb029e 0xec02f80988067) (w 0xd400f82ff0066 0x94412a804d000a 0x91c1d9804503fa 0x17404a40338176)) (q (w 0xcc0d580d300ea 0x26201bc035008a 0x22402e80010076 0x6ac06980370116) (w 0xde02280350066 0xf6c1ec817707b9 0xb401981a9006e 0xbfc01a806f008a))) (q (q (w 0x954026801f05ee 0x36c178402d84a2 0xcc0f483b68067 0x1cc17f8077006a) (w 0x7c181802d01ce 0xb61288255009a 0x134019c0b10a95 0xf1201bc25104aa)) (q (w 0xdc02a803d06b6 0x102417f8479006a 0x134016801f0606 0x81a01dc25104aa) (w 0x28409c84ad0532 0x10409d81370146 0xbfc23c82f708fa 0xb400f83030812)))) (q (q (q (w 0x4141288255009a 0xbfc23c81e10076 0xb400f83030812 0xb61288255009a) (w 0x94401c8115006d 0xeb40f48392806f 0xdc01680350532 0x6600c83a8806f)) (q (w 0x58c106805701d9 0x45425584c1044e 0xdc00c803900e2 0x141288255009a) (w 0x740624019805a 0x7600c800500a2 0xe403880f50081 0xec200ec01d04a2))) (q (q (w 0x14400280190202 0xb41288255009a 0xc0c1244019803a 0x2ec1288255009a) (w 0x59200ec019003e 0x740d681a90032 0x9540268083006a 0x66002805104a2)) (q (w 0xbfc23780b100fd 0x1440028083080e 0x94400c8255009a 0x107c0288005018a) (w 0x23405482510032 0x94400c8035083e 0x15401f80c8800b 0x5f41ba81030576)))))))) (q (q (q (q (q (q (w 0xe9400283a3036e 0x2ec1d240198592 0x741238392803b 0x8740568019074a) (w 0x14340064019800a 0x640b9802f0732 0x252006c005043a 0xe8c09f808d03fe)) (q (w 0x34196839b0482 0x86400b400d800a 0x95a00cc005001a 0x1400b401d800a) (w 0x1184185841e803f 0x3600c8005001a 0x6620f80050301 0xf02006c0030019))) (q (q (w 0xd8406a402d8266 0x18c0068274805f 0x1405c828a806b 0x65201bc00d003e) (w 0xbec24e403b828e 0x84062801f00c6 0xb4200fc037009a 0x18c24e40318062)) (q (w 0x9ba01bc00508da 0x18c07c403d800a 0x4940028017005e 0x3419b81130672) (w 0x6400f8037007a 0x23c25e80e08033 0x5a200fc0050032 0x14047840700ca)))) (q (q (q (w 0x660018019003e 0x7e00c85210725 0x75c1cd84950725 0xbe00280190746) (w 0xde1ca83a70149 0x2cc05780fb0751 0xdc06780230a22 0x20407f80c1018a)) (q (w 0xe540828111021e 0x18402d83b105f6 0x641d1806900ce 0xc41d64023800a) (w 0x340178023024a 0xe741d183b105f6 0x1403080210032 0x141d28257003e))) (q (q (w 0xb200cc0030032 0x140018461001a 0x8e0968301003f 0x4640778105018d) (w 0xb600c8005015a 0x5dc1b480bf0375 0x464120807a805f 0x18c0018019001a)) (q (w 0x5a00fc023003e 0x102011c005006a 0x26c15b4031805a 0x5c018830b0652) (w 0xb40d04031800a 0x8c001803100aa 0xaec02a4023803e 0x126c0238427004e))))) (q (q (q (q (w 0x6408b80fd005e 0x18c03e800504ae 0x5c01182db022e 0x64006801f000a) (w 0xbac036401f8006 0x24c0ca815b0026 0xb7c0034013813e 0x27c04982410352)) (q (w 0x1412b83a50032 0x25a011c01f001a 0x33c045823f0052 0x19c03481b500da) (w 0xeb413a809f0126 0x3408581d70046 0xe8c1d28395074e 0xe6a006c01f000a))) (q (q (w 0xe8c08c824101ba 0x3400f83a5000a 0x312006c0030032 0x6608580050036) (w 0xd8c2a581050249 0x109c19c8337000a 0xe405880410136 0x21c0d3401b801a)) (q (w 0xe4058801b003f 0x941fd401b801a 0x6c002808f06c6 0x7a00dc019003a) (w 0xaba011c0b10136 0x9e05880cb034a 0x8c01380870511 0x1362011c00d0072)))) (q (q (q (w 0x5a014c0170962 0x12541db4025804a 0x5c014802503ae 0x7400d8023000a) (w 0x8e00280288037 0x7c00680270071 0x7e00680390162 0x1ac20f802304e9)) (q (w 0x7c0028461080e 0xca00dc01d0036 0x7200fc00d022a 0x8e0068039010a) (w 0x9607380d9025d 0x6c0118007008d 0x1ac0848019003a 0x23c0c88023004a))) (q (q (w 0x6400e801b003e 0x96002800d0072 0x9e143820f0075 0x1404784b1025d) (w 0xa5c01380068053 0x8c04380250052 0x1400d801f011e 0x7400c800d0072)) (q (w 0x47200dc0590033 0x6c07b800501ca 0x1a4000401d8032 0x4402780e300ce) (w 0x6407540018026 0x4600d80f7000a 0x108c04681790001 0x11e41ec81d708fe)))))) (q (q (q (q (w 0x6c07b801901ca 0x740c88005002e 0x4e00c84f28003 0x106402580d7001d) (w 0x1400b800d084a 0x14c0a582d6801f 0x3c24a83c904da 0x3dc002801703ae)) (q (w 0x3408a854b014e 0x1400c80e50026 0xe400e854f0036 0x762007c001001a) (w 0x1124279800703a6 0x34000800f057a 0x600e801b0032 0x5c000800b0205))) (q (q (w 0x600d80050032 0x27403582bd0819 0x1404783290936 0x400c801b0022) (w 0x1400c80e5016e 0x6001801b01ee 0x1400b80150855 0x86c1b74007883e)) (q (w 0xe41fa8007022a 0x1240158049001a 0x1406180010012 0x2e0028130800f) (w 0x2e00580490055 0x3408a800100f9 0x2400380c30016 0xa72003c0050002)))) (w 0x12400380210a46 0x40268005002e 0x6 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2083891 : (runProg 5 (evenMask 217) (s2083891,get4 s2083891 0) p2083891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h31 h45 h79 h84 h86 h94 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u88 := (R u94 (R u86 (R u82 Z1113 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u94 (R u86 Z1535 86) 94) 126)
  have u96 := (R u126 (R u94 (R u86 Z1541 86) 94) 126)
  have u78 := (R u126 (R u94 (R u86 Z1546 86) 94) 126)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2180,Z4037,(R (R u1 Z18 1) u2 2)⟩,⟨Z616,(R Z2616 u179 179),Z4154,Z616⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3030 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R Z1900 u109 109),Z3905,(R Z1900 u109 109),(R Z1900 u109 109)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z2241,(R Z4057 u93 93),(R (R Z191 u66 66) u84 84)⟩,⟨(R u18 Z893 18),(R (R Z2696 u84 84) u114 114),(R u18 Z893 18),(R u18 Z893 18)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u160 160),(R u63 Z3135 63),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u160 160),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u160 160)⟩,⟨Z1988,Z3928,Z1988,Z1988⟩⟩,⟨⟨Z342,Z2329,Z4080,Z342⟩,⟨Z1139,(R u63 Z2821 63),Z1139,Z1139⟩,⟨(R u98 Z1736 98),(R u63 Z3271 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2051,(R Z3950 u78 78),Z2051,Z2051⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z2460 u16 16) u47 47) u176 176),Z4115,(R u15 Z518 15)⟩,⟨Z1277,(R (R Z2959 u123 123) u125 125),Z1277,Z1277⟩,⟨(R u98 Z1827 98),Z3651,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨(R Z2112 u109 109),(R Z4018 u93 93),(R Z2112 u109 109),(R Z2112 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2196 u47 47) u171 171),Z4042,(R u65 Z28 65)⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R Z2642 u119 119) u123 123),Z4159,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1399,(R u63 Z3037 63),Z1399,Z1399⟩,⟨(R u34 Z1918 34),Z3912,(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩,⟨⟨(R u1 Z207 1),Z2261,(R Z4062 u93 93),(R u1 Z207 1)⟩,⟨Z922,Z2716,Z922,Z922⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u63 Z3139 63),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2011,Z3934,Z2011,Z2011⟩⟩,⟨⟨(R Z401 u70 70),(R u45 Z2336 45),Z4094,(R Z401 u70 70)⟩,⟨(R (R (R (R Z1179 u85 85) u88 88) u95 95) u119 119),Z2859,(R (R (R (R Z1179 u85 85) u88 88) u95 95) u119 119),(R (R (R (R Z1179 u85 85) u88 88) u95 95) u119 119)⟩,⟨Z1763,Z3317,Z1763,Z1763⟩,⟨Z2055,(R Z3956 u78 78),Z2055,Z2055⟩⟩,⟨⟨(R u15 Z530 15),(R Z2487 u128 128),Z4120,(R u15 Z530 15)⟩,⟨Z1341,Z2965,Z1341,Z1341⟩,⟨(R u98 Z1838 98),Z3765,(R u98 Z1838 98),(R u98 Z1838 98)⟩,⟨(R u34 Z2122 34),Z4022,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2224,Z4047,(R u1 Z101 1)⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z2652,(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,⟨Z1412,(R Z3096 u188 188),Z1412,Z1412⟩,⟨Z1958,Z3916,Z1958,Z1958⟩⟩,⟨⟨(R u15 Z309 15),Z2269,(R Z4068 u96 96),(R u15 Z309 15)⟩,⟨Z961,(R (R (R Z2751 u85 85) u118 118) u125 125),Z961,Z961⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u63 Z3233 63),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2021,Z3938,Z2021,Z2021⟩⟩,⟨⟨(R u1 Z421 1),(R u127 (R u111 Z2414 111) 127),Z4103,(R u1 Z421 1)⟩,⟨Z1191,(R (R (R (R Z2909 u88 88) u118 118) u119 119) u128 128),Z1191,Z1191⟩,⟨Z1791,Z3488,Z1791,Z1791⟩,⟨Z2064,Z3981,Z2064,Z2064⟩⟩,⟨⟨Z548,Z2513,Z4136,Z548⟩,⟨(R (R Z1363 u31 31) u155 155),(R u126 Z2997 126),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨Z1852,Z3849,Z1852,Z1852⟩,⟨(R u98 Z2148 98),Z4028,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2230,(R Z4052 u93 93),(R u65 Z126 65)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z2679,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R Z3118 u123 123) u128 128),(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R (R Z1469 u30 30) u31 31) u157 157)⟩,⟨(R (R Z1979 u47 47) u167 167),Z3923,(R (R Z1979 u47 47) u167 167),(R (R Z1979 u47 47) u167 167)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R u45 Z2297 45) u47 47) u173 173),(R Z4075 u96 96),(R u15 Z317 15)⟩,⟨Z1037,(R u63 Z2814 63),Z1037,Z1037⟩,⟨(R u34 Z1724 34),(R u63 Z3241 63),(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨Z2040,(R (R Z3945 u78 78) u93 93),Z2040,Z2040⟩⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z2435,Z4109,(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨Z1236,(R Z2934 u185 185),Z1236,Z1236⟩,⟨Z1799,Z3637,Z1799,Z1799⟩,⟨(R u45 Z2077 45),Z4005,(R u45 Z2077 45),(R u45 Z2077 45)⟩⟩,⟨⟨Z575,(R (R Z2539 u81 81) u114 114),Z4141,Z575⟩,⟨Z1370,(R u63 Z3023 63),Z1370,Z1370⟩,⟨(R u45 Z1872 45),Z3900,(R u45 Z1872 45),(R u45 Z1872 45)⟩,⟨(R u98 Z2160 98),Z4032,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2190,Z4038,(R u65 Z24 65)⟩,⟨(R u15 Z621 15),Z2623,Z4155,(R u15 Z621 15)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3031 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1905,Z3906,Z1905,Z1905⟩⟩,⟨⟨Z194,Z2242,(R Z4059 u93 93),Z194⟩,⟨(R u18 Z898 18),(R (R Z2697 u84 84) u114 114),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u31 31) u160 160),(R u63 (R u45 Z3136 45) 63),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u160 160)⟩,⟨(R u111 Z1993 111),Z3929,(R u111 Z1993 111),(R u111 Z1993 111)⟩⟩,⟨⟨(R Z348 u79 79),(R u45 Z2330 45),Z4081,(R Z348 u79 79)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u63 Z2823 63),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R u98 Z1739 98),(R u63 Z3272 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2052,(R Z3952 u78 78),Z2052,Z2052⟩⟩,⟨⟨(R u15 Z519 15),(R u111 Z2462 111),Z4116,(R u15 Z519 15)⟩,⟨(R (R (R Z1282 u81 81) u90 90) u93 93),(R (R Z2960 u123 123) u125 125),(R (R (R Z1282 u81 81) u90 90) u93 93),(R (R (R Z1282 u81 81) u90 90) u93 93)⟩,⟨(R u98 Z1828 98),Z3670,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨(R Z2115 u109 109),(R Z4019 u96 96),(R Z2115 u109 109),(R Z2115 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u111 Z2209 111),Z4044,(R u65 Z30 65)⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R Z2645 u119 119) u123 123),Z4162,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1400,Z3071,Z1400,Z1400⟩,⟨(R u98 Z1932 98),Z3913,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u65 Z233 65),Z2265,(R Z4063 u93 93),(R u65 Z233 65)⟩,⟨Z934,(R (R (R Z2747 u118 118) u119 119) u125 125),Z934,Z934⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u63 (R u45 Z3140 45) 63),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2013,Z3935,Z2013,Z2013⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R u126 Z2367 126),Z4095,(R (R Z403 u70 70) u88 88)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2869,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z1764,Z3318,Z1764,Z1764⟩,⟨Z2056,(R Z3957 u78 78),Z2056,Z2056⟩⟩,⟨⟨(R u15 Z531 15),Z2488,Z4121,(R u15 Z531 15)⟩,⟨Z1343,(R Z2991 u62 62),Z1343,Z1343⟩,⟨(R u98 Z1839 98),Z3773,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨(R u34 Z2125 34),Z4023,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2226,Z4048,(R u1 Z103 1)⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z2653,(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨Z1413,Z3111,Z1413,Z1413⟩,⟨Z1962,(R Z3918 u78 78),Z1962,Z1962⟩⟩,⟨⟨Z310,Z2271,(R Z4070 u96 96),Z310⟩,⟨Z963,(R (R (R Z2752 u85 85) u119 119) u125 125),Z963,Z963⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u63 Z3234 63),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2025,(R Z3941 u78 78),Z2025,Z2025⟩⟩,⟨⟨(R u65 Z446 65),(R u127 (R u111 Z2416 111) 127),Z4105,(R u65 Z446 65)⟩,⟨Z1192,(R (R (R Z2910 u88 88) u119 119) u128 128),Z1192,Z1192⟩,⟨Z1794,Z3496,Z1794,Z1794⟩,⟨(R u45 Z2065 45),(R Z3985 u93 93),(R u45 Z2065 45),(R u45 Z2065 45)⟩⟩,⟨⟨Z554,Z2525,Z4137,Z554⟩,⟨(R (R Z1364 u31 31) u155 155),(R u126 Z3003 126),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩,⟨(R u45 Z1854 45),Z3866,(R u45 Z1854 45),(R u45 Z1854 45)⟩,⟨(R u98 Z2151 98),Z4029,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2231,(R Z4053 u93 93),(R u65 Z128 65)⟩,⟨Z821,Z2681,Z821,Z821⟩,⟨(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R Z3119 u123 123) u128 128),(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R (R Z1470 u30 30) u31 31) u157 157)⟩,⟨(R (R Z1982 u47 47) u167 167),(R Z3924 u93 93),(R (R Z1982 u47 47) u167 167),(R (R Z1982 u47 47) u167 167)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R u45 Z2299 45) u47 47) u173 173),(R Z4076 u96 96),(R u15 Z318 15)⟩,⟨Z1038,(R u63 Z2815 63),Z1038,Z1038⟩,⟨(R u34 Z1726 34),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2043,(R (R Z3946 u78 78) u96 96),Z2043,Z2043⟩⟩,⟨⟨Z512,(R (R Z2456 u47 47) u176 176),Z4110,Z512⟩,⟨Z1242,(R Z2935 u185 185),Z1242,Z1242⟩,⟨(R u34 Z1800 34),Z3639,(R u34 Z1800 34),(R u34 Z1800 34)⟩,⟨(R u45 Z2083 45),Z4009,(R u45 Z2083 45),(R u45 Z2083 45)⟩⟩,⟨⟨Z585,(R u34 (R u18 Z2551 18) 34),Z4145,Z585⟩,⟨Z1375,(R u63 Z3024 63),Z1375,Z1375⟩,⟨Z1875,Z3901,Z1875,Z1875⟩,⟨(R u98 Z2163 98),(R Z4034 u93 93),(R u98 Z2163 98),(R u98 Z2163 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2191 u47 47) u171 171),Z4039,(R u65 Z25 65)⟩,⟨(R u45 (R u15 Z622 15) 45),Z2624,Z4156,(R u45 (R u15 Z622 15) 45)⟩,⟨Z1394,(R u63 Z3035 63),Z1394,Z1394⟩,⟨(R u34 Z1906 34),Z3907,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u1 Z205 1),Z2255,(R Z4060 u93 93),(R u1 Z205 1)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R Z2699 u84 84) u114 114),(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u160 160),(R u63 Z3137 63),(R (R (R Z1631 u16 16) u31 31) u160 160),(R (R (R Z1631 u16 16) u31 31) u160 160)⟩,⟨(R u111 Z1999 111),Z3931,(R u111 Z1999 111),(R u111 Z1999 111)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R u45 Z2331 45),Z4082,(R (R Z378 u16 16) u136 136)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u63 Z2824 63),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3273 63),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩,⟨Z2053,(R Z3953 u78 78),Z2053,Z2053⟩⟩,⟨⟨Z522,(R u111 Z2463 111),Z4118,Z522⟩,⟨(R (R (R Z1286 u81 81) u90 90) u93 93),(R (R Z2961 u123 123) u125 125),(R (R (R Z1286 u81 81) u90 90) u93 93),(R (R (R Z1286 u81 81) u90 90) u93 93)⟩,⟨(R u98 Z1836 98),Z3697,(R u98 Z1836 98),(R u98 Z1836 98)⟩,⟨Z2117,Z4020,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2220 u123 123),Z4045,(R u65 Z32 65)⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z2646 u119 119) u123 123),Z4163,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1401,(R Z3092 u188 188),Z1401,Z1401⟩,⟨(R u98 Z1936 98),Z3914,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z300,Z2266,(R Z4066 u96 96),Z300⟩,⟨Z935,(R (R (R (R Z2748 u85 85) u118 118) u119 119) u125 125),Z935,Z935⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R u126 (R (R Z3224 u118 118) u125 125) 126) u128 128),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨Z2019,Z3936,Z2019,Z2019⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R u126 Z2369 126),Z4096,(R (R Z405 u70 70) u88 88)⟩,⟨(R (R (R Z1181 u85 85) u95 95) u119 119),(R (R (R Z2906 u118 118) u119 119) u128 128),(R (R (R Z1181 u85 85) u95 95) u119 119),(R (R (R Z1181 u85 85) u95 95) u119 119)⟩,⟨Z1769,Z3327,Z1769,Z1769⟩,⟨Z2057,(R Z3958 u78 78),Z2057,Z2057⟩⟩,⟨⟨Z541,Z2499,Z4122,Z541⟩,⟨Z1351,(R u126 Z2992 126),Z1351,Z1351⟩,⟨(R u98 Z1841 98),Z3823,(R u98 Z1841 98),(R u98 Z1841 98)⟩,⟨(R u34 Z2132 34),Z4025,(R u34 Z2132 34),(R u34 Z2132 34)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2228,(R (R Z4050 u93 93) u96 96),(R u65 Z115 65)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z2654,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1430,Z3112,Z1430,Z1430⟩,⟨Z1971,Z3920,Z1971,Z1971⟩⟩,⟨⟨(R u15 Z314 15),(R u45 Z2283 45),(R Z4073 u96 96),(R u15 Z314 15)⟩,⟨(R (R Z966 u81 81) u84 84),(R u63 Z2808 63),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u63 Z3237 63),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2028,(R Z3943 u78 78),Z2028,Z2028⟩⟩,⟨⟨(R u65 Z447 65),(R u127 (R u111 Z2425 111) 127),Z4106,(R u65 Z447 65)⟩,⟨Z1202,Z2912,Z1202,Z1202⟩,⟨Z1795,Z3613,Z1795,Z1795⟩,⟨(R u45 Z2070 45),Z3993,(R u45 Z2070 45),(R u45 Z2070 45)⟩⟩,⟨⟨Z558,(R (R Z2537 u81 81) u114 114),Z4138,Z558⟩,⟨(R (R Z1366 u31 31) u155 155),(R (R Z3015 u90 90) u114 114),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩,⟨(R u45 Z1866 45),Z3895,(R u45 Z1866 45),(R u45 Z1866 45)⟩,⟨(R u98 Z2154 98),Z4030,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩,⟨⟨⟨Z185,Z2233,(R Z4054 u93 93),Z185⟩,⟨(R (R (R Z826 u78 78) u79 79) u96 96),Z2690,(R (R (R Z826 u78 78) u79 79) u96 96),(R (R (R Z826 u78 78) u79 79) u96 96)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u157 157),(R (R Z3120 u123 123) u128 128),(R (R (R Z1471 u30 30) u31 31) u157 157),(R (R (R Z1471 u30 30) u31 31) u157 157)⟩,⟨(R (R Z1983 u47 47) u167 167),(R Z3925 u96 96),(R (R Z1983 u47 47) u167 167),(R (R Z1983 u47 47) u167 167)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R u45 Z2300 45) u47 47) u173 173),(R Z4077 u96 96),(R u15 Z320 15)⟩,⟨Z1129,(R u63 Z2817 63),Z1129,Z1129⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u63 Z3269 63),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨Z2045,(R Z3948 u78 78),Z2045,Z2045⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z2458 u16 16) u47 47) u176 176),Z4111,(R u15 Z513 15)⟩,⟨Z1247,(R Z2938 u185 185),Z1247,Z1247⟩,⟨(R u34 Z1801 34),Z3641,(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨Z2088,Z4013,Z2088,Z2088⟩⟩,⟨⟨Z613,(R u34 (R u18 Z2561 18) 34),Z4149,Z613⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3025 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1881,(R Z3902 u93 93),Z1881,Z1881⟩,⟨Z2170,(R Z4035 u96 96),Z2170,Z2170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2193 u47 47) u171 171),Z4041,(R u65 Z27 65)⟩,⟨(R u45 Z628 45),(R (R Z2641 u119 119) u123 123),Z4158,(R u45 Z628 45)⟩,⟨Z1395,(R u63 Z3036 63),Z1395,Z1395⟩,⟨(R u34 Z1910 34),Z3909,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u1 Z206 1),Z2259,(R Z4061 u93 93),(R u1 Z206 1)⟩,⟨Z917,Z2700,Z917,Z917⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u63 (R u45 Z3138 45) 63),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R u111 Z2002 111),Z3932,(R u111 Z2002 111),(R u111 Z2002 111)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R u45 Z2333 45),Z4086,(R (R Z400 u70 70) u88 88)⟩,⟨(R (R (R (R Z1177 u85 85) u88 88) u95 95) u119 119),(R u63 Z2826 63),(R (R (R (R Z1177 u85 85) u88 88) u95 95) u119 119),(R (R (R (R Z1177 u85 85) u88 88) u95 95) u119 119)⟩,⟨Z1746,(R u63 Z3274 63),Z1746,Z1746⟩,⟨Z2054,(R Z3955 u78 78),Z2054,Z2054⟩⟩,⟨⟨(R u15 Z525 15),(R u111 Z2465 111),Z4119,(R u15 Z525 15)⟩,⟨(R u18 Z1297 18),(R (R Z2964 u123 123) u125 125),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1837 98),Z3756,(R u98 Z1837 98),(R u98 Z1837 98)⟩,⟨(R u34 Z2119 34),Z4021,(R u34 Z2119 34),(R u34 Z2119 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2223,Z4046,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u45 Z638 45),Z2647,Z4165,(R u45 Z638 45)⟩,⟨Z1407,(R Z3093 u188 188),Z1407,Z1407⟩,⟨(R u98 Z1942 98),Z3915,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u15 Z308 15),Z2268,(R Z4067 u96 96),(R u15 Z308 15)⟩,⟨Z960,(R (R (R (R Z2750 u85 85) u118 118) u119 119) u125 125),Z960,Z960⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u63 Z3232 63),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2020,Z3937,Z2020,Z2020⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2377 u78 78) u109 109),Z4098,(R u1 Z408 1)⟩,⟨Z1190,(R (R (R (R Z2907 u88 88) u118 118) u119 119) u128 128),Z1190,Z1190⟩,⟨Z1770,Z3328,Z1770,Z1770⟩,⟨Z2059,(R Z3959 u78 78),Z2059,Z2059⟩⟩,⟨⟨Z546,Z2511,Z4135,Z546⟩,⟨Z1356,Z2994,Z1356,Z1356⟩,⟨Z1850,Z3847,Z1850,Z1850⟩,⟨(R u98 Z2145 98),Z4026,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2229,(R Z4051 u93 93),(R u65 Z125 65)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z2678,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z3117,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z1974,Z3922,Z1974,Z1974⟩⟩,⟨⟨(R u15 Z315 15),(R u45 Z2295 45),(R Z4074 u96 96),(R u15 Z315 15)⟩,⟨(R (R Z967 u81 81) u84 84),(R u63 Z2811 63),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u34 Z1721 34),(R u63 Z3238 63),(R u34 Z1721 34),(R u34 Z1721 34)⟩,⟨Z2031,(R Z3944 u78 78),Z2031,Z2031⟩⟩,⟨⟨(R u65 Z452 65),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4108,(R u65 Z452 65)⟩,⟨Z1235,(R Z2933 u185 185),Z1235,Z1235⟩,⟨Z1798,Z3632,Z1798,Z1798⟩,⟨(R u45 Z2076 45),Z3995,(R u45 Z2076 45),(R u45 Z2076 45)⟩⟩,⟨⟨Z565,(R (R Z2538 u81 81) u114 114),Z4139,Z565⟩,⟨Z1369,(R u63 Z3019 63),Z1369,Z1369⟩,⟨(R u45 Z1867 45),(R Z3896 u78 78),(R u45 Z1867 45),(R u45 Z1867 45)⟩,⟨(R u98 Z2157 98),Z4031,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z2236,(R Z4056 u93 93),(R (R Z188 u66 66) u84 84)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2695 u84 84) u114 114),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1628 u30 30) u31 31) u160 160),(R (R Z3122 u123 123) u128 128),(R (R (R Z1628 u30 30) u31 31) u160 160),(R (R (R Z1628 u30 30) u31 31) u160 160)⟩,⟨(R u111 Z1986 111),Z3927,(R u111 Z1986 111),(R u111 Z1986 111)⟩⟩,⟨⟨Z336,(R (R (R u45 Z2302 45) u47 47) u173 173),Z4079,Z336⟩,⟨Z1130,(R u63 Z2820 63),Z1130,Z1130⟩,⟨(R u98 Z1735 98),(R u63 Z3270 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨Z2047,(R Z3949 u78 78),Z2047,Z2047⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z2459 u16 16) u47 47) u176 176),Z4112,(R u15 Z517 15)⟩,⟨Z1248,Z2946,Z1248,Z1248⟩,⟨(R u34 Z1810 34),Z3642,(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨Z2093,Z4017,Z2093,Z2093⟩⟩,⟨⟨Z614,(R Z2615 u179 179),Z4153,Z614⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3029 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1894,(R Z3903 u96 96),Z1894,Z1894⟩,⟨Z2174,Z4036,Z2174,Z2174⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2083891 ok2083891)
