import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131956025983066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719399) (lf 133605361361107) (lf 3522847)) (node (lf 10134659219) (lf 12416622741) (lf 16711884953) (lf 3391835)) (node (lf 3959644171) (lf 4094124085) (lf 127558852591782) (lf 102264245534736)) (node (lf 56628003266567) (lf 15638012103) (lf 8121131093) (lf 100067235512366))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 3288702993) (lf 7852499029) (lf 3211569)) (node (lf 99516339658901) (lf 828762948696850582) (lf 6241869909) (lf 3211625)) (node (lf 6936696433977169445004) (lf 4094107697) (lf 136904835915945) (lf 102264782405656)) (node (lf 1384489) (lf 119860459298954) (lf 1693419987324829752) (lf 117659958689846))) (node (node (lf 13624369291) (lf 63225878454323) (lf 12617996333166656897094) (lf 3473723)) (node (lf 84023517546404981246148614) (lf 3825541145) (lf 778327) (lf 3391859)) (node (lf 270353) (lf 1876169) (lf 7315742765) (lf 113260167282716)) (node (lf 1400875) (lf 13893198023) (lf 208914994790492) (lf 131953878499386))) (node (node (lf 385035) (lf 8929061901273753084066) (lf 48934106505241) (lf 3211591)) (node (lf 88520954929301) (lf 1116994424494424216) (lf 958565) (lf 3416479)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 64329148555315) (lf 13825761358)) (node (lf 3288703019) (lf 16174882961) (lf 3514795) (lf 13825294414)))) (node (node (node (node (lf 1204363) (lf 15436914790) (lf 1204363) (lf 1204363)) (lf 96768768688294) (lf 133605092909203) (lf 3260709)) (node (lf 12013723795) (lf 9002857885867424759956) (lf 51133398278219) (lf 3318163)) (node (lf 102814874558611) (lf 33539064504349) (lf 62129454243913) (lf 119856431841296)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 136905641320629) (lf 117659421818926))) (node (node (node (lf 110511187435657) (lf 133057014022256) (lf 110511187435657) (lf 110511187435657)) (lf 7583703057) (lf 16443416787) (lf 3326259)) (node (lf 1677910035) (lf 100617260679318) (lf 14832853205) (lf 3359083)) (node (lf 2214813719) (lf 175925887434800) (lf 9150634525732254580904) (lf 15369175064)) (node (lf 3825606697) (lf 7315496973) (lf 136905574121656) (lf 126456051843126))) (node (node (lf 86321394720907) (lf 63225878437907) (lf 119311441748167) (lf 3375425)) (node (lf 118207768879239) (lf 94300641405253634983526424) (lf 1777825) (lf 3342709)) (node (lf 10805813393) (lf 1630279) (lf 130307430383788) (lf 15369207836)) (node (lf 58827831894059) (lf 13893214353) (lf 3129438) (lf 14362001475))) (node (node (lf 647215) (lf 3825639475) (lf 14564384981) (lf 3408207)) (node (lf 7969822190145161576596) (lf 33539064422427) (lf 2007269) (lf 3383707)) (node (lf 1482921) (lf 118211393151111) (lf 1666395641519685682) (lf 14631067738)) (node (lf 7315267629) (lf 50033618231379) (lf 3244303) (lf 119861129461846)))) (node (node (node (node (lf 1105927) (lf 16108003440) (lf 1105927) (lf 1105927)) (lf 11812593830) (lf 1089988771796639890) (lf 3309863)) (node (lf 7748434236364146507923) (lf 1396146674501828646) (lf 12765570287955625000986) (lf 3309923)) (node (lf 120409073885339) (lf 4094074909) (lf 66528037642313) (lf 9664544784)) (node (lf 127005875314855) (lf 58829979639883) (lf 1103514964915290292) (lf 126455514972206))) (node (node (lf 221195) (lf 97318524493969) (lf 16443482325) (lf 3424567)) (node (lf 47832447000599) (lf 3825655849) (lf 121510733389981) (lf 3285391)) (node (lf 6375563287) (lf 581699) (lf 1630362445917470794) (lf 133051108442136)) (node (lf 11879653543) (lf 1810637) (lf 1121530463204868280) (lf 136351656640566))) (node (node (lf 918828891648401546) (lf 102816619602099) (lf 118761685926086) (lf 3506497)) (node (lf 819738705199775878) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 352291) (lf 56630687948871) (lf 1657386792527921200) (lf 133051376877596)) (node (lf 90068884478223274941366282) (lf 1974479) (lf 3227907) (lf 16107044931))) (node (node (lf 11879587985) (lf 7852204085) (lf 14564384921) (lf 3277139)) (node (lf 1269787) (lf 1414162721943142426) (lf 1612345848116297766) (lf 3506559)) (node (lf 1876149) (lf 1035941177416278150) (lf 134706483585203) (lf 868387)) (node (lf 12684992683) (lf 63227757748243) (lf 3522841) (lf 14362165334)))) (node (node (node (node (lf 581639) (lf 16644874360) (lf 581639) (lf 581639)) (lf 3288719401) (lf 5973385299) (lf 3359023)) (node (lf 99516071190675) (lf 101717107957927) (lf 14698569931) (lf 3424615)) (node (lf 981870491076804746) (lf 103916399665309) (lf 136905372803303) (lf 85772107743256)) (node (lf 127005875298439) (lf 120410416455883) (lf 66527500640313) (lf 136351119769646))) (node (node (lf 5033385995) (lf 1080961228892078224) (lf 1761367) (lf 3211577)) (node (lf 3691175943) (lf 66524279136281) (lf 6376087639) (lf 3457393)) (node (lf 2214830097) (lf 630857) (lf 1941613) (lf 95667980976156)) (node (lf 12416589993) (lf 1695823) (lf 16242131130) (lf 12483076154))) (node (node (lf 5301739527) (lf 102816619585683) (lf 1777753) (lf 3227973)) (node (lf 963870385950048390) (lf 833265998702641304) (lf 133056209641634) (lf 3187075)) (node (lf 1400995) (lf 98530627489893313900199942) (lf 16175145137) (lf 12215148598)) (node (lf 102815948431499) (lf 1679505) (lf 3326211) (lf 119860592590926))) (node (node (lf 5570224147) (lf 12685058227) (lf 14564368537) (lf 3424599)) (node (lf 6107144219) (lf 12550824091) (lf 128108608413863) (lf 9663963152)) (node (lf 56628003282983) (lf 7047028807) (lf 2007157) (lf 16241279011)) (node (lf 15906349229) (lf 102158438020455122562727954) (lf 3359007) (lf 14630559834))))) (node (node (node (node (node (lf 1138823) (lf 133055537627226) (lf 1138823) (lf 1138823)) (lf 3154468903) (lf 120410819158163) (lf 3178789)) (node (lf 12013707411) (lf 16443187381) (lf 136903761928345) (lf 3490139)) (node (lf 6107127819) (lf 4094124077) (lf 127008761233574) (lf 9664225296)) (node (lf 56628540137479) (lf 1777865) (lf 8121131061) (lf 102266258800686))) (node (node (node (lf 11208417415) (lf 16107044970) (lf 11208417415) (lf 11208417415)) (lf 7583703085) (lf 7852433429) (lf 3162419)) (node (lf 117108525703317) (lf 101167352135846) (lf 6241869901) (lf 3260777)) (node (lf 8117288054694580748428) (lf 4094107681) (lf 136905372803273) (lf 113259898847256)) (node (lf 3288670247) (lf 1679437) (lf 136905641238745) (lf 119858981978166))) (node (node (lf 13624500363) (lf 32439284424723) (lf 12617996333166656897046) (lf 3506491)) (node (lf 100615582834835) (lf 8120639529) (lf 778319) (lf 3424627)) (node (lf 2214830097) (lf 1745101) (lf 7584194637) (lf 117658213859356)) (node (lf 32438747504683) (lf 13893189830) (lf 208914994790460) (lf 133053390143546))) (node (node (lf 647179) (lf 8929043885775664726162) (lf 66526426882073) (lf 3293511)) (node (lf 101715631349911) (lf 1531963) (lf 1876195) (lf 3441021)) (node (lf 1384611) (lf 127008023060679) (lf 63228563054643) (lf 14362001443)) (node (lf 4094009387) (lf 1974417) (lf 3547567) (lf 131955220676686)))) (node (node (node (node (lf 1335435) (lf 868453) (lf 1335435) (lf 1335435)) (lf 96768768688294) (lf 133605361344659) (lf 3309861)) (node (lf 14161207443) (lf 1499191) (lf 51133398212635) (lf 3514795)) (node (lf 120407060603027) (lf 4094124085) (lf 62129454243881) (lf 9664503824)) (node (lf 100617059377319) (lf 1663051) (lf 134706483601589) (lf 119858445107246))) (node (node (node (lf 900812294115631238) (lf 136355548954736) (lf 900812294115631238) (lf 900812294115631238)) (lf 91882494582086001678942224) (lf 14295916693) (lf 3375413)) (node (lf 1677910023) (lf 1515577) (lf 14832853197) (lf 3391851)) (node (lf 270363) (lf 175925887434784) (lf 9150666052578913616040) (lf 126454038577176)) (node (lf 3288670217) (lf 1679563) (lf 136905573990584) (lf 12214681654))) (node (node (lf 95118293049483) (lf 92484965266054652776169490) (lf 119311441748119) (lf 3408193)) (node (lf 118209782161559) (lf 101717107974297) (lf 14765719712) (lf 3252619)) (node (lf 10805780625) (lf 47834058006599) (lf 1974385) (lf 126454307012636)) (node (lf 58827026554891) (lf 1695945) (lf 3162371) (lf 14630469699))) (node (node (lf 9961593105863934033926) (lf 4094074931) (lf 136903762043093) (lf 3457359)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 1892455) (lf 3408255)) (node (lf 1876137) (lf 127007486173319) (lf 1666395090623021106) (lf 1876003)) (node (lf 7315365933) (lf 63227757764691) (lf 3227925) (lf 14362124374)))) (node (node (node (node (lf 73735) (lf 16241279077) (lf 73735) (lf 73735)) (lf 11745444006) (lf 1089990970819895442) (lf 3162411)) (node (lf 29139004497941) (lf 1396146674501828630) (lf 12765570287955624935450) (lf 3342691)) (node (lf 120409073868947) (lf 499765) (lf 66528037642281) (lf 131951059927056)) (node (lf 100617059360903) (lf 50033081278475) (lf 1117027413064843444) (lf 11677810734))) (node (node (lf 352267) (lf 132503030849705) (lf 14832803989) (lf 3473719)) (node (lf 3691175955) (lf 3825655833) (lf 14832803997) (lf 3375473)) (node (lf 1288081172622163990) (lf 614467) (lf 1630362445917470762) (lf 136349643374616)) (node (lf 12416524455) (lf 1941709) (lf 1990875) (lf 113262180548666))) (node (node (lf 139275) (lf 100617462112403) (lf 118761685926038) (lf 3522881)) (node (lf 963853893275631750) (lf 136901614297241) (lf 106994141352965631956762658) (lf 3449251)) (node (lf 417827) (lf 47834057990151) (lf 202317723697200) (lf 136349911810076)) (node (lf 90068884532266470469812234) (lf 1695889) (lf 3260675) (lf 16241279043))) (node (node (lf 1204243) (lf 4094074901) (lf 136903762043081) (lf 3342675)) (node (lf 1946378259) (lf 12685107379) (lf 1612345848116068390) (lf 3539327)) (node (lf 1026919682631073954) (lf 1035945575462789254) (lf 16309313747) (lf 1335402)) (node (lf 12685025453) (lf 63228026183699) (lf 3244315) (lf 131955757547606)))) (node (node (node (node (lf 2617434119) (lf 15435907174) (lf 2617434119) (lf 2617434119)) (lf 3288719377) (lf 6241820755) (lf 3457327)) (node (lf 117108257235091) (lf 101717107957911) (lf 14698504347) (lf 3457383)) (node (lf 1286173) (lf 103916399599773) (lf 132506789404873) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 113813212455051) (lf 1693419988130267224) (lf 102266795671606))) (node (node (lf 5033517067) (lf 1466419) (lf 48934106587207) (lf 3359035)) (node (lf 5838659591) (lf 3825639449) (lf 6376087631) (lf 3482023)) (node (lf 270365) (lf 11953940565911115726914) (lf 7584194667) (lf 100066027552796)) (node (lf 11879653513) (lf 52232104534087) (lf 7852630109) (lf 15369453626))) (node (node (lf 385041) (lf 133603213631667) (lf 66526426882133) (lf 3293509)) (node (lf 1253401) (lf 1116994424628740264) (lf 827491) (lf 3219847)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 132506990739632) (lf 12482723875)) (node (lf 102816082649227) (lf 16174915729) (lf 3350935) (lf 13825253454))) (node (node (lf 3422773267) (lf 12148170901) (lf 136903762026649) (lf 3490135)) (node (lf 50031738724379) (lf 12550758555) (lf 127008828350631) (lf 10939924496)) (node (lf 56628540153895) (lf 7047159881) (lf 8121131123) (lf 16241680498)) (node (lf 1433647) (lf 120410953392339) (lf 3408159) (lf 15369715802))))) (node (node (node (node (node (lf 1204359) (lf 136354072559706) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 133605361377491) (lf 3195173)) (node (lf 14161191059) (lf 16443220149) (lf 1794139) (lf 3539291)) (node (lf 6107389979) (lf 4094124061) (lf 1908841) (lf 113259361976336)) (node (lf 88858040197222780681601030) (lf 1908937) (lf 112434528969722038816768052) (lf 11677491246))) (node (node (node (lf 13355901063) (lf 16241279082) (lf 13355901063) (lf 13355901063)) (lf 3288670225) (lf 14564368595) (lf 3277107)) (node (lf 954862087519248530) (lf 101167352135830) (lf 6241869853) (lf 3309929)) (node (lf 8117414157133615939732) (lf 4094042145) (lf 136905372803241) (lf 117657945423896)) (node (lf 3825541159) (lf 6241755211) (lf 136904835801273) (lf 12214640694))) (node (node (lf 909820593553113227) (lf 63225878470707) (lf 12617996333166656798742) (lf 3522875)) (node (lf 118207768879251) (lf 8120639513) (lf 1810649) (lf 3473779)) (node (lf 88521223381137) (lf 1876181) (lf 7584194605) (lf 119857237147676)) (node (lf 58827026571307) (lf 1695949) (lf 208914994659388) (lf 136351925076026))) (node (node (lf 385031) (lf 8929061900174174208146) (lf 66526426865689) (lf 3342663)) (node (lf 6789122479188201341064) (lf 33539064487979) (lf 1908965) (lf 3539325)) (node (lf 1482915) (lf 118210990497927) (lf 1666395641519816786) (lf 14362632278)) (node (lf 7315234859) (lf 1080977173958426768) (lf 3383707) (lf 133054732320846)))) (node (node (node (node (lf 1335443) (lf 1876074) (lf 1335443) (lf 1335443)) (lf 96768768688294) (lf 1089990970954121427) (lf 3326245)) (node (lf 14161240211) (lf 31339772796967) (lf 50033349713947) (lf 3162467)) (node (lf 102814874558603) (lf 4094124077) (lf 66527500755017) (lf 15369109520)) (node (lf 127005338443943) (lf 50033081294923) (lf 136905641074869) (lf 11677769774))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 97318524526737) (lf 14832836821) (lf 3359031)) (node (lf 3691192343) (lf 3825655861) (lf 14832853149) (lf 3457387)) (node (lf 270359) (lf 175925887369248) (lf 59930564976683) (lf 10201415704)) (node (lf 7046832169) (lf 14832738507) (lf 1121530463204868280) (lf 131953610063926))) (node (node (lf 112710479093899) (lf 92487031301390908245950482) (lf 119311441649815) (lf 3440961)) (node (lf 118209782145171) (lf 136901614297269) (lf 1859683) (lf 3375481)) (node (lf 88521156264080) (lf 56630151028807) (lf 62129722695729) (lf 10469851164)) (node (lf 58827831861259) (lf 16174932169) (lf 3187075) (lf 1876035))) (node (node (lf 3288473613) (lf 7852171315) (lf 14564384969) (lf 3490127)) (node (lf 7969822190145161576584) (lf 1414163272303001626) (lf 57731273482311) (lf 3441023)) (node (lf 1482925) (lf 127008023044231) (lf 16443662547) (lf 15435874339)) (node (lf 7315234829) (lf 63228026216531) (lf 3211543) (lf 15369683030)))) (node (node (node (node (lf 188423) (lf 16242221170) (lf 188423) (lf 188423)) (lf 1450033) (lf 1089990970954113170) (lf 3244331)) (node (lf 10182981059645284720658) (lf 1396146674501730326) (lf 12765570287405265141786) (lf 3359079)) (node (lf 120409073868939) (lf 499757) (lf 108807456308923179341512744) (lf 133050571571216)) (node (lf 127005875364007) (lf 58829979607051) (lf 2039929) (lf 131953073193006))) (node (node (lf 614411) (lf 132503030849681) (lf 16443416725) (lf 3506487)) (node (lf 5838659603) (lf 8120639543) (lf 14832738461) (lf 3408241)) (node (lf 1318945) (lf 680003) (lf 1630362445917274154) (lf 10469269532)) (node (lf 11342766217) (lf 1679501) (lf 1990843) (lf 117660227125306))) (node (node (lf 5301739531) (lf 133602945179827) (lf 118761685827734) (lf 3547567)) (node (lf 963870386017198226) (lf 136901614280857) (lf 126459139874978) (lf 3473785)) (node (lf 811043) (lf 56630151012359) (lf 202317723664432) (lf 11677319203)) (node (lf 102816082665643) (lf 16174932113) (lf 3285391) (lf 16643981379))) (node (node (lf 1812111379) (lf 93091568025198314593337364) (lf 136903762043033) (lf 3359063)) (node (lf 1946378251) (lf 12685107371) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 1368103) (lf 1646665) (lf 16309313715) (lf 16107044899)) (node (lf 11879686285) (lf 102157552558725185994768402) (lf 3293467) (lf 133055269191766)))) (node (node (node (node (lf 4765048839) (lf 131956831289446) (lf 4765048839) (lf 4765048839)) (lf 7583703087) (lf 7852433491) (lf 3522863)) (node (lf 99516339626131) (lf 101717107859607) (lf 990912328639266970) (lf 3539303)) (node (lf 85837127663781805736280084) (lf 103916332548268) (lf 132506789404841) (lf 95667712540696)) (node (lf 8486285992611741450374) (lf 120410416439435) (lf 1693419988130267192) (lf 12214362166))) (node (node (lf 13624254603) (lf 32439284441139) (lf 48934106488855) (lf 3391803)) (node (lf 5838921751) (lf 8120639541) (lf 778331) (lf 3539313)) (node (lf 2214797329) (lf 1679561) (lf 62129722712141) (lf 102265050841116)) (node (lf 15637815465) (lf 5302214727) (lf 7852630077) (lf 126456320278586))) (node (node (lf 647185) (lf 133602945163411) (lf 48934106603545) (lf 3342661)) (node (lf 84628054252200188107210772) (lf 1116994424628740248) (lf 860261) (lf 3375485)) (node (lf 1859747) (lf 98531217821732469624815622) (lf 1990771) (lf 12483584058)) (node (lf 837764100167843978) (lf 1974473) (lf 3449251) (lf 15369617486))) (node (node (lf 5570256915) (lf 16443154611) (lf 16711885001) (lf 3539287)) (node (lf 3959644179) (lf 846779546229620890) (lf 127558852821190) (lf 95667175669776)) (node (lf 30239724199943) (lf 1646791) (lf 7852679253) (lf 16643981347)) (node (lf 26941189349415) (lf 133605092925651) (lf 3440927) (lf 126458467762266))))) (node (node (node (node (node (lf 1335431) (lf 15435874405) (lf 1335431) (lf 1335431)) (lf 97318524510375) (lf 120410953375891) (lf 3227941)) (node (lf 10403111059) (lf 16443154581) (lf 52233044189267) (lf 3244381)) (node (lf 85232590957988797898440714) (lf 499771) (lf 66528037642343) (lf 117657408552976)) (node (lf 88859811084653856798556166) (lf 1646729) (lf 136905641320661) (lf 113261375242286))) (node (node (node (lf 13356032135) (lf 16643981418) (lf 13356032135) (lf 13356032135)) (lf 7583703081) (lf 14832804051) (lf 3309875)) (node (lf 1237015) (lf 101167352037526) (lf 12839352759550854397980) (lf 3342697)) (node (lf 8117414155484147122316) (lf 3825606689) (lf 8855486620552901755048) (lf 119856968712216)) (node (lf 7046766631) (lf 7315628109) (lf 136905574121688) (lf 15369420854))) (node (node (lf 9887797121270329483274) (lf 63225610002451) (lf 12617996332616565440534) (lf 3350935)) (node (lf 100615582834823) (lf 66524279021593) (lf 1810593) (lf 3539315)) (node (lf 10805813401) (lf 125358554317000) (lf 110016382146554406048989228) (lf 10469810204)) (node (lf 58827831877675) (lf 16174932173) (lf 208914457788476) (lf 13825065027))) (node (node (lf 647175) (lf 1482805) (lf 66526426767385) (lf 3342667)) (node (lf 7969714099905612644488) (lf 33539064487963) (lf 1941733) (lf 3359103)) (node (lf 1417385) (lf 127008023109831) (lf 1666395641519816754) (lf 14630469667)) (node (lf 4094042157) (lf 1728595) (lf 3244301) (lf 136353267253326)))) (node (node (node (node (lf 89070240874630) (lf 16107044965) (lf 89070240874630) (lf 89070240874630)) (lf 11812593834) (lf 981902380739747986) (lf 3162407)) (node (lf 14161436819) (lf 31339772796951) (lf 12765570287955625001034) (lf 3260771)) (node (lf 120407060603019) (lf 4094124061) (lf 66527500754985) (lf 126453501706256)) (node (lf 100616656707719) (lf 58829979623499) (lf 1117027414004498644) (lf 15369355310))) (node (node (lf 106507) (lf 132503030849709) (lf 16443449557) (lf 3408183)) (node (lf 5838675991) (lf 66524279136309) (lf 121510733455517) (lf 3244397)) (node (lf 221207) (lf 175925618933792) (lf 58830516477995) (lf 131951596797976)) (node (lf 7046897705) (lf 13758980237) (lf 136904768684216) (lf 133053121708086))) (node (node (lf 112710479126669) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3473729)) (node (lf 118209782145159) (lf 101717107875993) (lf 63229100089443) (lf 3408249)) (node (lf 319523) (lf 56630687899719) (lf 202317723697256) (lf 131951865233436)) (node (lf 90067113590792198824411146) (lf 13893181585) (lf 3195139) (lf 868419))) (node (node (lf 9731940489) (lf 4094107701) (lf 16711885015) (lf 3162451)) (node (lf 7969822190145161560200) (lf 1414163272302936090) (lf 1612345848116297798) (lf 3473791)) (node (lf 1876141) (lf 963883583378350214) (lf 16443662515) (lf 15436374118)) (node (lf 11879686315) (lf 50033618214931) (lf 3490073) (lf 126458199326806)))) (node (node (node (node (lf 319495) (lf 16643981413) (lf 319495) (lf 319495)) (lf 3288719405) (lf 1744981) (lf 3309867)) (node (lf 86321931657363) (lf 1396146124410372118) (lf 14832853203) (lf 3408231)) (node (lf 837755303000948874) (lf 499741) (lf 108807751488355205353373736) (lf 136349106503696)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 66528306077753) (lf 133052584837166))) (node (node (lf 2885902347) (lf 132503030833297) (lf 9003002018649834406036) (lf 3522871)) (node (lf 47832446984211) (lf 66524279136297) (lf 995415378645057692) (lf 3441009)) (node (lf 2214830105) (lf 811075) (lf 1630361895557480490) (lf 10940022812)) (node (lf 15637749927) (lf 14832738445) (lf 1794235) (lf 119859250413626))) (node (node (lf 139271) (lf 102816485367955) (lf 118211594469526) (lf 3178821)) (node (lf 963870386017198214) (lf 136901614182553) (lf 1089997568963535010) (lf 3539321)) (node (lf 1368227) (lf 56630687883271) (lf 16175177961) (lf 12214255651)) (node (lf 96218878664843) (lf 1974477) (lf 3293443) (lf 117661569302606))) (node (node (lf 3422740499) (lf 12416622771) (lf 16711885013) (lf 3408215)) (node (lf 3959660571) (lf 12550824107) (lf 128108608643271) (lf 85771570872336)) (node (lf 30239724216359) (lf 5973286983) (lf 1099011914909499570) (lf 16107462768)) (node (lf 12684992653) (lf 102158438002440724053245970) (lf 3375389) (lf 136353804124246)))) (node (node (node (node (lf 10134560903) (lf 133056342933606) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 6241853525) (lf 3178801)) (node (lf 117108525670547) (lf 100617327796375) (lf 1810525) (lf 3178857)) (node (lf 85837127663781805736280076) (lf 103915929829532) (lf 136904835915977) (lf 100065759117336)) (node (lf 8486322021408760414342) (lf 113263389532298) (lf 1693419988130136120) (lf 113261912113206))) (node (node (lf 11476885643) (lf 63225610018867) (lf 47834326425623) (lf 3440955)) (node (lf 47832446984199) (lf 66524279119897) (lf 6376054863) (lf 3359091)) (node (lf 270361) (lf 1745097) (lf 7315742797) (lf 10469531676)) (node (lf 15637881001) (lf 1504253957890457670) (lf 7315628093) (lf 12483117114))) (node (node (lf 5301985297) (lf 6863008549520194945170) (lf 66526426882121) (lf 3162439)) (node (lf 84628054252200188107210760) (lf 1116994424628641944) (lf 893029) (lf 3391869)) (node (lf 434217) (lf 118211393167559) (lf 64329148555347) (lf 13825064995)) (node (lf 1417261) (lf 1646737) (lf 3482023) (lf 126457662455886))) (node (node (lf 5570453523) (lf 12685090997) (lf 14564270233) (lf 3359067)) (node (lf 6107127827) (lf 1548349) (lf 127558852821158) (lf 100065222246416)) (node (lf 56628540203047) (lf 14564270279) (lf 7852679221) (lf 16644333688)) (node (lf 3288719403) (lf 118211795902611) (lf 3490079) (lf 14630600794))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20be114821d0df9 0x20c60a7815509e1 0xf0a419c383068d 0x20bc2aa483586fa) (w 0x20e63748694906f 0x19242fcc6e90bf1 0x192241ec1331077 0x414099483f8dd2)) (q (w 0x194e2f186529083 0x1934421c6d30da1 0x1b4436986b6908b 0x211e37486188da3) (w 0x1ef2424c5070b35 0x1722425c7fd020a 0x1b9a426c5e50dce 0x20e4366484f8dd2))) (q (q (w 0x2146283884909de 0x182a31dc6e90c75 0xcec0b0865b0d12 0x21562ef869a90a7) (w 0x213c366485789ea 0x212442cc5c9109f 0x2176366859c90b7 0xa9230cc83f0c31)) (q (w 0x6dc295485f8556 0x218e1d5883290c3 0x1b9c432c6e90d65 0xf241e7834690cf) (w 0xf3e2f186008793 0xcba434c17f0409 0x1bc42e4486b843a 0x17242f186f290db)))) (q (q (q (w 0x1d3a300c60110df 0xc143a24871860a 0x29c15248738656 0x21de43183c290eb) (w 0x20da43cc39d0785 0x16642aa48378a0e 0x180c36c862290f7 0xa42311c161049a)) (q (w 0xc1c194487d856a 0x164e141859290ff 0x22062c1830b0b85 0x1152441c3b30ab5) (w 0x1a52442c37d0706 0x21962a7869590ca 0x221e29d850709e6 0x97a444c22f041d))) (q (q (w 0x18ec324425f84ee 0x179c36585ea9117 0x1a1c36586588bcf 0x13fa253c4a70676) (w 0x11d42d745eb832a 0x179436e46598a32 0x223635d866a8d0f 0x18c2336c68b0cd9)) (q (w 0x1b8432545dd8bba 0x223e19686318dbe 0x2246085810f001d 0x18f2449c6e90cfd) (w 0x22562fd863d8dc2 0x1d763ae88910f6d 0x4343b4c769001d 0x1d763ae81110212))))) (q (q (q (q (w 0xd1a448c8930db9 0x172244bc4ab0796 0x21bc31b46ed8dda 0x12ec25f87e890df) (w 0x186e2ef861a9133 0x1f5a44dc3c5068d 0x18b244ec4c30982 0x21142cf462d8dd2)) (q (w 0x227e3168648908b 0x178431a48a1852a 0x19e636986788c6b 0x1ba433a48a38bfa) (w 0x17f62ee85fc8ceb 0x1bba3acc759001d 0x178c30e48a58d76 0x229e0eb820e8c3b))) (q (q (w 0x22a63d082b50fed 0x1b7a455c1950551 0x17842ff48ad8dc2 0x17fe23a85aa8bc3) (w 0x58431c86db0c09 0x22be16982a48c73 0x182412785d50c49 0x1fb43b281728bab)) (q (w 0x22c632b833a8ecb 0x176e0b085db0c19 0x114a306c1db0425 0x65410848b3880e) (w 0x22de3708680916b 0x14643f746778cee 0x13043c448b98fe6 0x22f626087ec9177)))) (q (q (q (w 0x1fa245fc4c30f0d 0x84a460c4c1097a 0x20fc37348c3832a 0xc5c41fc5c9065a) (w 0x1d4418287c2918b 0x232618b8738918f 0x2012465c3170e99 0x141c27948cd897a)) (q (w 0x234626187e6919f 0xb2640b86390591 0x29231cc761001d 0x76c10740a584f6) (w 0x234e1ff84528ec3 0x14a20cec1570339 0x99246ac55b070a 0x1d2a2b7c27d0ade))) (q (q (w 0x1bc246bc7bd01ee 0x13a42d446f18d16 0x177c35c48d989ca 0x1aa637486a891b7) (w 0x1b442d048dd8d9a 0x72417748df8a9e 0x5a416e48e1861e 0x85410842dd85be)) (q (w 0x1b0e36986c285bf 0xcaa471c6e90d7d 0x18c618b85c50c62 0x23963d1817f0ff9) (w 0x18ba473c8e30d65 0x1afa317c6c10dc2 0x139c2a446878d0e 0x14ec28388de8a93)))))) (q (q (q (q (q (w 0x237e0ea820e8d7f 0xcac474c88b05d9 0x23b636c85ca91d7 0x23be0b080010c06) (w 0x1b02478c1c50396 0x238c36646c18dc2 0x23d615a882691e7 0x2150c23b0541)) (q (w 0xdca2e5c5cd0b96 0x22b435a45cd86fa 0x23de2bd85688d6b 0x7722e6c5cd0785) (w 0xae435f48f983de 0xacc15a87328d7f 0x23f644582ee91f7 0x23fe3e281c90f31))) (q (q (w 0x19121e6c3cd068d 0x15ec2e245e38bc6 0x24060bf84f48c8b 0x135e0ae84e309ad) (w 0xcba319c5df0c65 0x141c2d04903856a 0x1ae42ef864e920b 0xcac44f82928bbf)) (q (w 0x1ab635d86ac8d73 0x7cc10749078c82 0x6c410741f183e2 0x18ce319869a9213) (w 0x1aaa485c24505d9 0x241c29946ab8dc2 0x10a4208490785de 0x243e2f182ea921b)))) (q (q (q (w 0x195c337c6d90cdd 0x225a488c33b07ea 0x244e26588978952 0x24563ca821b0e25) (w 0x245248bc1fb043a 0x14ec2e34915905e 0x246e108882e9233 0x114c1af8469068d)) (q (w 0xd7c22a491d88ae 0xf0422a491f88da 0x247c48e8347084a 0x248e29d85529243) (w 0xf0a34cc6d30d31 0x12ac1a346d386ce 0x8c0138456924b 0x24a62168346924f))) (q (q (w 0x8e2495c03f041d 0x11b41a3492d82da 0xda422b492f88d2 0x24ce23e83469263) (w 0xd1a49ac23b0551 0xa0c2c84937884e 0x249249cc5a70b5e 0x8e410849258952)) (q (w 0x24f628285ae9277 0x169c2d581bf0a4d 0x155434a84f2927f 0x250e35685349283) (w 0x67244dc3cb1135 0x251615482a50366 0x17962f286dd0b8d 0xcec00088ed0cad))))) (q (q (q (q (w 0x8f412188ee8caf 0x58e0b1800e91db 0x24e24a3c3dd068d 0x132a4a4c5a709d2) (w 0x12e43eb494b8762 0x132a44cc8990fb2 0x12fc3c4494d8706 0x12e43c5494f8f0e)) (q (w 0x12942e349518f12 0x138c26a49538a76 0x25561bf836e89ab 0x16aa474c8e90659) (w 0x114a4abc5a7037e 0x1bfa4acc45706fe 0x5823c0c78100b6 0x7b442945d58baa))) (q (q (w 0xaf416184230752 0x47408f85c50b8e 0x19242fb86dd0656 0x1304057813283db) (w 0x108e12982a48753 0x167a4adc6e10bf5 0x213e2bd85c9109e 0x123c4aec8b70dd5)) (q (w 0xe4c32b495f8b92 0x3e40f6438d871a 0x14020f6c13b062e 0xbba4b0c38506fa) (w 0x11bc2294963912a 0x259e18b832a92cb 0xf92422c8450655 0xd0c19f84cb0292)))) (q (q (q (w 0x17962f2867e92d3 0x1a0233fc53b0a61 0xfa432b468192b6 0x11e41a3495b87de) (w 0x11dc499496b88fe 0x25b61eb89469267 0x25be1c880f90925 0x1c624b8c0f70265)) (q (w 0x115a4b9c6f50272 0x2424109497586ce 0x21be43782929213 0x1bf231ac6350cf5) (w 0x1804099497780ba 0x25ee2fe829292f3 0x13fa4bec0490089 0x19ea28ec1910a3a))) (q (q (w 0x1114378c5c90de2 0x2606300884092ff 0x1b844c1c6eb0b91 0x261e2e089858dbe) (w 0x26260c782cf054d 0x1b7e36f86e10dd5 0x25fa32ec65d0675 0x229434d46e1817a)) (q (w 0x13ba34dc4ef0b92 0x1a2c33d46eb90ca 0x172436f85c68cf7 0x21962f186f28dbf) (w 0x153a178c5c905e2 0x18da368c8490da2 0xae443746378caa 0x9422948a58162))))))) (q (q (q (q (q (q (w 0xf8c4bb497f88a2 0x263631b82969317 0x11424c7c4590b5d 0x11424c8c97f06e2) (w 0x94153499388b2 0xb442d74995804e 0x2666237893e932f 0x4ca4cdc429127d)) (q (w 0x24cc4cd499d817a 0x219c2e4499b868e 0x267e0a5871c90cf 0xa924d0c50709dd) (w 0x6cc2d749a38116 0x13fa4d2c52109fe 0x26a629089a78322 0x13f427f802706dd))) (q (q (w 0x26b61b585029357 0x218627e88610a05 0x149a4d7c5190b4d 0x26ce2d789b1836e) (w 0x26d616980c70549 0x120422280af0e39 0x41424949b788b2 0xcee32d833a9373)) (q (w 0x196e2778689069a 0x1aec377c6ef0b91 0x13d40d385168d77 0x11bc4c841a789de) (w 0x26f64bb87869377 0x1a0a4dfc47b0b55 0x21942e446838d16 0x270605e829290cb)))) (q (q (q (w 0x20da4e1c051024d 0x172437386e90d66 0x1b9e1e987950f22 0x118c16288c91089) (w 0x25a41f2814b0e3a 0x1ba626581350686 0x20de4a784691321 0x19aa422c86505d9)) (q (w 0x1aee1df866b8d76 0x21962e4895d0921 0x11424a7c351077d 0xacc197495d86ce) (w 0x29604180a4938b 0x99226ac15d09a9 0x55c0cd426582b6 0x163e274858e8337))) (q (q (w 0x13622c8c4e90b21 0x56c13144d982ba 0x7760ac81dc84c7 0x9820cfc157033d) (w 0x13a42c9426182b6 0x149e27285268b27 0x14a2295c4e50a55 0x56c12f452989ca)) (q (w 0x15be0ad856e84bf 0x74247cc15911f1 0x137428a41d182a2 0xd76198835c8a2b) (w 0x74a1cbc333072d 0x137428b41d382a2 0x161627085848a2f 0x932127c153049d))))) (q (q (q (q (w 0x54c125424d82a6 0x6160a781848497 0xfe22a3c4df0a8d 0xcd41fa43f9866a) (w 0xfde19a83f687eb 0x6220e7c151039d 0x53c0c34189829e 0xd6e198835a830f)) (q (w 0x134a1acc33106b1 0x55426844d382aa 0x210625e884089a3 0x188a4c4c0c71311) (w 0x1df4164462382a6 0x25a625989688593 0xe32478c15111e1 0xcd44ad438d8666))) (q (q (w 0x26de26089b692b7 0x24e3c13d1081 0x176400045d78bae 0x173e2e780008bb3) (w 0x22e8c5d10001 0x180c0b040018ba6 0x180e30281608ba7 0x582302c60702c1)) (q (w 0x182c0b046078c12 0x9d6315827482c3 0x17ba2e4c6f30b91 0x19542f845ef8d16) (w 0x182636c868c8be3 0x183a305c6d90cbd 0x1b64309460f8db2 0x173e36d85ce8c27)))) (q (q (q (w 0x1742301c6db0c05 0x1b2c30245d18d96 0x18ae358868e8c0b 0x232ac6b10d45) (w 0x1ac430340018d62 0x17d634485f48c0f 0x175a32fc6890cc5 0x1a2419d45d78d12)) (q (w 0x18a632386288677 0x3a2ecc6470bb1 0x594007415782ae 0x5760ae800e82cb) (w 0x3a0acc159001d 0x1dbc007415b82b6 0x198e3bd800e8c8f 0x3a344c777001d))) (q (q (w 0x1dfc007468b8e6e 0x1a3e3b9800e8d1b 0x5ca007c6fb001d 0x2c0b94007800e) (w 0x3600681728017 0x13420b9c33709a5 0x136c0b944d1866e 0x134626d84d082e7)) (q (w 0x2672269c4e309b1 0x130437044d98982 0x117c22d833a8d47 0x125409784468677) (w 0x260c37688b70cf2 0x1b2e1c8894e8d63 0x14ec2a746d98f0e 0x1e4c370c5070db7)))))) (q (q (q (q (q (w 0x1e544cd87990de7 0x19a645b86688df7 0x1e5439bc3d10db1 0x1bbc44688db0de6) (w 0x25443c9878b0f32 0x1cda3b7c7910f12 0x11dc49f86ef111a 0x1e443c489510ede)) (q (w 0x1e4c3c5878f068e 0x254c1e887948edf 0xc3c176863b0dba 0x1dce259873901f6) (w 0x1bcc35e83cf138d 0x3843ca86fd0e3a 0x132c21b83d107a6 0x1e443c987990ee6))) (q (q (w 0x97a070c0a70476 0x3842d5825f8536 0x11a422989910112 0x1e2c3c783470ede) (w 0x13542da87830aee 0x1cdc37386e881c3 0x1e244a886ef111a 0x213221bc7910f16)) (q (w 0x14ec2a786b3097a 0x26441e887950a0e 0x161c2188799086e 0x1e440708579085e) (w 0x1e4c3c5878f068e 0x10de190859c81c3 0x22b436685510b86 0x1bbc4c1884d11b6)))) (q (q (q (w 0x236c39b86fa8dcf 0x1e243c986ef111a 0x1e443c7834707fa 0x3841fe89510f16) (w 0x3862d9878f068e 0x56a010c0210339 0x1e52374c00b000e 0x1bbc46d83d70de6)) (q (w 0x1e443c580e1097a 0x1bee25e878a8de7 0x259a37ec3050655 0x1bcc3cc476f858a) (w 0x1e3c1eb893e8de7 0x22341e286d88ee7 0x11bc3c489510dde 0x3843c887730db3))) (q (q (w 0x1dce37987930f16 0x257a3bbc8b71305 0x143c429477b8722 0x19ac365477f8a1a) (w 0x1e1c4c884bb0f12 0x1e2c0708791078a 0x1e4437986d90f26 0x3863c9878b01c2)) (q (w 0x19ae002808b1289 0x3863b9856d01c1 0x154a36cc84d0c91 0xba429a46f390ce) (w 0x1dce2eb862685d3 0xa4a070c5b301c1 0x3e426c494f8c6e 0x257e4ae878692a7))))) (q (q (q (q (w 0x1bba4cdc4bb12a2 0x1e4c3ca867f0d5a 0x10041fe8950933b 0xf4c41785528803) (w 0x272618a85da938f 0x3ec2e388910925 0x21824e5c30f094a 0x19b426683bf0692)) (q (w 0x24cc3c7886d133a 0x14ec4e5873912d2 0x1e1c1c887830f2a 0xd1c2da85b30f16) (w 0x26763c980e10f1e 0x195a4e6c587135d 0x26724e7c3530696 0x1b7a4cec7871316))) (q (q (w 0xcb236fc7950a76 0x271c4e8c3070bbe 0x25724e9c3d3105e 0x14ec4e949d587fa) (w 0x271a4ebc79513a7 0x1e5429d884d0d66 0x26744e3c3d10f26 0x12ec234895e933b)) (q (w 0x1e2c4ce840112a2 0x1e3c1a380e10b66 0x1006433854e81c3 0x25ba433c4a512dd) (w 0x1ce446484a50bca 0x2326045840e8bcb 0xcba4a8c6b50b85 0x1924196495f8db2)))) (q (q (q (w 0x26762ec867292df 0xf144de49d987ee 0x38607089bd87b2 0xea24edc3d912ed) (w 0x1b7c3c949dd81f2 0x217e11d885e8dbf 0xea2379c53b0de5 0xdb422b46018c02)) (q (w 0x273623b89cc93bf 0xfb439b8669091d 0xf443c383910976 0x278644884908e6f) (w 0x17124cdc99b0f15 0x3ee18780fb13c2 0x26142e0853b0f25 0x1e5c3cc857b0f2a))) (q (q (w 0x1e2c25e849f01c2 0x27863c783470952 0x1e5c39bc7370f25 0x26424f1c79101c2) (w 0x127c4f1878907a2 0x12a43c58427085a 0x278e4f0878f068e 0x224c36e83170b89)) (q (w 0xf443c38391091e 0x127c2bd878907da 0x1ce43c980e10f2e 0x1e64254878b0966) (w 0x27964f0878f068e 0x1e4c4c188b710cd 0x278c4f2895d0f0e 0x12cc39c8427085a)))))))) (q (q (q (q (q (q (q (w 0x1e3c1a384a90f16 0x266c1e8883693c7 0x109c21689e113c6 0x20de3c783470952) (w 0x1ce424f83170dbd 0x26bc39b87909337 0x12cc24f87891336 0x3843cb84a90f16)) (q (w 0xd1c2168431106e 0x14ec2f247378f1e 0x25743c387930bcb 0x266e3c78795127e) (w 0x1e443c984cf0d35 0x11441a4899b135e 0x1e2c25984270e6e 0x141407087970952))) (q (q (w 0x10b421888370b4e 0x1e2c25e878f068e 0x1a6e3c783470952 0x129418b888f0b89) (w 0x1dbc38e47378af6 0x20bc372814b0ca6 0x129418b87370b8a 0x21d2372c1350af6)) (q (w 0xb14427476f8476 0x21d62bc8564906f 0x223e30186a10a29 0x133c42488dd0cfd) (w 0xfec4c848dd8af6 0x2bc09b89789337 0x278e09e83a893c3 0x22ea372c6e50e71)))) (q (q (q (w 0x5244bb49e588d2 0x1aee1c886ba93cf 0x262c3ca89690dc9 0x1a6c3cc84cb0f0e) (w 0x3843cb878f068e 0x17411549e9938e 0x14ec4f5c6030c42 0x170c0d481e9057a)) (q (w 0x1b74183832d0656 0x1d543c6884d0c92 0x275a4f6c57b026a 0x27b43c389d787a2) (w 0x1e2c2db87930f06 0x1a6c265813513d2 0x27a607087970f32 0x214a07dc4a501f5))) (q (q (w 0x1e5a4f6c5450a86 0x11643cc80e1106e 0xd1c4f484790e3a 0x22b42e148378f1e) (w 0x27be37d883693d3 0x14ec28384cf0dd5 0xf444ae87950f22 0xfec2288349117e)) (q (w 0x27bc3c989e51176 0x3843cb8799106e 0x179241bc78f068e 0x11dc3c3879512d2) (w 0x1e4c41b878f068e 0xaac2bc85aa8bcb 0x262c2f248bb8b8a 0xc1c41f45e58f0e))))) (q (q (q (q (w 0xcbc2ef85549317 0x17964e385e493cb 0x1e2405383fb08a5 0x1c7407b89e112f2) (w 0xf944b4814b0e72 0x132c2db8783026a 0x1a6c3c7834708ee 0x271e2f2878b106e)) (q (w 0x133c3c4835109dd 0x146421487911376 0xaac2d785ab0a0a 0x1bb432486990656) (w 0x271c1838135109a 0x1a6c26587870f26 0x20dc3c7834708ee 0x16dc3c180e10f2e))) (q (q (w 0x1e0c4eb85e50f16 0x17943c585b70f26 0x11dc34d84cb026a 0x17963c78347106e) (w 0x16dc3c989d30f05 0xf443ca84cb026a 0x179445f86fb08ee 0x1e3c1a3869b106e)) (q (w 0x3e425284908bcb 0x19ae047866a8d37 0xd723c8c9bd0bc9 0x5d427f435d8032) (w 0x6bc28a49bd8a0a 0x274e29d85c0938f 0x1154228808b0825 0x151e357854693af)))) (q (q (q (w 0xefa28dc51b09f9 0x32c22a435d86ba 0x197403185d88d5f 0x27be1d283be93c3) (w 0xefc01a80150bb1 0x27ce1a484fc93e3 0x1e41fc89f10ce5 0x14c24f8c441088a)) (q (w 0x271c2cf49f5877a 0x1fc1fa49c78b36 0x277a4fbc5670aca 0xc1c2e149df819e) (w 0x27ee1a4845493f3 0x27f61d383a50a61 0x3aa4e9c57b13a5 0xe0427f49ff814a))) (q (q (w 0xdb422a4a018a06 0x28161b283469407 0x25b2503c649065d 0x282e3c78a098686) (w 0x20de50583dd106d 0x20dc3ca853b13f1 0x22b43cc87970af6 0x20de3c187931306)) (q (w 0xcb4162899f1229 0x1e6409a83070656 0x89c161887e933f 0x282e2d9883693f3) (w 0x38419f878f12d9 0xba42494a0d906e 0x1e4c36f83910a76 0x22dc505878b0f06)))))) (q (q (q (q (q (w 0x28343ca89830d56 0xba424f894c85d3 0x28342e48653133e 0xba63c1883701c2) (w 0x25b236fc3d70bc9 0x1e3c36f8783867e 0x20de05d838c8dbf 0xba24cfc3510881)) (q (w 0x12940f64a0b8b6a 0x1e644f386e483db 0x127c4e987928dcb 0x16dc3c586e5129a) (w 0x260c45682e90f22 0x1e643cb86df0f2a 0x1b7e1ef897685d3 0xca2174ca0b05d1))) (q (q (w 0x16044f682c3044e 0x16062e385c50b06 0x132a372c5430a9d 0x275a3c5c96d08d2) (w 0x275a3c8c33f06fa 0x1b223c9c33f06c6 0x12bc1a347958bb6 0x18540e844af8962)) (q (w 0x9c0cd44b18c0a 0x9920cdc4ff09fa 0x1e6615482a704ee 0x218a4a6c2ab065d) (w 0x2d42234863884a 0x11ac1a3497787e2 0x147c27e446b88e6 0x282e0678a0293cf)))) (q (q (q (w 0x283627e837f1355 0x11ee241847b068d 0x14644d784311271 0x10b41d888328907) (w 0xcfc29189388763 0x148e183832a885b 0x69a419c3070659 0xe1449c4a0f8d4a)) (q (w 0x276c2f24a11867e 0x276e174878f1422 0x284e2e98613039d 0x285637686c30ac9) (w 0x278250bc50509f9 0xd4c1a583eb07e2 0x1e3405789b70886 0xe8c22c87550f0a))) (q (q (w 0x21b433d84810e3a 0x11bc3c4878f1266 0xba63cb82e913b6 0x1d5606682590551) (w 0x17923c2c2cd0b55 0x15523c6c33f0686 0x5a42c849b793a2 0xfb44cf49d18a4e)) (q (w 0x16243c246f18de2 0x267e05681328f0b 0x38617486df01c1 0x1882174c36709f9) (w 0x176a310c22b0c06 0x15e42d846df844e 0xcfc1af89d693b7 0x26e04d809093c3))))) (q (q (q (q (w 0x1b7a50cc3e708ad 0xa342ce46df8446 0x287613486229437 0x24a250fc34909dd) (w 0x1e542c24929875a 0x102406684528f2b 0xf1e1e383cc9443 0x24da1e6c0bd1081)) (q (w 0x189412543ad875a 0x289624c83c29447 0x26b235cc2450d71 0x10942094a278332) (w 0x1154045895c9453 0x21c4ba4a2b86ce 0xe244304a2d811a 0xd844f34a2f89fa))) (q (q (w 0x28c61f6844293cf 0x1682519c3ed0881 0x1e3444d485990b2 0x3863c780e10f0e) (w 0x19de2478677088d 0xbba3c3c431068d 0x18dc14a478f8bc6 0x28de28c84fc946b)) (q (w 0x164251cc3c51265 0xa142d44a3b885e 0xebe1d78050947b 0x28fe011808b02ad) (w 0x1152520c36908a9 0xb143d84a4388e2 0x291e36c887e948b 0xbbc524c1c1041d)))) (q (q (q (w 0x115421288769497 0x27b2498c93106d2 0x248a289c5110a26 0x1a43cf4a4d8bbe) (w 0xaf4189832a949f 0xcac13885c494a3 0x8642e94a538626 0x23f44194a55842e)) (q (w 0x40c2eb48fd860e 0x12cc1a34a5781fe 0xaec1954a59896a 0x8640b04a5b8602) (w 0xc144b74a5d842e 0x2c3ac496f909a 0x1cea52fc7a7001a 0x1c52f4a61862e))) (q (q (w 0x298e02e879e94bf 0x103a532c235041d 0x67c1094a67884a 0x1fc3114a699212) (w 0x84447c821294d7 0x29b60c684fe91f3 0xe82464c4251191 0x1e9c52f4a6f8756)) (q (w 0x274084812494bf 0x29ce0c6820a94e3 0x48c09281f700a1 0x29de17f832c94eb) (w 0x29e60ba82150419 0x24e649c89d1127d 0x1152473c8e70a9d 0x13d24e8c451147e))))))) (q (q (q (q (q (q (w 0x83a319c2950c66 0x8544194a3f8ab2 0x2124479856494f7 0x13c40fe853291e7) (w 0x236c42a86ad0aa2 0x29fe1af83c294fb 0x1152450c8a1065d 0x2240ad4a819452)) (q (w 0x67c0b381dc9507 0x29a401f88f914d2 0x218e4318454950b 0xdc2543c5410b85) (w 0xdfe22b845306fe 0x78c4774a89880e 0x8a452688329517 0x2a361cf849c949b))) (q (q (w 0xa9a547c19311f1 0x55c1094a91832a 0xacc4504a9382b2 0x2a5e1b38502952b) (w 0x5a40d982650549 0x115a54cc799033a 0x5e44774a819502 0x133c2b241798302)) (q (w 0x2a6e1af89388303 0x14142bc89510aa1 0x20624a8c5af0b56 0x1b042b44a9d91b2) (w 0x2a7e30e82048ad3 0x2022550c2450521 0x2a8e27184e505d2 0xd9c369886312e9)))) (q (q (q (w 0x186630c820490c7 0x2a9619b84db11dd 0x1402553c38b0a6d 0x914175450186ce) (w 0xe0422a4aa98392 0x11644fd4aab8712 0x2ab62bd859c93f7 0xbaa557c51909fd)) (q (w 0x226a185c23d0616 0x28e42654ab18966 0x24d60ba89349473 0x16aa559c53b0b85) (w 0x133c2b34ab58862 0x2ae602e8712956f 0x1743804abb8fc6 0x1c1255fc7b3157b))) (q (q (w 0x382560c06900b6 0x11bc44e4ac3917e 0x2b1e05e8442958b 0x2b263d980f70e81) (w 0x2b2e3e080f70e9d 0xc1c487c90f0b91 0x73c2eb8616959b 0x2c0038662839f)) (q (w 0x55c1054acf902a 0x2b46005800702b2 0x2b4e17e85b504c5 0x84a568c00d15a1) (w 0xecc2a44ad58326 0xa6416d4ad78ab6 0xdba16dc1b304ee 0x6cc1054ad99402))))) (q (q (q (q (w 0xd242814adb8372 0x2b7e213840e95bb 0x6ce0dc81b30421 0x5ca4e5c3911395) (w 0xefa570c5db0d26 0x64c1544ae38722 0x28ac2d282e895cb 0x2ba62bd87e495cf)) (q (w 0x2a02575c57b0e29 0x252c25b4a818b6a 0x2245694aed8996 0x133c3d44aef85fa) (w 0x2bce17d821295e3 0x2b6a57ac1970425 0xedc0284af785ea 0xcf419f84b6876f))) (q (q (w 0x114c4bf80d095f3 0x2bf60cb821095f7 0x2bfe2da84d309fd 0x2c061ec83df068d) (w 0x26c2581c0230421 0x26c62d485ab0712 0x1644217833f1365 0x141c2a849b39362)) (q (w 0x156a583c21d160b 0x13dc2284b098a32 0x260c355853289ef 0x2c361c884929617) (w 0x1baa1f0c3e1068d 0x141b84b0f8a76 0x1002588c41313ae 0xe2429544018a76)))) (q (q (q (w 0x9321c4c5a5037e 0x1844313818902be 0xbbc00b807b0bae 0x211c31d820505d6) (w 0x57e0e483290c92 0x192431d803105dd 0x57e0e4832902be 0x13fa0c4c1c90a65)) (q (w 0x1420745218a42 0x215c377436f86de 0xfb433b4627899e 0x1f1423187208cef) (w 0x1ec4231871e908f 0x2c4e1c2852a90af 0x7e60b781f911a9 0x99258ac49708a1))) (q (q (w 0x15c613e8571011e 0x28fe1c28a3f0a4d 0x2c5e19f834307c9 0x2642343c6870b85) (w 0x99258cc4510702 0x99615382a30112 0x2b0258dc1c10411 0xa8a58ec3d107c6)) (q (w 0x84258fc26505e6 0x20d2590c1bd036e 0x2b5a591c33d0742 0x4dc4cf4b258a4a) (w 0x2c9e05080ee933f 0x2322531ca630dfd 0xf41d748c98896 0x26e625e89b8875f)))))) (q (q (q (q (q (w 0x1ba2538c31914e1 0x130456346e9801a 0x28c625c8a30958f 0x1b2a572c0cf15c9) (w 0x12f434d46cb8976 0x219e25d88668d37 0x1e4a3c8c3830f21 0xd042164b2988e6)) (q (w 0x25de2608976885b 0x2a924eec13713b9 0x12ec3784aa582aa 0x73e0a881ce8de3) (w 0x2c924d8c8d91361 0x137c4f6416782ce 0x144e26e851293db 0x1dfa0bcc14f02f1))) (q (q (w 0x1304300477f89ba 0x1ac626186b08c03 0x35606a800501ad 0x278206bc4b91465) (w 0x16dc540447388e6 0x1dee25d877a9467 0x28fa25cc4b90ced 0x17a403546779212)) (q (w 0x64c3cc406b8ba2 0x28fe26784f08bd3 0x152200ec01d0309 0x62c5684185867a) (w 0xd4427945498422 0x2c960ba82109503 0x156a595c50515ad 0x1152273c4e509ce)))) (q (q (q (w 0x62c46a437186e2 0x14a22adc211032a 0x6544d84185830a 0x2c8e59183728a53) (w 0x14aa596c529054d 0x16a2295c4ff1402 0x9f41524a018a32 0x141c4164b2f8b52)) (q (w 0x141c4134b31903e 0x345494b339036 0x343464b358016 0x2cde40c80070016) (w 0x1fd256ccad90a05 0xe4429b4b398af6 0x162e2c585769677 0x222259ec5790aed))) (q (q (w 0x22442e24b3f83aa 0x32c15248918d36 0x2d0e1f685649683 0x20525a2c4b5125d) (w 0x2b3a5a3c8190af6 0x2c006868d0af6 0x572346cb47000e 0x138c003800b001a)) (q (w 0x2d2e0ca852a9693 0x55a5a6c2510dd1 0x10a42c84b4f801a 0x2d4e2bd882896a3) (w 0x2d563a884a51005 0xec5abc1e31425 0x15ec3d84b5982a2 0x215e42b87a096b7))))) (q (q (q (q (w 0x16725aec4311271 0x10144bf4b5f8a0e 0x3d407985d896c3 0x3d618b891881e7) (w 0xa9235ac6b51245 0x2d8e011818f169a 0x8425b2c1d50415 0xe0c2d74b678326)) (q (w 0x9442c84b69870a 0x21c1524b6b84b6 0x2b5a5b6c25905fa 0x3341524185830a) (w 0x2dc60ca82a296df 0x27c24c2c9850c89 0x28ec2d749f186a2 0x166a5bac5a916e7))) (q (q (w 0x144e4f6851308be 0x159a5bbc2450525 0x10a44bf46878d0e 0x1c9a5bcca3b0b22) (w 0x130c3914b7b897a 0x2c003868e96fb 0x5625bfc80d001a 0x18e25c0c00d000e)) (q (w 0x1f74006800b000e 0x2e1607b87449707 0x1ff20cdc5190335 0x4145c24b87899e) (w 0x2e260cf8210970b 0x1c9249bc93712fd 0x1eaa5c5c0bd015a 0x1cf25c6c79b0392)))) (q (q (q (w 0x2bc3da4b8f81f2 0x2bc3d04b918e42 0x3a5c9cb8b0e3e 0x1c3234b958016) (w 0x2e5e404800b001a 0x1722567c00d159d 0x5fc4104a9f953e 0x2f414a4b998f62)) (q (w 0x8140198a8a9737 0x2e7607b899e9517 0xcaa5cfc21d0659 0xa5a5d0c2b3027e) (w 0x9c40b042438486 0x5625d1c4e1034a 0x1b22064c0c50192 0x9b412685850c52))) (q (q (w 0x13a427285a6849b 0x2e9609f872a8c53 0x22424afc2b512bd 0x1c1a448c317094a) (w 0x2ea63c48ba780b6 0x1b224e4c3131391 0x2eae13885850dbe 0x2b825d6c55d04c9)) (q (w 0x2b862e1857b0b06 0x61a4d6c1971359 0x2c84295401b8036 0x165c2e14baf89fe) (w 0x16f42a84bb18aa2 0x106c4884bb38b3a 0x7045534487890e 0x268400e84f09223))))))))) (q (q (q (q (q (q (q (q (w 0x174c41c860f0a0e 0x2a9e3568532803b 0x192a5dac1050fd1 0x4042e549e993d2) (w 0x11f41eb8526976f 0x2ee62d485ab1266 0x14825ddc4810b55 0x18142a34521831a)) (q (w 0x181629d8b0a8a8f 0x1722585c3e30e0d 0x8bc3b2478f8f1e 0x8541074bbd8466) (w 0x4c41764a47948e 0x18b431d884d16ee 0x4c63fa8245060e 0x25ac26584b31601))) (q (q (w 0x5045264bbf87b2 0x1d0a5e0c3d30e0e 0x50409d8707177e 0xcac3928bc3826a) (w 0x1fb409886491742 0x19c41fa4131860e 0x159c2b586070afa 0x1b040e380fd020a)) (q (w 0xc1c4c18acd108a 0xf445e087f287eb 0xab41fa889d1783 0x1fbc26781310562) (w 0x1fd412287630fd6 0x4c43d043f58f42 0x2f1600b82968263 0x1b7442683d31139)))) (q (q (q (w 0x254411485c30e0e 0x16ac45c85790a76 0x291a45cc4810b5e 0x260c31e82ef0382) (w 0x2f0a523c105060e 0xa3c4bc4bc38fda 0xacc3928bc3108a 0x1fa44608105148e)) (q (w 0x291e18387a10b66 0x2f0e09f8bc30e49 0x1fc41fa84eb1171 0xaac45482b30e4a) (w 0xc1c3d08a470262 0x14b424941318f6a 0x63410843f58b8e 0x291e0ba820a9173))) (q (q (w 0x3a25e3c5e31495 0x172a5e4c14b0902 0xf144b54bcb8172 0x2f3e2d988c0979b) (w 0x174a5e8c63b1495 0x11dc265460f8c1e 0x11e45804bd392da 0x21125ebc4cb17ab)) (q (w 0x8744c54bd9848a 0x86c58587f297b7 0x2f7e4c58bdd843a 0x4c43da87891786) (w 0x1fc455487f497c3 0x20cc324863b0b66 0x23045ee8bc3060e 0x1e243d087b517c2))))) (q (q (q (q (w 0xde428b41318262 0xa5a28bc4f109ea 0x3f45db4aa9825e 0x5dc5f0c5d3176f) (w 0xc2c554830d02fa 0x178c31b82f105d6 0xf443f941778b92 0x2cc5e54aa98a76)) (q (w 0x2f8e1ec89329797 0x175a487c1c9121d 0x8125f2c06500c2 0x7ac2a941c38386) (w 0x17c3834be783ce 0x2fa60e088c280bf 0x224c45683f505dd 0x224e324864b0c76))) (q (q (w 0x1fc434283911371 0x26e63da8105178e 0x28721edc3db07c1 0xf8617782eb00f6) (w 0x28764d8827d1365 0x18ec420876f05d9 0x41419686490bf2 0x2fae267856a8edf)) (q (w 0xf824d3c1bf134d 0x57c32482c30c76 0x20fa0afc1c9065a 0x1aac29b4bed843a) (w 0x145a5f7c4cf1306 0x292a5f8c5db0d4e 0xa8a525c7e9020a 0x292a5f9c27904fe)))) (q (q (q (w 0x196a525c7b50b66 0x106c3eb81610efe 0x27f42b28aa90a82 0x2ce44c284cf0b86) (w 0xcac1618a4b0fea 0x1aac360869914a2 0x85432486dd0c7a 0x262c42689830dda)) (q (w 0x1fac3e487ef0fe2 0x1fdc3da83070ec6 0x20cc10a88b48cb7 0x1ed432d86d91497) (w 0xf4444c465b8262 0xddc2cd48998b66 0x1dfc2438bf589de 0x1fc12089fd0a82))) (q (q (w 0x2adc32285c30836 0x238c45688430302 0x192c32688390d52 0x22725fbc4cf0c92) (w 0x2fee32d8bf987a2 0x27e436e82230039 0x2fdc2e18a511066 0x16cc3fa8b39099e)) (q (w 0x2fec3f9853b1182 0x1fac3e487ef0fe2 0x1ed4183828b0ec6 0x1e2432d81310fee) (w 0x14ec5fc87f2803b 0x23042d98b390b86 0x292c32588ad0fe2 0x4c43c4865b003a)))))) (q (q (q (q (q (w 0x763fb87b5060e 0x2ed232dcbdf0f69 0x2c2a5dac7b50b66 0x1f242a0815f0436) (w 0x4c414587630fd6 0x6220afc7b5060e 0x85c35686dd15c2 0x23f4320863b0432)) (q (w 0x2ed40e4830705de 0x196c00e415f82be 0x20cc2ef8b068c83 0x22643f9821d0a76) (w 0x743fb87b50fde 0x57a2efc7f10c82 0x1ed42ae87630fd6 0x8745da88fc82bf))) (q (q (w 0x177c275815f0fe6 0x1fdc3da87f10392 0x2fe4320415f803a 0x14ec4f488328bbf) (w 0x1fc42ef87f3043a 0x1fdc00e815f1672 0x1fca00ec7b5060e 0x170c5de815f8a76)) (q (w 0x1dc3b7824d059a 0x128442082ed042a 0x17e431d8bd1115a 0xa2c324864b1126) (w 0x4140988595060e 0x15e45dc424d8f6a 0x2aa410885c30316 0x9a453545df8fda)))) (q (q (q (w 0xbbc17681c70c83 0x19c03c89d88c97 0x190c2f0884100c6 0x26e424a84a10c96) (w 0x1a142ef87d70722 0x6a45e88bc70dba 0xcac52582150556 0x1f24082824d1066)) (q (w 0xc1c14587630fd6 0x4c43f8801d0f6a 0x9363f485b90aba 0x7240828bdd11f9) (w 0x1ed43f4824d0f12 0x57c2e1424d8fe2 0x16a449985791106 0x1a6427885050b5e))) (q (q (w 0x21340ba86ed0dba 0xaac3f78211099e 0x20cc1958a4b042a 0x1e242d987f50db2) (w 0x743da83070fda 0x7612687f10262 0x720afc3e30fe5 0x2f043f8401d8cb6)) (q (w 0x7600e87b5113a 0x2c12126cbe514b9 0x99221bc507086e 0x24cc26545df8316) (w 0x196e05382a68c97 0x72342c14b17ad 0x12cc4b6401d9786 0x1ed615a873a8db3))))) (q (q (q (q (w 0x93a441c3ed11ed 0x8b446f48938ee6 0x17442f981069133 0x80410880e08be7) (w 0x224a47ec21502ea 0xcba449c15300f6 0x13624dcc2b1044a 0x1d024bdc0bd12f6)) (q (w 0x1a43f049d9862e 0x29ae1a889009497 0x17ca554c2ad0ba5 0x1c4a570c06300ce) (w 0xfb434d4b0b80b6 0x2ee62188b6a976b 0x23ee47d8a450e3d 0x2b3a522c00b1701))) (q (q (w 0xad437f4acf902a 0x55c1514b818e2e 0x29621a80a49783 0x20025e3c3170e9d) (w 0x16ba5e8c74f01f2 0x1a43d94bd78556 0x2f7e03480e097bb 0x1e3a5fbc19104c9)) (q (w 0x414183898b03fe 0x2fee28c85ae97f3 0x2ff63f480bd0f45 0xd6a5ffc0ff0cad) (w 0x1408c4c0186ee 0x21ac5e341198006 0x345ca4c038656 0x4143cd4b95800e)))) (q (q (q (w 0x43c0858638980b 0x2f060ad8bc0980f 0x209a604c1b5054d 0x17b406048ff91fe) (w 0x17b610e895e8183 0x175a605c35109e9 0x14ec3f14c0d8066 0x1ed43a94c0f8fc2)) (q (w 0x1e7c15a87e68f6b 0x297c15a8b369823 0x1c006868a94bf 0x34344468b8016) (w 0x214a59bc00b000e 0x214e3ba880f0fa2 0x48a010c1b50041 0x3b218ec31d03ee))) (q (q (w 0x5d456e4c099812 0x304e1f5865695bb 0xe5608183950929 0x28fa0f7c1ef1489) (w 0x1a43f14c1582fe 0x1f045af87c4982f 0x7244114c198f7a 0x27fc5a04c1b8f82)) (q (w 0x3dc37b49ff8196 0x1c3b44c1d8e02 0x2cda60fc00d0016 0xd4440e4b379022) (w 0x307e3fd8c1e9843 0xea25cac70d1729 0x1c32611c7231592 0x1a43ef4c2580b6))))))) (q (q (q (q (q (q (w 0x28c44518840984f 0xa7422785029147 0x1c2408287009853 0x112615c13300b6) (w 0x43c24e4c2d8736 0x115421283c6985f 0x13ac4ba83671546 0x30ce42788289863)) (q (w 0x2fda61acb1305d1 0x139427e4bf782d2 0x30ce619882a986f 0xd9c4ae842913ad) (w 0x30ee1b384549873 0x2d3e0058007169d 0x255261ec50710b1 0x1c9a4aac025089a))) (q (q (w 0x30c2114c3f8b66 0x23644d982648847 0x3106283840084cb 0x20a44118b53156d) (w 0x206c2bd8ab29887 0x1c5a559c81d103e 0x1d12622c7e700ba 0x261a623c9711082)) (q (w 0x16dc3934c498a76 0x6440de84fe9897 0x1a2e3a4868a989b 0xaa627c9191001) (w 0x1732076c0ed1812 0x53c5d14c098082 0x1e0e1a087829747 0xe52571c4bb15c5)))) (q (q (q (w 0xb345974395897a 0x235627388d4965f 0x284a508c3411421 0x5445ab4a1382a2) (w 0x151e26f854696af 0x2efa243c335090d 0x54c4764bbf828a 0xf6e0b783da91db)) (q (w 0x28724d9c8d91365 0x12ec5864a1d91b2 0x28461c18a108977 0x207225fc4bf13e1) (w 0x1c424f8c82b1886 0x310e2a88b0d8a76 0x314638b84630de9 0x314e37a805d0e45))) (q (q (w 0x1cf262ac0af12e1 0x127262bc7b7094a 0x1bda62cc4cb084a 0x127c342413d827a) (w 0x317609b874e98b7 0x2c0262fc13712e1 0x4f2630c6850952 0x25b209ec973026e)) (q (w 0x1ff24b9c4cb08f2 0x318e2228a3106a2 0x56a632c53b1609 0x133c4794c6784b2) (w 0x288e0008a2291e7 0x31a642c884f1661 0x31ae3f784630e55 0x2352559c30f1565))))) (q (q (q (q (w 0xe1c0154185830a 0x23566348c32870f 0x1ef43958c550e95 0x31743974c698fde) (w 0x7e60fc818498bb 0x1c3a104c18b0411 0x1743884c6d80ba 0x31c602e87e298df)) (q (w 0xd24491869509e9 0x133c34346958786 0x2acc3a54c738af6 0x19941ac4ab38f7a) (w 0x315e62b864498eb 0x153a2efc1690bbd 0x6dc61a4c7793da 0xbb20dbc2e9152e))) (q (q (w 0x251a61ac30f01ee 0x1bd24a3c4a90956 0x24d427a4c7980ba 0x11541f383490ad6) (w 0x5d447c44f588a6 0x31ee12c8b6e926b 0x2dba63ec1d51489 0x3344594c7f84ba)) (q (w 0x81610e82049167 0x320612c80cd1289 0x1e62641c5b71001 0xcb2642c2a9011e) (w 0x26043ec46198c32 0x5140904c878f66 0x58400a8c0c9913 0x19a63348ae2981b)))) (q (q (q (w 0x1f92645c435024d 0x10941b84c8d86a2 0x15aa647c413067e 0x2faa648c15302aa) (w 0x323440f4beb87da 0xdfa646ca31088a 0x734177437f991e 0x8261198208839b)) (q (w 0x2a624d1c08f1345 0xe6424e466b8cd6 0x323e2678b3a9533 0xbb2609c3f11825) (w 0x1944321832b10be 0x217e2378a0a8ca3 0x24ca505ca6f0785 0x130400e43998732))) (q (q (w 0x25b449c4a6f8b6e 0x115431483fb06ca 0x11bc42f845316c2 0x23041b2ca6f019e) (w 0x12f426187d890bf 0x11bc22a83691927 0xd961b2885f019e 0x1b5242fc1b90471)) (q (w 0x2124267853b14fa 0x20544088b470a0e 0x179440c8809101a 0xd941e28459125e) (w 0xda422a891f0b66 0xc5478a6f019e 0x179626187dc86cb 0x25fc22a83fb1409)))))) (q (q (q (q (q (w 0x130c3ef4a05925e 0x17945808ac094fb 0x1c8a64ac8bf0686 0x17a464a4c97827e) (w 0x141b285e5140a 0xd962d98a6f019e 0x31f264ac4c30fc5 0x31f610882130372)) (q (w 0x28121b2c5b706c9 0x29bc2f280cf1412 0x140a1b2c36507a2 0xdb42028a0589a6) (w 0x29bc1b2819913be 0x23a618388e886cb 0x1ff24efc3651181 0x33c4984a09897a))) (q (q (w 0x277e1b28c9313be 0x277c64cc4bd0ff5 0x12f43b4436586ca 0x277e25e88008ed3) (w 0x279628382c513c9 0x162a64dc3fd1135 0x161c4cc458b84aa 0x62c0eb8a44993b)) (q (w 0x8544178211041e 0x20be64c813513ca 0xa7c4f282151235 0x12cc218813d0aee) (w 0x3274466882f0996 0xf1444d892f0b16 0x135464d83d30796 0x1da44ef8c9916f6)))) (q (q (q (w 0x3340658a091926 0x162e2d988c106ca 0xf1444d83fd1239 0x11bc2348592905f) (w 0x20ba2c9cc7f0aee 0x16cc460858b1932 0x2f022c5c5b31926 0x58c0b280cb05c2)) (q (w 0xf9c4c9491b86ca 0x26840c0859b0692 0x1b8c41c88e31086 0x1b8e28384cf0dba) (w 0x1ffa4c9c4bd1005 0x1b8c4e949e5897a 0x20345a3881916f7 0x17025e0c811102a))) (q (q (w 0x20545a388190dc6 0x11bc31445c18a76 0x326e26187e498ff 0x60264fc4c30fc1) (w 0x266c49c4ca187ce 0x23442bd88f29947 0x2dea479c45908de 0x11b44f04b7b8af6)) (q (w 0x3286650845093c3 0x20345a3853b0da1 0x116444d86d18a0e 0x206444d4b4788d2) (w 0x226a5a3c469168e 0x2d1e2348b471022 0x11a45a388091135 0x1e325a3ca6f0b16))))) (q (q (q (q (w 0x23843c64ca5841e 0x84c3e187510bc6 0x153c0ba84cf0d7a 0x141c29d88870dd6) (w 0x85410f8ca4910f 0x84c02d878c843f 0x1c4410f894102ea 0x221e2db8507110e)) (q (w 0x14fc23382c710a5 0x166c2ce826903ca 0x1b3461a82ef0b86 0x1a5c41c85e3115a) (w 0xb1e18784ef0d3a 0x181c471867113ed 0x241c12086dd038e 0x1a5e2678c730b86))) (q (q (w 0x24c4fb88e304e9 0x214c33782bf0482 0x1a5c2a0853f1162 0x133c163850f0a1a) (w 0x2d4c41487c1061e 0x1f44407872f1046 0xfc443874f0eea 0x1274078891b021e)) (q (w 0x114406583490782 0x162c20b83fb08a6 0x22cc21c85b7090a 0x24e5a383d314de) (w 0x20343dd8a4d0e19 0x226a13ac1351022 0x132c1e982750126 0xd1a049c5b7168e)))) (q (q (q (w 0x125c228835f1782 0xafe24f84ab0952 0x209c3e28a4d0e2d 0xf4c09a82c79056) (w 0x162c15f84cb0126 0x24e5378b470b6e 0xfc559821f0d69 0x1c3c1fd849d021e)) (q (w 0x20242db83d31136 0x87e1ce881d1036 0x20844048647112e 0xd945a388b30126) (w 0x1d02049ca6f0b16 0x1ecc60382bf861e 0xf9c1dd838b093a 0x1164479885111ba))) (q (q (w 0x32821ddc57b099e 0x1bac359834911c6 0x127c2e183bb0a9e 0x15ec5bd853b0dc6) (w 0x326c4688507099e 0x24c53e8c95193e 0x16dc2c5836514de 0x1a24526800e8127)) (q (w 0x534087875d0d1e 0x114406583c1093a 0x226c09a83fb08a6 0x22cc314891307a6) (w 0x12141b28a6f08de 0x22f444d43bb8126 0x11443148a9a8a1f 0x12a424b850f08de)))))))) (q (q (q (q (q (q (q (w 0xeee049858b0776 0x17945628a111945 0x162c04983bb113a 0x2304234889a8127) (w 0x24521ddcc991926 0x60224bc215041e 0xf9c4f2853b11ce 0x15ec4ef8a090a0e)) (q (w 0x6062c580931326 0x143e049858b0b71 0xd244f284cf161d 0x23041dd818108a2) (w 0x277c283858b1326 0x1120c0c0931412 0x5340ec804b021a 0x1bac28289970016))) (q (q (w 0x143c4f284cf0a76 0x32c1a483c10ed2 0x114c22883d3019a 0x10c4214858d1472) (w 0x233423789991272 0x32644c989e10302 0x23045048c9313be 0x24e2c583650126)) (q (w 0xd9644e818187a2 0x1eca1ddc0cd1511 0x24bc4cd450f8986 0x6042f28c9312da) (w 0x24c1eb83dd06ca 0x60653788c08127 0x2a5a1b2cc37145d 0xd9c51589d102ba)))) (q (q (q (w 0x191e10e85508b17 0xd8e1a383631629 0x654337cb1d117d 0x19ba34bc3d10126) (w 0x1a5c27f85590422 0x19be1e8809309a6 0x19ba34bc4c30e09 0x19be1e88c930b66)) (q (w 0x19bc64a8a4d0d2d 0x4d464f85b70a1e 0x72430c469d9926 0x5d40ca88bf043a) (w 0x143c3378c950126 0x18666498c9f0b6e 0x141445f821d136d 0xc1c30c84ff0422))) (q (q (w 0x19bc64a809300e2 0x324c09a85b70a1e 0x2a42038c4d30d3a 0x2b0456185eb0712) (w 0x11a41b28b01089a 0x134c03884cb08de 0x179444e866f0126 0xd8a038cc930b66)) (q (w 0x1c426284ab0952 0x24c44e85e51926 0xd8e1fd889a80e3 0x134c0db846f12ba) (w 0x24c2758aa30cde 0x30a42d5436580e2 0x1154269895d036e 0xd9c1b2892f1872))))) (q (q (q (q (w 0x24c33784eb1546 0x6060c08071078a 0x2a8c44d892f13a9 0x1c41e2809309d6) (w 0x1c60c08bcf0302 0x1e7a049c9a717ed 0x2a320c0c0710986 0x23421b2c009010e)) (q (w 0xc1c35c82b50cb2 0x29c1b280d101c6 0x25b41fd897f08a6 0x227403881350992) (w 0x266c1eb81810bca 0xf5c3c5896d125e 0x130e2f2889d07ba 0x21c1b283ab0939))) (q (q (w 0x2274038845315f6 0xa444de854e86cb 0x1b1c362863711b6 0xd9230cc2b911ee) (w 0x1a5c580868507f6 0x227409a84c9149a 0x130c64a8c9f0bca 0xd9664d85b70a1e)) (q (w 0x1e426d8511090d 0x2ddc2b389d30a9e 0x18dc47188ad11b6 0x1b5c36686cf0daa) (w 0x15ec15c86190b3e 0x24bc4688b7d0746 0x132c22c846f08e2 0x227421c85e506ca)))) (q (q (q (w 0x325429d8181048a 0x16dc28784d30986 0x266215ccc9f1936 0x1a5c468857907be) (w 0xc1c5268c730d0e 0x9142f2889d026a 0x325429d850f0302 0xd9664f8a7d099e)) (q (w 0x11c446886bf16f9 0xd94265845908de 0x130c64a82b914fa 0x22742db850f193e) (w 0x2c6a0c0c1811936 0x130409842b9842a 0x2044368881886cb 0x11a40db889b1012))) (q (q (w 0xf4422c84d308de 0x16dc0c0807106ca 0x23a41228780890f 0x5fc45044c180e2) (w 0x141c4db44c3856a 0x87c26187ad0f36 0x1e340a38917022e 0x12740438a8515f6)) (q (w 0x114c22880a70782 0x16dc03883fb12fe 0x4d40c083d307a2 0x226a08bc4870996) (w 0x132c2db811704ea 0xf4426981b707a6 0x16dc1638181090e 0x4d40c083d307a2)))))) (q (q (q (q (q (w 0x1c5208bc4870996 0x13044148825149a 0x5fc2678694843f 0x1f0c3de87bf0f82) (w 0x1e3448b821f0f36 0xf0424e80f1150a 0xfec4bf895d08a2 0x1c408b86291136)) (q (w 0x6041e983d10b6e 0xd9424384cb026a 0x1e8a08bc0710b6e 0x2ada0c0c071097a) (w 0x238c42184f11436 0x153c35986b71072 0x14ec5048507099e 0x134c1e889df036e))) (q (q (w 0x60464988c113ca 0x87e4c988cd0af6 0xad40c04275822e 0x8c07180d0858f) (w 0x28ac54b84550b56 0x324c03883671872 0x1bea038c8c108de 0x32640ba817f18fa)) (q (w 0xaac31985b90302 0xd2437585050b5e 0x163448e8451014e 0x282449f84cf0852) (w 0x2794269853b00e2 0xf1450881811326 0x2304237889b13be 0x132c1e88c931932)))) (q (q (q (w 0x324c460827508de 0x45e2d98071822e 0xa4c2ce823b1679 0x1adc31b8843058e) (w 0x2334283854f0d7a 0x282426a8c9d0a76 0x24bc1fe80a712ba 0xf1444d882f13be)) (q (w 0x324c4f283d10796 0x45c46081811932 0x131458a407180e2 0x12a4255834706fa) (w 0x2dfa08bc5e500e2 0x20443148aa30b82 0x225c0b8816b02de 0x45c1e884c5093e))) (q (q (w 0x45e53785b300e2 0x45c163421f843e 0x153c11d86bd129e 0x282426a85070aee) (w 0x10c4053895d0a76 0x226c41789df07fa 0x1c44f284c507a2 0x23340c08c991926)) (q (w 0x60608b88c1043e 0x24fa10fcb5d127d 0x226c213843112ba 0x60423783d10796) (w 0x45c4608c931932 0x29343cd407180e2 0x45e3d687ab0dfe 0x14aa0c0c4630e45))))) (q (q (q (q (w 0x23620b1c15702c6 0x9d60b8816b05b2 0x1eac39d88e10f35 0xd9628c8a0c858f) (w 0x1fca1e0c53b0a69 0x3d63a187f101ea 0x146427f81b102cd 0xb642d7419b8336)) (q (w 0x26bc4d285190b1a 0x109c21885768363 0x12ae52c84ca890f 0xf0a25ec1db14d1) (w 0xdf422844c18742 0x143e038884c8987 0x1efc2e0c6690975 0x11422f2c7b70f66))) (q (q (w 0xe141be85a70ada 0x18663bb84ba8adb 0x1ffa319c1f50471 0x22b445b8491189e) (w 0x1c44c5465980e2 0x19c40d486068cd3 0x20cc52981e109c2 0xcac2e2841d07ee)) (q (w 0x19be29d89ca883b 0x1d043a284bb0e99 0x18f445b82ef061e 0x1c45c28c470bf6) (w 0x54403f841c8d0f 0xc1c177865905da 0x17e432488ad0c7a 0x13ec243441d8bf6)))) (q (q (q (w 0x121e2da8a8311f2 0xaac539838701dd 0xc1c419832b042a 0x1a1c2fc81c10c92) (w 0x121c0048afb188e 0x10cc24f8b1d01c2 0x26444a58345126e 0x2be41f18453014e)) (q (w 0x131c576842708a2 0x4ec37b443380e2 0xf8c21984878282 0x2e1420e8c468867) (w 0x1aec3a6441d80e2 0x13ee03887410e8a 0x1cb4391866f0e4d 0x1966038813718ba))) (q (q (w 0x29c20e813b09f5 0x10e424f855d0692 0x109c22884530866 0x1792219c4c715da) (w 0x13ee3db873d01f2 0x654105864914f5 0x1a1c07085f90382 0x16d427d8b1d188e)) (q (w 0x4f61f1813d00e2 0x1d043a285c10e99 0x4f420e8b850cb2 0x29c27d84330196) (w 0x264422884530692 0x2be42638aed084e 0x16d42ae849f0872 0x20340828618827b))))))) (q (q (q (q (q (q (w 0x25b420ec7fb0fba 0x1c409e84b3093e 0x260402e87088867 0x2b439444c780e2) (w 0x131c64344fb8f4e 0x41424844c780e2 0x31043fe45c180e2 0x17043ff8801100a)) (q (w 0x15cc27e886d0d06 0xdf42b6845107ce 0x29621c2c071070a 0x4f424f8385083a) (w 0x1dea1c2c0710866 0x52455e441d87ce 0xdf420e84508867 0x1edc3d987bf14b2))) (q (q (w 0x16d424f83850f76 0x1dda09ec4c5027a 0x4ec3a2438580e2 0x131609d874c883b) (w 0x1ca22b6c13f0e31 0x2b441e4573827e 0x19a22e0c0711742 0x5ec14a45e5842a)) (q (w 0x22412f4619856e 0x19661698b4084bf 0x15b2337c629127d 0x1c45ed456d8276) (w 0x1a561c8867e8d0f 0xbb234bc1410e09 0x23ec197469d820a 0x1ade038883e8d6b)))) (q (q (q (w 0x1c9a35cc4cd0d29 0x1a6c3a046bb858a 0x1c3c0bf86fe8d7b 0x1e0038b348d7f) (w 0xdb61b681970a05 0x1b1608681090c71 0x1eb2367c1db02b1 0x1bb2368c81d02fe)) (q (w 0x1c44af46d580e2 0x1b8e0388bde8daf 0x2192375c13b0e91 0x232415246ed80e2) (w 0x1da657487e68df7 0x1dde52c8b450f25 0x18dc1978a790529 0x3340ac47818ca6))) (q (q (w 0x23aa0acc2a915ca 0x2a4415482ab0476 0x1c4099478d832a 0x110603884408267) (w 0x1242249c0710925 0x1c4247449180e2 0x11160388444891f 0x110a223c071088d)) (q (w 0x1c424a444380e2 0xefe03883be892b 0x213a3c9c0711189 0x1c44b8483980e2) (w 0x20fe038886e907b 0x3ea426c0711149 0x1c437340fb80e2 0x172603885c88dcf))))) (q (q (q (q (w 0x21b2427c0711305 0x1c4377485180e2 0xd76038835c8ddf 0x25e2178c07105e1) (w 0x1c44f7486580e2 0x38603880e090db 0x1002437c0711599 0x1c4313440180e2)) (q (w 0x221e0388a148c4f 0x216a44ec07112dd 0x1c44cf485b80e2 0x229603889869143) (w 0x211245ec0711309 0x1c45ce484580e2 0x1bce03886f2917f 0xfd2302c0710c09))) (q (q (w 0x1c448743f580e2 0x5de03881769183 0x2a7a462c07117dd 0x1c447e48c980e2) (w 0x1e3e038878e919b 0x17b2468c07117f1 0x1c45f645ed80e2 0x23860388bd891bb)) (q (w 0x30f246ac07111a9 0x1c461948e380e2 0x23a60388c4891cf 0x311a475c07118c5) (w 0x1c461548f380e2 0x241e0388c6891fb 0x3152487c07118bd 0x1c442c491380e2)))) (q (q (q (w 0x246e0388c8c90b3 0x2dca038c0711301 0x84a48eca010a32 0xe144334937853e) (w 0x250610780e0927f 0x15da4a7c67b0889 0x138c4b646fb8df6 0x17ec45b849092bf)) (q (w 0x1f641f686bc92df 0x21045c746bd8fae 0x5d428b49718266 0x83610680e092f3) (w 0xb623bbc4ad0eed 0x22d407042d98506 0x2e7c4c0c21512ff 0xdac5024983865a))) (q (q (w 0x94c5b741998332 0x234e06688d2930b 0x200a4c3c0cf1481 0x24f42a8498b8b6e) (w 0x113622685ae9327 0x149a4cbc3170ea1 0x6e42ef499b9556 0xc00480d2933f)) (q (w 0x269e2038974934b 0x2a406e80750265 0x26f628786dc80eb 0x1b742c049cb8b8e) (w 0xc1c2e4850f0ca6 0x274e0a087148b03 0x205409d8bbf0ea1 0x143c32449d393a6)))))) (q (q (q (q (q (w 0x277e31b8b9a93ab 0x1cc24f0c1c10f1d 0x1ada4e9c9d3027e 0x72417849e5842a) (w 0x27de18b8b9e93df 0x55a49bc1db126d 0xa9c152819304b2 0x28260ca85029403)) (q (w 0x1bb250ac0271415 0xfb424a4a1b87da 0x1a0634084949457 0x2912517c1c11281) (w 0x1f0216bc2d705aa 0xb542d84a41848a 0x29be1a48a0a8b63 0x2b0253cc6830975))) (q (q (w 0x7941774237846e 0x16942f541eb83d6 0x169640e87ad1522 0xa5253dcb110819) (w 0x14644d54a7d919a 0x281e2878a06950b 0x111a248c3ed0921 0x3c44324a8987da)) (q (w 0x23cc4b887b6951b 0x25c64ea832a91e7 0x1b52260c0030981 0x4fc54a4a9b8d86) (w 0x4fc2e04a95815a 0x155428786b28b83 0x2aae44f8b9a953f 0x2ace4d5837d09f9)))) (q (q (q (w 0x13c2561c2b51735 0x2bc2214ac5919a 0x8a42a94acd88c6 0x281c46d887a95cb) (w 0x2f4432487b8dde 0xea609f83a895d3 0x3fc1ab822900d5 0x111c435832f0206)) (q (w 0xd5e057813f0752 0x170a576c67b088d 0x4ec3a04af9937a 0x2c3e10e8a0695f7) (w 0x2ffa2b4c569109d 0x128c2508495072a 0x1dec1a9834b116e 0xd2e1c886b1109e))) (q (q (w 0xe5627084db110d 0x2c460a881550a6d 0x1ac41ca83310695 0x213c3558b1107da) (w 0xef4223434b8722 0x26f448c4395892a 0x1ac64a186ee877b 0x250e1ee8a5912e5)) (q (w 0x2efa4b9c0a710c9 0x85436b4b118fda 0x28f613f8a3c962b 0xb662d382d90b5d) (w 0x2be258dc6ad0ddd 0x2cd62bc8af98a76 0x175259ec08f04c5 0xa4414a831300ee))))) (q (q (q (q (w 0x88c32986370656 0x175650385c9044e 0x15e42e183211325 0xaac3f8853b0b56) (w 0x143c36e86b31152 0xacc39288a90902 0x2c445c94b478f42 0x18dc3a18707052a)) (q (w 0x281c2e489670452 0x2f0c5a3850f0c92 0x15e455b47438f42 0x295c0188106968f) (w 0xa4c432801700f6 0xc4c0b085f51726 0x1c94159832b12ce 0x2f0c3e487630fd6))) (q (q (w 0x1d0c09882e30f42 0x88c11385c90c6e 0x3d43f68c5a820f 0x271207ac54b1622) (w 0x2f0c07a8725020e 0x3d636e86490f42 0x3d438382291245 0x3d63f8850f0d66)) (q (w 0x41e3b28bbd1171 0x2a520d6c1ad111d 0x5d40b68ad7042a 0x2ef446f81068beb) (w 0xb542fa8724820f 0x146427f85a9020e 0xa0c08345f58fee 0x283421783c6820f)))) (q (q (q (w 0x4c42fa810717f6 0x1fdc28c87ed0f42 0x2c52083c0f50fe6 0x17d63d0842f9786) (w 0x51c4a14743841e 0x22a4287885c911f 0x217656b85050b2a 0x2ce43a181d50bea)) (q (w 0x3d43f98131020e 0x4c40ea885c820f 0x10bc10780f50fe6 0xa3428b442f8f42) (w 0xac44e485670d4e 0x281c35b88550d86 0x1fc426786ef0daa 0x1fbc5e187630fd6))) (q (q (w 0x21423a1c2150beb 0x2154562485d8cda 0x17d426786ef0a0a 0x83c0ea87f115ae) (w 0x4c43fa87a10e86 0x41c3f780f50fe6 0xf443eb442f885e 0x14fc2ed865d069a)) (q (w 0x13c4299817b0a82 0x141442a86ad09de 0x1fc456b84cf0dde 0x4c410781c103aa) (w 0x1e843e487630fd6 0x15fc3f780f50fe6 0x2d6429945db8afa 0x1ab415885bd0a62)))))))))) (q (q (q (q (q (q (w 0x133c3778a070d6e 0x15fc2ed82150fe2 0x1fac08387ef085e 0x4c417187a11786) (w 0x41e26981fb0fea 0x1f5c02f80f502bd 0x2ea202fc1070f12 0x1fcc02f83d5020e)) (q (w 0x17e09885b501ea 0x2b4207ac3910d61 0x1252083c31b0632 0x57e1f681318722) (w 0x10be3d1879f0f56 0x23ba2edc9250995 0xbbc0198015038e 0x17d6427863d10ca))) (q (q (w 0x1ac63d889050f51 0x1e3a365c85d0d95 0x15ec07d4743860a 0xd444a7885081f7) (w 0x79c13988ee8ec7 0x1d406e81ab0026 0x272a009c0df065e 0x15ec4524075860e)) (q (w 0x37e09d86fc81bb 0x2d3459b827f0549 0x27c20d5c18b1022 0xaac152823b143a) (w 0x172436186530656 0x1d3a0f3c2ff0daa 0x16d40f382738276 0x6ae0ca81ab0636)))) (q (q (q (w 0x1a6436184f50fe5 0x1cbc36a845908c6 0xaac165882b11ce 0x2d3459b82a5059a) (w 0x27c20f3c8291022 0x8ec14c8a1d1536 0x133c0f381d505fa 0x62c2da88291046)) (q (w 0x6ae0d58195103a 0x1bb41a48a190fe5 0x1a220f3c6271436 0x1e4a27ac109021a) (w 0x83c10a822d090e 0x6ac27a81d50e9e 0x79c41146fd8326 0x20042da84a51052))) (q (q (w 0x79e078881d022a 0x16d44158b530c61 0xaac16582cd18ba 0x20042528a010e9e) (w 0x2cdc0f386890226 0x62c0ca81750dfa 0x64c0d584f50e9e 0x31f20f3c2a70357)) (q (w 0x20440f382510356 0xb2c1678b3683cf 0x6ac0f382a8859f 0x4e009832a8357) (w 0xc42f785e10c92 0x4fc428850f10ca 0x79e40787750fa2 0x84c0ac87f308c6))))) (q (q (q (q (w 0xaac053882b0c1a 0x1cbc0d5829b053a 0xb4459b45ef859e 0x31f22f7c5ef059a) (w 0x5b40d5829d1022 0x4ec43245ef8bde 0x3c427a874f0c63 0x29c109829f05fa)) (q (w 0x18c227ac1ab15aa 0x2044083874f17a2 0x22f2318c1ab014e 0x2cdc18c874f094a) (w 0xa8c0c5863103e6 0x200427a82ff05e6 0x17bc2da85b71052 0xb140f342f39056))) (q (q (w 0x79e39787f308c6 0xa8c54180c7019e 0x17bc0ed882b014e 0x79a318c2f30356) (w 0x64c34480c318f6 0x76c41580a70c62 0x79e17981ab0bde 0x2d341288b2116e9)) (q (w 0x2b5401181d50546 0x79c2f781ab1022 0x221c1f68c8285e7 0x14a440e8579099e) (w 0xbcc54182a3032a 0x20a40f385ef0356 0x1a22179c8230b6a 0x1fca318c0cd019e)))) (q (q (q (w 0x6ae0d5863105e6 0x6aa179c2850a51 0x1d840d545298c1a 0x7cc1798b368c1b) (w 0x62c0f385ef0c1a 0x6ac0ed84f50a52 0x79e09d87928357 0x14da179c4a50e99)) (q (w 0x2ff422244f59636 0xad43e2452981ae 0x1edc20e88728a6f 0x183609d87528bdf) (w 0x1bf640081050f81 0x2be23c4c98d0b91 0x10f446747a1860e 0x1f2612282f0887b))) (q (q (w 0x148a439c8951869 0x161244acb77113e 0xc1c03a85c30842 0x1fd203ac50f0dba) (w 0x205405380bd10c6 0xbb418085d28b0b 0x2aa244fc12f1796 0x227c432883f176e)) (q (w 0x227e2e485e311da 0xc0c158806300ce 0x143c324832d065e 0x237e02e87e49153) (w 0x23b62378bbb01a5 0x82c477c22f0dd1 0x84a482c2510412 0x2fac3eb494385ee)))))) (w 0x1f643f287e10fbe 0x263610e8922929f 0x1b543618a0b129d 0x2716269850300d2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682832433320),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,3568508561317665567577733999289327619024273418),(13,10847144907794660253719),(14,14362820694),(16,126455515504777),(47,14362787926),(53,193138595101796551330933850118),(56,50031738748950),(58,13724918085474601885748),(73,8929264587446643253417),(77,64383048328715367900954771),(82,134702188167317),(96,118477903405421912725274630),(100,968367938397724810),(106,117659959230615),(107,12618090910408166268998),(110,66528171884636),(111,175925820325917),(112,1425454),(118,4381495706021814894946548746158214),(121,15089733908563463725062),(122,486447589735653418),(125,4464630029828141572125),(131,68915745429563624255717533),(139,8855274924976497934368),(140,119857237680263),(152,12765628834200420999194),(153,157232310468630),(158,1094496220117393614),(171,91819019944070),(172,64986515114354248252702858),(173,98416089710726),(174,124804368777350),(175,104576326629737570555781146),(176,14905419600110310195234),(177,74962256293718157952106630),(178,99515601338502),(179,136905372336297),(185,194621209362531),(187,247607957310063222529385119778),(188,2089335797133173826439968242941962),(192,7600743172038122463310),(194,9150670554525783654568),(195,10847144907794660253702),(196,13355929156955920621615),(204,1089998117309702279),(205,9187564043226314096814),(206,1035923583082487942),(207,1035927981128999046),(211,7302553858654636807934968194465862),(213,1080966727188471920),(214,2271889873848535090615370587144226),(216,616566985868164852638689968280),(217,12416573609),(219,9150666051479267893455),(225,11142099159290017587238),(230,11585037196439035527179),(231,163425616307353245215308726278),(232,10994736874783114616842),(233,10994736881380184383498),(238,102266125508746),(243,393245),(245,1414190210337841178),(246,1020099166066955370944262324253),(247,1026919682966642856),(248,12685009069),(252,9150670554526656102568),(258,1360149213027319846),(260,1085468127255675049),(262,96768433111086),(271,616567288431679170618871972040),(283,1085480771773636655),(289,11437247068317056942099),(293,11289668611578937106450),(294,30225580694797580841009170),(295,11289920815357093109778),(303,102266997989527),(304,1089973376620331187),(305,1089971177462849682),(306,616567288431679147526644490420),(313,131951865233441),(314,136904567079064),(336,828762947891413043),(348,96218407903275),(351,927827290380279867),(355,94907539848284707880296474),(356,614054529363309102598229131288),(359,8855270421928506237040),(363,9187505471138766872729),(364,9187523502580377649304),(365,136351858450599),(366,136351858475160),(367,11745411121),(372,1044962122311327951),(376,32438948806682),(377,85769021268059),(389,1414162722278776874),(398,544750745893543643508466991252),(413,122408203798455938494070850),(421,517972787127312463),(427,31243166006481619968613993713473677299585825128473),(428,12027664488512367419398),(429,12027736546106405347334),(430,100957333674372041009610824),(433,1026941125993849039),(434,75264524642109967430238414),(438,1040455773166362759),(439,65894353330339971014918343),(440,69521204589668203077222534),(447,599232500292500697545736077446),(450,347),(451,92368641532038),(452,131957033476281),(454,2028466290842674116885172300431366),(458,856757873700759480692629520406),(459,12175256455500821782538),(460,9187505489833484738763),(468,157236001456153),(470,1026942225236975816),(471,111611974123661),(472,15302631641),(475,995390085313699978),(477,69521315270132644193656966),(478,62129588371516),(479,183623744045126),(480,1630365194696343594),(483,132506453704911),(484,125358554341521),(486,10551947485560669921312),(487,3547423),(493,132505379643537),(496,52174511276858908223245567086349860904),(506,940939005888303287318314573850),(507,12470512451469814947858),(508,12470512453668838203410),(512,7584178280),(526,119857237147681),(529,828762948898070675),(534,1121529364297220297),(535,856720401243530424248489656346),(537,837758051913687098),(539,931042135182645058132356423741),(542,886401642303803699714391851031),(544,1540279456911474758),(545,1540279456911474710),(546,1540279456911376406),(547,1540278906820018198),(550,9187523502031762817175),(565,1121521666105204940),(569,9187568539678377894089),(573,1121521666105114777),(577,75264561580636860640370904),(579,10470162465),(583,1558296054712647754),(584,12765664863547799822362),(585,1558296054712582170),(586,1558295504352788506),(587,131952805019697),(595,247616118703174372530829410332),(597,1026939475719356573),(599,1026942225773822109),(600,2150183021712667094620374800023562),(604,34760011924705551143452694),(605,12765628834750780792858),(606,8486344547104015343750),(607,465561775529117575924051373723523167567906),(608,981898531912073351),(609,118761685926089),(610,10469851169),(611,65894058065304357844549654),(616,194620672491619),(617,1982691),(618,1884387),(619,16242229475),(620,1288077325875019802),(627,16175112368),(634,58830449360938),(635,8597223194671640666322),(637,125906296438807),(640,1044962121573064870),(647,413),(649,511804786775567017320404041085301027045410),(650,13282160193960348811304),(651,891425031574052344718489354278),(653,1085494518957547718),(654,1085494518957400233),(656,1121523315976298665),(657,175925820325920),(659,1080992019110232232),(660,846816881224395287228716867654),(661,9150666051479267508390),(667,1116994966062047287),(675,277331515939561726010775109666),(676,8412539555311223431340),(685,74962293209725405503029423),(692,63779392602162),(694,10470228001),(695,134702658117778),(696,134704335896755),(697,15369175073),(704,299615645351229325294250188834),(706,8929264576996449902615),(709,8523368657784717525126),(711,136355885498580),(712,134706416484532),(713,601707171408358357520178626707),(722,5050914270840438401461761145094198),(728,9187577554574280925337),(736,32989040033817),(740,432),(741,14351864145614343323654),(742,1035945575932575878),(743,14499438098204019736582),(744,14647012050793696149510),(745,14315123789751604543522),(746,2312474499490454489182211777249312),(747,14942159955973048975366),(748,15089733908562725388294),(749,1026941126060867744),(750,3449143),(751,8929061902373466005673),(752,3514655),(753,3547451),(754,11878752288),(755,2269453),(756,73146875099735434166681735),(757,1044962122311065775),(758,544997681010171936),(759,11806898094157930905656),(760,3547417),(761,1825580289944514897476308764278790),(762,145657469730896578290034604044681839067154),(764,3383583),(766,2547999),(767,1121530462063755417),(768,47830903504921),(769,14499591230488700059682),(770,62129588420650),(771,14794739135668052885538),(772,3187043),(773,3187015),(774,136349911810081),(775,10884029392041627942946),(777,3186987),(780,11437526317883373985814),(781,3481903),(782,3547439),(784,2271877479334687806636249575604240),(785,282280554095039643588122443794),(787,517972787932479526),(788,16711983320),(789,3285347),(790,3383607),(791,3039543),(792,8855405529915917942896),(793,1080961228623446157),(794,2810167),(795,3547447),(796,927821796849270862),(797,3383611),(798,3416379),(800,282280555164973319511150526504),(802,1711434386572542012),(803,1657386792527921199),(805,1121521666306441376),(808,129361814882669232803545114),(809,3547457),(810,3285353),(811,2028448957264014187361744988487686),(812,1121514516997619865),(813,101167352037399),(814,15052993570294320398402),(815,3318087),(817,1089951383434608754),(820,3959816224),(821,599232500034115663481835536518),(822,3514703),(823,9187577558973267247304),(826,3383639),(827,128108541108394),(828,3449175),(829,3514711),(831,1630365194696540234),(832,1292583126337929242),(833,3514715),(834,125359090770065),(835,62126366777376),(836,1080944184179867760),(837,810742502202245148),(838,9150675030637351862389),(839,80273610948714),(842,13355951674954057736271),(843,113259361976353),(844,3449191),(845,190221619183645),(846,1414180314800414770),(849,48384350666807),(852,3383659),(853,3416427),(854,3481963),(855,972895730301067417),(856,931005871429744064899861381174),(858,11807033199947459985440),(859,4026925088),(860,13356465088610716835919),(861,981868289771388985),(862,104580127140965141401460814),(863,8486322008206566809616),(864,3416435),(865,3449203),(866,7600900817820719300686),(869,481941791085092943),(871,842269349062525062),(872,8855473083357954695207),(873,127008023109834),(874,420),(875,66524144861216),(876,132506453778589),(877,202317723689064),(879,15089945614031377539106),(880,1657391190910001255),(881,1425487),(882,202317723664461),(883,544999334170427496),(884,1026919683100868776),(885,15369207841),(886,50583642456090),(887,424),(888,4243215057748501389391),(889,7584178224),(893,604188189753717388217981264050),(894,1080983769819512859),(923,4464630029825859649565),(929,32438411829274),(938,968376736504135827),(940,819735405792378934),(942,707150362641645626),(944,102816149790859),(945,463919145969901590),(946,963869287847886934),(948,1117025762320228430),(951,55617339620464475131740192),(953,11326598117525976858630),(955,8929264588548503953565),(957,481935743771099215),(959,2454431560583041301546289728946210),(960,130872677099352133174820886),(961,1974473),(962,1121529912375042229),(963,1103507267864068296),(964,30239925518358),(965,1085492869287567520),(966,571983612963129055019895357466),(967,32989308600346),(968,133055538454729),(969,3221487645),(970,2434178864865468816020628893401122),(972,8929061901822569136274),(976,63779258589243),(986,1116992773615460380),(996,517946396431958042),(1047,1094500068206698646),(1048,196819561537571),(1049,175925820260384),(1050,13893189833),(1051,16617195862012337906097615701350211602),(1052,66528171720760),(1053,2629919),(1054,1288061931168702486),(1055,30790016974870),(1056,1288079525166710806),(1057,3449209),(1058,32989308665882),(1059,9150422813659485626426),(1060,13872496542763753201752),(1061,1035947773545725979),(1062,544983387359035417),(1063,416),(1064,428),(1065,594245071879327059109264850984),(1066,3481959),(1067,9150548930945954291766),(1068,66527433523256),(1069,544999334170386520),(1070,335),(1071,1080965627274166416),(1072,74962256293719262832951494),(1073,1040456872678252694),(1074,2147696662),(1075,1558304301049831453),(1076,11142297321521979711530),(1077,1441214006924009504),(1078,1504253408134668358),(1079,3959832618),(1080,1080949679992578107),(1081,157783878418461),(1082,1666466560019808338),(1083,1026940026280861894),(1084,120410416398475),(1085,544997683291881504),(1086,1396182408629731366),(1087,175925820325936),(1088,1711434386102509621),(1089,13651135613328006242354),(1090,14430052502),(1091,63779392733266),(1092,132502896615594),(1093,2629947),(1094,3481935),(1095,132506453254297),(1096,63777781989405),(1097,282270278373146871828672757766),(1098,4243016880121228558358),(1099,125359158419663),(1100,102816082665617),(1101,15302557903),(1102,32438814507037),(1103,16616688732438838410733783526718652422),(1104,1288059731944095769),(1105,34759975017706603835293718),(1106,7785513052),(1107,96768768712843),(1108,247611886577249404253492232224),(1109,1040432131183337622),(1110,3416445),(1111,1121496924475826326),(1112,14315123807345938333762),(1113,986407080079843475),(1114,127005875372207),(1115,3416411),(1116,127005405601961),(1117,14020647011079904788537),(1118,66528171753532),(1119,1288061932712206361),(1120,481918149437308975),(1121,127005875364010),(1122,517972787932512298),(1123,1089973374874959933),(1124,26391433527334),(1125,10469851197),(1126,401447),(1127,13208413754460270542886),(1128,50031738871840),(1129,972895731307700371),(1130,74962330121229046781771832),(1131,1035930179346415643),(1132,16711983288),(1133,3481969),(1134,62126433886240),(1135,133054732320785),(1136,517946946456313882),(1137,544997684231733304),(1138,8486484158686758821927),(1139,9150675063618673508408),(1140,63779258589276),(1141,846820508149126327687409426454),(1142,75264635259500920730435718),(1143,72846193157825370428661928),(1144,2170465435547780508135207559380998),(1145,10552519497145680920598),(1146,136346555850807),(1147,1666398390298755122),(1148,102266326794378),(1149,136351656902713),(1150,86446239720610822038487062),(1151,1116994973847191595),(1152,13208332681418425950255),(1153,1441218404903419936),(1154,596756014607177867081553363110),(1155,708171223601909577270332014624),(1156,11745444009),(1157,11585073225236054728730),(1158,1103514963975757970),(1159,1288061930967343126),(1160,1630414677014831202),(1161,10551929455767185498137),(1162,131953073455153),(1163,131951059410991),(1164,1711429987989159996),(1165,846824135369716858559388114966),(1166,9187568552323835166900),(1167,118211393167510),(1168,8412683685344585539734),(1169,202317723689008),(1170,125359158419656),(1171,118211594215559),(1172,1026942225639629000),(1173,96768768565387),(1174,1080963428250878096),(1175,125358889951436),(1176,1026938926433222791),(1177,136904500256972),(1178,102266326564903),(1179,6899906540717217079435),(1180,616567288431679170618536394952),(1181,8855225379884650250384),(1182,136903694680169),(1183,58829979639837),(1184,11812552750),(1185,102816351117478),(1186,8486326530506415587462),(1187,132506453778651),(1188,1121529363693240532),(1189,14497194144),(1190,175934275977248),(1191,916148777569752264777151397938),(1192,75263602093174969743147056),(1193,10551947485560401297437),(1194,119310837670039),(1195,136905573990569),(1196,118211594494102),(1197,2028466291749516060052333485178886),(1198,1040450275608510671),(1199,16175096020),(1200,15503794342),(1201,1292566082363932698),(1202,136903627784342),(1203,175925618802717),(1204,1080982672120594589),(1205,125358889861273),(1206,16175104212),(1207,1292583676697788442),(1208,4026990624),(1209,10133700634),(1210,1040449725517127830),(1211,1540294300318351379),(1212,891425033308082321392344514600),(1213,3209985700644520198170),(1214,7453250304037310570635),(1215,127005875372078),(1216,127005874331694),(1217,11806956639300933353504),(1218,968375087236817043),(1219,972895730905047175),(1220,100616656593031),(1221,133053457252442),(1222,202317723689007),(1223,136904768421977),(1224,8486475169637500305608),(1225,111230362855973273595641904),(1226,109413756493959),(1227,133051376877629),(1228,75264635363109006095343816),(1229,8855486620552029077654),(1230,12507189738243388162054),(1231,8929061901823307538601),(1232,13208413754460270772294),(1233,116010826260627),(1234,117657945956491),(1235,8523382168583599734931),(1236,1121523315976364201),(1237,8560329705974331457736),(1238,1040455772629491847),(1239,1121530463808970968),(1240,9187577558973266985127),(1241,75264561576132708304060583),(1242,1121496924475826311),(1243,508963936457326624),(1244,1441182120080048145),(1245,9187514494833246453960),(1246,381),(1247,1121530461929537689),(1248,1396163716999209010),(1249,4462635249165255837419295248351370),(1250,599228873367391317883831599151),(1251,931039717331005828323848421448),(1252,1842027227269890082),(1254,1121529914053157077),(1255,16617114724944771795730637837180223498),(1256,972895730300936330),(1257,16241279009),(1258,321),(1259,8929206035155875692742),(1260,113260167282749),(1261,1121523865061097589),(1262,1288079527045734425),(1263,1950106471165780006),(1264,94012271190042),(1265,1288077323928805393),(1266,11878760480),(1267,1121523315976560841),(1268,176479401771068),(1269,2271877487495047783011337424404514),(1270,279807395206457740615961870370),(1271,481917599077490714),(1272,111834788989416825252872242),(1273,127558852821063),(1274,13355929156955920785479),(1275,1441214006319906845),(1276,1441218408795824169),(1277,118207567044679),(1278,1630361895557636173),(1279,534855084556336815274632355976),(1280,6899911046515867697290),(1281,1040450275608019079),(1282,133056410730662),(1283,3758489632),(1284,1040455772025577647),(1285,119860660584586),(1286,8560329705974532849870),(1287,8194979881215310306588647251050566),(1288,16712089801),(1289,247605539200129040543652315146),(1290,981898529428553863),(1291,127008761233513),(1293,517964540790104090),(1294,75264561576132708304052391),(1295,1612398074985767010),(1296,1094493471136735379),(1297,1338782651207984607975840436797446),(1298,120410684907718),(1299,1040455772629557383),(1300,1089990971155439762),(1301,12765664862997775466522),(1302,1040449725315375251),(1303,11811536939),(1304,12618090910408166268950),(1305,968382784086392978),(1306,1950089428668301334),(1307,1121528813870399686),(1308,1121521666306465952),(1309,134706416525492),(1310,136904768463029),(1311,13208386729564038815782),(1312,8855274888140710928435),(1313,118210788794518),(1314,1026919682631098536),(1315,96768768688167),(1316,11812593707),(1317,13825294383),(1318,508965585724637201),(1319,113261911916591),(1320,175929981050912),(1321,1711543786435682336),(1322,14315123789751940145186),(1323,14942272563556993163270),(1324,125359158263965),(1325,1441184319908610073),(1326,14905419600110645796898),(1327,9150404814659709632569),(1328,100066027610166),(1329,113261912653878),(1330,132502896590993),(1331,981904030141407378),(1332,1035927981598785670),(1333,108202661326189092844003375),(1334,1044962122311000233),(1335,119860660092999),(1336,8117409665079062012051),(1337,1040428282691272873),(1338,544755278406032920444406988938),(1339,175934544412704),(1340,15827788350986566361114),(1341,599232500292505204447992463560),(1342,1396146674501820438),(1343,118211393175753),(1344,13208337187767973437478),(1345,98416425255046),(1346,75264524642109967228846280),(1347,1711431637256339501),(1348,12618090910408099020822),(1349,3367548648892260790728930442054176270729756678),(1350,10402136086),(1351,837770147750035591),(1352,1040432681274695830),(1353,96217066455174),(1354,30239791300633),(1355,1040455773166624934),(1356,8117553796213210980506),(1358,15369437304),(1359,7584153648),(1360,11437499272096421175334),(1361,125908511481958),(1362,29922832695026112912244742),(1363,1914089222441812010),(1365,1445703312900284454),(1366,1693419988063158328),(1367,1121528813870399654),(1368,125359158321309),(1369,1044962122311319758),(1370,1121517817747382456),(1371,13651113095330943262770),(1372,131951059927119),(1373,131955220938864),(1374,102264245706810),(1375,113262181089338),(1376,13825605679),(1377,1396182410777255974),(1379,1540279456911474743),(1380,927843788289327131),(1381,1080966175620202523),(1382,1540297598853333017),(1383,1089970077414260850),(1384,8412526042313250930856),(1385,56826413423925238221193362),(1387,132506721845420),(1388,8523413693231168536710),(1389,101716571013289),(1390,127008760193063),(1391,995415378779332754),(1392,222853085791537283609668050962),(1393,1504261105521385542),(1394,202317723697169),(1395,75264155684704447117074579),(1396,47832447057946),(1397,1089950282781990928),(1398,1932092074401251350),(1399,56826413423925238221193367),(1400,8486321992267675230262),(1401,102816082608283),(1402,127005338452103),(1403,851283146326794409),(1404,63779258589244),(1405,113260167282721),(1406,127005405601927),(1407,127558852501670),(1408,15302557841),(1409,96768768532615),(1410,13577348635934797389872),(1411,13577348635934797389871),(1412,1121528814205984944),(1413,131951059927087),(1414,79172421394448),(1415,62126165450784),(1417,136355549880488),(1419,131955691208848),(1420,8597218685024632193230),(1422,1974319),(1423,8929075413172348158118),(1424,15637799081),(1425,69521278372141447976665222),(1426,11812593703),(1427,65288783476248604570755208),(1428,9187568546825404866761),(1429,132502963716201),(1430,75264635363083714307678358),(1431,1121523862846480534),(1432,9150675058121249792105),(1433,1117019159009247337),(1434,134697758580796),(1435,1080962878159519856),(1437,13355924648408021327914),(1438,1089987120515678387),(1439,132503701938349),(1440,968375087236792473),(1441,13651113095330339184727),(1442,1026942225639727261),(1443,13651694059682874056754),(1444,124806650757288),(1445,74962256293718160435437736),(1446,8412557571359201657000),(1447,1026919682631073959),(1448,134706416476340),(1449,1090003059340124272),(1450,1089990967061004381),(1451,247606446115881703097323814922),(1453,1116992770998689846),(1455,13872496542763753201720),(1456,1094495120471548039),(1457,68915671629080378624761991),(1458,842269899086995622),(1459,100617126535303),(1460,16711753912),(1461,1103498469489172659),(1462,6936818046012461760659),(1463,968375087236792467),(1464,1040432681274720431),(1466,1121529363692978356),(1467,11437499272096421175318),(1468,1103514964042612871),(1471,98967590600810),(1472,1116992772810154000),(1473,927840490828922958),(1474,119857236893723),(1475,8486484121854260568154),(1476,8486322025807343845510),(1477,117657945169943),(1478,837769589873303595),(1480,963872585039691799),(1481,117659959230487),(1482,810742502202146832),(1483,1035926881885814886),(1484,9150620988537844391975),(1485,1396163716999208998),(1487,1441214007192444960),(1488,175925887426585),(1489,1819518574713471015),(1490,126454038577185),(1491,117657408553007),(1493,2434178864865948503441732438204450),(1494,6863017558368784269427),(1495,9150666051479267565734),(1496,940945655496914586780666634288),(1497,931042135182631542382517485616),(1498,1558308699096408093),(1499,14351864159359312551942),(1500,1103503417291497651),(1501,136905573728409),(1503,125354862911633),(1505,14362001441),(1506,1396146124410241031),(1507,131951865233469),(1508,9187307295161499943057),(1509,14351864157160289263626),(1510,125358889885849),(1512,1080983767806246939),(1513,1121528813669023904),(1514,125358889443473),(1515,136904768684089),(1518,113262180384815),(1520,2028404386283927211470834052063238),(1521,136904500256913),(1522,1823994136123162642),(1523,202317723312173),(1524,127005875363883),(1525,111829881547431942942285874),(1528,487304290122605574901487157182466651111458),(1529,103916131229862),(1530,931039112868096016611281748041),(1533,1121528813870317752),(1534,981902378725490711),(1536,12027736552154121953286),(1537,11806997156850347401248),(1538,837769592356388891),(1540,8486466158036507517062),(1541,13208332681419566997542),(1542,2028404384168011874736454016098322),(1543,131955220652110),(1544,1117005969499996217),(1545,19109680895795185690677187267669344262),(1546,108203104088588605979025455),(1547,131955220676655),(1548,931005871798895159290219675704),(1549,1080966172666880043),(1550,837755302261776400),(1551,981883686357368922),(1552,8855473044873370263623),(1553,708163969013839111175342243872),(1554,15369109551),(1555,126457662455855),(1558,7637875377908189593739),(1559,8117553796212875042955),(1560,1085494518219399318),(1562,172627285393437),(1565,1040450275608486038),(1567,133600864059416),(1569,13577452218725958025232),(1570,136353267449976),(1573,102814538481688),(1574,1040455771018895529),(1576,9150269686874108518416),(1577,113259899387928),(1579,940900323176949429703350386746),(1580,8117553797862142509210),(1582,1080949682677350433),(1584,125359023661201),(1586,13577348635934730281008),(1587,842273747645841542),(1589,8486466127797655748697),(1590,126453501706319),(1591,9664544847),(1592,131955220676625),(1594,15052930516600733884422),(1595,7464206540027863899234917966741538),(1596,83572548034584),(1597,968376736571383955),(1599,16711983319),(1600,69521167570066619963170950),(1602,8929174493463661822102),(1604,56825306493165181198278796),(1605,74054823978158554413744268),(1607,109412029908202684592807978),(1608,203417369329699),(1611,113259898847265),(1614,616567590663134074275762970824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29641ec81490c95 0x272e1a88a888c97 0x16dc4a189c501c1 0x94067829f0476) (w 0x24124a1c25b18ce 0x11ec069490583b6 0xf8c1c3447b88d6 0x3be09a856d01de)) (q (w 0xe1e4018ab70ffd 0x3e43a88ab70e99 0x3e43fe4387870e 0x219436083870e96) (w 0x15e405280ef109e 0xc053823b0b56 0x94448e8b750a4a 0x16dc4a1829b04b6))) (q (q (w 0x3be51d88ec814b 0x250c0018259014a 0x296128829b04b6 0xd0c1ed8c2d1581) (w 0x236400185ab08f6 0x2ee46458b6a870f 0x2c7c052804b070e 0x1ba40ec80e105f2)) (q (w 0x96412d8b750a4a 0xa6c46c890504a2 0x1f62025c29f1286 0x24dc4a140a591d6) (w 0xe1e214841283b3 0xcb21edc1d901c1 0x27644a8447b978e 0x303a292c0690fc6)))) (q (q (q (w 0x1f8a292c52500d2 0x3bc2928069043a 0x250c02583db0006 0xa6c12d825904a2) (w 0x3bc2d58b6b12d2 0xa6c128825904b6 0x3be02589430006 0xf6e51483870b55)) (q (w 0x1c4a292c4d3152d 0xf4c48b805b1886 0x2dd4282850f0d66 0x96c07082510536) (w 0x12e02581d901de 0x2112077c215140d 0x76605382a50476 0xf7c1e987dd068d))) (q (q (w 0x1ba63148b008537 0x9542c486fb0f09 0x12042d74589859a 0xde42a746fb85a6) (w 0x23b649985ae8f0b 0x241601f88c31811 0x20f249bc3ab0785 0x287c1e1487390e6)) (q (w 0x24de49b83469287 0x2e9a19ec33d0741 0x21921d0c05b18a2 0x12c15341d983b2) (w 0x102406684568097 0x8cc45c495186ce 0x12e02582a29173 0x34a0c7c18f05a2))))) (q (q (q (q (w 0xa6a202c40b080a 0x4dc489429b87b2 0xb2e1658422826f 0xeea205c0051901) (w 0xcfc64e43bb800a 0x12c60a884b08847 0x14a20d6c4dd0359 0xcd460945298872)) (q (w 0x244e3148938866b 0x108a10fc629043d 0x5b448e4423868a 0x24160018904923b) (w 0x17ca46ac59511a9 0xc3454345f38062 0x271615989709273 0x276639380ad0f45))) (q (q (w 0x1f1218ec31d0249 0x29ca50cc721058a 0x1eca0deca6d037a 0x4c250fc7d9020a) (w 0x23443ec4131820a 0x12ea536c06917ba 0x9a44494a878256 0x21ea544c297052a)) (q (w 0x14dc3cd4a978452 0x1eb415a882a8a6f 0x2aa6082878e9537 0x2014562c2b50a45) (w 0x2c46062809095ab 0x2c5618383170e79 0x1102477c23311dd 0x182c34f4b1b86a2)))) (q (q (q (w 0xa5c31a8446963f 0x15ac11d88aa8c6b 0x135e2ae84cd09ae 0x1ea259ccc210fc5) (w 0x245435b4b59817a 0x294c0f485d296bb 0xcb419581a90b8e 0xdc0f084b096d7)) (q (w 0x129a5b9c2ed05d6 0xf7c3254b7b874e 0x2e3e25283bc96fb 0xf4c58083e312d1) (w 0xf661ec892f173b 0x28c45d3c67b10a1 0x2ee618788e09753 0x10244a884d50b25))) (q (q (w 0x120a2c9ca2104ba 0x22dc1fa44838762 0x143c4278aa90dba 0xb4c5dd43f5820a) (w 0xd4426789a092a3 0x3e4082873c9443 0x4ca554cb850f6e 0x7243f0496f92de)) (q (w 0x2f062408bfa977b 0x1c9a5e7c1c90f1d 0x50437f4bd98566 0x2f7e0a0870897b7) (w 0x2a6a5f6cc050f45 0x20725cfc32b173e 0x20a4400882317d6 0x8742a94bef8fe6)))))) (q (q (q (q (q (w 0x1fa451087fc97ef 0x1c623f4c8050ffe 0x15742164bf9858a 0x29540e185d2885b) (w 0x90a0e1c2ad0562 0x69427840b7816e 0xecc5844243835e 0x1924146887e8767)) (q (w 0x72428788c11192 0x133c3de428d860e 0x2bc43d54bff8f7e 0x30160e4886895e3) (w 0x301e1e983d1122d 0x223a604c1410e25 0x4fc0a086f50e1a 0x1fc41d4872c9827))) (q (q (w 0x30a618b874a9843 0x1faa0ccc5b50331 0x136c3fc88131686 0x220c38b47eb89c2) (w 0x141c5d948838e12 0x2d0e0a087170e1e 0x1dac3e683570e51 0x28e65588a3886af)) (q (w 0xee41698ba506ae 0xfb45a181350556 0xca4604848717be 0x1acc3668bc313a6) (w 0x281c2f0867b0ca6 0x245c42885c90a1e 0xaac0cc85b70b6a 0x8440ea885e8333)))) (q (q (q (w 0x66407081930426 0x20b463288248333 0x26545054357903e 0xf440cc85b70006) (w 0xaa40df8b4c8333 0x6620dfc4e5054e 0x4fc399419987a6 0x2d0e2da84d290bf)) (q (w 0x296c52a8bb70751 0x1cbc3e8880f0eea 0x172432988dd0d6e 0x289c2d984d29767) (w 0xc1b58a0a9857 0x15bc4da436b9856 0x15be00282d31776 0x26d627485871135))) (q (q (w 0xcfc23b83d10cdd 0x26d64da836b1136 0x30ae291883b1081 0x1fec09f80af0556) (w 0x26d43dd872911b2 0x228a4dac01d0ade 0x205409f80af08b2 0x1eec39486290ff6)) (q (w 0x17a600285e89147 0x17845548b7d11f9 0x2a3a616c85110ca 0xf445d94a8f8006) (w 0x21442f08011060e 0x2a3c070856f003a 0x2ecc5c88c2c9767 0x3842b7801d1146))))) (q (q (q (q (w 0x15b25d9c9b5151e 0x228c5d981351472 0x15be2b7801d136a 0x15bc451c46f130d) (w 0x8545b389148adf 0x281c1558264922b 0x19bc09a85870b1a 0xf2c49983470996)) (q (w 0x5041974265878a 0x1c3646c870d0556 0xf4c386889704c9 0xdac2b785c90ca6) (w 0x2452132c8a30332 0x9961e8826507a6 0x1d821b5c0030979 0x28045a0825111de))) (q (q (w 0x51c4ff44bd8196 0xd041a2802b01da 0x28040ed8a65097a 0x32c153818b0326) (w 0x10ac2db84128057 0xac01080eb08a6 0x96c06582a718f6 0xf4c24340219682)) (q (w 0x3ae1ef85da8057 0x1d32076c12b0925 0x213c45b80ed0722 0xf4c3428741093e) (w 0x1074243856d0dd6 0x96e015874081db 0x2eba1a0c1691259 0x2c544b844bd832e)))) (q (q (q (w 0xca42a685c28adf 0xb0c2cc8c768bb7 0x23a43a64599857a 0x1bda386c7530af6) (w 0x16fc3a4868515ca 0x16fe28786b3093e 0x1c342df8af90e99 0x1d022dfc7530af6)) (q (w 0x19741e983a506ba 0x294436f86f70cca 0x1d1c14586b5152e 0x19b4324873f0e6a) (w 0x2d7c233846510a2 0x4d42bd850f0d9a 0x127c38c84630996 0x2fe441c84590e1a))) (q (q (w 0x17aa232c7530b7e 0x1cec601873909a6 0x1414265813508ca 0x20e42ce874b08b2) (w 0x1b342df8bf916be 0x15742a5850f0c92 0x1c3424f87530af6 0x5ec21e885888cb)) (q (w 0x18dc28382b70c32 0x2f34265417b8b92 0x1e943ce85f4856f 0x9a40a88077051e) (w 0x1e3c4228865044a 0x896183866912e2 0x257a21ec2290e21 0x2d2455745bf939a))))))) (q (q (q (q (q (q (w 0x15641744619969e 0x16ac12f85768def 0x97e1fe858708a6 0x25b41ee83fd1321) (w 0x2642386c46f07bb 0x293437a44c38986 0xd9c55189368e73 0x97a39fc95d07fa)) (q (w 0xaa212fc3fd09ee 0x14012879905ee 0x13de2698a0515b2 0x1dc23ccc95505b1) (w 0x225e0a881551676 0x158403ac6c900e9 0xc2c299886f0dbe 0x178c37786ad0a76))) (q (q (w 0xc2e1838af90b92 0xc2a03ac6df00e9 0x1bcc10a821d145e 0x1f1441388170efa) (w 0x4cc02b8bb68617 0xad429185d48ac3 0x17ac27f87af02ea 0x8742828b310f2e)) (q (w 0x204c3bc86f30802 0x1724329882d09a6 0x228e11486f28d93 0x23a640a8b7d0e2a) (w 0x1d8a48aca5b17c1 0x1a43cb492d815e 0x251e4a38bd2926f 0x281a1f0c32107c1)))) (q (q (q (w 0x1f924afc2190582 0x16c38a893707a6 0x1e424a47978f2e 0x214434180ff10ca) (w 0x21941738292926f 0x26d62e48637015a 0xbf24ffc9d31519 0x8540118a8314ee)) (q (w 0x1924078820f0426 0x29c3cb850f10ca 0x27fe05389fe940b 0x1eba51cc7610f2d) (w 0x29c11d829f052e 0xbfc35b4a7782ea 0x8541098a7705fa 0x76c2e486371472))) (q (q (w 0x27fe4e989ff0f2e 0x28164ff89d31409 0x14ec1e98ae50e29 0x1acc41283d11052) (w 0xd340b94a778a1e 0x172c2eb88b10d22 0x1c5420b805500b2 0x1de41f1896d15c6)) (q (w 0x20a440a88130fa6 0x2cec07a853b0a7e 0x1cc4128a770fca 0x28140e089ff0cc6) (w 0x214433685b71006 0x2c9a02ac6ef0d5a 0xacc3988481028e 0x166155804b0f5e))))) (q (q (q (q (w 0xb143d780c70e61 0x23a4414434d856a 0x20b402c8acf0466 0x281c18b8751069a) (w 0x84c10a81d50d6e 0x20944e987971606 0x7e02a801f0046 0x9ac12780630ee5)) (q (w 0x23342c282910fca 0x1de443280b90166 0x8e2e486370fa6 0x2e444981031005) (w 0x5d414a82910b6e 0xb8c3cb87d30422 0x40c4c540558556 0x16617187d31126))) (q (q (w 0x8542e4863700a9 0x25c450380230626 0x8e15582e30f5e 0xc3c3cb89e1041d) (w 0x1563e1875101ee 0x1f0c02a81350bc9 0xfbc05a839480ab 0x8440ba8a88849f)) (q (w 0x1e5c3e9803100ae 0x22aa187c6d50bba 0x10c505434d84ee 0x9c44b843958786) (w 0x161636f89c915f2 0x1c542f2c3d111bd 0x1ddc4cb477387c6 0x209442788ad1232)))) (q (q (q (w 0x20a43fa8815093e 0x1dec3f248df8ee6 0x114c61d882507ce 0x1fd42658055003e) (w 0x200e5aa880311be 0x132c40185b700a9 0x23a4364405591be 0x1543b9882913a6)) (q (w 0x1b244124055904a 0x11bc3b9882913a6 0x260a02ac7f500aa 0x274c4e246c9860e) (w 0x2cd441448038f5e 0xad44168bc11776 0x143c32485230556 0x274c3d788030e62))) (q (q (w 0x1e5c45a8307104a 0x237e1e88ab29007 0xb9c41f498b8a32 0x1b5a173c86512e2) (w 0x1ebc05e82b514fa 0x172431b805513a6 0x65427b820a93c3 0x262c41683d113c2)) (q (w 0x134c02a84390f2e 0x17ac5b281be8417 0x2645e444f7832a 0x175433182b30e62) (w 0x7540ba8197159e 0x83c10885210e2a 0x13644168a39061e 0x1ebc01189e1017a)))))) (q (q (q (q (q (w 0x20a42e483cf09ee 0x200c3e1801f0416 0x1e5c4e988130ef2 0x34a011c4d300aa) (w 0x7c04488c7028e 0xa8c2818a91132a 0x15421c8797032a 0x281c15586b709a6)) (q (w 0x156011821513a6 0x1cc4105c147132d 0x281c02a87af0566 0x8c10a89d30d6e) (w 0x1f0c00f8a9080ab 0x1e5c50386690556 0xc3e011821513a6 0x132c4a58b690f0d))) (q (q (w 0x20b43988bbb0902 0x281c4f082ab0566 0x85402a830f0f5e 0x8e4e988150046) (w 0x15640a8a59132d 0x120402a820b0995 0x1adc50382b30e62 0x82e4e986d7105a)) (q (w 0x150415a82b10f29 0x17142e38971082e 0x127c02a834714a6 0x204c3bc84cb1296) (w 0x192441289d3102a 0x1c5202ac50f0dba 0x1b6c1148b3117c6 0xc3e01188150de6)))) (q (q (q (w 0x12fc39880b11235 0x1f9420b84790fea 0x20a41e8896d0f16 0x15422c83b1061e) (w 0x207c40a87d30ef2 0x143c35988250046 0x156428867b0cda 0x20a438a82290415)) (q (w 0xc4403380588417 0x22fc5d0883f0f86 0x1cc405688a10566 0xf4c0a587510fca) (w 0xf3c28786490292 0x179410540598b92 0x15602a80590e2a 0x23a43a8405987be))) (q (q (w 0x1adc36b882d062e 0x274c02c87150452 0x25b44144059904a 0x15419f881500b2) (w 0x1acc187882480ab 0x1cc202cc8290a1e 0x1f944b587f5125a 0x1641e883d70f16)) (q (w 0x205422c84c90762 0x264a02cc023103e 0xaac41283570a76 0x1acc02c89d3140e) (w 0x8c3b988290a1e 0x259c5be875080b3 0x1e5c40a8a010556 0x1c54287864913a6))))) (q (q (q (q (w 0x1ebc3b988290452 0x100200fc01f00aa 0x1d84412801f1662 0x16410a80230f2e) (w 0xf8200fc7731052 0x7c3e185231492 0x16410a8223044e 0x19244e987971026)) (q (w 0x20a42e485e30a1e 0x25c200fc0550ee6 0x95447740238b2e 0x4ca02acb71116a) (w 0x226c39140598be6 0x1b32105c4690e52 0x17ac47d42558a1e 0x166c282806901c2))) (q (q (w 0x15ec41c850f0d9a 0x11642da801f09a6 0xc3e105846f0e66 0x1ca457c896d0e5d) (w 0xcfe2d9801e8623 0x1ccc23483110af6 0x1c84183872d08de 0x2234571430f861e)) (q (w 0x152c43086ef0692 0xd5e1ec86f48623 0xec6234872912d9 0x1bbc18886ad0d71) (w 0xc3c39383b10e5e 0x1cb4237846d0e52 0x15ec57c420b8416 0x141c200872c861f)))) (q (q (q (w 0x82c395846f0e66 0x11a44b6420b8e5e 0x7a105c7290416 0xf8c63c43118b6a) (w 0xf721d8c3d10e46 0x8ec5b843dd87a2 0x105e42e8ae287c3 0x7641ec80f70e31)) (q (w 0x1ca419682290dea 0x19a2236c3b10e5e 0x1c7a23cc2290282 0x3dc15588e108da) (w 0xf6438c856d01be 0x143c32484790dea 0xec43978729060e 0xc9c2aa446d803e))) (q (q (w 0x11b439044bf8b3a 0x15b40a0835688db 0x29c03843578e52 0x13de5b08a030e4e) (w 0x161c44d8b0118a5 0x82c23687290b4e 0x2c0411486f48b2f 0x165c282825f136e)) (q (w 0x11b41ab87210e52 0x97e10583b10e5e 0x1cb22cbc8fb12e1 0x236c10a85510a76) (w 0x260c0ca864f0422 0x141439783070b2e 0x97c39083570762 0x1c8c34a8c3e8b67)))))))) (q (q (q (q (q (q (q (w 0x140426686a90e5a 0x260c0ca85eb0c92 0x1c842d983070b2e 0xec4397846d06ae) (w 0x2104393425f84be 0x30ec4ae80a7080a 0x19242fc80690e46 0x97c38e821d1066)) (q (w 0x11b41ab872109ee 0x82e10583b10e5e 0x127c18388bb0a45 0x108c580873884bf) (w 0x1c841d8872f0e52 0xd5e105835708da 0x1cbc1ab86e10e65 0x1acc105872b0762))) (q (q (w 0x1a52105c72d0a1e 0x1bcc3964357899e 0x24fc62544058452 0xf6439187190e5a) (w 0x1ca420286f507a6 0x82e1d8872f0416 0x170c46d80230aa1 0x8e19689bd0c9e)) (q (w 0xec63c783251191 0x91455081fd05d5 0x5de0e48176880b 0x2c639780b10f59) (w 0xfb439384631009 0x16e2222c445088e 0x1a7c28b446d8aba 0x1406056820a89ef)))) (q (q (q (w 0xbb22b8c57108a5 0x2e2a184c3090482 0x28c402f45018a02 0x20aa2cbc45908de) (w 0x83c10a86f307a2 0x32c17045b3904e 0x1dec2dd88868b73 0xe4437786ad0a62)) (q (w 0x73c1aa84168b8b 0xfcc019839109ea 0x1ab429885410b8a 0x20141c886ef09ea) (w 0x7c41385b7099e 0xb8c3ea88210b6a 0xd562d987e703f6 0x27409083b714e1))) (q (q (w 0xede0b681090632 0x1ada1f9c135090e 0x16d63e0887104e6 0x15b424386eb18c1) (w 0x3ac09d80ec8b8b 0x3ae09a86eb090e 0x14442aa832710b1 0x2ec2076c50f0d66)) (q (w 0xca415e82c313da 0x1bac5ea80ea8bcb 0x1792075c56d090e 0x11a2f2c65d0dbe) (w 0xbc03680950bce 0x171c52983e903d2 0x1a6c35b811f023a 0x17dc3248317094a))))) (q (q (q (q (w 0x213c45b850f0dba 0x2d442885e113ba 0x2eea017c0f910ca 0x1c3a023c2d50b1a) (w 0x233443f406d8282 0x50409f86f4812b 0x47e23c87b6823b 0x208a16ac3ed1121)) (q (w 0x15ec44343e99666 0xc1c17645e787da 0x150c45245f3820a 0xe4c24a45f78946) (w 0x3fc127464f8206 0x9141568b72849f 0x12bc61746638352 0x80c3c446a9873a))) (q (q (w 0x7a101c7c9048a 0x15742c745778aee 0x16462ae85908b1f 0x7a269c55d09a5) (w 0x157413145758aea 0x104e2ae841284c7 0x10321fec3fd003d 0x1574208440d8aba)) (q (w 0x10562ae84148823 0x982204c409003d 0x161c00f42618aba 0x97612e801e8b0f) (w 0x252235cc55d1219 0x15744eb46db8aba 0x1c564e6801e8dc3 0x1e4238cc55d1421)))) (q (q (q (w 0x1574594471d8aba 0x11ce2ae84728e63 0x26ca39cc55d1225 0x157457547518aba) (w 0x1de62ae8b528ee7 0x2de2346c55d0d19 0x157451d477b8aba 0x1e462ae8a1c8f0f)) (q (w 0x239a3cac55d11a9 0x15744f847978aba 0x177e2ae85de8f5f 0x7a3e1c55d1235) (w 0x157433544238846 0x1f262ae8c848cd7 0xdfa3e9c82f003d 0x1574049437f8aba))) (q (q (w 0x4f609e801e8127 0x1da210fc55d043d 0x157448e47698aba 0x1f962ae899e8fab) (w 0x2d423fac55d14f5 0x15745ba48038aba 0xf6e2ae83da9027 0x28a240ac55d129d)) (q (w 0x1574292481f8aba 0xe1e2ae83868a4b 0x2fba2c4c589003d 0x164c00f48258aba) (w 0x120e2ae84828b27 0x7a3f5c55d0fd5 0x15742f4470d8e1a 0x16fe2df801e8bd3)))))) (q (q (q (q (q (w 0x2cf239fc73f003d 0x15743bb48298aba 0x15602a801e8abb 0x1f0200fc3dd003d) (w 0x11d42b843dd90e2 0xb4c2ff86590196 0x104e58b84128ae3 0x196622983e70dd9)) (q (w 0x1dde2528a7910a1 0x2a416cb2b0b39 0x281a005c231045a 0x91441f482f91f6) (w 0x1bbc2678aa690b3 0x22863ef87e110e3 0x1ab407a8b870a65 0x1fd44c848a58dde))) (q (q (w 0x22ee04e81268feb 0x22fe3a686270e95 0x231e3df86270f79 0x1e6a46ac507147d) (w 0x239e3df87bd182a 0x1cbc3d682b310b1 0x243612289ee91d3 0x20e4489c47111f5)) (q (w 0x246e23787b108b2 0x2e4a48ec1c109e9 0x243c3cd492d8902 0x1cec240871f0b6e) (w 0x19ec51887a30bc2 0x246c02f845910a2 0x1eb2487c91b125a 0x79c2e1854d07ae)))) (q (q (q (w 0x20e21ebc96b062e 0x116448787b111f6 0x1ec45ad859b07ae 0x143c36686dd121e) (w 0xf5e22c87a70e76 0x172c5db81cd09a1 0x15144e341cd8c12 0x170c0e6869f0ba6)) (q (w 0xc5418741cd860e 0x195430384d1138e 0x73412586250c56 0xde447b888709da) (w 0x1e743ab87a5087e 0x178c36a86c30dba 0x1b342cd81af0b92 0x20e415e857b0a1e))) (q (q (w 0x73605a80bb08b2 0x1eac3d687a10f35 0x1e9c294888f0b6e 0x272445e443f80be) (w 0x110c1f5865d094e 0x10fc1bc81cd1462 0x11c44b5805f0746 0x1e9c3ce87570f4a)) (q (w 0x214433d83d70236 0x143c366859b035e 0x73622c88390af6 0x15ec3228b7b0b85) (w 0x20e40e688fa887f 0x1e7a0e6c4590b2a 0x278c02e80f11532 0x1e8c1f3864b0dfe))))) (q (q (q (q (w 0x178433d8a310886 0x2e4c25a871f10a2 0x24cc23e848100be 0x1e9c0e687b108de) (w 0x1cea0e6c3d708b2 0x1e9c5df43d78276 0x28c58043d787ae 0xf5e1eb8bda8147)) (q (w 0x13c4b580a301cd 0xf5c09f871e81cf 0x11f638c84aa87af 0x143c36688fb0d61) (w 0xd2426688608957 0x1e8a20bc4170d2a 0x1eac20b84b5867e 0x1e9c37786ad0956))) (q (q (w 0xf4c3cf87ad039a 0x2efc42b838307c6 0x1e9c5ce83d916fa 0x105e18389708707) (w 0x132a255c38314c5 0x24f42aa462b9562 0x20bc50386b30556 0x51c11483d70a1e)) (q (w 0xf4c37f81cd0996 0xf2c52c83d10f5a 0x12d2255c7a70956 0x12b409e44b5820a) (w 0x12d411287aa8aab 0x12ac1eb83830dfe 0x11c426543838f36 0xe0c2558310896b)))) (q (q (q (w 0x192e38e87f48707 0x2fc21bec37d0a35 0x6c148451b8432 0xc94202401b8526) (w 0x2e540a1868a864b 0xfac21088868287 0x1956212840c87d7 0x103213cc27904c1)) (q (w 0x11645d446b1884e 0x26bc14186188f3b 0x8be119822f17f6 0x2142417c2b50655) (w 0xd0c2c7485795da 0x243e1c8880490c3 0xd9654283650859 0x1fea248c4a50921))) (q (q (w 0x304c3a4491b9752 0x24f610a83170dae 0x116c22f82af18ed 0x1f343b5885b16be) (w 0x1bbc46d88430a0e 0x5ee36a869902f6 0x2e52157c53b10e1 0x5c410d894987c6)) (q (w 0x874408816f02d6 0x28c418887ba929f 0x264e2fc86751082 0xc1c3dd891b0621) (w 0x2bc4c986490656 0x11641558765027e 0x18a446c8c7f0e52 0x5ac3fd84e912a2))))))) (q (q (q (q (q (q (w 0x179a48dc17102de 0xc444c9c80d099e 0x2e5c48d88190ff6 0x5ac0b8816f0eca) (w 0x1d944c98b96932b 0x264e0b5817102de 0x1d2424f81470639 0x21434d86ed011a)) (q (w 0x15dc39483e7081e 0x22dc2f0823b0752 0x213c42888451326 0x26543dd8307020a) (w 0xd1427484e30eca 0x5bc48d88190ff6 0x250a3a4c17102d6 0xe2c3ee88810efe))) (q (q (w 0x14bc29684a30942 0x1bb424a8131038e 0x8ec2bb83e7101a 0x1e3c34c88b7115a) (w 0x138c36a884f108a 0x4143e6876b09d2 0x1f7402e89488a5b 0x5bc0b8816b07a2)) (q (w 0x2eb42dc82a88a5f 0x204440688d502ea 0x8ec36a86990a5e 0x2e5c40c852d108a) (w 0x5bc0b8816b060e 0x246c3fd87bb020a 0xb14394452d8e92 0x1b8422c84710b42)))) (q (q (q (w 0x203426789a10692 0x246c40c83450a0e 0x1b5434c88430e92 0x5bc5cb852d0622) (w 0x139a297c17102d6 0xf8c6094577842a 0x11c401045a18dd6 0xcbc15582c50e52)) (q (w 0x14bc40885770b42 0x1d2429685c90ca6 0xa6a010c91b1032 0x3841a28c2500d2) (w 0x138c27285eb0537 0x16b452f40218042 0x177422c8b9b0556 0x139427486d50d46))) (q (q (w 0x1e9c0b7817102d6 0x5c40b582e90eca 0x13fc0ba802102de 0x2032174c4e309ca) (w 0x1f7442e87fb15c6 0x139427189f305d2 0x29c52184fa85d3 0x5ac63f8a5f052a)) (q (w 0xd163d3816f02e2 0x5c415588d914bd 0x18a2274c16f02d6 0x172213ac2750902) (w 0xba440444fb8c6e 0x15dc2d086d685d3 0x14b613a88190f4e 0x14b440888cf05d1))))) (q (q (q (q (w 0xd141a486d50d32 0x13a427d8b9b0fda 0x843d382751032 0xc4404a87ba868b) (w 0x143c324834509d2 0x2d7c17440958042 0x5ac27480950d1a 0x1b54421816f02e2)) (q (w 0x14b440882751032 0x105c3dd40218042 0xba615581d8812b 0x16dc14584e90129) (w 0x16dc01040958042 0x2a7446a880c868b 0x15dc5d6881102ea 0x1b5435b82ab0d32))) (q (q (w 0x138c2f58b9712e2 0xc1c04a87a709ca 0x5ac0b8816f0f76 0x253c35b4095868a) (w 0x1eec183809501c2 0x256010833f068a 0x132c3bf84590b35 0x127c4fe83eb0482)) (q (w 0x1a3432289390ace 0xc1c2b986fb1032 0xcfc40687bb099e 0x1f343b584e50b6e) (w 0x210c04a81350042 0x22b435586d50d86 0x5c40b78765109e 0xf8c0a1434582d6)))) (q (q (q (w 0x116440884cb095a 0x5c42bd883902f6 0x4d4010816f02d6 0x9d440c833f012a) (w 0x841a287a709d2 0x5ac0b8816f0eca 0x5ee0ba8b9a8287 0x17ac3d384e909fe)) (q (w 0x138c3b281431012 0x5bc0b8816b09ca 0xa520a1c6d50bba 0x202427f8175025a) (w 0x13a43d3809509ca 0xf8c49e427589c6 0x20442bb84e70652 0x1e9c274827516be))) (q (q (w 0x192436a85dd1086 0x5c419f868d0a1e 0x20640b5802102de 0x12fa13ac14318fe) (w 0x2e5c2d088110a0e 0x1a3440c82750bd6 0x236c0a1833f18fe 0x138c36a86ef1086)) (q (w 0x5bc0b8816b09ca 0x8614d8021012a 0x17a204ac2ab1759 0x16dc20a4143819e) (w 0x414340416b8622 0x1c2438088fd02df 0x7fc15d832e82e3 0x13d4032864911e2)))))) (q (q (q (q (q (w 0x133c287895f126e 0x1c240b887110622 0x1bd4007870f073a 0x16c1c5870b0e06) (w 0x258439f427587ce 0x25c214dc4eb0a4a 0xbfc1ed8717058a 0x1bd40b8831105fa)) (q (w 0xa6c14f805b053a 0x162c1ce80430082 0x4741c583e704ea 0x112c4c380cb0786) (w 0x21020b8c0a70116 0xbf4380816f82de 0x9d638486b705fe 0x127c093842b1135))) (q (q (w 0xf9c24a848f1552 0x245214dc3850042 0xcbc09982c100ae 0xc0c2e48653079e) (w 0x1d9c3fc87270f6e 0xbfc17e829b0f96 0x47435b429b823a 0xa7c13a803d0536)) (q (w 0x10410782150426 0x261c549839d0086 0x5c4070808b0896 0xf0c1c580cb023a) (w 0x5c61e980a707ce 0xe8213acaa910c9 0x1b5433c844307a6 0x66400e8a8f01c2)))) (q (q (q (w 0xf9c05380d304ca 0x3a069c1710116 0x2a4c070805b07a6 0x3e04580d3018e) (w 0xf601e80410245 0x299c56f81350995 0x51c13a40d390f2 0x269406980a70996)) (q (w 0x5c40b58adf14ce 0xf2069c00f0116 0x21e4069403d828e 0xf9c42b400f801e) (w 0x29c0b5801d0692 0x3e007844f0116 0x281a069cb0b01c1 0xf4c603805b1702))) (q (q (w 0x3640128a2482d7 0x21920b8c00f0116 0x9426042759596 0x103c1a1800f01b2) (w 0xf0a06cc08b02e2 0x5c624c80d9089e 0x3640b8844f1415 0x1e8c0b7879a82e3)) (q (w 0x201415a82e68537 0x1e042e442c182de 0xa6e14d82c10a6e 0x382160c02106c5) (w 0x109c265813502d6 0x112c00780211136 0x38c265416b81b2 0xfec1fe842707b6))))) (q (q (q (q (w 0x364225816b1136 0x3c0b8800301a2 0xf0a0b5c0210116 0xa6a01ec487007a) (w 0x38c2ff81b706d6 0x10a4269803d0996 0xf441d683fd0856 0x10c1e583d31136)) (q (w 0x5ac1e182c10716 0x113c0b8800301a2 0x29c00780d90896 0x3e010808b07ce) (w 0x841ec403d88a2 0x5ae010834681b3 0x226a0b8c0211241 0x84497429b8042))) (q (q (w 0xd1e010896c868b 0x26621b1c02110ed 0x8449943858042 0xeb6010896a8743) (w 0x11aa006c0210019 0x843c543cb8042 0xf6e01084ae87b3 0x218a1fec0211261)) (q (w 0x84580440f8042 0xf1e01083c6882b 0x2b42213c0211251 0x845a6442b8042) (w 0x112e0108b628887 0x1a12227c0211561 0x845df446b8042 0x13060108a44895f)))) (q (q (q (w 0xe62271c0210fa5 0x8449243998042 0x139e0108b4489cb 0xb5a274c02114b1) (w 0x8400342d78042 0x41e0108106800f 0x7ba27dc021111d 0x841e441ef8042)) (q (w 0x149601085488793 0x23b2296c021169d 0x845be452f8042 0x15ce01088ee8a93) (w 0x1862241c0210905 0x842ad45778042 0x162e010870c8ab7 0x251a15bc021056d))) (q (q (w 0x845e945a18042 0x16e60108c608b5b 0x157200fc021003d 0x8402a455d8042) (w 0x17a601086d880ab 0x2a30cc0210d51 0x84051400b8042 0x39e01080e68147)) (q (w 0x2e7223ec02108f9 0x8431546298042 0x86010822e8c57 0xfe2050c0a10241) (w 0x215c20c807d133a 0xc403383510ec6 0x10845d5412190ca 0x2be41de89710d6e))))))))) (q (q (q (q (q (q (q (q (w 0xb34225804a845f 0x3c61d43f982da 0x19b41df442192ba 0x1f1c199833110a2) (w 0x42c092433187a2 0x198c41943db87b6 0x19fa225c3070a46 0x1082331c6ef0d5a)) (q (w 0x198c3e7467988de 0xcc43e883370666 0x194c16f832e8663 0x1084234836285bf) (w 0x63c260433386ce 0x11241b7418f87f2 0x4cc41d832a866f 0x1c8c1d487d686c7))) (q (q (w 0x8a40a08a0686df 0xfe60d587c08753 0x1b8a0f9c1f30471 0x472234c6391526) (w 0x1a062b6866381b2 0x4ca04dc3ff0135 0x2b143e0468592c6 0x2e7a346c7ad1056)) (q (w 0x174a354c50f0c92 0xa541488bcb04d6 0x85c10c820100c2 0x1b5435486d70bba) (w 0x20ac3d68775101e 0xbf236cc3311536 0x159411d848d123a 0x213c36080f10ace)))) (q (q (q (w 0x1fcc05e8ba8891b 0x1bae22c846f0acb 0x20ac37587190cdd 0x1bae2bc87ad0af6) (w 0x16f442981a30651 0x15f44fa85410a7e 0x15ac3f1826d099e 0x11541f3800f110e)) (q (w 0xaac51f84ef08a2 0x16ac1ba85050702 0x208c267866f0b4e 0x213c36086ab103a) (w 0x172432986d50d32 0xca62868bf484db 0x1254018886d0cad 0x117c22d838d091e))) (q (q (w 0x1db21bac33107da 0xe060a781551816 0x2142174c2e912e1 0xcc44e7438d8bc2) (w 0xa4c2fe813288a3 0x123e2578c088267 0x14362108475036d 0x37c0d48a5b0be9)) (q (w 0x172432983dd0b6a 0x1d3c3e0880f0eea 0xf744b845fd8662 0x16d40ff878e8caf) (w 0x3032381c3dd0f82 0x16d412081e10352 0x2194422878f0cae 0xf743e0880f0eea))))) (q (q (q (q (w 0xcfc2dac33104e6 0x42c08980f100e6 0x4e42dc87128217 0x9d432bc74f18ba) (w 0x1456353851484eb 0x2112027c04f1911 0xf763e083dd1596 0x20c0a284ad0639)) (q (w 0xf7455c810b04a6 0x1d3a129c7e30476 0x51609a814510e6 0x1c363a7865710e5) (w 0x514072802907b6 0x2454180830476 0x2aec05e8029800a 0x9dc13c87ad0f82))) (q (q (w 0x1fcc129833f04c2 0x1f0405888e8828b 0x2c60a287f3067e 0x20ac596829911f1) (w 0x140048a830c8a 0xe7a0a2c7c1060e 0x51424f849d0756 0x24085850f0dba)) (q (w 0x1b8c058833f011e 0x16945a540b18fc6 0x24c4378c1b01c2 0xeec45984eb09a6) (w 0x1f0411d833f0516 0x51600280091506 0x2594129ca9b0f2d 0x51419f845308b2)))) (q (q (q (w 0x140048a830162 0xe143d740b1811e 0x1b0411d89a712b2 0x2a0c04780b1109e) (w 0x2c619f80050012 0xa5c5d181830bad 0x51619880bd1382 0xe7e004819511f1)) (q (w 0x25c41d5c13f0e5d 0x1ebc59682ab05a6 0xcfc1cf884f0d82 0x208c18388c101c2) (w 0x24541823b0f82 0xa439743db800a 0x5d410a8239152a 0x9dc0ee88f9041e))) (q (q (w 0x98405e816902da 0x3841ed87ad04f2 0x8ec19f83071182 0x1fcc41187c10012) (w 0x2b2c2da40298162 0x23e40ba86348163 0x2f41e185b70692 0x22ac3e087ad048a)) (q (w 0x1424c85cd0b6e 0x23c1f3833f0012 0x34c04584070fe6 0xcc412688c881a7) (w 0x100c1e480d283bb 0x1dd403981dc81a7 0xcfc4378241101e 0x1cbc09f8522849b)))))) (q (q (q (q (q (w 0xaa415180c30556 0x21bc11d824d02ea 0x19240708c1b0f82 0x1dd40bb424d8a1e) (w 0x91419887c1101e 0xcfc070824d0f5a 0xa5a126c7c11046 0x2431f85dd126a)) (q (w 0xcfc3e08245049a 0x17745e24279814e 0xab42e98bb70daa 0x1f0440787750562) (w 0x71c12288590662 0xbb417587c11046 0xcfc12280a704f2 0x225213cc7c1060e))) (q (q (w 0x982154c0ad027e 0x98619f802904fa 0x25c39782b30551 0x1f0419f82790122) (w 0x42c069828b04c2 0x9862fe882281a7 0x70453442799596 0x2f443942a985e2)) (q (w 0x134c154850d0fe6 0x1d3c3e082450516 0x195c56582790e5e 0xcfc039800501a6) (w 0x1cc05840d3849a 0xf0a154c33f04f3 0x189c1a4820f1222 0x1adc10a821102ea)))) (q (q (q (w 0x20743e084cf060e 0xe7c37786ad1046 0xcfc12680d30f5a 0x93624783aa81a7) (w 0x34e2db82a901a6 0xf742c8878712d1 0x34c11d802904fa 0x208a014c33f0b6e)) (q (w 0x1b042b382a9899e 0x159a1cfc81d109e 0xaac26682df0d8e 0xe7c0ca8b7115b2) (w 0x1cbc09f806901c2 0x175c507439f8fc6 0x40403385630757 0x215c230846310aa))) (q (q (w 0x2ce43b186ef10ca 0x1f8c4078775103a 0x2b621e4c331015e 0xeaa1edc19509a6) (w 0x215408080670abe 0x215c1cf846108c6 0xf243b186ef10ca 0x1cc002881d1672)) (q (w 0x34c3f1880f0eea 0xa419f85b70f82 0x1cbc09f87f3015e 0x1a407083db0662) (w 0xcfc06987e3000a 0xc7413f89a2873f 0x51c2568091024a 0x42c03980b1012e))))) (q (q (q (q (w 0x30c01485b7067e 0x1be03780e684ff 0x29d2073c27f073d 0x12b4091806f076a) (w 0x9fe0048097028e 0x7dc24e84af075d 0x9fc09281230116 0x1c3404b8147095a)) (q (w 0x22e2db87c10216 0x20ac02e85490e25 0x1eb412287e3109a 0x2f4045872f04ea) (w 0x34c07387ad048a 0x1fcc19f85b70f82 0xaac34085228117 0x2c40488b6f012e))) (q (q (w 0x42c03980090c62 0x192404584070052 0x16dc3e0833f0a1e 0x1cbc05688e881a7) (w 0x25c05840ad8f5a 0x1cc06980ad1622 0xcfc2db87c10216 0xa604584070052)) (q (w 0x13a2045c3270649 0xbfc4e240ad88fe 0x11c422940b1827e 0x1fcc062840901a7) (w 0x39e3158c70818b 0xada085c3d31811 0x18043f940ad815a 0x1bf409f83c5068a)))) (q (q (q (w 0x7de31580290622 0x3643f980af00e1 0x1f8c18887c11572 0x4fc014880103ee) (w 0x2b431541f78e5e 0x1c4c02e87e3015b 0x1fca0fbc1f7095e 0xd8c3f180af0b26)) (q (w 0x1f0437e830700ba 0x1cbc09a80290622 0x7dc0a48713028e 0xc1c2e042758556) (w 0xc4413fc7c10dfa 0x1cbc01482750f5a 0xa9213ac1f7028e 0x4d401486fd12e6))) (q (q (w 0xc4412e827503ee 0x1bf44da85c084bb 0x1eb415983110f82 0x4d40a3872f04ba) (w 0x2b20fbc02903ee 0xc1c17440ad828e 0xa43e086fd04bb 0x118c2a4882a84eb)) (q (w 0x200402d8ba90e26 0x38405380c30e5e 0x7dc01482750356 0x2443588122863b) (w 0x2b34397809700de 0x1c4c0a485491056 0xc74428805b0cf6 0x384400843907da))))))) (q (q (q (q (q (q (w 0x9d408482590356 0x492037c1f70052 0x25c0a382cf0636 0x11bc23e40978212) (w 0x2c2a091ca7105c2 0x157404b81230292 0x1d544a28c7b0322 0x38403787f30c62)) (q (w 0x1413a82590356 0x1be12681f70012 0x200422c84710ac9 0x7dc03787ad0052) (w 0x25c31587e2812f 0x12bc389805d028e 0xd141e28c70812f 0x31c2073c71301ce))) (q (q (w 0x29d2091c713089e 0xf1414d80f1013e 0x19f43f183cf13c6 0x132c22c8a3100ba) (w 0x1c4c07387f30246 0x7dc01488010012 0x1eb404b85010e5e 0x14043ce409f80de)) (q (w 0x7dc04b806f0f5a 0x27c31480291002 0x39c06c87f281cf 0x2c4246409f813e) (w 0x207437584cf10ca 0x208c02e87e30842 0x1eb4014880104fe 0x1bf412281328163)))) (q (q (q (w 0x11bc12940e78f82 0x52438980b108b2 0x140404f81350e5e 0x7dc03787ad012e) (w 0xf3c2f880128163 0x28c433e80530ca6 0xe3c25c40138662 0x172c1a488b10946)) (q (w 0x1f8c41180571416 0x244f1805d0206 0x2004407877500e6 0x11741c683310052) (w 0x1c4c159801308c2 0x140404f81350292 0x20040fb806f0f5a 0x1cbc3ba880f0052))) (q (q (w 0x4e05887f3012e 0xa40098bd110c9 0x1962037c01304e6 0x11c40538801094a) (w 0x1d3c28080bd0fe6 0x1bc014801317a2 0x305c57381b680df 0x31ec070840b09a6)) (q (w 0x1bc3d682790356 0x254441540978026 0x2bc2bc87790e5e 0x1fcc1f6896f1122) (w 0x1d3c40084a5012e 0x1eb4139802917a2 0x1eb204bc01300de 0x27e265813515d2))))) (q (q (q (q (w 0x27c1fc83f51045 0x2f1c252805b01c2 0x2004062846b0e26 0xa40098bd10e9e) (w 0x4e4017409f812e 0x1fcc1d1846b0e26 0x200404f8471075a 0x27e01480130e9e)) (q (w 0x20041d683a3005d 0xce40f640b18e9e 0x1dd4415802f0a1e 0x1d3c0148801101e) (w 0x4c04b80eb018a 0x2ad425b41238662 0xbc4b883a30556 0x2c43a78801178e))) (q (q (w 0x27c06280eb0246 0xbe0148013012e 0x1cbc039831104c1 0xa45e8802f18ba) (w 0x23c2009c013012e 0xcc419d402f8662 0x27e19885d0812f 0x175a000c3310001)) (q (w 0xcc42ec40b18662 0x48e19888b0818b 0x172a092c3310cb9 0xcc42e741338662) (w 0x7b619884a68273 0x295a0fbc33113d9 0xcc40e742538662 0x5e61988178839f)))) (q (q (q (w 0x3ca130c3310efd 0xcc428940f38662 0x9e61988a8a84eb 0x2f2a13fc33117c9) (w 0xcc45db42cf8662 0xc961988892863b 0x160219cc33115c1 0xcc42fa433b8662)) (q (w 0xe36198889e86c7 0x1aa1c7c3311151 0xcc42cc406b8662 0xe8e1988a22873f) (w 0x1621d5c3310ac1 0xcc42f240598662 0x5de1988176875b 0x4821d7c331087d))) (q (q (w 0x28d42e441218662 0xcc63d680e10da2 0x16b21dac009076d 0xf442c543b78bd2) (w 0xf6e00483f28793 0x25d21eec2e3098d 0x1c4a1f9c421103e 0x121a1fac05b07a6)) (q (w 0x279449543f99826 0xf4446e87028807 0x2c5420180e101e2 0x75c49d44038056) (w 0x230c0ca8baf1352 0x102e3f282388813 0x108659782cd0899 0x231c21fc0f70f1d)))))) (q (q (q (q (q (w 0x102c1088175117e 0x11361a481c103ae 0x1144848633041d 0xe741e18409089a) (w 0xf445ae833f09a6 0x83e2018b150056 0x100e1ce80030b99 0x100a107c3d3041d)) (q (w 0x3c3e481950582 0xcfc1ce88350c32 0x29fc30c42c1841e 0x3c3354409873a) (w 0x100c19f80030812 0x279c58984fc8813 0x21ec47f436186c2 0x245c46480ad023a))) (q (q (w 0x11042d3862901c2 0x5d41e1834909f2 0x104435c87c9084a 0xd8430c83e7001e) (w 0x24c1fa88510cf6 0xe74004801d09a6 0xb0420480e1067e 0x102436983d1041e)) (q (w 0x16dc1ce820f0582 0xc01f8a68801f 0xe007839d0da6 0x83e0158b150d6d) (w 0x139414d83fb0939 0x2e02160c39d106a 0xd8635b832b0452 0x83a001c0030581)))) (q (q (q (w 0x24ac10a8115021e 0x139462c829a841f 0xb061ce820f106a 0x1160eb81f50089) (w 0x45e08b80bd10ad 0xb0424e813507ce 0x16dc1e883d309ca 0xd24001805f041e)) (q (w 0x3c1ce83c3106a 0x4d41a481168007 0x16dc02f84cb0786 0x12741f383fb084a) (w 0xe741e8800f0952 0x2b1441341178536 0x45a0fac7ab0f7e 0x189c387411787a6))) (q (q (w 0xcfc02d87110d7e 0xe741ea83c30692 0x83e00180e1001e 0x13d4333853d072d) (w 0x2e343cd80c50312 0x1d5c57887ab0f5a 0x213c35580bd016a 0x43c07882c68313)) (q (w 0x45c08a85c90bc6 0xb0600180e1001e 0x3142848c750c4d 0x1ef43ad88e702fe) (w 0x1d32163c90d0f82 0x2cc16387bf1772 0x1a6400a81890582 0xee419f86d510ca))))) (q (q (q (q (w 0x43c078802d090a 0x454107800301c2 0xa5a0c4c00f022e 0x5fc16382c1848e) (w 0x80c3de87bf00ca 0x1b5434c85c90c6e 0xcfc2018439025a 0xee4107818907ae)) (q (w 0xc070800f005a 0x62608b811501e2 0x16c107c3d30e01 0x4540788203058f) (w 0xf5c05e800301c2 0xe740c486d300be 0x80e19f800f022e 0x2e3439d87430f35))) (q (q (w 0x3c40018ae901c2 0x17c1018115021e 0x45c1ce81890da6 0x65416f4003801e) (w 0x238c4fd88ce801f 0x14c40f281ce821f 0x38208bc3911676 0xb0c2e9418991f2)) (q (w 0x294435b8a07062a 0x1bd20e7c50f0c92 0x25dc19c40af815e 0xff20f2c9cb06a2) (w 0x2b2c3814203819e 0xbac01b82ec872f 0x9361268272806f 0x9ce422828f10c9)))) (q (q (q (w 0xbae053840f0039 0x1f0412280e712f6 0xcc25840e78dfa 0xc340f585c685db) (w 0xc3609985d283d7 0x3d21cec6550121 0x29043d643fd8a76 0xecc1e589ae8807)) (q (w 0x14643ea8ad68813 0xecc1e58bfa8823 0x10941418408884b 0xd361a68a908507) (w 0x1096485888b105d 0x18c03880670745 0x30609c80c08747 0x1106031884100ce))) (q (q (w 0x165445e84a508c9 0x113e13f8160889b 0x198222ec5790b85 0x1c742aa41398272) (w 0x11943a7446389d2 0x11fe0ba829688fb 0x84410981b903dd 0x12b409a84b48373)) (q (w 0x132a0f7c5c50cc6 0xd161a2862b08c6 0x2382231ca6501c1 0x4ec39e448d970a) (w 0x127606c80ea891f 0xf92037c06f0d11 0x11c409a83e59296 0xc8c42c44a5910a)))))))) (q (q (q (q (q (q (q (w 0x4f4265432391c2 0x41425280a70646 0x2f7c09a81410e02 0x121c27d847103de) (w 0x1c420f7c49d023a 0x22141f244a58282 0x13ec0f783d70196 0x127408e848708e2)) (q (w 0x2b424341ef826a 0x7bc1f2c3d3023a 0x247c1af803c83df 0xd7e1838bce807b) (w 0x38224ec3271609 0x176c2ce4235846a 0x1a04056802a894f 0x1a0c54384c48057))) (q (q (w 0x16e420e8afb10a2 0x11c4265849f090e 0xae01581350d02 0x252c01585b70689) (w 0x7bc09a868108e2 0x7be0a08b808057 0x48e091860b06b5 0x21921a2c21101c1)) (q (w 0x64313435b81fe 0x2f414b4487802e 0x12c612282968953 0x38225bc0a70ca1) (w 0xc1c4e241d583aa 0x131e10a832e8973 0x1f9a25ec4bd01c1 0x139640288270696)))) (q (q (q (w 0x382052cba90149 0xd340dc45139112 0x18421a6c1951522 0x2d2a0c3c1870162) (w 0x2f425845318126 0xa601486888963 0x213c36084031049 0x47e08f87088807)) (q (w 0x18f428786490895 0xd2c3d1444b909e 0x2ed439d453d8f56 0x1cea2aac3830f46) (w 0x3ec212855d8706 0x136421740fb860e 0x157e183822e885f 0x1eb22b0c30512e1))) (q (q (w 0x1d5c3cd87ab0abe 0x1d437945638f4a 0x6e307801a80eb 0xd322b2c2151281) (w 0xaac2b74581814e 0x16062c088648adf 0x167418a84670359 0x28644b88a071072)) (q (w 0x143c366875b0e42 0x315a0d6c7c50af6 0x29440d684fb162a 0x17244278653115a) (w 0x6b62a584eb0f8a 0x119e3d883071215 0x3022c5cac50705 0x54c124853d058a))))) (q (q (q (q (w 0x2c5434e848d12e2 0x143c32480710b16 0x213c31e806700c6 0x18f4070834d08ce) (w 0x1c44278069014e 0xfe2060c1ad020a 0x30606081ad87c6 0xc92246c0a70f19)) (q (w 0x1404432883f00ce 0x281c10a88b50f36 0x294439e84fb1432 0x194c42788b710ce) (w 0x1efc3e280630b92 0x15722c5c0c10dc6 0x19c41fb80bd10ce 0x12ec49b841b0002))) (q (q (w 0xd340fa83910262 0x1a4053806701c2 0x18c2c5810500e2 0x22dc3558653112e) (w 0x6b4060884f0b92 0x17bc27d89d88003 0x91415a883f0183 0x172432987b70f46)) (q (w 0x13ec35d85228abb 0x194c3db85811552 0x1c9a2c5c6e30b92 0x107409f859189f6) (w 0x164c2c5855c8b27 0x162e15585228abb 0x304173405580aa 0x38402a87a3056a)))) (q (q (q (w 0x15742e4865300d2 0x43db88050b26 0x17cc15583e08003 0x21042fd863d1856) (w 0x306183842480ab 0x414183848d00a9 0x1f9c562879e80ab 0x14dc41c43e18f66)) (q (w 0x2b442344258f8a 0x15602a80e0891b 0xf34175455d91a2 0x119c32185e11082) (w 0xc92175c1050f62 0x20fc029805704d6 0x25c202bc97110ca 0x1ecc183855d1822))) (q (q (w 0x1f62135c3d10002 0x9ae135800107a2 0xf3664b84fb15f5 0x9ac1fc800107aa) (w 0x9ae2c080e08003 0x1a402a446780d2 0x89c16785d280ab 0x1c418183010066)) (q (w 0x91442282f1071e 0x205c3be87b11056 0x3043cf42f1820a 0x133429845998fce) (w 0x1a41d180e10ace 0x4bc23380ff0516 0x1b04233857b14a2 0x1f142e4884f0ca6)))))) (q (q (q (q (q (w 0x1574000875b0f66 0x374245886481ff 0x153404b82cf06ba 0x5842e986650a22) (w 0xc4c4e485f70b3a 0x1b3403184250af6 0x25c43368223044e 0x1f0442886d70a1e)) (q (w 0x1ecc3e2879b0a6e 0x1eb21aec7b90eb6 0x3fc1ae81050182 0x1132060c4eb0002) (w 0x30418388e10956 0x3fc1ae810505e2 0x12d2060c4eb0002 0x3042cc42f1828e))) (q (q (w 0x13ac07f835d020a 0x1b243db40c18002 0x3fe2e486531002 0x194c07f8ac50f45) (w 0x3043db88050b92 0xd045d640c18002 0x3841558195116a 0x1f04380805b0752)) (q (w 0x30400083d306bb 0x172432986c88747 0x122e2ae83a2889b 0xe8c245844d1001) (w 0x2a6c07343a38002 0xe8c06080010f5a 0xbae17587c481cf 0x14dc226c3a9041d)))) (q (q (q (w 0x39e06083a301ce 0xccc00e83ed01f5 0x30417580e7020a 0x2ff444a40e78746) (w 0x20143d182b50666 0x3041d180e70f6e 0x304000824c8183 0x29c228885681cf)) (q (w 0x14c426684d707d6 0x35a07dc02b1786 0x1a4404b80b106a6 0x17dc127864f09a2) (w 0x1a0c2bd834b0bce 0x1ecc3e288510cf6 0x35e1f687b90eb6 0x93c32780fb0dc5))) (q (q (w 0x1b04648867b0d2e 0x1a0c24a83a5109e 0x2f0c50d83ed10a2 0x217a07dc1050056) (w 0x179a175c60d095e 0x48a1a9c531099a 0x2ea41bb801908b6 0x12541d2806910ae)) (q (w 0x286c1f688510d06 0xd4c070812d0033 0x1fac07d82eb0247 0x414000884f0d82) (w 0xac5e180e701ae 0x1c9a07dc4eb0182 0x1074175cbdf095e 0x3ee060813f01f6))))) (q (q (q (q (w 0x2f406b81050645 0x216206bc02b1786 0x35c3db8805056a 0x39c07d83d7017a) (w 0x3040158bc309d6 0x2f0c275812281af 0xf4c38b40e78056 0x213c36087eb01ce)) (q (w 0x35c10781050056 0x39e00080c10282 0x7bc5bb862f1105 0xf5c122802b1786) (w 0xf5c05e820f07a6 0xac0a08bc301ce 0x2f7a073c0d70182 0x30406b80e707a6))) (q (q (w 0x2f4199801c8183 0x194c34640d780e2 0x1f8c37e84670b92 0x1543e240e78002) (w 0x105c3db40558fce 0x3ee40287a3056a 0x1a4c30486df039d 0xe4433f8a5102e6)) (q (w 0x225c08287b90f7e 0x172432984eb08ce 0x48c2ae87b28247 0x39c42780550d56) (w 0x85401140558182 0x654183853b0422 0x1b8c3ff88050f6e 0x8e07380550fb2)))) (q (q (q (w 0x31434981730d29 0x19c0fa8391126e 0x17243298063112e 0x3ea02ac84f0d56) (w 0x1541f040fb8046 0x8c2e4865301f6 0x8e06084eb01ce 0xbbc053834d11fd)) (q (w 0x19242fc863b1082 0x15608283071306 0x248a073c55d0f81 0x1acc3df800f0642) (w 0x172432989830a1e 0x3c16380e0801f 0x3e000802301ce 0x188c4f78771089d))) (q (q (w 0x137426f855081f7 0x7405a80fb0247 0xb0c18186b30666 0x8742878071057a) (w 0x16040708b0f11ba 0x39c007810500aa 0x8c14580c10002 0x1f02007c00101fe)) (q (w 0x8c0008537089a 0x35c3d84055801e 0xc1405a83628183 0xe0c3d5873b00e2) (w 0xaf416187a50eae 0x1cea038c105056a 0x1c406b83830ac2 0x1540608333003a))))))) (q (q (w 0x2ff202ac00f0046 0xad417380a7081e 0x1543db88050f46 0x1c82007c023001e) (w 0x5040758701095e 0x1560078023827e 0x1c61838be90f1d 0x30642f84af0e2d)) (w 0x282038c10500e1 0xfc02489a517e6 0x23e4461834d0016 0x5c1950422)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117025214242963642),(1,14698537099),(3,98967791960232),(5,571992982544208120034010308753),(6,98967590600851),(7,1117019715812147232),(9,16107331696),(12,2454456319082185917624028070363158),(13,421967084667289578646179748031015021772834),(14,14362820694),(15,1085493968530759794),(16,9187564043225642967215),(17,12482723873),(20,1080984316354281584),(21,1761313),(23,264949393471234821048244518918),(27,1414163272303001611),(30,118761685901513),(34,7453281839131581956235),(35,136903493329049),(37,1121499123901980838),(39,61964384938171274156474513),(42,1117019715812147258),(43,34456525933561299637288977),(44,5800991993382128016838113708097542),(47,14362787926),(53,23575750736072334194589702),(54,126453501706273),(55,1080939785864740919),(56,1040432130981322811),(58,2434171436923296900349682273124386),(69,777520040665255825968759955489),(73,8523413677836462268531),(74,6863013053118949515321),(75,14942407690241203429452),(77,64987621918987124745617555),(79,1787947744971800582),(81,86321931657361),(82,846820508149536170096974290966),(86,13892821145),(87,684626314036174864),(88,1823976541990764550),(91,11437373171306787553299),(96,1116979027303997456),(98,1841990940500246534),(100,968367938397724810),(105,118211594100886),(106,117659959230615),(108,14429692049),(110,66528171884636),(111,175925820325917),(112,1425454),(117,1277985),(118,544997683224977441),(119,11878727712),(121,1841990941238583302),(122,486447589735653418),(131,6973711529761297465501),(133,131955287785505),(135,886430053425704782943010357286),(139,60149737269758787654810196241998233606),(140,119857237680263),(142,10201727009),(143,981886983012753498),(144,282281462117727569246540791830),(145,202317723639856),(146,1837523629186318408),(152,12765628834200420999227),(153,1751918947952836614),(155,1288077326143430681),(156,1472695771055865862),(158,995415378846400626),(161,7932937721842857205875),(162,51509958133631061579194132508990128138),(171,91819019944070),(172,64986515114354248252702858),(173,98416089710726),(174,124804368777350),(175,104576326629737570555781146),(176,14905419600110310195234),(177,74962256293718157952106630),(178,99515601338502),(179,136905372336297),(181,14228750536),(183,3357676757270472687638),(184,968387733030002838),(185,194621209362531),(187,32342455289248690274164770),(188,255045873156951779398740230154),(189,1396207699544703031),(192,7600743172038122463310),(194,9150670554525783654568),(195,252553672137058329290067755014),(196,102265722585134),(199,9187320822454533054599),(204,963884132261617799),(205,9187564043226314096814),(206,1035923583082487942),(207,1035927981128999046),(211,7302553858654636807934968194465862),(213,1080966727188471920),(214,1974305),(216,616566985868164852638689968280),(217,12416573609),(219,9150666051479267893455),(220,101716906598566),(222,1040455770481967273),(223,8597025012095827361942),(225,7870322672225898957079418149060642),(230,119309226369078),(231,14315218391732326776864),(232,10994736874783114616842),(233,10994736881380184383498),(234,102815948431406),(236,6789226010846232313882),(238,30225064163441669942034450),(242,56826829551951518652948251692725657622),(243,393245),(245,14020939676883748233242),(246,30226576990133590396829724),(247,1116992772810154017),(248,12685009069),(249,1080967826297389200),(250,11807033202148496982048),(251,34156176172663297475412002),(252,9150670554526656102568),(257,118211393020039),(258,1360149213027319846),(260,1085468127255675049),(261,14429650968),(262,96768433111086),(263,113811936198672),(271,75264487744115471537471603),(274,6715096760428146147345),(279,297140067983796383705364447264),(282,132503030603822),(283,1085480771773636655),(289,1612345298024603689),(293,11289668611578937106450),(294,16107044897),(295,12766687180113188610067),(297,1824007879146037254),(298,377),(301,85767141728284),(302,100609273626650),(303,114859759901114763456241696),(304,299613227610234533879222730786),(305,819754100241612915),(306,136903090692231),(309,1040432122323795994),(310,616567892894588971335986077808),(313,2213875032562933694490),(314,62476170260689333168994633920605913122),(316,411077715827796721407849408258558233034758),(319,222654259019794),(321,9187564043225575891120),(326,481917599413043247),(333,1736911),(336,828762947891413043),(340,1080927140004552803),(343,517976086736068650),(347,120960171901081),(348,96218407903275),(351,927827290380279867),(352,11437499269896189689875),(355,113811936198703),(356,614054529363309102598229131288),(357,100617461899411),(359,1751930493898776586),(362,522480784801194013),(363,1121498023584948377),(364,9187523502580377649304),(365,136351858450599),(366,136351858475160),(367,1950154857059385376),(371,265743168031686678),(372,824191721117319194),(373,981871036469616664),(374,32040223802814887383883816),(376,120960708747417),(377,85769021268059),(388,11585073224685896048666),(389,1116994970223255607),(390,247603725516224686323537100806),(391,544998784414605372),(392,1532018),(398,1751932692922064902),(401,4243016879569996300310),(402,34456525915544701768908806),(404,113652235457531251960594505),(408,72544035498902454085812246),(410,2332724718724998253256490438705158),(411,65894464010804413272228039),(412,27203745788120274504474642),(413,36574175457913735997775906),(414,119860392173706),(415,1794162),(416,131953543487632),(418,11812519982),(419,1974484),(421,517972787127312463),(426,9150620991290315456632),(427,109412029935226482185691215),(428,12027664488512367419398),(429,50029926727699),(430,72544072410409949964689466),(431,58827831894042),(432,96723215973965198516518944),(433,17780452833154253255857309269333590034),(434,75264524642109967228846195),(437,1035930730847658123),(438,1040455773166362759),(439,10552501493742019657754),(440,69521204589668203077222534),(442,31608697296444705490859237808514012121835503763462),(446,132506655146185),(447,569518312461471699435135221875),(448,1612415116274950179),(449,12215099446),(450,9187577558973267239112),(451,1103501769634365555),(452,131957033476281),(454,2028387053914156230609479758069766),(455,30226060341671993282936864),(458,119860660584619),(459,1080966175620202543),(460,1121516718302814411),(462,4422102624257213091369524367876211),(463,911160443089448252067805601826),(464,16711885004),(468,7583760401),(469,117578587760863920963895313),(470,4237642536536500301073356450880533675463049250),(471,7707615265637448891231962543915036),(472,2176927492972508094490),(473,1121528813870227632),(474,6899897523071393882256),(475,136905372205213),(477,8486488680436113793171),(478,62129588371516),(479,183623744045126),(480,1630365194696343594),(483,16174973135),(484,1121528813803200626),(485,136903762043084),(486,132504976212001),(487,3547423),(491,12214255649),(492,132505916858528),(493,842272645986779169),(494,8043708236829399711766),(498,1695777),(500,1117024664419123305),(505,69823509831548701609443443),(506,131955287785519),(507,12470512451469814947858),(508,16174415905),(510,508965587872505898),(512,7584178280),(513,594280740135354661853543161968),(514,6369444173129812637842476311650351),(516,9187577559523090161840),(517,594267440659900176538755268723),(518,981902380739747955),(520,9187564043223495475315),(521,72543592907666668718784627),(522,1736849),(526,119857237147681),(528,9187523502031762809013),(529,9187559539076192968818),(530,9150422830153904881722),(531,121510599155912),(533,810744701695393960),(534,1121528812863561843),(535,7018421890460007251477009539530778),(537,837758051913687098),(539,931042135182645058132356423741),(542,79172421369905),(543,32989308600349),(544,47521746761534239977301491585189609490),(545,842273747646120104),(546,846825948315481241548315213846),(547,1540278906820018198),(549,34760528474056617219178528),(550,932347385030852664),(558,208923651833916),(561,132502560841774),(562,1116978477213294620),(564,113259496685702),(565,14765203601),(566,14631256179),(569,9187460451637516640371),(572,7583784977),(573,11806997156854105505824),(574,1117024659453141020),(575,1396207697397170198),(577,1121528813870358643),(579,63229100089351),(582,74961038605909372913246266),(583,102265050841121),(584,12765664862997775097882),(585,1558296054712582170),(586,1558295504352788506),(587,131952805019697),(590,111225640025577860217905185),(594,9664544801),(595,940948080690393990574039859256),(596,1396163716932059174),(597,100066095161398),(599,10537345169),(600,11437499287489785290790),(603,129361814477344714772398103),(604,32439284269081),(605,12765628834750780792858),(606,9150666051479267237934),(607,113652604392412726822764577),(608,98967590625448),(609,1035946675981140174),(610,10469851169),(611,175933739171872),(617,1859699),(618,1884387),(620,1288077325875019802),(625,118211392749682),(626,9150566958536456036439),(627,121510599254173),(628,14832697501),(634,58830449360938),(635,960749673774033640112840310822),(637,16174522521),(640,10200997911),(646,8855477611153751400601),(647,413),(649,132502762373166),(650,15053047625036465766440),(651,891425031574052344718489354278),(653,3991996744684384869592982791661288652735299618),(654,1085494518957400233),(656,1121523315976298665),(657,175925820325920),(658,824257699667894444),(659,1080992019110232232),(660,103371201177185291808202822),(661,9150666051479267508390),(662,98967590600871),(663,136904768585912),(664,614090803558139171936910303347),(667,1116994974383554617),(670,8043600134497303650358),(675,277331515939561726010775109666),(676,16711393425),(682,12766128783789052846134),(685,9150670557824788332719),(687,297140067983796383705297338400),(689,72542412185394280965521440),(690,11408908334),(692,63779392602162),(694,10470228001),(695,102266997800992),(696,1121514517198987417),(697,1085466478256726191),(698,15235178610),(699,9187564043223227007144),(706,1012669108237898796818969673760),(707,136905641074802),(708,9187496482082192269426),(709,175934276067360),(711,136355885252723),(712,1085487367500546072),(713,132505781616673),(715,103372345032980684209872918),(720,136905372688544),(726,136905372696736),(728,9187577554574280925337),(729,1117006518786801784),(732,14698094737),(735,1121528813870407794),(738,14698119201),(740,432),(742,1035945575932575878),(745,14315123789751604543522),(746,2312474499490454489182211777249312),(750,3449143),(751,6863017558368448749683),(752,3514655),(753,3547451),(757,1044962122311065775),(758,544997681010171936),(761,172629432950834),(767,1121530462063755417),(769,14499591230488700059682),(770,62129588420650),(771,14794739135668052885538),(774,136349911810081),(777,3186987),(781,3481903),(782,3547439),(784,2271877479334687806636249575604240),(785,282280554095039643588122443794),(787,517972787932479526),(790,3383607),(795,3547447),(796,927821796849270862),(798,3416379),(800,282280555164973319511150526504),(803,1657386792527921199),(805,69521278381153046150889587),(809,3547457),(813,101167352037399),(815,3318087),(820,3959816224),(822,3514703),(823,9187577558973267247304),(826,3383639),(827,128108541108394),(828,136904701567183),(829,3514711),(831,1630365194696540234),(833,3514715),(834,2213875024315052933142),(835,62126366777376),(837,810742502202245148),(838,96723216235197071279128608),(839,80273610948714),(842,13355951674954057736271),(843,113259361976353),(844,3449191),(845,190221619183645),(849,48384350666807),(852,9150666024530091565088),(853,3416427),(854,3481963),(855,972895730301067417),(858,11807033199947459985440),(859,4026925088),(862,104580127140965141401460814),(863,8486322008206566809616),(864,3416435),(865,3449203),(866,7600900817820719300686),(869,481941791085092943),(871,842269349062525062),(872,8855473083357954695207),(874,420),(875,66524144861216),(876,9150666024533581226016),(877,1121523865061326963),(880,8043753311868605218931),(881,1425487),(882,202317723664461),(883,544999334170427496),(884,136903694909585),(886,50583642456090),(887,424),(888,4243215057748501389391),(891,8892371099301170503857),(893,136904768413849),(894,1080983769819512859),(906,1121528813870293106),(908,16711753843),(910,119861197480051),(920,9187519000082476769395),(923,4464630029825859649565),(924,75264487744112722489966707),(936,75264487744095128156168307),(938,968376736504135827),(940,819735405792378934),(942,707150362641645626),(944,102816149790859),(945,463919145969901590),(948,1117005965138223182),(951,55617339620464475131740192),(953,648584874647511056),(955,481935193209544730),(957,1103500118286458995),(960,130872677099352133174820886),(961,1974473),(962,1657386792527667271),(964,30239925518358),(967,32989308600346),(968,75264487744095128089059443),(969,3221487645),(970,8855473049823051710520),(972,616564264862611900152912478359),(976,63779258589243),(983,111834788980404120722473010),(986,1116992773615460380),(993,846820507706404471567714803734),(1012,7261716725888061932480330596040783),(1013,1666451723256750181),(1018,569518312498405754068088193139),(1025,134704335847539),(1033,1121523862913581171),(1034,916145150349553544317935140914),(1039,981904029939548275),(1044,950359589014364275),(1046,113647919167146770964578360),(1047,1441218405239021600),(1048,196819561537571),(1051,16617195862012337906097615701350211602),(1052,66528171720760),(1054,1288061931168702486),(1055,30790016974870),(1056,1288079525166710806),(1057,3449209),(1058,32989308665882),(1060,13872496542763753201752),(1061,1035947773545725979),(1063,416),(1064,428),(1065,594245071879327059109264850984),(1066,3481959),(1067,47834259308566),(1068,517946396499173398),(1069,544999334170386520),(1071,136349643374625),(1072,136355885195379),(1074,2147696662),(1075,1558304301049831453),(1076,11142297321521979711530),(1077,1441214006924009504),(1078,1504253408134668358),(1079,3959832618),(1080,517973337956999210),(1082,1666466560019808338),(1086,1396182408629731366),(1087,175925820325936),(1089,916150590515426508145647042576),(1091,63779392733266),(1094,3481935),(1099,199017712181283),(1100,102816082665617),(1102,32438814507037),(1104,8486430078658799058986),(1105,7584178193),(1106,69521277926230652866912298),(1107,96768768712843),(1110,3416445),(1111,1121496924475826326),(1115,3416411),(1116,132506654728361),(1117,66497856869814173953056908),(1118,66528171753532),(1120,481918149437308975),(1121,127005875364010),(1122,517972787932512298),(1124,26391433527334),(1125,10469851197),(1126,401447),(1127,13208413754460270542886),(1129,972895731307700371),(1130,108203325485551235583762470),(1131,1035930179346415643),(1133,3481969),(1134,62126433886240),(1135,1085495069049110742),(1136,517946946456313882),(1137,544997684231733304),(1138,8486484158686758821927),(1141,846820508149126327687409426454),(1145,10552519497145680920598),(1146,136346555850807),(1147,1666398390298755122),(1149,136351656902713),(1151,1116994973847191595),(1152,13208332681418425950255),(1153,1441218404903419936),(1154,7896138809287613046923),(1155,708171223601909577270332014624),(1156,11745444009),(1159,9150566911256583331915),(1161,1117012019029393465),(1164,1711429987989159996),(1169,202317723689008),(1171,118211594215559),(1174,1121515618589655063),(1179,50032745381907),(1183,58829979639837),(1184,11812552750),(1189,14497194144),(1190,175934275977248),(1192,136905573720217),(1193,10551947485560401297437),(1194,119310837670039),(1195,136905573990569),(1197,2028466291749516060052333485178886),(1202,136903627784342),(1203,175925618802717),(1204,1080982672120594589),(1208,4026990624),(1211,1540294300318351379),(1212,891425033308082321392344514600),(1214,7453250304037310570635),(1215,127005875372078),(1216,127005874331694),(1217,11806956639300933353504),(1218,968375087236817043),(1220,100616656593031),(1221,1121528813870399702),(1222,202317723689007),(1223,136904768421977),(1224,8486475169637500305608),(1229,8855486620552029077654),(1237,8560329705974331457736),(1238,1040455772629491847),(1239,1121530463808970968),(1240,9187577558973266985127),(1244,1441182120080048145),(1245,9187514494833246453960),(1247,1121530461929537689),(1248,1396163716999209010),(1249,4462635249165255837419295248351370),(1250,32989040082969),(1252,1842027227269890082),(1253,103367400792108542871592982),(1256,972895730300936330),(1258,321),(1261,1121523865061097589),(1263,1950106471165780006),(1266,11878760480),(1268,176479401771068),(1269,2271877487495047783011337424404514),(1275,1441214006319906845),(1276,1441218408795824169),(1278,1630361895557636173),(1280,6899911046515867697290),(1283,3758489632),(1284,1040455772025577647),(1285,119860660584586),(1286,8560329705974532849870),(1289,247605539200129040543652315146),(1290,981898529428553863),(1291,127008761233513),(1292,1116994972370288697),(1293,517964540790104090),(1295,981897980947316763),(1296,886401642377635721902182555727),(1299,1040455772629557383),(1301,12765664862997775466522),(1302,1040449725315375251),(1303,11811536939),(1305,968382784086392978),(1307,1121528813870399686),(1310,136904768463029),(1311,13208386729564038815782),(1315,96768768688167),(1317,13825294383),(1318,508965585724637201),(1319,113261911916591),(1320,175929981050912),(1322,14315123789751940145186),(1326,14905419600110645796898),(1328,100066027610166),(1329,113261912653878),(1332,1035927981598785670),(1333,108202661326189092844003375),(1334,981897980947062816),(1335,119860660092999),(1337,1040428282691272873),(1344,13208337187767973437478),(1345,98416425255046),(1351,102266863739015),(1353,96217066455174),(1357,1117024661197946937),(1359,7584153648),(1360,11437499272096421175334),(1362,29922832695026112912244742),(1364,119859250954267),(1365,1445703312900284454),(1366,1693419988063158328),(1367,1121528813870399654),(1371,13651113095330943262770),(1372,131951059927119),(1374,102264245706810),(1375,113262181089338),(1376,13825605679),(1377,1396182410777255974),(1379,1540279456911474743),(1380,927843788289327131),(1381,1080966175620202523),(1385,56826413423925238221193362),(1386,96723216136065094663987232),(1387,132506721845420),(1388,8523413693231168536710),(1389,101716571013289),(1390,127008760193063),(1394,202317723697169),(1396,47832447057946),(1399,56826413423925238221193367),(1400,1035927977571672118),(1401,102816082608283),(1402,127005338452103),(1403,851283146326794409),(1404,63779258589244),(1405,113260167282721),(1406,127005405601927),(1407,127558852501670),(1410,13577348635934797389872),(1411,13577348635934797389871),(1412,1121528814205984944),(1414,79172421394448),(1415,62126165450784),(1416,64987511238522682488291475),(1418,12483526717),(1419,131955691208848),(1420,8597218685024632193230),(1421,12618036865563303231567),(1422,1974319),(1423,2957639),(1424,15637799081),(1425,69521278372141447976665222),(1426,11812593703),(1429,132502963716201),(1435,1080962878159519856),(1439,132503701938349),(1440,968375087236792473),(1441,1859771),(1443,13651694059682874056754),(1445,74962256293718160435437736),(1451,247606446115881703097323814922),(1452,1035927976699158551),(1453,1116992770998689846),(1455,13872496542763753201720),(1460,16711753912),(1461,960756330244685100811729256480),(1462,6936818046012461760659),(1464,1040432681274720431),(1465,52174349017582079009859655311515041832),(1467,11437499272096421175318),(1471,98967590600810),(1473,927840490828922958),(1474,119857236893723),(1476,8486322025807343845510),(1479,508965587872350237),(1480,963872585039691799),(1481,117659959230487),(1483,1035926881885814886),(1484,9150620988537844391975),(1485,1396163716999208998),(1490,126454038577185),(1491,343),(1501,136905573728409),(1502,927784408151613483),(1505,14362001441),(1511,481918149437284378),(1512,1080983767806246939),(1515,136904768684089),(1516,981868287690743863),(1518,113262180384815),(1519,119856431841313),(1523,202317723312173),(1525,111829881547431942942285874),(1526,981886985562406939),(1528,487304290122605574901487157182466651111458),(1531,202317723697199),(1533,1121528813870317752),(1535,1035930176594927674),(1536,12027736552154121953286),(1538,91277847448039477437923375),(1540,131951059927073),(1543,131955220652110),(1544,1117005969499996217),(1546,108203104088588605979025455),(1547,131955220676655),(1548,931005871798895159290219675704),(1550,837755302261776400),(1551,981883686357368922),(1552,1288147151373549594),(1553,708163969013839111175342243872),(1555,126457662455855),(1556,126454307012669),(1557,409860005442093078),(1560,1085494518219399318),(1562,172627285393437),(1570,136353267449976),(1574,1040455771018895529),(1587,842273747645841542),(1589,8486466127797655748697),(1590,126453501706319),(1591,9664544847),(1597,968376736571383955),(1607,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292a01fc07100a9 0x41401f80e106be 0x2c371403f80aa 0x4d401f87d917be) (w 0x2e00780eb0056 0x3ac25284af0e59 0xae43c7403f827e 0x1724329830710fe)) (q (w 0x8741464049820a 0x2e6c0ba804901c2 0x93401f830b056a 0x18dc5e183d700aa) (w 0x3c005802b0b92 0x4fc07582eb0002 0xf940074001801e 0x2c430b40018002))) (q (q (w 0x19c1c6400b83a2 0xe3c111822700c6 0xfe1238338801f 0x1c02024c24104e9) (w 0x1561eb81ef10b2 0x30d2038ca0901c1 0x1f143d88753048a 0xc1413980de8143)) (q (w 0x35e287864901ee 0x39e33480691301 0x3ee0a782050ee9 0x39e3e280e70fcd) (w 0x32c22983fb068d 0x2c744bf40ff88e2 0x82c1628a07042a 0x156c07040ff81fe)))) (q (q (q (w 0x155c2ac81d1963a 0x39c3c180ff1356 0x2952073c00109a6 0x1a1c60b40ff863a) (w 0x39c29880e117ba 0x39e000833f09a6 0x4ac0348bbd0761 0x24c29541ef97ba)) (q (w 0x14c407081ef02ea 0xcfc07381ad09a6 0x39e1e880938002 0xa41e9868706b9) (w 0x3840008003144e 0x39c04984d30a62 0xf4c5868bf681cf 0x289c0d680290282))) (q (q (w 0x143c359800309a6 0x39c0d6853101c2 0xcfc049800109a6 0x35c53140298002) (w 0x14dc47d87b50b72 0x2c54014800112e2 0x1d6c01f87b28127 0x46c42c883f10ca)) (q (w 0x13ec47d8501007f 0x424280930956 0xc3c05040938052 0xbc400e40a1962a) (w 0xad401f80bd0a02 0x28425684ab0616 0x19242f1868d03ea 0x1214049850f0b92))))) (q (q (q (q (w 0x419f80290002 0x9a403b8362807f 0x20f43d287570127 0x6a407b80d7186a) (w 0x2c544b886b70f6a 0x17242f188510bc2 0x39e1e8803e8143 0x1e6c1c180a10f55)) (q (w 0xc3c3e041ef8052 0x2c5406b87c50f7e 0x1234212421188fa 0x134c01f81b7003a) (w 0xa407381ef0422 0x2a6c15a830a8423 0x2f410882e70573 0x39c0db801d03de))) (q (q (w 0xfe01f802909a6 0x39e018807b00d5 0xfe000803f067d 0x15442c85b90e41) (w 0x50409f83d70572 0xf5c0158bc3017a 0x401f81ad0052 0xfe1e9811c8053)) (q (w 0x60008029067d 0x10fa014c8a51141 0x291c0704055860a 0xc743fc85d283df) (w 0x24dc0354211820a 0x282c1e1802d0716 0x174a173c3b903f6 0x2d0400e42eb863a)))) (q (q (q (w 0x71c2a0853285df 0x9040bc81dc85e3 0x2f3c460810101fa 0x1df440b80e111fe) (w 0x7a42994179904e 0x13ec39541dd838e 0x14c058430b8e96 0x18841d580ab0152)) (q (w 0x152054c1610ba6 0x92400540ab85da 0x7fc0f08033002a 0x15441e8c3502a2) (w 0x17242f188510bc2 0x14e44f4832a8017 0x6a415d80a88493 0x3dc18482c88153))) (q (q (w 0x13ec05087530516 0x5e40fd80a90e66 0x17842f186ab03ba 0x172442789710352) (w 0xc1c3348851099e 0x1df441087c5104e 0x5e62a58001102e 0x18942e185410c0d)) (q (w 0xb0c27d824b162a 0x1d6c3dc8a19056a 0x14fc4fe80dc83bb 0x167418a841904c2) (w 0x1fc0ee89711072 0x1b0c3558a510ace 0x221c32486cd0dba 0x2ffc28786d5109e)))))) (q (q (q (q (q (w 0x15ec3ad87bd0f7e 0x3763b8854680ff 0xe0a0eec1d10141 0x7a406e81dd03a2) (w 0xaf42e18539074e 0x1b7410a81a9056a 0x143c3348971117a 0x1fc183857b0a96)) (q (w 0x13ba03fc00102f2 0x15f409285090f0a 0xef457c858513fa 0x6a4413853b099e) (w 0x25c446d88550d5a 0x20ac18386ef0cd2 0x205c3be88210f8a 0x23dc0ba82a081bb))) (q (q (w 0x114c1a483e7119e 0x25c00e80cb0d5e 0xb0c2a1854502c2 0x294415585371432) (w 0x1a64361859d0dce 0x141c22c86490d9a 0x1f0442d850f0daa 0x15ec3dc875b0f7a)) (q (w 0x58404b801c824b 0x1c6c395820b1092 0x25c17741798e5e 0x5845b9859b0476) (w 0x20743b686870a9a 0x25e0f484df060e 0xbba0e8c7750a8d 0x20c420f823b04ea)))) (q (q (q (w 0x1a1c283884916e6 0x11f41c1809703a2 0x1b5434c86cd0016 0xaac0d485c90bc6) (w 0x137c4b882bd056a 0x170c0f488bd074e 0x15ec183850f0dba 0x214a005c66901ba)) (q (w 0x133c44383290836 0x5e4005853b103a 0x170c26f83a703d2 0x1a640d482bd058a) (w 0x25c445e86cd0dba 0x15ec28786d50cd2 0x1fc06e8125060e 0x9041b1400b8002))) (q (q (w 0x1fe432884500ee 0xf204bc21301c1 0xcf201ec4e909ce 0x1ac2e68373005a) (w 0xee40fd8a8f05ce 0xfdc062867281bb 0x5e654780e0824b 0x47a0e8c00b067d)) (q (w 0x13ec37e81dd87a6 0x40c0c1832483d3 0x14dc26c8b9b1382 0x43de87b70f36) (w 0x13241ec42138016 0x89c509424b803e 0x14ec58280f50446 0x4f412586fd17ba))))) (q (q (q (q (w 0x1efc3de87b90772 0x143c3248a510d66 0x3d63db81030f8a 0x2c1411480d90e01) (w 0xf412586fd0a76 0x1f1455480f5143e 0x143c35987bf0f7a 0x12542508124807b)) (q (w 0x18c1c884bb126e 0x219442880150d06 0x3d427187b281eb 0x1efc01e8865014e) (w 0x2c000875b0f6e 0x28c08f403d8872 0x13ec0a380e90dfa 0x1c9c0658aa908e2))) (q (q (w 0x20144b882ab058a 0xc1c1748307020a 0x8a410740a3807a 0xf4437e853b160a) (w 0x1edc35986cb143e 0x37207ac50f0f8a 0x2c1c58280e10452 0x1ecc1e887c10a76)) (q (w 0x219405a80bb0d96 0x1ef43db87bf01ea 0x1acc00e875b0f8a 0x88c37e40b58a1e) (w 0x48405d821109f6 0x1ff455486690352 0xb143938a510ece 0x41428786490a46)))) (q (q (q (w 0x3740f48a1e81bb 0x41440282c50e4e 0x143c32485231552 0x7405a830705d2) (w 0x2e00580010146 0x28e5f6810515a9 0x5403584410f45 0x9cc0a980770066)) (q (w 0x2194422878f179e 0x23ec06d80a3044a 0x10e401e83070a46 0x19240fa88510bc2) (w 0x84a00ac00b0a1e 0xe0a01ec7c514a2 0xf405080a309b2 0x17740fa8015003a))) (q (q (w 0x214436a86490bc2 0x73a005c00b0a1e 0x18413f813314ba 0x56287864914a2) (w 0x170a005c1d10015 0xdd201ec4e109be 0xd4412789cb0176 0x1a0c33d866d0de2)) (q (w 0x272c40240a190a2 0xc1c1d740a39042 0x116c42589cb0f6e 0x287c47580a308be) (w 0x1b7409d8bc30252 0x1fac428867b0a1e 0x2d601586d50d86 0x20143f3812d1395))))))) (q (q (q (q (q (q (w 0x214433d8bc31042 0x12bc5d240bb8056 0x4ec036874b01b7 0x3d6000800b01bb) (w 0x117c081c45b073d 0x15ec092c85b16be 0x3d405085931002 0x1b343598bc30702)) (q (w 0x1b0c3f586990a1e 0x2c05d802b0daa 0x27e402440a18002 0x23dc25085070dce) (w 0xfb450d87e30af6 0x1f643ef875f079a 0x2d405d80a10f66 0x143c36686491786))) (q (q (w 0x2c01586d50d86 0x15ec25f40498002 0x2d6095800a8143 0x4a630680ad10bd) (w 0x127c09a82b7007d 0xfe0158bc31436 0x164c40085070141 0x2d409480dd007e)) (q (w 0x143c35986cd0092 0x256a01fc00b0002 0x19c031876308be 0xac5e18495025a) (w 0x215c22f88368093 0x128402484891636 0x1a0c33d824f0946 0xac5e1835110a2)))) (q (q (q (w 0x256c00b88ce8093 0x1272050c45f0876 0x37642488e30b76 0xac5e1845f01d9) (w 0xaf42c184a681db 0x36e06d806c8253 0x2c07581410181 0x2f0c0968762827b)) (q (w 0x6b412641cf8056 0x2840e741d18016 0xac5e186e50726 0x141c418850f0d66) (w 0x124c37686d50d32 0xdba050c8510d06 0x3ac0508697095e 0x4f405a88510bc2))) (q (q (w 0x744005802b01ea 0xc1c09483ac8143 0x12406e87b308be 0x2f0c05084a30942) (w 0x1b7436686b30c92 0x141c41880b50a1e 0x1a6407a813d03a2 0x126005802b0daa)) (q (w 0x138426f84370079 0x1acc0e880490143 0x4f428786dd0d9a 0x1a8c311404981ea) (w 0x7ac094834f08be 0xc1c4fc85f30676 0x192437683ef041e 0x178c28786dd0d9a))))) (q (q (q (q (w 0x1a6428388310b92 0x16ec25f41298daa 0x5045e181290a9e 0xac28786cd0d66) (w 0x12408580a10a0e 0xfc09e80b5035a 0x1b7436686b301ea 0x37201fc00b0a1e)) (q (w 0x1b9419d81ed083e 0x143c36686b301da 0x1fe42c988010a0e 0xfc3db88050ece) (w 0xfe07a800b0276 0x111c031845f0669 0x4b41a8876300ce 0x12645e85c3074e))) (q (q (w 0x216a050c0db0b89 0x1f0460c80ed0206 0xe0428786cd0d66 0xac5e186d50d32) (w 0xc1c01e8048816b 0x1b745e18381016a 0x1a64428867b0a1e 0x2c0d6802b0daa)) (q (w 0x3d409e857b0002 0x117c22d81f68093 0x2d7c42d86e7057a 0x1ecc3af89f90a0e) (w 0x15ec07a80490fc6 0x143c36686491786 0x4f400581ad0056 0x1c42024c03f067e)))) (q (q (q (w 0xf4c60487010f42 0xcfc2e280c10af6 0x2c0a081ad0092 0x89c197400b807e) (w 0xb344c2403f8562 0x17cc11386408093 0xaac0e3863d0ede 0x30ac342816f0bf6)) (q (w 0x2d6183828b1082 0x10241e5880308a5 0xb442ef40c18766 0x8ac18e861e81b7) (w 0x148c17882e90352 0x208c26783070cd2 0x37628786490eea 0x148c26782f10151))) (q (q (w 0x1f8439180a98cd2 0x1d7c3ed81fb0ae2 0x17843d9850f0c92 0x3fa076c54b10a2) (w 0x7fc437878f0482 0x38403283070cd2 0x1ecc3ed87df01da 0x2c42786ab0ebe)) (q (w 0x233418e84f681db 0x133c1748243090e 0x1f8418386690a46 0x1a6428786490ebe) (w 0x1aa07ac54b0daa 0xc1c23c82e901fa 0x18e401687e1090e 0x1ecc3ef81fb0286)))))) (q (q (q (q (q (w 0x1ae1dd87e30ebe 0x2c2207fcb190b4d 0xc1c15585790492 0x7345fd89af0042) (w 0x42e405844a8207 0x264433783e710e9 0x9b45a388228253 0x18143b8413d903a)) (q (w 0xbaa0b7c15102aa 0x238415882ad03c2 0xe3c183852310de 0x143c3248775101e) (w 0x61a0e3c24500ce 0x3f414b81a5029e 0x26fa07ec24516ee 0x6043f341878b0e))) (q (q (w 0x177459282968303 0x4e41ac41a58daa 0x2e605e80b90166 0x194123823f005d) (w 0x4e636a85dd052e 0x1eca0e7c57b1831 0x7463de87b71396 0x2194564805d1839)) (q (w 0x1f9c2bd8ab683d3 0x13b41df41eb8fbe 0x1efc20083910d2a 0x7b63e087b70f66) (w 0x3820aec15d02c5 0x64c07041638316 0x64e0cb80e08317 0x3820cbc23301c1)))) (q (q (q (w 0x65407041db83b6 0x6360c680e0832b 0x3820fbc23101c1 0x81c070420f845a) (w 0x75e0eb80e0840f 0x672108c76101c1 0x7c4070419d83f6 0x84e48480e083e3)) (q (w 0x382112ca6901c1 0x29cc070422b9526 0x8c657980e0845b 0x382119cadb01c1) (w 0x10ac07041b38366 0x92657b80e08483 0x382125c8c301c1 0x19dc070424f9642))) (q (q (w 0x9b62f580e084c3 0x38213ac89901c1 0x82407042a19696 0x66e0fd819a8413) (w 0x38215bc78101c1 0xdb407042bb8a42 0xb2657e80e0857b 0x3820acc15901c1)) (q (w 0x280407042e79712 0x1e00380e085db 0x382083c10701c1 0x22e407041ab8356) (w 0xc2657a80e085df 0x38218ec90501c1 0x2dc407043258a4a 0xcce2b980e08653))))) (q (q (q (q (w 0x3820dec1bd01c1 0xd54070433986d6 0xcf62d980e08677 0x3821a6c6cf01c1) (w 0x26b407040218042 0xd5659f80e086a7 0x3821aec8a701c1 0x102c07042df85be)) (q (w 0x7ee0fd833086bf 0x382022c04501c1 0x69407041b98372 0x36e06d80e0834b) (w 0x3820a1c14301c1 0x40c070406b80d6 0x40e0158bc281c3 0xcc60ba82150689))) (q (q (w 0x39a1b1c175012d 0xea426c89c10306 0x18dc1e787bd0f82 0x1f042ea814f0b92) (w 0x9e2073c75b0f72 0xa5c05b8151017e 0xb96172817f10d2 0xdae27084db0acd)) (q (w 0x136400b814f05d5 0x14144ed436d8962 0xd241f384f30ad2 0xa5c053845508a6) (w 0x1b5434c85c90c6e 0x87a1bac47506e7 0x11bc1bbc4cb0e32 0x8a40a58700871f)))) (q (q (q (w 0x2c544e286b70e42 0x152438043938866 0x4ca1cfc48f0282 0xa5c05b80bf006e) (w 0xacc16f43a38386 0x9bc15882e4874b 0x187435b8a0710d2 0x1eca172c5c90c6e)) (q (w 0x2af21d3c7bd14d6 0x1c821d5c7b307c6 0x1c0418b85b9138a 0x19c4bb805d00b2) (w 0x19ec2e483cf017a 0xeb6242875b10a2 0xc040d1814f0035 0x25c45038aa10606))) (q (q (w 0x1b0c1b585c90c6e 0x21fa00dc2450daa 0x194c31b85e3080a 0x5f414b41a3860e) (w 0x133c178417d817e 0x136408080fd071a 0x172431b83cf017a 0x9141b5884f0d56)) (q (w 0xc8a180c6d50d86 0x12c40a781450202 0x40c2e48637017a 0x213c35582f1048a) (w 0x133c2b583f10ace 0x40c12286d50d86 0xc0e1898b56829f 0x1adc15682231425)))))))) (q (q (q (q (q (q (q (w 0x19fc01d830312e2 0x1efc3e0803f055e 0x19243dc87bd17fe 0xee42786ab0a1e) (w 0x1d2a154c2a91039 0xacc06b872b015a 0xdb402f43238036 0xbc42bf820b06db)) (q (w 0x18dc1e7828b0972 0xdac42786ab0b92 0x91436a86c30ace 0x17fc111836c871b) (w 0xd8435b82ab055a 0x2b42dc8b1512e2 0x172431b83cf0516 0x1b54361824506d6))) (q (q (w 0xe342878649007e 0x15e42878649007e 0x1b5436184cf0ace 0xbac4704361848a) (w 0xbc42bf81a90022 0x19a403783070a46 0x133c2b383610eea 0x1aac28786490646)) (q (w 0x1b0c122836b109e 0xec08580030daa 0x133c00787de80df 0x9141b581550552) (w 0xc020aac6d50d86 0x3fc02f84b1002e 0x5bc01f838d0902 0x18dc28786490516)))) (q (q (q (w 0x15e42b583e70b92 0x1b0c08581550ace 0x1f8a175c2450daa 0xec00582eb038e) (w 0x11cc1c2406f80de 0x159c5f5857900be 0x71c0ee8800838f 0x1b0c19184cf0016)) (q (w 0x1bc122810b0daa 0x3fa0e3c03b0516 0xe0400740ff88de 0x1a64145805f102a) (w 0x1b54361824506d6 0x15e407f800a801f 0x3c2b5856707ce 0x91436a86c302aa))) (q (q (w 0xec03781c70216 0x1a34237813c801f 0xec122800f0806 0x143c324828b00de) (w 0x73a007c6d50d86 0xa2c1cf87c50a6e 0xee007850f0d9a 0x504037c5490e21)) (q (w 0x53c05040ff898a 0x3c01d800b01fe 0xd2c0a787fc8143 0x2054005810301fe) (w 0x1b5436183e5048a 0x3c050802b0076 0x30141908aa0801f 0xee12288c102fe))))) (q (q (q (q (w 0x1acc3df898d0f81 0x42e00780a18a1e 0x42c00786871045 0x9140e4886e827b) (w 0x5fc1d18102829f 0x206c09e81a3060e 0x9141b5814f0ee2 0x178c361800f0216)) (q (w 0x172436a861d0c6e 0x40400b80fc801f 0x12c405e84d9002f 0x12cc58a83bc81fb) (w 0x132c3808415093e 0x11bc3d9839315ca 0x14ec28786b30cf2 0x1172080c00b0f7e))) (q (q (w 0x1c840568bbb162a 0x1134085c2ab0566 0x1efc29d850f0dba 0x100209ec7c10016) (w 0x2aa20aac349142e 0x1c042a48155075a 0x136409e87b315ca 0x14ec005810100be)) (q (w 0x134c14587bf0f82 0xf3c28786b3001e 0x3f402f413d8b92 0xa5c00b886481fb) (w 0x29c2e48637048a 0x15e42b483e712ca 0xaac122820b1776 0x407e801b0566)))) (q (q (q (w 0x3c275828b027a 0x5e2e48637079e 0x19a44378215145d 0x6000800e8037) (w 0x120423b84150239 0x246424f84cb001f 0x407f824d060e 0x1b7400b81350046)) (q (w 0x5dc41140018a1e 0x3ee0a880fa802f 0x9141b58687002d 0x172430e80fb027a) (w 0x5e00086d50d86 0xae2050c0a10001 0x1924145887f01fe 0xa3405080170a1e))) (q (q (w 0x28404580010142 0x172431b85e3002e 0x42c1d440018002 0x36419f870103da) (w 0x1f04428866d0a76 0x1aac28786dd0f7e 0x5e3de8001109e 0x14ec1dc810b01cd)) (q (w 0x2c5400b805f0dba 0x1ee43ad8595045e 0x1efc3e0850f0016 0x482045c28b0002) (w 0x14d404587b30722 0x2f426c80311426 0x14ec3de801700be 0x213c35588510bc2)))))) (q (q (q (q (q (w 0xa2c2878649007e 0x8bc18a8b150626 0x1ee43ad800b0b2a 0x5e3df80010f82) (w 0x14cc26c80390605 0x4040b9805f0cfe 0x178429d801709d6 0xa2c42786ab10a2)) (q (w 0x165411789c90d26 0x1ee43df80010016 0x143c324803f0eb6 0x1acc2a940178f82) (w 0x14ec01cc21d0a1e 0x8c3e087bf002e 0x192415c8522802f 0x22e00b828b0a1e))) (q (q (w 0x12040a3825f0995 0x1d1c39a855e8143 0x35c050874d0e9e 0x22c2ca80170002) (w 0x28628786dd0c92 0x1cb4397871b0abd 0x28418384b9007a 0x22c2ca850f0dba)) (q (w 0x20fa045c001002e 0x9c411e84cb125a 0x171c57c8075093e 0x3fc183853b007a) (w 0x2c2ca824d02de 0x4145884f115a 0x22c0158135002e 0x5e19886d68003)))) (q (q (q (w 0x21a201ec649098d 0xda03ac1c5042e 0x2dc17281330642 0x70c1ba805f017e) (w 0xec14b87710e5a 0x18dc30e828b02fe 0x9141b585c90bc6 0xacc15586d50d86)) (q (w 0xb3c123883e8077 0x1a9c28b81830162 0xc544e481610ba6 0x143c324832b0626) (w 0x1e4a045c6d50d32 0x121c02c81450442 0x17c5f580bd07e2 0x159c2b585790bfe))) (q (q (w 0x172431b83cf0516 0x16602986d50d86 0x146a00dc2450035 0x19241958a070626) (w 0x28636a86990a1e 0x68a05fc2b117e1 0x22a01dc81b0076 0x52438089b900a6)) (q (w 0x152c1958b15076e 0x1d6c28786490002 0x14e00585950f72 0x162045c3d10001) (w 0x16e438081e9051e 0x22c3d988670f6e 0xacc39084fb0e7a 0x400580530556))))) (q (q (q (q (w 0x1efc3ad88510d06 0x6c029c7bd17fe 0x1072011c0230037 0xfe42f985490b42) (w 0x17242f180010016 0x8c122801b026a 0x53c01d81f48037 0x143c324828b00a6)) (q (w 0xe9a011c01b0b92 0x1a640008bff07a2 0x8c081801b0daa 0xdc05b81328077) (w 0x68c183817f0386 0x5f40a787711036 0x40c01d824506d6 0x178c361801b0046))) (q (q (w 0x172436a861d0c6e 0x140402b87008037 0x2c541db84fb0292 0x192400d80010656) (w 0xd1a011c00b0a1e 0xaac1598721030e 0x400d800b0046 0x6e00d833e8047)) (q (w 0x41400d85910e89 0xc1c25c852304e6 0x143c324800101ae 0xedc005401b8046) (w 0x400d813501d6 0x8e4e485148037 0xa0c0d880e30181 0x262c208834708de)))) (q (q (q (w 0xacc3348720806f 0x8540108a070902 0x120c0cd85ad006e 0x6c005828b09a6) (w 0x1c541a3403b8002 0x6c005803b00a7 0x16fc46f403b8002 0x4d401585ad0906)) (q (w 0x6c00585190076 0x8401b40018002 0x120c1b285ad08de 0x90c03f401b89a6) (w 0xde21e86688043 0x2aa01dc35d0649 0x25c40f0822704d2 0xc1402a86b7108a))) (q (q (w 0x2f5c503405781ee 0x1661d0821504c2 0x11bc23988d30e71 0x8a41e986fe8117) (w 0x1eb41c1873b113a 0x2592055c0010f36 0x24205bc0cd080e 0x14bc21a8299053a)) (q (w 0xa6c38c85270cde 0xf141cc849b0932 0x62411580b70b9a 0x36c0bc846d0006) (w 0xa6a001c0ab0016 0x2de00580030846 0x16206bcb231415 0x35c01d80430736))))))) (q (q (q (q (q (q (w 0x16240bc80b70b9a 0xc00584d5067e 0x1fa001c3e50156 0x1d5c3cd86b7044e) (w 0x16542b180010f4a 0xc143d6800b01ee 0x1eac3cd83830e76 0x15d4194403b8002)) (q (w 0xd7c11c8c4d0366 0x6241a281d707a6 0xc01d8195012e 0xb1c001c3d107ca) (w 0x10e34380028077 0xea001c3f50005 0xf441f280030086 0xee16681b88007))) (q (q (w 0x28843b48c0f0dcd 0x10e37788550a0e 0x1663ec81810f85 0xd440518c6b11d5) (w 0x8202cc44500b2 0x37c1828855099e 0x1bbc324805701ee 0xe0c3d4850f0e76)) (q (w 0x43cd87570f4a 0x266c1fd86da8043 0x4a203fc46f12ca 0x1c045ff80a387be) (w 0x1b0c23787b300ba 0x2ae001800b0daa 0x1d32035c00300d5 0x28a05bc80b00ae)))) (q (q (q (w 0x11bc06c80b7099e 0x4a2051c6d50d86 0x1b54361846f0e32 0x1ac0518c6f099e) (w 0x2c00180210156 0x28e06c870e80d7 0x1f7c432805d11ae 0x1fc053806b0006)) (q (w 0x1ae005802101b6 0x266c1bf83ff0db5 0x50c23780db12ca 0x1ac001800b0042) (w 0x104c58c86da80ff 0x11bc47980d912d2 0x1fc05380cd0006 0x2c01085c9079e))) (q (q (w 0x2c545b5406b80d6 0xcd408d813310da 0x794018806708c2 0x1c84432876310ae) (w 0x1c044bb85b91722 0x1ee43d9805d06a2 0x223400e80030eb6 0x1b742e486530dde)) (q (w 0x1fe428867b0a1e 0x2ae00185b91845 0x16ba06dc56f054d 0x29c3b184590b16) (w 0x13bc0ba850501b6 0x133c05583510c4e 0x1bbc42a8549016e 0x842e483cf0ca6))))) (q (q (q (q (w 0x2de23c87048157 0x189c0ba858b054d 0x2dc1a8805d0e22 0x37e2e486530006) (w 0x1d8c22c89690db5 0x13bc28280df014e 0x215402e8711099e 0xc05b83510dde)) (q (w 0x36c05381e881bf 0x1c44313817501be 0x2ac05b835100ba 0x84035801d00fe) (w 0x241a03fc00b0006 0x1f7c63685490b72 0x1ac2e483cf00fe 0xa9a03fc0030016))) (q (q (w 0x2e4416988af0f22 0x19ec00e81d1014e 0xba2055c00310a2 0x152405bcb85162a) (w 0x1fc005802101b7 0x47c082825c81bf 0x1ac01080ab01be 0x372010c07f0016)) (q (w 0x1f8c3e0806700ba 0xc37786ad103a 0x8601080010f5a 0xcfa035c003157d) (w 0x108c20a407f8042 0x1cec3bb80568157 0xe0c3cf87a317da 0x43cd87a50f5a)))) (q (q (q (w 0x1f8206ec07f0006 0x2d206fc705149a 0x4c41c88683096e 0x1c243858711020a) (w 0x1ac06f805d060e 0x11bc05584c307ce 0x37403f80210006 0x1edc36587be80d7)) (q (w 0x36a055c0030f66 0x2ac05ac0dd00fe 0x1fc005806b003a 0x11e4385855e80d7) (w 0x1ac0f6803702de 0xc377888d0d5a 0x84005859500fe 0x1f8c05a8ab8806f))) (q (q (w 0xc00580370f82 0x16542af881a806f 0x1ef43b688070016 0x860108037103a) (w 0xde0008003149d 0x2b02035c00317b9 0xc60b407f8a92 0x840018ac08157)) (q (w 0x1a415f88dc816b 0x1ac05a8549072e 0x86010800b0006 0x21144b882270125) (w 0x3dc182889d10ca 0x1eb41c1873b00ae 0x43cd87570f4a 0x24e2a48b1480af)))))) (q (q (q (q (q (w 0x8541a08095140d 0x8402b8195068a 0x1c0445187be812b 0x19244c18093060e) (w 0x8400580570a1e 0xcfc2a480948127 0x8413586fd1596 0x86049800b00ae)) (q (w 0x8410e866900d5 0xa9a010c0210156 0x1ba202bc0c70316 0x12044a8846b0862) (w 0x5aa035c5490ada 0xb4c58b8b691296 0x4d4001811d0902 0x401083d70016))) (q (q (w 0x841eb800b00d6 0x9a44f540218002 0x1adc42281e10352 0x3dc182805512e2) (w 0x1d5c3d2879f0e76 0x152c00180010f36 0x2a043de40558042 0x235a035c0030f66)) (q (w 0x1ac0ec8ac91502 0x1bbc35b8855119a 0x141458a801d0006 0x15416986fb0ae2) (w 0x1ae005802109f6 0xc38285b914d9 0x2c5435b821b00d2 0x1ae010806b09f6)))) (q (q (q (w 0x156000838300a9 0x8400180ed003d 0x29c1bf401f88de 0x234c0a1870107ba) (w 0xf24261805d07f6 0x840018549068e 0xc1d5409388de 0xf8c0a640958042)) (q (w 0x2dc00580210b42 0x1ac00f8093012a 0x1c7a02ac00b00aa 0x1e6c1c1873b026e) (w 0x3d43ef40938002 0x25601080030f66 0x1c3c38580a90e21 0xf3c28786490dea))) (q (q (w 0x152c55e805d0b92 0xe0442786ab0042 0xf8c00e86ef10aa 0x17241e78093012a) (w 0x2562ca8021003a 0xdba054c0af07b9 0x23ca055c003143e 0x2c5c88abd0a92)) (q (w 0x152455440af80d6 0xc1c02e82e90152 0x25419f80ab015e 0xc2e483cf0126) (w 0x15400e806b0016 0xdc034801e80ab 0x308a00fc00b00aa 0x21442f0800300fe))))) (q (q (q (q (w 0x1ac02a80690016 0x9b2001c01f003a 0x3843cd401d89a6 0x146400e80210002) (w 0x2c0018b1d0042 0xc00580530042 0x601081ad0042 0x1caa001c0690799)) (q (w 0x2e39187271396 0x76428867b0149 0x200fc29d0371 0x16dc000402185c6) (w 0x14e1578820806f 0x209c1f488f51559 0x15628786cd0f56 0x2029c0531055))) (q (q (w 0x95c000406b84a2 0x24e18c800080ff 0x204ac2f90001 0x44c00040a5822a) (w 0x2ae08880008153 0x2057c10d0001 0x42400040b585f6 0x31e17e8000816f)) (q (w 0x206dc02103a5 0xbd400040dd8622 0x3860ea800081bf 0x2071c1db0001) (w 0x96400040e785ee 0x3b618d800081d7 0x207ac0210eb9 0x8c400040f78422)))) (q (q (q (w 0x406519800081fb 0x2082caef0001 0x2bfc000410995a6 0x43612480008217) (w 0x284a088c4430001 0x845ab41138042 0x46e5b68000822b 0x208fc2750001)) (q (w 0x1b14000412198f6 0x4c63aa80008253 0x2099c2ed0001 0x6ac0004107820e) (w 0x12e0258000826f 0x209ec1bf0001 0x66400041438672 0x5261da8000828b))) (q (q (w 0x20a7c33b0001 0xd34000415587b6 0x5ce1aa800082df 0x20bbcc670001) (w 0x2d0c0004179831e 0x8601081168003 0x15aa08bc213000d 0x2cc03b807915e2)) (q (w 0x6061e0882682fb 0x5120c1c1ef052d 0x131c10641458406 0x12a0c3c50f0c92) (w 0x12a0c4c2d102c6 0xccc4a0418f8f22 0x68e50a83448333 0x9c4e8881f124d))))))))) (q (q (q (q (q (q (q (q (w 0x1eb2013c005068a 0x1ea20d4c30f105e 0x1ea20d5c8d510fa 0x14ec45241b1855e) (w 0x1f9c48788268367 0xd241ca41818302 0x6fe50a80968373 0x20744008c8f0fc5)) (q (w 0x7160f1832c8387 0x71e3ec87e91001 0x19c01041c987da 0x2e434f81a68043) (w 0x303c45041a7859e 0x2b5c1278184839f 0x1a9a0e9c21503a3 0x51406b40f381e6))) (q (q (w 0x31c1308a3c83ab 0x35c08880e3063a 0x9940c4811f000e 0x3840bc816e83af) (w 0x86267802082f3 0x233c3d841d980c6 0xffc14d41db8f52 0x1ff415787fe83bb)) (q (w 0x30a41d480a283c3 0x21540ed88d5056a 0xe541a480170dde 0x143c32480530352) (w 0x4c0e080550362 0xdc071816f01ae 0x17c5c98444802f 0x14c36b85548147)))) (q (q (q (w 0x8541b4805f00aa 0x1a0c00b81a3072a 0x38c0e0803710a2 0x26c2c7401787a2) (w 0xaac17f807f0512 0x1adc26080c90132 0x8540cb86b5065e 0x143c32480e301c2)) (q (w 0x3260f088008137 0x70a013c0e3004d 0x70402a80290a76 0x1ed2014c6ef0d5a) (w 0xcbc27d81a38f26 0x74c28786490d6a 0xdc07080170052 0x50c0df8224802f))) (q (q (w 0xcbc05681a28053 0x5d410682150d6a 0x31c11d87af0356 0x53c02a81a905fe) (w 0x172431b850f0c92 0x1b5436186ef10aa 0xd5c3d141a3802e 0x83410a86d70f52)) (q (w 0x1ebc0f581ab02ea 0x6a417f80c70476 0x1ab436181a300aa 0x1b54324863710aa) (w 0xdc28785c90dde 0x298a0d1c017029e 0x85411a83d10dae 0x5c0a781a31282))))) (q (q (q (q (w 0x1cec18b832c802f 0x219c3cf41a38706 0x1e8c1c187ab0e76 0x5e00b80dc8353) (w 0x6ae3d581b10f59 0x1c4c38882af0e1d 0xf7c08c83708363 0x5a0dfc47101b2)) (q (w 0xc3c3d641c3816a 0xa20e9c7b10f56 0x1b5a0edc0370386 0x14040df8c45092e) (w 0x6a4432805f014e 0x70c00b80f1085e 0x76c42886830bc2 0x13ec08c41bf806e))) (q (q (w 0x298c0cb8501033e 0x219423180971282 0xdc0ed81bf01e2 0x83200bc0170386) (w 0x37208cc1bb036a 0x2ba402f4017802e 0x68e4ea81a2833f 0x1a0c2f084d90351)) (q (w 0x111a0dac05f10a2 0x6ee05e83ed14de 0xfb433d81b9088d 0x40c0648851017a) (w 0xdc1e881c107ae 0x6e601b8029002e 0x3720dfc0b50051 0xd2c06441b98372)))) (q (q (q (w 0x40c0d68055039e 0x70e01b81b9002e 0x10c3fe834b0fbd 0x6e40818055049a) (w 0x70c0e0814f006e 0x171200bc017035a 0x5c06e40438156 0x18dc0c18a62802f)) (q (w 0x6a428080ab8b92 0x6aa0c1c8510d06 0x214433d80c90376 0x5320dcc05f0286) (w 0x5bc58883d31386 0x10d43bd83430852 0xe1439c821f0b1a 0x6e42378473071e))) (q (q (w 0x70407080e701be 0xa400b80370286 0x10a41c24029806e 0x11bc38e84c30c96) (w 0x272c1a5881a8287 0xcb20a6c0c9039e 0x85415682b1022a 0x5340e08941056e)) (q (w 0x6a40da80bd0062 0x194c428867b116e 0x50c3f5805f0b92 0x213c36080170052) (w 0x50c0da4029806e 0x5c01480f1037e 0x4561e88029806e 0x15644a0802705cd)))))) (q (q (q (q (q (w 0x1fd421485a712ae 0x9e237842d1376 0xe942c685b10015 0x65c2ac8207000e) (w 0x14b402382d8800f 0x250404b81970ab2 0xacc5cd414382e6 0xd1402381750016)) (q (w 0x50c00381670482 0x214433d8173068e 0x7422c85c90c6e 0x4bc42788b70352) (w 0xa4013805f036a 0x37408a8017006e 0x2e09a8376800f 0x9e00b8007035a))) (q (q (w 0xe845c983c50039 0x9c01b84590902 0x1c0158103002e 0xd5c5c1400781ba) (w 0x307c5cb8b7f166e 0x28ac1c882f2802f 0x2f644b3401d9436 0x29423440278e8a)) (q (w 0x5dc15140298152 0x85412080f702c6 0x3b44b886b70556 0x11e0a282ff0126) (w 0xb840ee809d0121 0x56409080cd02c6 0x5140b780e3015a 0x38c07380d7000e)))) (q (q (q (w 0x4560038145006e 0x1c9c3958beb0e59 0xcbc162820b0e4a 0x8ec0bb80f7042a) (w 0x2b408a833d018e 0x194c01b8145008e 0x37436a86c30b92 0xa042604047800e)) (q (w 0x4840ee81630122 0x219406b80a702b2 0x39c0b780c901f2 0x5140e080e101c6) (w 0x374023847d006e 0x2d0410540f9800e 0xbfc4b882ab058a 0xe6c0b84115818e))) (q (q (w 0x3dc14f8117008a 0x4540358177012e 0x11619e8007028a 0xbfc097c5650d6d) (w 0x23120b3c0c70287 0x232c61482c30226 0xcbc0ef838b04de 0x85408b85cd0d6e)) (q (w 0x1ac0bb802d01ee 0xcf402287eb02ce 0x194c361804701f2 0x3740a285c90daa) (w 0x35a016c037000e 0x514071816f0116 0x2592022c00701ba 0xe1c2d7858d003e))))) (q (q (q (q (w 0x11cc1c285270e72 0x62406e846f0116 0xb401b81d5003f 0x7cc07b4047800e) (w 0x1140c480c7008e 0xb401b801f03ae 0xa643c8401f800e 0xb4022801f012e)) (q (w 0xf9401b800701ba 0x3640d8401f87a2 0xaac4b383a908fa 0xac09b80cf0266) (w 0xb600385c90ca6 0x11638b810f0e1d 0x36446580211851 0xaac4b883a9008a))) (q (q (w 0x4c409080cd02ea 0x18c016816f00e6 0x73c37788550d5a 0xdc09b801f0192) (w 0x1c01580e30382 0x4b40a6402d81ba 0x116428867b0206 0x1fda023c8830e0d)) (q (w 0x29c02c87f1061e 0x3744b882ab0266 0x22e00388510cf6 0x58412981b31841) (w 0x17840458313062a 0x1bbc356889710a2 0x37436a86c30fd6 0xb7a066c0670117)))) (q (q (q (w 0x332067c2a30556 0x843f740cd844e 0x4cc05380590fe2 0xb2c066832f0556) (w 0x1724329867b00e6 0x214403186ef0d5a 0x55a010c00701ba 0x5c01080598316)) (q (w 0x38c07080cf02c6 0x1ab42e481cf0192 0xb406e80450dde 0x7c09b80370382) (w 0x26240454021800e 0x4440bb81a10022 0x3240e780450042 0x384071802d01ba))) (q (q (w 0x1c09b801f0382 0x32c1bf4011806e 0xaac162820b00ae 0x62c14f837e8043) (w 0x845038215041a 0x53c015811501d6 0x434151402181ba 0x24c076801702c6)) (q (w 0x31c0a1813b08fa 0x5e06e86ef0d5a 0xb60fb820f0221 0x3dc106818b02ed) (w 0x205402e8047005a 0x1b0c01080170476 0xdc00880dd0daa 0x1fba008c007003e))))))) (q (q (q (q (q (q (w 0x53406487f103b2 0x29c01b867b0d5a 0xa940e788510dde 0x1cc06e82cd0092) (w 0x3840bc84c10222 0x5e00381890382 0xaac4d882850ea1 0xbfc2e48971019e)) (q (w 0x2e007800a8043 0x3e06e8021018d 0x63c1558299030d 0x5c06e800b001e) (w 0x3e00f80070022 0x3840b182070309 0x5e06785c88023 0x5c035833303a1))) (q (q (w 0x3c0d680e10022 0x8540fc4011800e 0x66200bc2ff0d6e 0x5c063801f80d6) (w 0x3c0d680110412 0x16341a34011800e 0xb3415280810512 0x5e426080e701be)) (q (w 0x5e003818901c2 0x4400b81ad02cd 0x4400b801f001e 0x2532007c007001e) (w 0x2d40074011842a 0xd244678c288043 0x55c02080af0786 0xcf40038145026e)))) (q (q (q (w 0x114c06b402d82ea 0x46c155879508b2 0xb40048087011a 0x3c09782ff01fa) (w 0x51401b86ef10aa 0xb6010833d000e 0xb4015831d01ad 0xdc003800f028a)) (q (w 0xa940088940805b 0x3c4008c865014e 0x17243298021001e 0x16407e4041800e) (w 0x4ec23e80b7015e 0x116003800f0082 0x61c155865b10c9 0x1ddc3f840478316))) (q (q (w 0xdfc0e386bd003a 0x5dc05280af08fa 0x3c443280a7008e 0x215442886830042) (w 0xb400780eb0dde 0x2ea023c007008a 0x40c02181c911ee 0x8ec01680470056)) (q (w 0x1b5442a86c3008a 0xb606e800f0dde 0x3c42e486530021 0x8401681ad001e) (w 0x84016801f000e 0x2c0204011800e 0x3c04a80dd0022 0x144c166852c8017))))) (q (q (q (q (w 0x3f443280a7054a 0x5c04a818901e2 0x3c008800b035a 0x20bc4024007800e) (w 0x11f418b81d312a6 0x28c56e82948017 0xe0c0568b9311f6 0x19ec32986370016)) (q (w 0x17c42885c90bc2 0xdc2698007036e 0x4609d825a801f 0x5e06e83e5001d) (w 0x134c00384bd02dd 0x1c141fe8708803f 0x259c23e4021887a 0x1b5c1d4802101b2))) (q (q (w 0x862e48653056a 0x8402f817b15b1 0xdc0d48181056a 0x134c0e080070026) (w 0x172431b88510d06 0x1400b86ef0d5a 0x5d45614021803e 0x4c01b8ad90302)) (q (w 0x84015810307ae 0x18dc356801f000a 0x1c26985c90dde 0x1606e80170382) (w 0x5e07680930a59 0x4bc00b813b08f9 0x37417f81bd0a56 0x1c00280c70002)))) (q (q (q (w 0x86072811c803f 0x1e8c37f82290e6d 0x3dc1e98340805b 0x106003815d04c6) (w 0x6dc02f80bd0f11 0xb439d404389a6 0x47c00980430706 0x5d4020807f001a)) (q (w 0xcf401b81bd0a56 0x7c11d80070612 0x3a2016c4d3000a 0x23ec053814b08e2) (w 0x8540d18291052e 0x29c069404181ee 0xd0405584130306 0x574131827b0082))) (q (q (w 0x12f42e486370476 0x1c29582db02ea 0x244c148404189a6 0x23c0448453039a) (w 0x172431b823b0082 0x134c003852b02ea 0x2c25483828083 0x14ac0ba804100be)) (q (w 0x134c00f823b000e 0x21442f08005006e 0xb42e486370ca6 0x2c0c680968017) (w 0x12a2005c005000e 0x172431b852b02ea 0x7c11d800709a6 0xb600583d70206)))))) (q (q (q (q (q (w 0x7dc04180890041 0x8b4119811904c6 0x2c09a802d02d2 0x374002801f000e) (w 0x2e555832a800b 0xe5200fc3670729 0x2b5c010c34509f2 0x1564085402d81c2)) (q (w 0x1401b802d040e 0x14f43cf4041800e 0xa2443080508087 0x13ec27482dd1176) (w 0x20b2022c09d01b2 0x384287809b0d9a 0x134c00382bd02de 0x11e00282b50af6))) (q (q (w 0xbbc26080e30089 0x141be80df01c2 0x134c00382bd02de 0x1e8c49f873a808b) (w 0x1d4a024c7ab0f3e 0x209c3f38805127e 0x1040228049008e 0x9545564045806e)) (q (w 0x139402f8043056a 0x11402f89ab0a0a 0x14003803706fa 0x6b4073804109a6) (w 0x5c04b4041800a 0xad41b1800a808b 0x1cec5ad82d48017 0x2e01b800b0f46)))) (q (q (q (w 0x30c2023c04102cd 0xaf437b80f71506 0x3bc4a04051800e 0x31142318a63056a) (w 0x11c020805108c6 0x240a028c00509a6 0x2f414b862d0c92 0x3dc0ba82150706)) (q (w 0x66403f8165012e 0x1c184805f0476 0xf44a04057867a 0x2f415a82930c5a) (w 0x15c0058a61007b 0x2e02f823b067a 0x2c272803d0085 0x8ec01b805100be))) (q (q (w 0x6b40208005008e 0x2d4002c0dd000a 0x6dc0cf87588017 0x11a201ec4d30612) (w 0x2a4052803d0612 0x2c00280f1000e 0x2dc057815c807b 0x79c23e4041800e)) (q (w 0xaf44a082150082 0x3c4003842f00be 0xf4269800b000a 0x3c42886830bc2) (w 0xf6184822a801f 0x2c00280a9014a 0x2c4a04041800e 0x3e1e8800e808f))))) (q (q (q (q (w 0x20143f387770ea5 0x14602486d7104e 0x14405b80af0079 0x3c0208047042a) (w 0x2c00280f1000e 0x1a3a01ec3e5001f 0x2bc07a812902be 0x1072020c0f1016e)) (q (w 0x10423e84910052 0x2144341810301e2 0x14003803d0612 0x3c0d6800f0016) (w 0x31344bf400581ba 0x1c00280010542 0x111455687f68017 0x192432686751086))) (q (q (w 0x6b40168215065e 0x2b6406182ab006e 0x5941948159014e 0x141409e8349004a) (w 0x13fc03884c10222 0x38407184d30a3a 0x1c002800b032a 0x37400380050496)) (q (w 0x11645d38528800b 0xb62005c05f0b5e 0xb5c14080d5073a 0x8450583490016) (w 0xaec260807f01c6 0x1401b801f01c2 0x1032005c4d3000e 0x1fc14480910b1a)))) (q (q (q (w 0x168c0428288801f 0x7e03f845508ae 0x19ec3298597004d 0x17240248b930b56) (w 0x27404c828710a2 0x130427e801f001e 0xdc07084d30576 0x3e003800501be)) (q (w 0xa1c50684490121 0x3c27c85a90b5e 0x134c15d84c100fe 0x3e0708007000a) (w 0x7e02781470291 0x5845f382230d6d 0x2f4435e80670162 0xa543f582b1003e))) (q (q (w 0x1acc36181530062 0x69443286830c6e 0x172428786d50086 0x1b8402f80d510a2) (w 0x13f428f85a302d6 0x37c01b807304ce 0x163404080a70016 0x1c26982bb0982)) (q (w 0x16ba00fc00501c2 0xa2400f84f912aa 0x37c03f800f0102 0x1c26982bb0982) (w 0x5d4005800501c2 0x17244ef8042801f 0x13f41c48454803f 0x13e419b86da8043)))))))) (q (q (q (q (q (w 0x1cc404883ff0042 0x13f41c489d08043 0x9427c8798804b 0xa0400f805f0042) (w 0x5d400782ab05ae 0x130401b807f01c6 0x38400384d30576 0x5bc1a2800b000a)) (q (w 0x5bc54f80128017 0x81c27f8505042a 0x2e003800b09a6 0x1ffc400853b0aa1) (w 0x10c05e885707da 0x14141a4850f0d66 0x140c01b805f042a 0xd4c15e82c909fe))) (q (q (w 0x3e26980070326 0x3fc20e834b0021 0x40c0aa80370a92 0x1304007816f0016) (w 0x1c00284d30576 0x342005c0b501c2 0x1a2a007c3f30a1a 0x2cdc5bf8c1f171e)) (q (w 0x42417f804503e2 0xdc0058001037a 0xf4c11c4011800e 0x440b6816501ee) (w 0x2c0038001037a 0x1c33c80048023 0xaac4c785288027 0x13e44288a070cf6)))) (q (q (q (w 0x85404b8a0b0692 0x14009805f1282 0x2401b800b000e 0x279408340098022) (w 0x12008c10905fe 0x12a4021401392ca 0x5d42e48637003f 0x20a4009805f15b2)) (q (w 0x3b406381050476 0x134c0de8011001a 0x2401b800b000e 0x460f8831e801b) (w 0x31c082882912c9 0x3400580050022 0x3400880c68027 0x8ec00f400d8016))) (q (q (w 0x2b640ba800d0023 0x1724009863700be 0x2401b800709a6 0x8344be8238801b) (w 0x40409384f9084e 0x17fc1e580d1009a 0x16a428f80c702b6 0x4e00380050b56)) (q (w 0x17c56c8175003d 0x9dc2e486370026 0x8ec03f827b04fa 0xdc0038093018e) (w 0x34000816d02d2 0x11fa009c0090016 0x11bc5dd8ad91726 0x8ec13e82770b56))))) (q (q (q (q (w 0x172431b8143018e 0x3400980010092 0x1c00280370012 0x28b400740018016) (w 0x1a0c26c85548013 0x2402f88510bc2 0x3c400384d3006e 0x2bc23440098002)) (q (w 0x248c465400d816e 0x250410a847b0d6e 0x143c35985c90ca6 0x2c0008009001a) (w 0x5c00880c68003 0x40c2e4863702ea 0x10741a580fe8013 0x214434180090d7a))) (q (q (w 0x6f401b83e515b2 0x4081802b09a6 0x1c002800b0612 0x1af400e841c8013) (w 0xf9442886830082 0xac00480f1006e 0x2c18480010206 0x6a000c0dd000e)) (q (w 0x1400080dd07a2 0xec0254001800e 0x1c0028001032a 0x1b4454d8b9a8003) (w 0x2d640958018800b 0x8144348b9911ca 0x40c377861b043a 0x1b0401587eb07ae)))) (q (q (q (w 0x1b62003c001109e 0x15402981ab0bda 0x1c54d81fa8013 0x2408180bd006e) (w 0x1e0e080010356 0x14ec01781af0c8d 0x19403980550012 0xbfc13781230212)) (q (w 0x1acc3548b0f043a 0x1b6400380010a1e 0x263402a40078002 0x1c08183d7000a) (w 0x143c36a86b30bba 0x184c06d40058002 0x2e491881a800f 0x9e40e080730211))) (q (w 0x194005817f10d2 0xfc09182ff055a 0x87446e8b0f01f6 0x186c28786b30c92) (w 0xd8dde 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,132504975958049),(2,74962256289190371350757491),(3,1751958532116537354),(4,614090803521047486364096217120),(5,1657451114293674032),(6,4868347812307238490622425506897952),(10,36573695603845150776901638),(12,2454456319082185917624028070363158),(17,277330306866276256179238010914),(21,1761313),(23,264949393471234821048244518918),(27,219),(28,7584186415),(37,136901547188390),(42,9150666050926558470250),(47,14362787926),(54,126453501706273),(55,136899734618128),(58,11142315362309238022189),(79,1787947744971800582),(80,163354147403327258089368422175683916349472),(92,23576710133417695477161994),(95,3991996744684384869592982976155753736374108194),(96,616566985868115293249096302707),(98,1841990940500246534),(109,1342130966025822218),(110,114),(121,1625818159124799494),(125,166042362306595),(127,16710975521),(129,704545),(145,202317723639856),(146,931042135182645058132020748322),(156,2332742053813524014039424399884310),(176,14905419600110310195234),(190,13651626542522639245331),(205,9187564043226314096687),(206,1035920284480225327),(211,3991996744684384869592983750995567674436804618),(213,8855473083358156079146),(219,9150666051479267893455),(226,1441178272057876512),(258,1360149213027319846),(283,1085480771773636655),(289,1612345298024603689),(294,16107044897),(306,136903090692231),(319,222654259019794),(340,1080990362124550243),(352,11437499269896189689875),(359,1751930493898776586),(389,1085493960878817304),(390,247603725516224686323537100806),(410,2332724718724998253256490438705158),(428,12027664488512367419398),(429,50029926727699),(434,75264524642109967228846195),(439,10552501493742019657754),(441,5050854846392788943917650935169062),(449,12215099446),(483,16174973135),(485,136903762043084),(486,132504976212001),(491,12214255649),(498,1695777),(506,131955287785519),(528,9187523502031762809013),(562,1116978477213294620),(579,63229100089351),(599,10537345169),(617,1859699),(634,58830449360938),(647,413),(651,891425031574052344718489354278),(676,16711393425),(692,63779392602162),(699,9187564043223227007144),(732,14698094737),(740,432),(745,14315123789751604543522),(750,3449143),(752,3514655),(769,14499591230488700059682),(781,3481903),(782,3547439),(787,517972787932479526),(803,1657386792527921199),(809,3547457),(815,3318087),(828,136904701567183),(829,3514711),(833,3514715),(843,113259361976353),(844,3449191),(845,190221619183645),(859,4026925088),(862,104580127140965141401460814),(863,8486322008206566809616),(865,3449203),(872,8855473083357954695207),(874,420),(875,66524144861216),(876,9150666024533581226016),(887,424),(936,75264487744095128156168307),(948,1117005965138223182),(953,648584874647511056),(1013,1666451723256750181),(1033,1121523862913581171),(1047,1441218405239021600),(1064,428),(1066,3481959),(1074,2147696662),(1077,1441214006924009504),(1080,517973337956999210),(1091,63779392733266),(1124,26391433527334),(1125,10469851197),(1134,62126433886240),(1146,136346555850807),(1147,1666398390298755122),(1152,13208332681418425950255),(1169,202317723689008),(1208,4026990624),(1211,1540294300318351379),(1212,891425033308082321392344514600),(1222,202317723689007),(1275,1441214006319906845),(1283,3758489632),(1307,1121528813870399686),(1311,13208386729564038815782),(1319,113261911916591),(1322,14315123789751940145186),(1362,29922832695026112912244742),(1367,1121528813870399654),(1379,1540279456911474743),(1405,113260167282721),(1415,62126165450784),(1422,1974319),(1423,2957639),(1429,132502963716201),(1485,1396163716999208998),(1490,126454038577185),(1523,202317723312173),(1536,12027736552154121953286),(1543,131955220652110),(1544,1117005969499996217),(1546,108203104088588605979025455),(1547,131955220676655),(1555,126457662455855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x34007c98d0f55 0xa42006c50f0d66 0x282008c23f055a 0xaa44118075017e) (w 0x21542ee80110027 0x1b4437786d50c36 0x1dd440787ad103a 0x142ca8001001a)) (q (w 0x1afc2a4874a801b 0x3fa00bc00102fe 0xac41238065005e 0x2e6c0088205052e) (w 0x4ec0a08123002e 0x40c00080bd043a 0x186c28786b307ae 0x5e36a85dd0dde))) (q (q (w 0x16002800d049a 0x309a006c2010dad 0x6e02d870f07aa 0x1b5c52a82cf0529) (w 0x30443ed875f0022 0x18403486d50bba 0x167c1bd8022803b 0x1924366882f0b3a)) (q (w 0x13742ce401f856a 0x1b340be82b5002a 0x15ec36a86c30a1e 0xa54148815300ca) (w 0x5fc36a85dd056a 0x1a41ea87e68043 0x86010805b0e2e 0x15ec36b8219003d)))) (q (q (q (w 0x843b688071042 0x7e000850f0a96 0x121c2a080350619 0x293a011c87109ea) (w 0x400f802587a2 0xf2c1b94027800a 0xa5c15580bd00be 0x1b542ee817f0522)) (q (w 0x6bc5cd40298002 0x13c428b837906b2 0x1c42016c17f1202 0x199401684cf07aa) (w 0x91c13f80c50d4a 0xf1c1a1802902a6 0x1bbc42a85950a96 0x1a403286d50bba))) (q (q (w 0xa6000805b00c2 0x9a4121802f0045 0x219414a829700f6 0x30543138379034e) (w 0x1f843ed875f099e 0x19403480610052 0x21542ca854b02fe 0x436a85dd0dde)) (q (w 0x9c000801b0047 0x140008025000a 0x4ec09f830a804f 0xad412185168063) (w 0xa42a588f5099e 0x1a413f86a5079a 0xa5414b8153048e 0x40c1eb80bd02fe))))) (q (q (q (q (w 0x1b542ee86ef10aa 0x14014c0310002 0x1c2e94005804e 0x9e1bc80b8800f) (w 0x142c03480b90271 0xde426e81cb02a2 0x189c3778855182a 0x2436c803182fe)) (q (w 0x184003400980aa 0x81409181e30062 0x237443580fb0562 0x143c3598649043a) (w 0x1e0bf86ef0c36 0x1c3ba880f0025 0x99c0bf80090b2a 0x2637788550c36))) (q (q (w 0x2440e821d0015 0x1eb2004c50f0d66 0x143c3598009001e 0x2322004c0050002) (w 0x2cc160400b82fe 0x2400d8000801f 0x133c0e280da8027 0x185433286a7005a)) (q (w 0x194034809f018a 0x16540bf854b001e 0x1924005803302a2 0x177437788550a1e) (w 0x7c00080130daa 0x2cac278401b8012 0x18410c8217154a 0x99c0b6800f00ca)))) (q (q (q (w 0x1b542ee86ef10aa 0x1400d821502fe 0x9400080130012 0xa4004c0010012) (w 0x6e1938b9a8027 0x2e9400b84af08c9 0x4c036881d0276 0xbc02a401f8012)) (q (w 0x3c03280170562 0x1b542ee82671736 0x2c0bf80050206 0x48c00483d7003e) (w 0x4009850f0d66 0x160048013049a 0x17741eb801b0205 0x7c0bf80050daa))) (q (q (w 0x16000800907ae 0x1be438580150e2d 0x9c278400980b6 0x21543ba82a91202) (w 0x1c3a005c17f0dde 0x16c03487df07a6 0x8c010400f8002 0x1a009c001001e)) (q (w 0x5fc009800b0022 0x1a44328061001e 0x1b542ee800501e2 0x7fc2a940058002) (w 0x1acc3d681ab0a76 0x1e7c1ea87ab0a1e 0x1402d80690dfe 0x19e40db40058002)))))) (q (q (q (q (q (w 0x2e5f38160800f 0x1a43f3800d0039 0x25dc6008ac6801b 0x2c32f827f07e2) (w 0x187435980fb0246 0x143c15882ad0cf6 0x2c3c46e88510b92 0x2005c065043a)) (q (w 0x303c01c400f949e 0x460008069182e 0x14008819b0019 0x2a006c00109a6) (w 0x17c1fa80010772 0x13ac00084d3000e 0x341e88005001a 0x1cea003c00f000b))) (q (q (w 0x1724329838313ee 0xf4400280010f5a 0x1a40004005800e 0xb440c8804a800f) (w 0xa7411b80c08017 0xd9421085771026 0x1464557800b146e 0x4008800509a6)) (q (w 0xde458f83588017 0x8043138a3f0a2e 0x1a6410c84cf00ca 0x1a844bc400d8daa) (w 0xaac12186030096 0x1adc50383150626 0x3e36a86990b2a 0x16e428b80f306dd)))) (q (q (q (w 0x10e435e80650402 0x152410c800d0e82 0x1a0c34c8705001e 0x1b5402d84cf0bc2) (w 0x1f6c3af87e110a2 0x165400580070fbe 0x442a580050002 0x1f403d88f68017)) (q (w 0x1b0c4328065002a 0x1e42b440118daa 0x19400a401380ee 0x1f6c00080110026) (w 0x2c3f3857b0ebe 0x16f44b8400b800e 0x7f402588710556 0x180c350851702ea))) (q (q (w 0x1b5434c85950afe 0x460078219042e 0x137426f8647101d 0x248c03788ca802b) (w 0x143c35988dd043a 0x1a6c3a740178002 0x1fcc40083ed0a92 0x19e401b80170e26)) (q (w 0x2144341800100b6 0x5e0058001163a 0x12c0ce81690ea1 0x6e0008b0f0556) (w 0x21c41a7853f0669 0x7fc00688870c4e 0xaa400780110402 0x19400d8823103a))))) (q (q (q (w 0x407d801500c2 0x187413285950772 0x2c7428786b30b92 0x140058001002e) (w 0x1dcc009835a800b 0xf4c00487170e12 0xdc000805b00ca 0x1f9a002c00b000a)) (q (w 0x3fa004c7d90032 0x143c359824d131a 0x22005c001000a 0x2c034812d0256) (w 0xdc36a86c30fd6 0x14081802b0002 0x14000800309d6 0x1da409287e68013))) (q (w 0x2bec3f187df0a92 0x1b3407d80070d2e 0x1724287861d0d66 0x400480050206) (w 0xf9400280010006 0xdd000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h7 h15 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h104 h112 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u48 := (R u112 Z2435 112)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4129,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u7 Z1135 7),Z2096,Z3467⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),(R u112 Z2268 112),Z3735⟩,⟨(R u15 Z632 15),(R u32 Z1501 32),(R (R Z2645 u119 119) u123 123),Z3902⟩,⟨Z936,(R u98 Z1828 98),(R u62 Z2977 62),Z4017⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1196 32),(R u34 Z2134 34),Z3546⟩,⟨Z497,(R Z1388 u95 95),(R u62 Z2335 62),Z3794⟩,⟨Z718,(R u32 Z1617 32),Z2682,Z3924⟩,⟨Z970,(R (R Z1903 u97 97) u117 117),(R (R Z3096 u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z238 65),Z1242,(R Z2191 u59 59),Z3594⟩,⟨Z536,(R u32 Z1411 32),(R u63 (R u15 Z2401 15) 63),Z3835⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1737 98),(R u62 Z2762 62),Z3949⟩,⟨Z1023,(R u104 Z1985 104),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4061⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1283,Z2232,Z3644⟩,⟨Z592,(R Z1446 u96 96),(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,Z2921,Z3994⟩,⟨(R u18 Z1077 18),(R u104 Z2056 104),Z3337,(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1176 u71 71) u95 95),Z2106,Z3493⟩,⟨(R u65 Z446 65),Z1337,Z2281,Z3756⟩,⟨Z650,Z1506,Z2653,Z3908⟩,⟨Z941,(R u98 Z1839 98),Z2995,Z4023⟩⟩,⟨⟨⟨Z185,Z4162,Z185,Z185⟩,(R u32 Z1202 32),(R u98 Z2151 98),Z3561⟩,⟨(R u15 Z513 15),(R (R Z1393 u95 95) u123 123),(R u112 Z2356 112),Z3801⟩,⟨(R u15 Z725 15),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2697,Z3933⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),(R (R Z3119 u123 123) u128 128),Z4044⟩⟩,⟨⟨Z275,Z1254,Z2198,Z3614⟩,⟨Z547,Z1418,(R u112 (R u104 Z2479 104) 112),Z3849⟩,⟨(R u112 Z818 112),Z1746,(R (R Z2804 u117 117) u126 126),Z3954⟩,⟨Z1038,(R u104 Z2041 104),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4081⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R u18 Z1290 18),(R u112 Z2250 112),Z3682⟩,⟨Z614,Z1455,(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u82 Z907 82),Z1790,(R (R Z2935 u59 59) u61 61),Z3998⟩,⟨(R u18 Z1089 18),Z2065,Z3385,Z4114⟩⟩⟩,⟨⟨⟨⟨Z88,Z4146,Z88,Z88⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2114 u97 97),Z3505⟩,⟨Z455,(R (R Z1363 u31 31) u59 59),(R Z2299 u61 61),Z3773⟩,⟨Z654,(R u32 Z1512 32),Z2664,(R Z3913 u117 117)⟩,⟨Z952,Z1866,(R Z3016 u126 126),Z4028⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1214,(R u98 Z2160 98),Z3575⟩,⟨Z522,(R u32 Z1399 32),Z2364,Z3823⟩,⟨(R u15 Z737 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3937⟩,⟨(R u82 Z997 82),(R u104 (R u98 Z1942 98) 104),(R Z3123 u128 128),Z4048⟩⟩,⟨⟨(R Z296 u66 66),Z1262,(R (R Z2217 u111 111) u123 123),Z3618⟩,⟨(R Z559 u79 79),Z1429,Z2511,Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R (R Z2881 u55 55) u64 64),Z3958⟩,⟨Z1046,(R u112 (R u104 Z2045 104) 112),Z3321,Z4095⟩⟩,⟨⟨(R u104 Z399 104),(R u18 Z1303 18),(R u112 Z2256 112),Z3703⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R u82 Z914 82),(R Z1795 u97 97),Z2948,(R Z4007 u117 117)⟩,⟨(R u82 Z1107 82),Z2080,Z3439,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4150,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1187 32),(R u34 Z2119 34),Z3536⟩,⟨Z488,Z1369,(R u125 Z2319 125),Z3787⟩,⟨(R Z666 u79 79),Z1532,Z2678,Z3918⟩,⟨Z963,Z1880,Z3091,Z4032⟩⟩,⟨⟨(R u1 Z212 1),(R Z1234 u96 96),Z2170,Z3582⟩,⟨(R u15 Z529 15),Z1404,(R u63 Z2394 63),Z3829⟩,⟨(R u15 Z779 15),(R u34 Z1719 34),Z2753,Z3943⟩,⟨(R u82 Z1007 82),Z1958,(R (R u125 (R Z3175 u117 117) 125) u126 126),Z4057⟩⟩,⟨⟨(R u7 Z307 7),Z1273,Z2223,Z3635⟩,⟨(R Z564 u79 79),(R Z1441 u96 96),(R (R Z2539 u97 97) u117 117),Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),Z1768,(R u104 Z2904 104),Z3984⟩,⟨Z1057,(R u112 (R u104 Z2052 104) 112),Z3327,Z4104⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1319 82),(R u112 Z2262 112),Z3719⟩,⟨(R u15 Z622 15),(R u125 Z1492 125),Z2630,Z3898⟩,⟨Z924,(R u34 Z1802 34),Z2965,Z4011⟩,⟨(R u82 Z1120 82),Z2089,Z3460,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u7 Z1141 7),Z2097,Z3488⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),Z2269,Z3739⟩,⟨(R u15 Z633 15),(R u32 Z1502 32),(R (R Z2646 u119 119) u123 123),Z3904⟩,⟨Z937,(R u104 (R u98 Z1836 98) 104),(R u62 Z2978 62),Z4018⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4158 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1197 32),(R u34 Z2137 34),Z3553⟩,⟨Z498,(R (R Z1389 u95 95) u123 123),(R u62 Z2337 62),Z3797⟩,⟨Z719,(R u32 Z1618 32),Z2690,Z3928⟩,⟨(R u18 Z971 18),Z1905,Z3111,Z4040⟩⟩,⟨⟨(R u65 Z239 65),Z1247,(R Z2193 u59 59),Z3595⟩,⟨Z541,(R u32 Z1412 32),(R u63 (R u15 Z2402 15) 63),Z3837⟩,⟨(R u32 Z791 32),(R u98 Z1739 98),(R u62 Z2767 62),Z3950⟩,⟨Z1025,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4062⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1285,Z2233,Z3649⟩,⟨Z597,Z1447,(R u98 (R u82 Z2577 82) 98),Z3876⟩,⟨(R u82 Z901 82),Z1780,Z2932,Z3995⟩,⟨(R u18 Z1081 18),(R u112 (R u104 Z2057 104) 112),Z3339,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4143 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1177 u95 95) u119 119),Z2109,Z3495⟩,⟨(R u65 Z447 65),Z1341,Z2285,Z3763⟩,⟨Z651,(R u62 Z1507 62),Z2654,Z3910⟩,⟨Z948,Z1852,Z3001,Z4024⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4163,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1205,(R u98 Z2152 98),Z3563⟩,⟨(R u15 Z517 15),Z1394,(R u112 Z2357 112),Z3803⟩,⟨(R u15 (R u7 Z726 7) 15),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2699,Z3934⟩,⟨(R u18 Z982 18),(R u104 (R u98 Z1932 98) 104),(R (R Z3120 u123 123) u128 128),(R Z4045 u117 117)⟩⟩,⟨⟨Z281,Z1256,Z2200,Z3615⟩,⟨Z548,Z1423,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3854⟩,⟨(R u112 Z821 112),Z1751,Z2859,Z3955⟩,⟨Z1039,(R u112 (R u104 Z2042 104) 112),Z3317,Z4083⟩⟩,⟨⟨(R u7 Z323 7),(R u18 Z1293 18),Z2252,Z3684⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),Z2594,Z3882⟩,⟨(R u82 Z909 82),Z1791,(R (R Z2938 u59 59) u61 61),Z4002⟩,⟨(R u18 Z1094 18),Z2067,Z3415,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4147,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2115 u97 97),Z3517⟩,⟨Z471,(R (R Z1364 u31 31) u59 59),(R Z2300 u61 61),Z3774⟩,⟨Z663,(R u62 (R u32 Z1513 32) 62),Z2665,Z3914⟩,⟨Z960,Z1867,(R Z3017 u126 126),(R Z4029 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1215,(R u98 Z2161 98),Z3577⟩,⟨(R u15 Z524 15),(R u32 Z1400 32),(R u112 Z2368 112),Z3826⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3938⟩,⟨(R u82 Z998 82),(R u104 (R u98 Z1943 98) 104),(R u127 (R u125 Z3162 125) 127),Z4053⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1264,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨(R Z560 u79 79),Z1430,Z2512,Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),Z1764,(R (R (R Z2883 u40 40) u55 55) u64 64),Z3959⟩,⟨Z1048,(R u112 (R u104 Z2046 104) 112),Z3323,Z4097⟩⟩,⟨⟨Z406,(R u18 Z1305 18),Z2257,Z3706⟩,⟨(R u15 Z619 15),(R u125 Z1480 125),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1796 u97 97),(R u125 Z2955 125),(R Z4008 u117 117)⟩,⟨(R u82 Z1113 82),Z2083,Z3445,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4153 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1190 32),(R u34 Z2122 34),Z3540⟩,⟨Z489,Z1370,(R u125 Z2322 125),Z3789⟩,⟨Z671,Z1534,Z2679,Z3920⟩,⟨Z964,Z1882,(R (R Z3092 u59 59) u64 64),Z4034⟩⟩,⟨⟨(R u1 Z213 1),Z1235,Z2172,Z3589⟩,⟨(R u15 Z530 15),(R u32 Z1406 32),(R u63 Z2396 63),Z3830⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 (R Z1729 u2 2) 34),(R u62 Z2755 62),Z3944⟩,⟨(R u82 Z1008 82),Z1969,(R u62 Z3194 62),Z4058⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1274,Z2226,Z3639⟩,⟨Z565,(R Z1442 u96 96),(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),Z1769,(R (R Z2907 u119 119) u128 128),Z3985⟩,⟨Z1063,(R u104 Z2053 104),Z3328,Z4106⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1322 82),Z2265,Z3722⟩,⟨Z628,(R u125 Z1493 125),Z2636,Z3899⟩,⟨Z926,(R u34 Z1813 34),(R u62 Z2966 62),Z4012⟩,⟨Z1129,Z2091,Z3462,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),Z2102,Z3489⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2276,Z3741⟩,⟨(R u15 Z634 15),(R u32 Z1503 32),Z2647,Z3906⟩,⟨Z938,(R u104 (R u98 Z1837 98) 104),Z2989,Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4159 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1199 32),(R u98 Z2145 98),Z3559⟩,⟨(R Z510 u66 66),(R (R Z1390 u95 95) u123 123),(R u62 Z2339 62),Z3799⟩,⟨Z720,(R u32 Z1620 32),Z2691,Z3929⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z3117,Z4042⟩⟩,⟨⟨(R Z244 u71 71),Z1248,(R Z2195 u59 59),Z3596⟩,⟨Z542,(R u32 Z1413 32),(R u112 (R u104 Z2472 104) 112),Z3839⟩,⟨Z814,(R u98 Z1742 98),(R u62 Z2768 62),Z3951⟩,⟨Z1027,(R u112 (R u104 Z2039 104) 112),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4063⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z1286,Z2239,Z3651⟩,⟨Z612,Z1452,(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨(R u82 Z903 82),Z1781,(R (R Z2933 u59 59) u61 61),Z3996⟩,⟨(R u18 Z1083 18),(R u104 Z2060 104),Z3341,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4144 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1178 u71 71) u119 119),(R Z2111 u97 97),Z3496⟩,⟨(R u65 Z450 65),Z1343,Z2294,Z3765⟩,⟨Z652,(R u62 Z1509 62),Z2655,Z3911⟩,⟨Z950,Z1854,Z3007,Z4026⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1211,(R u98 Z2154 98),Z3572⟩,⟨(R u15 Z518 15),(R u32 Z1395 32),(R u112 Z2359 112),Z3806⟩,⟨(R u15 (R u7 Z729 7) 15),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2710,(R Z3935 u117 117)⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R Z3121 u123 123),Z4046⟩⟩,⟨⟨Z282,Z1259,Z2205,Z3616⟩,⟨Z554,Z1424,Z2488,Z3858⟩,⟨(R (R Z824 u79 79) u96 96),Z1752,Z2872,(R Z3956 u117 117)⟩,⟨Z1043,(R u104 Z2043 104),Z3318,Z4088⟩⟩,⟨⟨(R u7 Z356 7),(R u18 Z1297 18),(R u112 Z2254 112),Z3686⟩,⟨Z616,(R (R Z1470 u31 31) u61 61),Z2597,Z3883⟩,⟨(R u82 Z910 82),Z1792,(R u125 Z2944 125),Z4005⟩,⟨(R u18 Z1095 18),Z2076,Z3424,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4148,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1182,(R Z2116 u97 97),Z3521⟩,⟨(R Z483 u2 2),(R (R Z1366 u31 31) u59 59),(R Z2302 u61 61),Z3784⟩,⟨Z664,(R u62 (R u32 Z1515 32) 62),Z2670,Z3915⟩,⟨Z961,Z1872,Z3071,Z4030⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1218,(R u98 Z2163 98),Z3578⟩,⟨(R u15 Z525 15),(R u32 Z1401 32),(R u112 Z2370 112),Z3827⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3941⟩,⟨(R u82 Z999 82),(R u104 (R u98 Z1944 98) 104),(R u127 (R u125 Z3163 125) 127),Z4054⟩⟩,⟨⟨(R u7 Z304 7),Z1265,(R (R Z2221 u111 111) u123 123),Z3620⟩,⟨(R Z561 u79 79),Z1436,(R (R Z2537 u97 97) u117 117),Z3862⟩,⟨(R u18 (R u1 Z840 1) 18),Z1765,(R (R (R Z2884 u40 40) u55 55) u64 64),Z3981⟩,⟨Z1051,(R u104 Z2047 104),Z3324,Z4099⟩⟩,⟨⟨(R u1 Z411 1),Z1311,Z2259,Z3716⟩,⟨(R u15 Z620 15),(R u125 Z1482 125),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨Z917,Z1799,(R u125 Z2956 125),Z4009⟩,⟨(R u82 Z1114 82),Z2086,Z3447,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1191 32),(R u34 Z2125 34),Z3543⟩,⟨Z491,Z1375,(R Z2324 u111 111),Z3792⟩,⟨Z694,(R (R Z1548 u96 96) u126 126),Z2680,Z3922⟩,⟨Z966,Z1893,(R (R Z3093 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z227 65),Z1236,Z2179,Z3591⟩,⟨(R u15 Z531 15),(R u32 Z1407 32),(R u63 (R u15 Z2398 15) 63),Z3832⟩,⟨(R u15 Z782 15),(R u98 Z1735 98),Z2756,Z3945⟩,⟨(R u82 Z1009 82),(R u7 Z1971 7),(R u62 Z3195 62),Z4059⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),Z1277,Z2227,Z3641⟩,⟨Z588,(R Z1443 u96 96),(R u34 (R u18 Z2557 18) 34),Z3873⟩,⟨(R u82 (R u65 Z866 65) 82),Z1770,Z2912,Z3986⟩,⟨(R Z1074 u117 117),(R u112 (R u104 Z2054 104) 112),Z3333,Z4107⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1323 82),(R u112 Z2266 112),Z3724⟩,⟨(R u15 Z630 15),(R Z1494 u95 95),(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨Z934,(R u104 (R u98 Z1826 98) 104),(R u62 Z2971 62),Z4013⟩,⟨Z1130,Z2093,Z3463,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1156,Z2103,Z3491⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2277,Z3745⟩,⟨Z643,(R u62 (R u32 Z1504 32) 62),Z2652,Z3907⟩,⟨Z940,(R u104 (R u98 Z1838 98) 104),Z2994,Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4160 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1200 32),(R u98 Z2148 98),Z3560⟩,⟨Z512,(R (R Z1392 u95 95) u123 123),(R Z2351 u48 48),Z3800⟩,⟨Z722,(R u32 Z1623 32),Z2696,Z3930⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),Z4043⟩⟩,⟨⟨(R Z270 u2 2),Z1251,(R Z2196 u59 59),Z3613⟩,⟨Z546,Z1414,(R u112 (R u104 Z2476 104) 112),Z3841⟩,⟨(R u112 Z816 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2776,Z3953⟩,⟨Z1032,(R u104 Z2040 104),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4079⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z1288,Z2243,Z3670⟩,⟨Z613,Z1453,(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R u82 Z906 82),Z1789,(R (R Z2934 u59 59) u61 61),Z3997⟩,⟨(R u18 Z1087 18),Z2064,Z3375,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4145,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2112 u97 97),Z3498⟩,⟨(R u65 Z452 65),Z1344,(R Z2297 u61 61),Z3771⟩,⟨Z653,(R u62 Z1510 62),Z2656,Z3912⟩,⟨Z951,Z1860,(R Z3012 u126 126),Z4027⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1212,(R u98 Z2157 98),Z3574⟩,⟨(R u15 Z519 15),Z1398,Z2362,Z3813⟩,⟨(R u15 (R u7 Z735 7) 15),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2719,Z3936⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R (R Z3122 u123 123) u128 128),Z4047⟩⟩,⟨⟨Z288,Z1260,Z2211,Z3617⟩,⟨Z558,Z1428,Z2499,Z3859⟩,⟨(R u18 (R u1 Z833 1) 18),Z1754,(R (R (R Z2880 u40 40) u55 55) u64 64),Z3957⟩,⟨Z1044,(R u104 Z2044 104),Z3319,(R Z4093 u117 117)⟩⟩,⟨⟨(R u104 Z392 104),(R u18 Z1299 18),(R u112 Z2255 112),Z3697⟩,⟨Z617,(R (R Z1471 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R u82 Z912 82),(R Z1794 u97 97),(R u125 Z2945 125),Z4006⟩,⟨(R u82 Z1103 82),Z2077,Z3437,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4149,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1184 32),Z2117,Z3524⟩,⟨Z486,(R (R Z1367 u31 31) u59 59),(R u125 Z2308 125),Z3786⟩,⟨(R Z665 u79 79),(R u62 (R u32 Z1516 32) 62),Z2673,Z3916⟩,⟨Z962,Z1874,Z3086,Z4031⟩⟩,⟨⟨(R u1 Z211 1),Z1224,Z2166,Z3579⟩,⟨Z528,Z1403,(R Z2380 u126 126),Z3828⟩,⟨(R u15 Z778 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R u127 (R u125 Z3166 125) 127),Z4055⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1267,(R (R Z2222 u111 111) u123 123),Z3632⟩,⟨(R Z563 u79 79),Z1440,(R Z2538 u97 97),Z3864⟩,⟨(R u82 (R u65 Z859 65) 82),Z1766,(R u104 Z2897 104),Z3983⟩,⟨Z1052,(R u112 (R u104 Z2051 104) 112),Z3325,Z4103⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1316 82),(R u112 Z2261 112),Z3718⟩,⟨(R u15 Z621 15),(R u125 Z1491 125),Z2623,Z3896⟩,⟨Z922,(R u34 Z1801 34),(R Z2962 u123 123),Z4010⟩,⟨(R u82 Z1119 82),Z2088,Z3451,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4155,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,(R u34 Z2128 34),Z3545⟩,⟨Z492,Z1381,Z2329,Z3793⟩,⟨Z695,(R (R Z1552 u96 96) u126 126),Z2681,Z3923⟩,⟨Z967,(R (R Z1901 u97 97) u117 117),(R (R Z3094 u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z237 65),Z1239,Z2185,Z3593⟩,⟨Z532,Z1410,(R u63 Z2399 63),Z3833⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1736 98),(R u62 Z2761 62),Z3947⟩,⟨(R u82 Z1011 82),(R (R Z1979 u40 40) u55 55),(R u62 Z3197 62),(R Z4060 u117 117)⟩⟩,⟨⟨(R u7 Z310 7),Z1282,Z2231,Z3642⟩,⟨Z590,(R Z1445 u96 96),(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨(R u18 Z891 18),Z1777,Z2920,Z3993⟩,⟨Z1076,(R u112 (R u104 Z2055 104) 112),Z3335,Z4108⟩⟩,⟨⟨(R u1 Z426 1),(R u82 Z1325 82),(R u112 Z2267 112),Z3733⟩,⟨(R u15 Z631 15),Z1500,(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z935,(R u98 Z1827 98),(R u62 Z2972 62),Z4014⟩,⟨(R u7 Z1132 7),Z2094,Z3465,(R Z4128 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
