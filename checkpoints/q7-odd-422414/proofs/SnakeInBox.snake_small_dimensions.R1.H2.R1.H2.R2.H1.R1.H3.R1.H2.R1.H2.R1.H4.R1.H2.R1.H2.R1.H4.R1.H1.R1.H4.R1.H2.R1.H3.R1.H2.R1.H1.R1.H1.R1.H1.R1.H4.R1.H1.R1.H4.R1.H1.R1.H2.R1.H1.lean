import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 90119) (lf 97318524510351) (lf 16443416787) (lf 3424567)) (node (lf 96216999387275) (lf 1396146674501828630) (lf 133606435250403) (lf 3359083)) (node (lf 120407060603027) (lf 811075) (lf 131957302051020) (lf 11677319192)) (node (lf 100616656707719) (lf 1695823) (lf 1711438234930479164) (lf 131953610063926))) (node (node (lf 9597689991) (lf 62125695688721) (lf 14430027926) (lf 3522881)) (node (lf 7674638256168252850316) (lf 66524816023607) (lf 128108608643239) (lf 3424627)) (node (lf 6375563287) (lf 113812943986823) (lf 132506990543024) (lf 10469531676)) (node (lf 12416524455) (lf 62127843434573) (lf 3293443) (lf 15435874371))) (node (node (lf 5033517067) (lf 1466419) (lf 14832853195) (lf 3162451)) (node (lf 29139004497941) (lf 4093992987) (lf 132506789404873) (lf 3391869)) (node (lf 35736342700049) (lf 15638077641) (lf 1099011914909499570) (lf 14362001443)) (node (lf 129204227498123) (lf 16174948553) (lf 3440927) (lf 128657222615126))) (node (node (lf 774704907479523466) (lf 7852171315) (lf 995415378645057692) (lf 3244381)) (node (lf 117659959222418) (lf 4362575925) (lf 15906726059) (lf 95667175669776)) (node (lf 1417385) (lf 129206509461643) (lf 13872528070710125199416) (lf 117659421818926)) (node (lf 15906218155) (lf 120410819158163) (lf 3359023) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 96768768688270) (lf 1098999269653364884) (lf 3211577)) (node (lf 113811198713999) (lf 101717107957911) (lf 827491) (lf 3244397)) (node (lf 119857170497674) (lf 1745101) (lf 1974385) (lf 13825064984)) (node (lf 127005338427527) (lf 12322848423588720590862) (lf 1056863) (lf 13825065024))) (node (node (lf 13355835527) (lf 62126769446953) (lf 48934106505241) (lf 3227973)) (node (lf 5570224147) (lf 66524279119897) (lf 127558852821158) (lf 3342709)) (node (lf 1288081172622163982) (lf 127007486173319) (lf 64329148555347) (lf 126454307012636)) (node (lf 15637815465) (lf 14027448525) (lf 3449251) (lf 16643981379))) (node (node (lf 13624254603) (lf 7717969971) (lf 1810525) (lf 3359063)) (node (lf 3691192343) (lf 172627352436762) (lf 136905372803241) (lf 3539325)) (node (lf 352291) (lf 50033081294923) (lf 7852679221) (lf 15435874339)) (node (lf 1053936882281627786) (lf 8855378520966094717072) (lf 3178789) (lf 14630559834))) (node (node (lf 1140973579) (lf 93091568025198314593337364) (lf 6376054863) (lf 3309923)) (node (lf 48932092846103) (lf 12685050012) (lf 15772246187) (lf 113259361976336)) (node (lf 1368103) (lf 1679437) (lf 16712106216) (lf 128654538260526)) (node (lf 15906349229) (lf 133605092909203) (lf 3506479) (lf 133056611369066)))) (node (node (node (lf 1335443) (lf 35737416622125) (lf 12617996333166656897094) (lf 3506491)) (node (lf 927820697673220230) (lf 101167352135830) (lf 1892455) (lf 3375473)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 13577380161132188991536) (lf 15435874328)) (node (lf 8486322021408760414342) (lf 114912858267791) (lf 1056833) (lf 15435874368))) (node (node (lf 40133852274697) (lf 132503030849709) (lf 52233044189267) (lf 3162443)) (node (lf 12013707411) (lf 66524279021593) (lf 1908841) (lf 3424633)) (node (lf 2214830105) (lf 1035945575462789254) (lf 1666395641519816754) (lf 136349911810076)) (node (lf 1400875) (lf 132505178595529) (lf 3383707) (lf 126457662455886))) (node (node (lf 11476885643) (lf 133602945179827) (lf 12839352759550854397980) (lf 3490135)) (node (lf 5838659603) (lf 4362575917) (lf 1925227) (lf 3441023)) (node (lf 1400995) (lf 58829174300683) (lf 136905641320661) (lf 16107044899)) (node (lf 4094009387) (lf 50033618214931) (lf 3309861) (lf 133055537627226))) (node (node (lf 5301739535) (lf 12685090997) (lf 1802448) (lf 3424615)) (node (lf 6107144219) (lf 35737953509409) (lf 7315742797) (lf 126453501706256)) (node (lf 56628540203047) (lf 14027432139) (lf 1990891) (lf 12214337590)) (node (lf 26941189349391) (lf 1089990970819895442) (lf 3244337) (lf 136355683172466)))) (node (node (node (lf 2617368583) (lf 26941189333009) (lf 118211661586583) (lf 3408193)) (node (lf 88520417992841) (lf 1515577) (lf 1612345848116297766) (lf 3482023)) (node (lf 2214813719) (lf 56630687883271) (lf 132507057856689) (lf 16643981336)) (node (lf 7046766631) (lf 114363102478478) (lf 3162371) (lf 16643981376))) (node (node (lf 1812062219) (lf 132503030833297) (lf 12765561280206010400794) (lf 3440975)) (node (lf 12013756563) (lf 136901614297257) (lf 66527500754985) (lf 3539321)) (node (lf 4362346521) (lf 7047028807) (lf 16443662515) (lf 524323)) (node (lf 7181000715) (lf 132505178595473) (lf 3391773) (lf 136353267253326))) (node (node (lf 86321394720907) (lf 1089970077883973778) (lf 121510733455517) (lf 3440987)) (node (lf 118209782145171) (lf 499765) (lf 1630362445917274154) (lf 9663873040)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 134706416484532) (lf 16644333688)) (node (lf 7315365933) (lf 120410953392339) (lf 3309863) (lf 16107044965))) (node (node (lf 3154239495) (lf 31339772796967) (lf 1859683) (lf 3178857)) (node (lf 6107127827) (lf 11806492703664302850080) (lf 110016382146554406048989228) (lf 136349106503696)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 8657805373) (lf 119858981978166)) (node (lf 1360113478899417102) (lf 7852433491) (lf 3326259) (lf 1360113478899417102))))) (node (node (node (node (lf 155655) (lf 97318524477583) (lf 14295916693) (lf 3473719)) (node (lf 113809185431691) (lf 1396146674501730326) (lf 128658297348258) (lf 3391851)) (node (lf 120407060603019) (lf 11953940565911115726914) (lf 131957302050988) (lf 12214255640)) (node (lf 127005875314855) (lf 43435743043599) (lf 1711438234930348092) (lf 133053121708086))) (node (node (lf 13355786375) (lf 35737416605713) (lf 118211594469526) (lf 3547567)) (node (lf 1204243) (lf 66524279136281) (lf 128108608413863) (lf 3473779)) (node (lf 6375563279) (lf 127008023060679) (lf 132506722107568) (lf 113260167282716)) (node (lf 15637749927) (lf 62127843434569) (lf 3326211) (lf 15704342595))) (node (node (lf 9597722763) (lf 3691421747) (lf 14698569931) (lf 3277139)) (node (lf 1237015) (lf 3422904347) (lf 136904835915977) (lf 3416479)) (node (lf 10805813393) (lf 15638012041) (lf 2007157) (lf 14362632278)) (node (lf 129204361715851) (lf 14027399313) (lf 3473695) (lf 131955757547606))) (node (node (lf 918820095555379338) (lf 4094107701) (lf 6376087639) (lf 3318163)) (node (lf 117659959222406) (lf 4362575917) (lf 130307900137643) (lf 100065222246416)) (node (lf 1482921) (lf 981897982156300426) (lf 13872528070710125068344) (lf 119858445107246)) (node (lf 12685025453) (lf 133604958691475) (lf 3408175) (lf 133056342933606)))) (node (node (node (lf 1335431) (lf 96768768655502) (lf 1761367) (lf 3359035)) (node (lf 113811198697611) (lf 101717107859607) (lf 860261) (lf 3260781)) (node (lf 85837127663781805736280084) (lf 14228750536) (lf 62129722695729) (lf 14362001432)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 25636634718) (lf 14362001472))) (node (node (lf 11208417415) (lf 62126769446929) (lf 66526426882073) (lf 3293509)) (node (lf 3422773267) (lf 35737953443865) (lf 1044962122311188646) (lf 3252619)) (node (lf 1288081172622131214) (lf 127008023044231) (lf 64329148424243) (lf 128653330300956)) (node (lf 12416524425) (lf 132505178595533) (lf 3482023) (lf 117661569302606))) (node (node (lf 10403045515) (lf 7717937171) (lf 6241869909) (lf 3408215)) (node (lf 5838675991) (lf 172626681348122) (lf 1080992019110232232) (lf 3359103)) (node (lf 417827) (lf 58829174317131) (lf 8121131093) (lf 15436374118)) (node (lf 1053937981793255562) (lf 1728595) (lf 3195173) (lf 126458467762266))) (node (node (lf 1140973575) (lf 12416622771) (lf 778327) (lf 3342691)) (node (lf 1269787) (lf 12684984476) (lf 1062978719843958954) (lf 117657408552976)) (node (lf 30239724216359) (lf 6241755211) (lf 136905574121656) (lf 131953073193006)) (node (lf 8707709976289488486540) (lf 133605361344659) (lf 3522863) (lf 136355146301546)))) (node (node (node (lf 89070240874630) (lf 26941189365777) (lf 12617996333166656897046) (lf 3522875)) (node (lf 44532435656719) (lf 828762948696850582) (lf 57731273482279) (lf 3408241)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 13577380161132188794928) (lf 15704342552)) (node (lf 8486322024707295297670) (lf 113813078204559) (lf 8658034801) (lf 15704342592))) (node (node (lf 92368641532038) (lf 97318524493969) (lf 12765570287955625001034) (lf 3342667)) (node (lf 10403111059) (lf 94298575369917379513745432) (lf 66528037642343) (lf 3449251)) (node (lf 2214830097) (lf 1646665) (lf 1666395641519685682) (lf 11677319203)) (node (lf 3154485291) (lf 114912858284177) (lf 3244303) (lf 128656685744206))) (node (node (lf 13624369291) (lf 133602945163411) (lf 14832853205) (lf 3539287)) (node (lf 3691175943) (lf 4362575901) (lf 59930564976683) (lf 3473791)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 136905641320629) (lf 16107462768)) (node (lf 7315234859) (lf 63227757748243) (lf 3326245) (lf 136354072559706))) (node (node (lf 43433863553039) (lf 12416622741) (lf 1802400) (lf 3457383)) (node (lf 50029725442067) (lf 11806492703664571351088) (lf 7315742765) (lf 128652524994576)) (node (lf 56628003266567) (lf 14832738507) (lf 1990875) (lf 12214362166)) (node (lf 26941189316623) (lf 1089990970954113170) (lf 3162419) (lf 26941189316623)))) (node (node (node (lf 4764852231) (lf 62125695688745) (lf 14430126278) (lf 3440961)) (node (lf 97317584773263) (lf 35737953558581) (lf 1612345848116068390) (lf 3539313)) (node (lf 2214813711) (lf 98531217785703672605851654) (lf 132506789224625) (lf 95667980976156)) (node (lf 3825606697) (lf 114363102445710) (lf 3187075) (lf 13825065027))) (node (node (lf 2885804043) (lf 1080961229026328720) (lf 12765570287405265141786) (lf 3457359)) (node (lf 14161436819) (lf 101717040857256) (lf 108807751456828358694338600) (lf 3187075)) (node (lf 4362346513) (lf 14027399367) (lf 16309313747) (lf 1335360)) (node (lf 90068884478223274941366282) (lf 16174948557) (lf 3522845) (lf 119861129461846))) (node (node (lf 95117487743115) (lf 1482805) (lf 121510733389981) (lf 3473755)) (node (lf 118209782145159) (lf 499757) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 1384611) (lf 120410282221707) (lf 2039929) (lf 11677466670)) (node (lf 11879686315) (lf 133605092925651) (lf 3244331) (lf 16241279077))) (node (node (lf 5301723143) (lf 31339772796951) (lf 63229100089443) (lf 3211625)) (node (lf 221195) (lf 581699) (lf 132507057873101) (lf 10469212184)) (node (lf 88859811120682653817520134) (lf 15906611405) (lf 7852630109) (lf 12214640694)) (node (lf 1360113478899384334) (lf 7852499029) (lf 3375413) (lf 1360113478899384334))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218744414351) (lf 16443482325) (lf 3506487)) (node (lf 96216999387271) (lf 1396146124410372118) (lf 133056343859362) (lf 3457387)) (node (lf 119857237680274) (lf 1679561) (lf 130307833036972) (lf 524312)) (node (lf 100617059360903) (lf 12322848423588720623686) (lf 1711438234393477180) (lf 136351656640566))) (node (node (lf 10134610055) (lf 62126769446957) (lf 66526426882133) (lf 3178821)) (node (lf 1812127763) (lf 35737953542169) (lf 127008828350631) (lf 3506547)) (node (lf 1288047087359016974) (lf 127008023109831) (lf 1085497268139327664) (lf 117658213859356)) (node (lf 12416589993) (lf 44535523123217) (lf 3350935) (lf 16107044931))) (node (node (lf 10403029131) (lf 7717953587) (lf 14698504347) (lf 3293523)) (node (lf 1677910035) (lf 172627352502314) (lf 136904835915945) (lf 3441021)) (node (lf 10805805200) (lf 1044949476249747592) (lf 8121131123) (lf 14630469667)) (node (lf 783720904639398026) (lf 132505178546321) (lf 3490079) (lf 133055269191766))) (node (node (lf 918828892453707914) (lf 7852204085) (lf 6376087631) (lf 3514795)) (node (lf 48929945346069) (lf 4362575901) (lf 15772442827) (lf 9664200720)) (node (lf 1482925) (lf 1053955576194228362) (lf 13872528070709319761976) (lf 11677769774)) (node (lf 11879686285) (lf 133605361377491) (lf 3440943) (lf 136354877866086)))) (node (node (node (lf 1204363) (lf 96218677297294) (lf 48934106587207) (lf 3391803)) (node (lf 113811198697607) (lf 100617327796375) (lf 893029) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 1630279) (lf 62129722499121) (lf 14630469656)) (node (lf 6715398561535624495238) (lf 114912858300615) (lf 1056889) (lf 14630469696))) (node (node (lf 13355901063) (lf 91882494582086001678942224) (lf 66526426767385) (lf 3342661)) (node (lf 5570453523) (lf 66524816023593) (lf 127558852591782) (lf 3375481)) (node (lf 1288081172219478030) (lf 963883583378350214) (lf 63228563054643) (lf 131951865233436)) (node (lf 15637881001) (lf 114912858316945) (lf 3514795) (lf 119860592590926))) (node (node (lf 11476787339) (lf 92487031301390908245950482) (lf 6241869901) (lf 3424599)) (node (lf 47832447000599) (lf 1548349) (lf 1117020816129196200) (lf 3383707)) (node (lf 811043) (lf 58829979639883) (lf 8121131061) (lf 15704342563)) (node (lf 1417261) (lf 63227757764691) (lf 3227941) (lf 128657491050586))) (node (node (lf 43431850270727) (lf 12685058227) (lf 778319) (lf 3359079)) (node (lf 1946378251) (lf 35738222010417) (lf 1941613) (lf 119856431841296)) (node (lf 56628003282983) (lf 7315628109) (lf 16712106168) (lf 133052584837166)) (node (lf 1433647) (lf 981902380739747986) (lf 3178801) (lf 133057014022256)))) (node (node (node (lf 1105927) (lf 62125695688749) (lf 12617996333166656798742) (lf 3350935)) (node (lf 44533509398543) (lf 101167352037526) (lf 57731273252903) (lf 3441009)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 13577380161131920359472) (lf 16107044888)) (node (lf 3288670247) (lf 114363102478534) (lf 8658034753) (lf 16107044928))) (node (node (lf 109962438189190) (lf 132503030849705) (lf 12765570287955625000986) (lf 3359055)) (node (lf 12013723795) (lf 94300641436780481642561560) (lf 62129454243913) (lf 3473785)) (node (lf 4362346525) (lf 5436416071) (lf 1666395090623021106) (lf 11678277678)) (node (lf 7181017131) (lf 16174948559) (lf 3457297) (lf 131955220676686))) (node (node (lf 13624500363) (lf 819754100241744018) (lf 14832853197) (lf 3359067)) (node (lf 5838659591) (lf 532541) (lf 1630362445917470794) (lf 3506559)) (node (lf 1859747) (lf 120410416455883) (lf 134706483601589) (lf 16241279011)) (node (lf 4094042157) (lf 102157552558725185994768402) (lf 3162407) (lf 15435874405))) (node (node (lf 3154239499) (lf 16443187381) (lf 14765654176) (lf 3506535)) (node (lf 6107144219) (lf 11806492703664571351072) (lf 7584194637) (lf 131951059927056)) (node (lf 56628540137479) (lf 15906480331) (lf 1925339) (lf 113261912113206)) (node (lf 25841409253391) (lf 1744981) (lf 3277107) (lf 25841409253391)))) (node (node (node (lf 2617434119) (lf 35737416622097) (lf 118211594469526) (lf 3473729)) (node (lf 114910844690577) (lf 35737953558569) (lf 1612345298024710182) (lf 3359091)) (node (lf 2214780943) (lf 118211393167559) (lf 132506990739664) (lf 100066027552796)) (node (lf 7046897705) (lf 113813011087502) (lf 3195139) (lf 14362001475))) (node (node (lf 5033287691) (lf 1080961229026295952) (lf 121510733439179) (lf 3490127)) (node (lf 7748434236364146507923) (lf 136351858458792) (lf 108807751488355205353373736) (lf 3219847)) (node (lf 35736342732825) (lf 15638012103) (lf 16309313715) (lf 13825064995)) (node (lf 96218878664843) (lf 14027432081) (lf 3359007) (lf 14362124374))) (node (node (lf 95118293049483) (lf 3825639475) (lf 14832803997) (lf 3490139)) (node (lf 100065692762246) (lf 499741) (lf 15906726115) (lf 9663963152)) (node (lf 1417379) (lf 129207314800843) (lf 66527500640313) (lf 11677491246)) (node (lf 12684992683) (lf 118211795902611) (lf 3309867) (lf 16643981413))) (node (node (lf 5301985295) (lf 30239992635415) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 6107127819) (lf 614467) (lf 132507057873069) (lf 286744)) (node (lf 100617059377319) (lf 14832738445) (lf 7852630077) (lf 126456051843126)) (node (lf 1360112928808026126) (lf 7852433429) (lf 3359031) (lf 1360112928808026126))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 16443416725) (lf 3522871)) (node (lf 113809185431687) (lf 101717107957927) (lf 133056612294818) (lf 3539307)) (node (lf 119857237680266) (lf 1745097) (lf 131957301805228) (lf 548888)) (node (lf 127005875364007) (lf 12322848423588720623630) (lf 1711431637323710524) (lf 548928))) (node (node (lf 11208351879) (lf 35737416572945) (lf 66526426882121) (lf 3195205)) (node (lf 3422740499) (lf 66524816023605) (lf 127558852821190) (lf 3539315)) (node (lf 1288081172622163990) (lf 118211393151111) (lf 1990771) (lf 119857237147676)) (node (lf 11879653513) (lf 62127843434513) (lf 3416479) (lf 16241279043))) (node (node (lf 11476770955) (lf 3691405331) (lf 990912328639266970) (lf 3342675)) (node (lf 1677910023) (lf 172627352502298) (lf 136905372803273) (lf 3473789)) (node (lf 319523) (lf 1663051) (lf 7852679253) (lf 14631067738)) (node (lf 1053937981860438178) (lf 16174948497) (lf 3522847) (lf 136353804124246))) (node (node (lf 1171471) (lf 7852171285) (lf 778331) (lf 3162467)) (node (lf 48930482233367) (lf 12685050028) (lf 15772442795) (lf 9664225296)) (node (lf 98967590600866) (lf 1053962173263995018) (lf 136905641238713) (lf 126455514972206)) (node (lf 15906250925) (lf 120410953375891) (lf 3457327) (lf 131957099724906)))) (node (node (node (lf 1335435) (lf 1450033) (lf 48934106488855) (lf 3473723)) (node (lf 783705509597364358) (lf 101167352135846) (lf 958565) (lf 3285391)) (node (lf 6936696433977169445004) (lf 47834058006599) (lf 13577380161132188991568) (lf 827416)) (node (lf 8486285992611741450374) (lf 114912858300559) (lf 1056881) (lf 827456))) (node (node (lf 13356032135) (lf 97318524526737) (lf 1794139) (lf 3211591)) (node (lf 10134659219) (lf 66524816023577) (lf 127008761233574) (lf 3408249)) (node (lf 1318945) (lf 1035941177416278150) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 15637749897) (lf 14027448521) (lf 3547567) (lf 13825253454))) (node (node (lf 13624270987) (lf 100617462112403) (lf 6241869853) (lf 3473751)) (node (lf 3691175955) (lf 4362575925) (lf 1117024664621220008) (lf 3408255)) (node (lf 1368227) (lf 50033081278475) (lf 112434528969722038816768052) (lf 15704809578)) (node (lf 3288703019) (lf 63228026216531) (lf 3260709) (lf 131956025983066))) (node (node (lf 3154255887) (lf 16443154611) (lf 14832771233) (lf 3408231)) (node (lf 237595) (lf 35738221944865) (lf 7584194667) (lf 9664503824)) (node (lf 30239724199943) (lf 7315496973) (lf 16712007864) (lf 136351119769646)) (node (lf 26941189349415) (lf 1089988771796639890) (lf 3211569) (lf 136355548954736)))) (node (node (node (lf 1543626759) (lf 35737416622121) (lf 12617996332616565440534) (lf 3375425)) (node (lf 82209907429036952849072136) (lf 100617260679318) (lf 1612345848116297798) (lf 3457393)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 132507057856721) (lf 16241279000)) (node (lf 3825541159) (lf 936862535504150670) (lf 8657969217) (lf 16241279040))) (node (node (lf 1138699) (lf 132503030849681) (lf 12765570287955624935450) (lf 3408207)) (node (lf 14161207443) (lf 136901614297269) (lf 66527500755017) (lf 3506553)) (node (lf 2214797329) (lf 5973286983) (lf 16443662547) (lf 12214255651)) (node (lf 7181033515) (lf 14027448465) (lf 3375389) (lf 133054732320846))) (node (node (lf 7453250302387237781643) (lf 1089971177462849698) (lf 14832853149) (lf 3391835)) (node (lf 5838921751) (lf 4094074909) (lf 1630362445917470762) (lf 3539327)) (node (lf 434217) (lf 129206509478091) (lf 136905641074869) (lf 16643981347)) (node (lf 7315267629) (lf 102158438002440724053245970) (lf 3211559) (lf 15704342629))) (node (node (lf 5301723147) (lf 1499191) (lf 1704096) (lf 3539303)) (node (lf 221203) (lf 11806492703664571285536) (lf 7584194605) (lf 133050571571216)) (node (lf 88858040197222780681601030) (lf 14832771277) (lf 16242262234) (lf 117659958689846)) (node (lf 1360113478899417126) (lf 6241820755) (lf 3309875) (lf 1360113478899417126)))) (node (node (node (lf 4765048839) (lf 62126769446959) (lf 14430126230) (lf 3506497)) (node (lf 7674638247921714299016) (lf 35737953558553) (lf 128108608643271) (lf 3391859)) (node (lf 1812127759) (lf 127007486189767) (lf 132506990739632) (lf 10469507100)) (node (lf 11879653543) (lf 1712209) (lf 3227907) (lf 14630469699))) (node (node (lf 2885902347) (lf 1080961228892078224) (lf 14832853203) (lf 3539279)) (node (lf 15944596496403) (lf 4094058523) (lf 136905372803303) (lf 3375485)) (node (lf 35736342732817) (lf 13490512009) (lf 16309182643) (lf 13825761358)) (node (lf 129204361732267) (lf 132505178579089) (lf 3408159) (lf 126458199326806))) (node (node (lf 112710479126669) (lf 4094074931) (lf 14832738461) (lf 3539291)) (node (lf 117657878806662) (lf 35738221977629) (lf 15906726091) (lf 10939924496)) (node (lf 1482915) (lf 120410416439435) (lf 13872528070710125199448) (lf 113261375242286)) (node (lf 11611234445) (lf 133605361361107) (lf 3326251) (lf 128658296356966))) (node (node (lf 81605370723237347941498886) (lf 1396146674501828646) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 745499) (lf 680003) (lf 132507057627309) (lf 1335320)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 1711438234930479196) (lf 128655075131446)) (node (lf 97318524510375) (lf 14832804051) (lf 3408183) (lf 97318524510375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6a3f9c3e50835 0x1b923fac2210456 0x1fd63fa86e1043e 0x1fde17d8301092d) (w 0x1fe60a3814d0931 0x1fee1ce833b0731 0x7e23fec7f50a29 0x1b3433647ff80de)) (q (w 0x16f636685bc9003 0x201609388038c2e 0x19c42f2c6b30bc9 0x20263668616900f) (w 0x49a405c80305ed 0x134047480d81fe 0x2241d68398901f 0x18862d786209023))) (q (q (w 0x171417c85ad0c3d 0x205635986b09027 0x120425348178c36 0x206e36685e09033) (w 0x162a40ec4b30abd 0x158a40fc5b10d96 0x1b2a358c5a90d62 0x1b3430548218d9a)) (q (w 0x20962d586729047 0x20843564827893a 0x20a640e88218b16 0xa422f0c8090bc1) (w 0x68c267482b8532 0x20be012839a905b 0x1b2c418c6cd0d21 0xeb41d9830a9067)))) (q (q (q (w 0xece1ac830a875b 0x171a35bc5ad0d6d 0x3fc09485c78b5e 0x7da41ac58b0dae) (w 0x206c348483782e2 0x87c17c483983ee 0x1b5636a858a9077 0x170a41ec5c50b5a)) (q (w 0x1cb241fc5e70d32 0x32c386484185a6 0x211606182909087 0x1ff2423c0ff0251) (w 0x6dc0fc47fd8966 0x15762ae85149093 0x17ca425c3b70735 0x56412685c90d76))) (q (q (w 0xcf425184cc8be7 0x213e16a82f2909b 0x16342a682d90b01 0x148c1bc851e90a3) (w 0x19b6418866c90a7 0x12cc24d88558a1e 0x95242bc58d09de 0x208c30b425584d6)) (q (w 0x216e25f851e90b3 0x18a242ec3b50a39 0x114418186610d56 0x18a60c384a888a3) (w 0x1d6c3b88791097e 0x4aa330c7990f2a 0x11da42fc2f71006 0x16c435f4861876a))))) (q (q (q (q (w 0x219634c863a90c7 0x18f2433c3c108ed 0x16a4300463d8cca 0x1b0436186188b53) (w 0x4a435c2f710d3 0x1952436c1010206 0x16b430846558d9a 0x21c6361860c90df)) (q (w 0x21bc32e48738b7e 0x1d1e3a3801290df 0x4a43ac6550d7d 0x169431648778e76) (w 0xc2a43cc5d30606 0xc941ca487b875e 0x21ee22a887a90fb 0x1eea368c6d10b15))) (q (q (w 0x179a43fc46508d2 0x3408248818b56 0xea41854105820e 0x1eaa441c789020f) (w 0x11ac3c5488588d6 0x22162368884910f 0x158a2fec6cd0bf9 0x17f430b46b78d6e)) (q (w 0x1812445c2831113 0x1acc32646058b5a 0x1054446c5c10c9b 0x1ab43668648911f) (w 0x22462d485c08c93 0x162c2f386990da5 0x17ae2d785ea8bcf 0x1adc328489383f6)))) (q (q (q (w 0x225632686388d6f 0x1b0244bc187052d 0x16b42e248998d86 0x182435e85ca8b5b) (w 0x1d0c0b345c582b2 0x226e31283028e87 0x16960ac85a50ba5 0xa5a2e9c3e7083d)) (q (w 0x17fa44ec14f02a6 0x17fe14282c710e2 0x195a44fc6cd0c69 0x228e32588a18d86) (w 0x16343cc48a5886a 0x21942e148a78b22 0x1efa455c3891153 0x1802456c7c3097e))) (q (q (w 0xa642b645e58bca 0x22be23587608c03 0xe6c1ca804f011d 0x223e447812a9163) (w 0xdcc22a810500ad 0x22d6236875e9167 0x22de23584670f75 0x83245cc1870959)) (q (w 0xcc402a88bb830e 0x22f6045839b0732 0x162c17b88090d95 0x1cba404c2e50d97) (w 0xf3c3cb48bf85a6 0xb9438d48c18f1a 0x14840f082069187 0x2302462c3b50462)))))) (q (q (q (q (q (w 0x1f4a460c5750ae2 0x11b43dc48c788ce 0x204e409812a9193 0x4a39ac7350025) (w 0x1cfc009489d913a 0x232e1ee841e8e7f 0x13320c7c14f031d 0x2336290851f0682)) (q (w 0x14e6137853904b1 0x4aa467c0ef0e51 0x16ac34b48d1907a 0x23561bc850691a7) (w 0xe6a340c6cd0d01 0x6dc16448d78652 0x87417c48d985ba 0x1a8635986a091b7))) (q (q (w 0xe6c1ce837106cd 0x1b36366869c91bb 0x148c28f83790a09 0x160c43482f491bf) (w 0x238e366869091c3 0x1aba34ec8630d39 0x1abe2b0857f1132 0xbd4431c859058d)) (q (w 0x239e35d859891cb 0x23a60ac80050b92 0x148234fc6c30d3d 0x6dc0fe48eb841e) (w 0x23be14f870a91db 0xb540fc85e105ed 0x12478c589043a 0xcc22ccc59b0b32)))) (q (q (q (w 0x1ac4362459b8676 0x23ce44c86928d63 0x160247ac02d0735 0x151429948f78a86) (w 0xe742cd839891f3 0x23ee42c82f68b37 0x1c2a47ec1db0391 0xa8438c48ff855e)) (q (w 0x21641644901853e 0x240e0db876e90b3 0x184a482c3b10615 0x13b42c245af8b5e) (w 0x241e2a285828c27 0x1212484c2a30e19 0x208c35f448582aa 0x24362d586029217))) (q (q (w 0x18d2487c35d0739 0x16ac30e46359062 0x20c617c86978d2e 0xa02488c2490a69) (w 0x1a12444c2f51112 0x245630789138d32 0x64448bc19f0411 0x19ce48686729233)) (q (w 0x135a341c6c30d05 0xfba486c2c9122a 0x23fc17a49158802 0x24762d782c49237) (w 0x1472255c1690955 0x1aec320491f89da 0xc0c1ea86250c83 0x18c635d86309243))))) (q (q (q (q (w 0x11dc43dc45310f5 0xed4238492388e6 0x1dac10e86f4924b 0x24a60f6821f124f) (w 0x1612493c7f5124d 0x15d43c6492b89de 0x24be1518798925b 0x1e341af85d30025)) (q (w 0x1e32498c73b08ce 0x36443b846706be 0x1e22498c8871262 0x119c3c6493388da) (w 0x24c64988932926b 0x108249bc31d0841 0xc2c1ff8471071a 0xe6a49cc937083e))) (q (q (w 0xbc210493b804e 0x24c449ec02b110e 0xbc013839d1263 0x13bc289493f9266) (w 0x19c635986709283 0x1ace0c781a10521 0x220a4a1c3250739 0x11c2441c789075e)) (q (w 0xf6418e830b08aa 0xf644a2c883072a 0xc7418549478f12 0x252e22a830a9293) (w 0xe54025831d088e 0x114c238494d8732 0x254606c841e929f 0x25364a7894d0026)))) (q (q (q (w 0x111c436814508e5 0x25341db888308a6 0x1e24233878d128e 0x1cec498893f08da) (w 0xb7438f4931910e 0x9242ff886d127f 0x107c3cb80c30056 0x114c223857301d6)) (q (w 0x1dc444381690e76 0xe0444189351262 0x11544a483948bff 0x140a4a3c94f088e) (w 0x1841bf857510a6 0x251c185886d08aa 0xc74233878d129e 0xe641ca808b0112))) (q (q (w 0x6440b0819f0346 0x21f4498873b0326 0xe5a030c8870bfe 0x17fc0308027005e) (w 0xc741ca40619266 0x11b44a2878886ff 0x17fe49a8061110e 0x221c2ff83d91269)) (q (w 0x253c185406180c2 0xc74233878d06aa 0x17fe0308887071a 0x1e620c9c9190325) (w 0x214e2a185450ad2 0x106a2ffc5ff1265 0x24d42ff888707ce 0x184027886d8026))))))) (q (q (q (q (q (q (w 0x1cec43649198e76 0x1e24441839a90db 0xc1c48c85ff08da 0x251e0b2823e928b) (w 0x6342b682090576 0x121c25381a3099e 0x64c20d83db0802 0xd8444183b5076e)) (q (w 0x221c39d83810736 0x15448c85ff1262 0x64e030886d128a 0xd6c18583d90835) (w 0x17fc44384650f1a 0x186030886d128a 0x18603081930f11 0x1820c9c421110d))) (q (q (w 0x6a42664061927a 0x1dc21adc51d0a42 0x17fe14c82a3052a 0x179614185e503ed) (w 0x23aa436c3b50a41 0x58415e491989da 0x107621e841c9263 0x156249ec3ff0615)) (q (w 0x25162b4856f04ea 0x14440fb849309ad 0x16ac34885e30d0a 0x183430785b10b4e) (w 0xb7427782c90c16 0x252a249c1b70b12 0x10fc20f45a788a6 0x17fc21586b08b57)))) (q (q (q (w 0x251442987990b06 0x162438285730f2e 0x64c19e844900c2 0xc2c16e85ab0f16) (w 0x115c38f845308aa 0x64e23384710f1a 0x158a249c7f50925 0x124c3ad45638856)) (q (w 0x8f40b0823a8927 0x8f61ec841e8477 0x119c236878d1106 0x5120c9c193110e) (w 0x11dc00985ab8106 0x2dc21e8397004a 0x1cec1d7831d0836 0x114c18584570326))) (q (q (w 0x11ec3c945b188aa 0x16c449945e38f22 0x21dc016841a8b63 0xe3420d45ff8166) (w 0x1e242ff844708e2 0x64e2d8819308da 0x16c4223835f1265 0x124c3c845ff8326)) (q (w 0xedc1da83250f2a 0x1e4c3c48399073a 0x1c7c2ba846d041a 0x14c08180510096) (w 0x1840c985ff01d6 0x11c4236888280c3 0x18603083d90b62 0x64e24d86730505))))) (q (q (q (q (w 0x132a249c4b10add 0x16c62b4856d035a 0x162428a866d0935 0x18603089348bff) (w 0x221a26cc91309b1 0xebc083406180c2 0x182e1da8394820f 0x4a336c6b3052d)) (q (w 0x239c31246738dfe 0x23a2312c303000a 0x11ca342c243048e 0x4a358c41f07fe) (w 0xf04185415b82b6 0x11dc1bb84728d67 0x1eb423187aa8dff 0x21e40ac473b90fe))) (q (q (w 0x1d84231876290a7 0x13bc227858490f3 0xf9420f487f8b12 0x218e43182f69107) (w 0x221e2b481ad0ad9 0x239e23580cb024d 0x16fa499c4a50909 0x21cc09449358d86)) (q (w 0x252e16a813b058e 0x10cc4a6c8a10d9d 0xd3c31249538b16 0x21cc16443498692) (w 0x255e07788e712ab 0x256614088910255 0x16444adc2e505e9 0x11cc0a183c892bb)))) (q (q (q (w 0x257e184830708e2 0x13524b0c37b0a09 0xcfc01a496389de 0x148a011c1ab0046) (w 0x24d432b41ab897e 0x3fc21b880d067f 0x83c25885228caf 0x1ace1dd86b2926b)) (q (w 0x25961a680f1086d 0x148c28e81e712c1 0x15d42b883f092cf 0x25ae077812692d3) (w 0x4ce36c81330df5 0x8324b6c3250845 0x1fd417c4917922e 0x168c30a863292df))) (q (q (w 0x19424b8c00506a6 0x20f409346058c0a 0x20f641e880c92e7 0x1b3a4bac6cf0b15) (w 0x162c360c6c10d86 0xc0a4bbc57f0d9f 0x10ac380462d8c5a 0x25ee1cf847092f3)) (q (w 0x125a434c8690b09 0x145c2b4485590aa 0x1946332865092fb 0x1b062c586c10b09) (w 0x162c16585af0dad 0x181e311860692ff 0x26062c582810dae 0x260e20d802d083d)))))) (q (q (q (q (q (w 0x26161cc80290729 0xb1a4c3c2990ac1 0xb41ce498985ba 0x1b4e369858a9317) (w 0xed44c2498d8d32 0x26463038284931f 0x264e4c1832f0835 0x26561ca89850661)) (q (w 0x265e017802d0529 0x1d824ccc2b90add 0xac0c7499b883e 0x25fa4cec28f0522) (w 0x10042d8499f81fe 0x268e06b81269343 0x26961bd837908e1 0x162a4d0c9a10615))) (q (q (w 0xabc38048339066 0x26a62598496934f 0xa424d5c1a50529 0x6842b749ad816e) (w 0x12a24d7c4c50952 0x26ce26289b18306 0x129c254802f0659 0x26de19484ae936b)) (q (w 0x20b6253882d095d 0x183630686c312e9 0x12fc2b449b98592 0x26f607f82ca9377) (w 0x41c4dfc3571329 0x68c26549c18616 0x11d40a186e09387 0x10da4e2c39f074e)))) (q (q (q (w 0x18ac18149c781fe 0x12740cc84bc8c57 0x199432e49c9892e 0x199606b82808cbb) (w 0x25e43b388290ed5 0x272e1da835a92f3 0xb1a4e6c9a70eb5 0x263431d460d8c1a)) (q (w 0x10d24c6c3850c77 0xe124a6c58b129a 0xc9420d49cf8626 0x274e25f851c93a3) (w 0x23424eac1690931 0x1c409449d780e2 0x276e14f82f893b3 0x22ae03888ab0251))) (q (q (w 0x962241c1550905 0x53c0c6425982a6 0x121e0aa8486831b 0x71a0e2c1510389) (w 0x5440e441c782a2 0x6460a781908393 0x72a12bc15304ad 0x54c12a41cb82a2)) (q (w 0x14e60a9853884ab 0x6ea47ec15111f9 0x164c40e41bb8292 0xd4e17e8352903b) (w 0x12f225dc48b0975 0x123c2a744bd8916 0x9360a5824c8a9f 0x13e20bbc14702ed))))) (q (q (q (q (w 0xbfc1ea44f9891a 0xf5e17f83d687ab 0x5e20bdc14702f5 0xbec18d4179828e) (w 0x11fe0a6847e8637 0x203223ec14d08f9 0x52c2f9480d88ce 0x257e22e895e8be7)) (q (w 0x22ca4b8c2fd12e1 0xbf41a448b388be 0x22ae23688aa8693 0x20324eec5911011) (w 0x168400249df826e 0x168e2d180048b43 0x122cec59d0009 0x17240ac40058b3e))) (q (q (w 0x17262e581588b3f 0x5622e5c5cd02b1 0x17440ac45cd8b9e 0x9a62fd826882b3) (w 0x162a181c6270605 0x1b0c2dc458b8dae 0x16d634c85b48b73 0x199a2ddc6230b75)) (q (w 0x1aec2ea45cf8d76 0x167635e859c8ba3 0xc0a2e4c6bd0b91 0x1aac00243038d7a) (w 0x172e35585ca800b 0x17322eac68f0d15 0x198c32245cd8d1e 0x168633185a08bf7)))) (q (q (q (w 0x177a311c6630c55 0x18542fc45df8c2a 0x168e30a85a28bf3 0x4a0a7c14f0025) (w 0x554009415f82be 0x5460a8801282ab 0x4a0a9c1530025 0x1d2c009415d82ba)) (q (w 0x189e3a980128c2b 0x4a315c7590025 0x1b7c00946458e9e 0x2e00581668027) (w 0x59a007c00f02cd 0xc0423f40118022 0x11f6180847c82cf 0x11f20b3c48902cd))) (q (q (w 0x68c426447d8912 0x198e2c8884e88ff 0x195a333c46b1345 0x164c3fe465788ce) (w 0xdf61be88b28d17 0x255a347c0071179 0x109431146998262 0xdcc2384425884e)) (q (w 0x1aae1a689ce884f 0x13bc28746bb8ebe 0x1af62b887690966 0x1b0e3b589a10ede) (w 0x183236bc8a10c6d 0x117438d80f505ba 0x25ec35e46df8482 0xe7c1da86ba8e97)))))))) (q (q (q (q (q (q (q (w 0x58426685228d77 0xd6c3a7c50503ce 0x1d2c3b586bb0ea7 0x1b7c369886511a6) (w 0x1da43b1830b0ede 0x1d9c3b088790ae2 0x1d2e07a89888dbf 0x1aec238845d0e36)) (q (w 0x1b4c4ba886510e2 0x1d8443c86df0b62 0x1da43b1830b0ece 0x272a36fc2410ae2) (w 0x21fc2c2876b09da 0x21c441189750d7e 0x1c6c07a82dd058e 0x277a3acc44908ba))) (q (q (w 0x1c0435e869b0b8e 0xe7c1db876b0dc2 0x1dbc3ac8471124a 0x9043b385710ed2) (w 0xa2412a47598186 0x2d43ac856d0ffb 0xc2c36f841f1326 0x15c424185410ec6)) (q (w 0x1d662c8875a8dbf 0x1aec4bc46df8dbe 0x1d8443c86d310ca 0x11c42c687670ec6) (w 0x213e233881e909b 0x12cc277850f0d22 0x21344c989250ed6 0x1dbc238858d073e)))) (q (q (q (w 0x1b7c2a18551080a 0x1da43b1830b0ece 0x1aec36146df8ae2 0x1da4369886511a6) (w 0xc2c1ed87610ae2 0x11c43ac839f0ece 0xf6c43c83ff0ec6 0x1aee2b9830b0dbe)) (q (w 0x1b0e007800b02a5 0x4bc38080ff11cd 0xeec35e876a8dbf 0x1b7c23a86bd873e) (w 0x21c43a5871b08be 0x1b544ba88d30b5a 0x1d8c3b088790da6 0x19c23388d0909b))) (q (q (w 0xea409783590732 0x1bfc06180b50e6a 0x21fe20f89831326 0x22ce16a892705ed) (w 0x1504120887f1099 0x15c43b186bb0906 0x3d438d484d8ece 0x21fe224845f086a)) (q (w 0x234c32e86bd08e2 0xf2c3b786d30daa 0x1d9c3b7884d08ce 0x1d6a35ec7630d76) (w 0x83c3a582dd11f6 0xdec22f85210e36 0x16c409783bb08e2 0x120c2a082410dfe))))) (q (q (q (q (w 0x1af42b887630d76 0x22f64508974909b 0x161247dc34d12a5 0x2264164843909a6) (w 0x185c30c88230caa 0xb7407a875b05ee 0x117c38d8521041e 0xeec238844906f6)) (q (w 0x1aec37f85b1025e 0x21341e585710ed2 0x148221cc7630d7a 0x1d6421c46bd86f6) (w 0x12dc25c88528873 0x1d8431d86aa909b 0xea43af899308ca 0x1afa31dc471073e))) (q (q (w 0x1c6c16e8583109e 0x18ec3b1844908be 0x1da43b186bb0ece 0x18ee21c85430ae2) (w 0x1aae00480b70cd9 0x18ee21c85370c75 0x144a427c81f0c2d 0x30c4cd49539066)) (q (w 0x255e2c4896b11ce 0xb2421b84d30b0d 0x161e43888a11132 0x1bfc09789570e01) (w 0x3d416e85870b7e 0x1da4224845f0e36 0xeec23885890a86 0x1aec2b8858f0ed6)))) (q (q (q (w 0x1d8c21c863b0a6e 0xeec2c7876a8873 0x10e62b984388b0f 0xa0231dc3551329) (w 0x22a409446bb8c0e 0x25e6027836692af 0x1d7a4c4c39b072a 0x79c282499b93a2)) (q (w 0x1b4a4d0c51d0a46 0x1da43b589631226 0x106c186898c9347 0xf7c1ed88789397) (w 0xedc3fa851287bf 0x3442d149cf873e 0x169206ac12b01aa 0x22f421b42e385c6))) (q (q (w 0x1c6c4f1c0f513c3 0x27961a6844908ba 0x3d42c28875086d 0x20b243ac2dd089e) (w 0x18f423c8385061a 0x195a4f3c6d51346 0x16b436f49e98196 0x26ea4f5c7610daa)) (q (w 0xf6c4e549ed8aa2 0x11c4239839f13d6 0xc5418786249397 0xd344f289ca862b) (w 0xc2c2b887690ebe 0x1b02312c5730ec6 0xb744e5c76b09de 0x90430649e58ed2)))))) (q (q (q (q (q (w 0x182c4d0849f0a82 0x11241a389e5076a 0x3d416e83ff080a 0x1d6a4f5c45d0e36) (w 0x1484097820f05ee 0x1dac31083b508ee 0x10dc27684ef0cbe 0xb7407a89eb10ea)) (q (w 0x1da4224845d0e36 0xb5434b82f693d7 0x1d6c3fa89cf13df 0xf6c4e849cf876e) (w 0x273e27789ce93e3 0x249409789f38ed6 0x1da44f5847108e6 0xc2c21c85710c4a))) (q (q (w 0x266a312c5730ec6 0x18941ef887908ca 0xc2c21c85730ec6 0x1896419850e87bf) (w 0x1b02419c44f12c9 0x1b06224845f1186 0x1c6a43cc84f05f1 0x50c23a48c3938a)) (q (w 0x27ae22f83bd1337 0x27d61eb85a30c8d 0x3c008800b0e69 0x12c40b484ac8e6b) (w 0x18f4038838693ef 0x1b843af86d5069a 0x1da41cf83bd0752 0xe9c4ab838693f3)))) (q (q (q (w 0x272c3b4495780e2 0x21c426982c89397 0x1c6c16e89750d82 0x117c38d80f508be) (w 0x1c6c07a844913c2 0x1da41ef875b08be 0x4dc4ab46c18ae2 0xd344f3495781fe)) (q (w 0xe7c1dd83a90ebe 0x15c43b483df0872 0xf7a360c6c108e2 0x259a4f0c57113f2) (w 0xb744e589e7897e 0x272e224845f0e36 0x11c2415c2411055 0x15c436089e11396))) (q (q (w 0x254a1efc3df0872 0x15cc3b146c189de 0x1d8a1efc3df12a7 0xcac21149cb88ce) (w 0xf7c2b989ca93c3 0x1dac4f6876e87bf 0x10e4185858f0b1a 0x279c3b749f987be)) (q (w 0x15c42c7876b0b1a 0xf7c4fc85870872 0xf7c4fc858708e2 0x14bc350863887bf) (w 0x1b418b83888873 0xc5e276852080db 0x10d22c3c2a30ac1 0x1d2e2c1874b0a56))))) (q (q (q (q (w 0x25d435f88711142 0x27e607a82dd103e 0x27ee38d83df0eda 0x27ea295c52b0b05) (w 0x114c3b1845d0892 0x114c3b184670616 0x50438049fb8616 0xb94435858293fb)) (q (w 0x1082435c545089e 0x9c0a749ff8186 0x211612088449403 0x1a32501c5430a5d) (w 0x264a346c4f90c46 0x4c44b94a0587b2 0xd344c64a078196 0xb544d382f4931b))) (q (q (w 0x4bc40f86170eb6 0x27ce49289f2934f 0x27ec4d3c9a708e5 0x13d44294a098ede) (w 0x22642c044f789ee 0x28364e58a089417 0x13bc259847b10a9 0x24944e8876b0ece)) (q (w 0xf6420d830d116a 0x1da4238839f115e 0x1dbc5048a0d0aea 0x27ec18583df0eda) (w 0x283606588d09413 0x107a507c4bf1369 0x113c4fc4a118796 0x1db44af871b1427)))) (q (q (q (w 0x1d8250ac30b07be 0x12fc20089930dbe 0xbd414c856f0ada 0x185c2e3875b05aa) (w 0x11cc097881f0b16 0x285450489fb0616 0x28562a1856c8dbf 0x28662c18a178532)) (q (w 0x1fd450dc2d50d95 0x1d2a50ec12f0eb6 0x1daa3a5c44f01ea 0x145250ec3b7143a) (w 0x287250fc2f90d2e 0x11c423986df124a 0x30c11e46df93f6 0x3bc50389730ec2))) (q (q (w 0x4bc4af871b0e02 0x1d8c4fd830b08e6 0xc4c24b423d8dbe 0x1d9c4c9847b0ec2) (w 0x15b425884bf0802 0x19c417a82990ade 0x4bc40f86d10c2e 0x1da411e875b05aa)) (q (w 0x27ec239875f0aea 0xf7c3b68a090616 0x1da44f986df0ec6 0x4bc36f87630aea) (w 0x8f64fd847308e2 0x4bc2ba89cf0ed1 0x24943b5847108e6 0x27ec11e88b51396))))))) (q (q (q (q (q (q (w 0x3c42278434847b 0x1aae05d86aa8dbf 0x15fa4e7c4b10a39 0x2dc1f849f389de) (w 0x13e24fdc4210836 0x12c448f46898d12 0x281e19184a6923f 0xe1401e80170b45)) (q (w 0xdd41b2403d8712 0x14bc05683d49413 0x36c4f04a1d8a62 0xdb41b584d493c3) (w 0x288e2d2867e9443 0x12a24f9c54513e5 0x125a512c4af067a 0xcac21049cf939e))) (q (q (w 0x28a630b82f8944f 0x28ae11482ad0cc5 0x1042516c44908e5 0x13bc3b44a2f8626) (w 0x1fd43b385131032 0xf0c1a0833b0d16 0xbca345c3df073e 0x152c27b82ad0452)) (q (w 0x13de2c285830a9a 0x13d61d084f50a1d 0x11c41e083bb0479 0x269e4d3876e9033) (w 0x28c6183832313f5 0x25d444c82d50b05 0x1db42a289a70892 0xbe24d3c75b0ede)))) (q (q (q (w 0x1fd44e6862113fa 0x1a2c1e1869b0dc2 0x1dac23b83df0eb6 0x269c1ef876f10ce) (w 0x269e16a82f48d17 0x2736157858b0c42 0x130618284c11341 0x1c024fec0c31421)) (q (w 0x4bc3ad876f139a 0xf2c299468b8d16 0x28460788434939b 0xc2a4f1c34d13c5) (w 0x6ea22cc45b08b2 0x1d8a22dc5cb0bb6 0xbc0c645db8aea 0x962519c4a9094e))) (q (q (w 0x28d614b829504d6 0x105a51bc2990ad5 0xc2a51cc3d301a2 0x130c2534a3b898e) (w 0x281e2618a06947b 0x251251fc0db144d 0x12fc4dd8a41880a 0xc1c26389449487)) (q (w 0x291e27d851c948b 0xbda39ac1a50e69 0x16842ec4a4985aa 0x19f44e44a4b82ee) (w 0x293601580dc8cfb 0x1daa527c065013d 0x294625884c70a1e 0x294e18383411289))))) (q (q (q (q (w 0x18843ad87f51491 0x2514258850f0d36 0x294c11e8309077a 0xe7c2ed876909de) (w 0x2064238812f0ed6 0x16122edc68b08e6 0x1d6c17289dd0a1a 0xb96097881f0d7e)) (q (w 0x1dac17284ef14a1 0x294c4a28a4508ee 0x115c38d84490ed2 0x115411e881f0d22) (w 0x1a2c3b185db08a6 0x14ba172c7630aea 0x15b2286c6d10d42 0x13144cc45db856e))) (q (q (w 0x197443f881893bb 0x1a2c522823d0daa 0x21fe172876d079e 0x294618383090479) (w 0xc3c20b80a70079 0xf6334866b0c46 0x7413e834f1495 0x126c1c280a7032a)) (q (w 0xf423e8313082e 0x143c2bd852f0a66 0x113c38d89c50a2a 0x1d743b284490896) (w 0xf627a83cf0e66 0xf413ec0ff0869 0x194432e86710d42 0x1b5436886910c7a)))) (q (q (q (w 0x25143b584b1103e 0x294434584d110fe 0xf6172876d079e 0x264c197800912d1) (w 0xc3e19e8a51097e 0xef437080ff1155 0x4bc2248471073e 0xdc4213434f8dfe)) (q (w 0x1d6c4f588b2884f 0x207c30b89f90e36 0xc3c37f812f0eda 0xcf411e834f0702) (w 0x10bc4fd830d128a 0x1a2c01e876114a2 0x27bc28a403d85ca 0x132c0b18558861f))) (q (q (w 0x15ee4b7875a869f 0x1cce224844f1185 0x1ccc47d85290afd 0x268c34886bf0a1e) (w 0xb941a6876d103e 0xf43b4876b09de 0x1a2c4a284b1097e 0x27ec3b0473394a2)) (q (w 0x13b44e7830d0626 0x19c434186b309aa 0x11ec36889751346 0x1db421787330ece) (w 0xb9401e8769069a 0xf3c517403d94a2 0x1cce3598a4685cb 0x49a2edc5530bb5)))))) (q (q (q (q (q (w 0x15c401e47658192 0x148c27e873490ff 0x255c37047358a3a 0x11841a681430e02) (w 0x15c423b84710ed2 0x294421783df060a 0x254c01e83df0682 0x21fc3b446e1807a)) (q (w 0x207c35f857f09de 0x1a2c37085690a86 0x15ee097857a8dc3 0x15bc2a987351341) (w 0x1dac35984c70ad2 0xf7c1828a510dc2 0x11c2370c68b007a 0x1cd601e83df0682))) (q (q (w 0x11c423983c30af5 0x15bc14c881f0c2e 0xf7c37084490e6a 0x20643b5868b007a) (w 0x37201ec6e10892 0xb743a5457b800e 0x1b8619284a68d17 0x17ba39ac5570ad9)) (q (w 0x10822f7c22d0b92 0xc2a3a5c327105e 0x18c41a9476b8802 0x12fc0c746319136) (w 0xc744fd48198992 0x3644b6482f860e 0x89411485a490ff 0x9e613c85609167)))) (q (q (q (w 0x17ca461c0d70255 0x171c406495384ba 0x25be19e839492af 0x25424d1c3610731) (w 0xeac482495187d2 0x15b41448540920b 0xa261ed8551083e 0xc2c1d884c71341)) (q (w 0xdfe1d8837e938b 0x9524dfc305137d 0x107c2b68541016a 0xf6c2a88289139f) (w 0x27ae0d285228513 0xc9443e89790735 0x27be06b880c92f3 0x27e6182831d1311))) (q (q (w 0x1d3e1ad83750e9d 0xcf44d04a2f932a 0xc142b985711312 0xdcc49e4a478762) (w 0x208641085649497 0x125c52ac4b11341 0xe6c1cc830d06aa 0xe4e1c9844686ab)) (q (w 0x222616a82491111 0x26da52bc1b909b5 0xca425649b78316 0x2dc4e84a598316) (w 0x28f252dc3250842 0xc841cd4a3d863e 0x29761e784128643 0x145252fc3cf0821))))) (q (q (q (q (w 0x28343b04a618966 0x298e0838476941b 0x299601e875f14a2 0xfa420d4a678286) (w 0x41c2384a69863a 0xf43af8a5114d7 0x10cc451841694db 0xc744f487609147)) (q (w 0x41c1cc839b068e 0x8f401e875f14a2 0x1d2c45849e98e02 0x27a40338a0d063a) (w 0x1d8c532812f0e02 0x112422f8457047a 0x1d7c528810714da 0x1d8a4f4ca67007a))) (q (q (w 0x1d8e4f4871b1426 0xe52437c86f0591 0x30c4684a0d8882 0xe6c1ca841d00ce) (w 0x1d7c5288107063a 0x115411e812f007a 0x1c6c2ba89e4883b 0x41c238844913d2)) (q (w 0x1d8c01e875f14a2 0x279618f8a0c8e37 0x157a509c5271489 0x205424b852f081a) (w 0x11ec36886710d42 0x13044b387670962 0x1dbc2a285750ed2 0x1c6c20e87611426)))) (q (q (q (w 0x11dc2388455047a 0x1d7c52881070ec6 0x1184238423d807a 0xf43af8a51020e) (w 0x1db41ef830513d2 0x8f43b68573047a 0x8f6202830a807b 0x256201ec7590079)) (q (w 0x12fc25343df8192 0xac05b814e881b 0x1c6e1938420883b 0x8223acc2af0f09) (w 0x1a5c4a0475f8362 0x1d9e04583988ec7 0x1da607b80fb0b45 0x1dbe15382e105e9))) (q (q (w 0xb8417a82650b05 0x84410b859e93d3 0x299e42c8a4894cb 0x11741854a6d85aa) (w 0x29c62388a6f88be 0x29ce16782a505e9 0x29d6108821702b1 0x1c0a042c0850415)) (q (w 0x8dc1044a778196 0x29ee118820894f3 0x83253ec08b0739 0x229253fc9170322) (w 0x17ca452ca5f079e 0x23f41064a81815a 0x72410348fd8416 0x223e065888e9507))))))))) (q (q (q (q (q (q (q (q (w 0x642542c17f0951 0x5fc1034a878346 0x3c4233812882ff 0x2a2e0b4820c9513) (w 0xb7446c890b1255 0xc9c04383969217 0x29065208568864f 0xd3e4a2834f0b61)) (q (w 0x144a471c8e30a1d 0x10742104a8d89da 0x15d42434a8f8836 0x2a4e12482809523) (w 0xbe254ac51b0411 0x2d40a9488b9116 0x2a660e888e8952f 0x1d8e11587631491))) (q (q (w 0xa5254dc365088d 0x53c1064a9d830e 0x5945274a9f82a2 0x2a860f0851e949f) (w 0xe64192805514fd 0xa7c4454aa38736 0x12bc0d1818c9117 0x4fc17b418d894e)) (q (w 0xcac2574aa585a6 0x2aa619284ae954f 0x58c0d082590521 0x23a2555ca35031e) (w 0x14ba0b6c17302da 0xc741a7417388f6 0x15c424284ea955b 0x15bc2588498955f)))) (q (q (q (w 0x17ac0fb4ab19002 0x2ad6124827e9567 0x10824edc21f13b5 0x17840fb4ab7864a) (w 0x2ae61a384da8bc3 0x108255dc3250959 0x285c2994abd867a 0x9c51a45338502)) (q (w 0x1340e54a179556 0x9c01484ae957f 0x2b0e0db88f09583 0x12ba562c21d1491) (w 0xcf41cd4ac7890e 0x12a21d8c3b11342 0xb641624ac9897e 0x11740834acb8486))) (q (q (w 0x13941b34acd88ee 0x2b46215870c959f 0xcc2569c37306cd 0x13bc2c04ad5867a) (w 0x3cc05f810a95af 0x3ce23d8530817f 0x1ba256cc4c70a39 0xf256dc07d00de)) (q (w 0xc4c1c44add916a 0x2b861d3851495bf 0x23422f3c5e703f9 0x3bc3914ae380fa) (w 0x2b9e077872c95cb 0x143a574c0d712b1 0x24742c54aeb8b1e 0x1e22576c2d5123b))))) (q (q (q (q (w 0x53c1034aef80fa 0x2bc6007800b02a2 0x824103804b1401 0x2bc60088af09403) (w 0x21da579c3ff07e1 0x2bd6005800f0022 0xcb257bc34d0f19 0x1204257432d944a)) (q (w 0x1e44189878a95f3 0x2bf624084a895f7 0x2bfe0d281a1040d 0xfb2580c3ff07d9) (w 0x6fc47e43ed8842 0xd3443a4b03841a 0x2c16224847090eb 0xa5a583c6b30a45))) (q (q (w 0x19ac0b34b0984d6 0xd341c2466b8b4a 0x6940d0820a9617 0x2c3e0c28296961b) (w 0xc2a588c1850419 0x15143e84b1387ba 0x11cc37f8460962b 0xc141838460962f)) (q (w 0x107c4c180dc9633 0x2b040c4820a9637 0xef41e1830a963b 0x94015820a877b) (w 0xc1c4e1856e8057 0xa3a4e1c56d0ab2 0x1340e44b1f83fe 0x6840b08aff0416)))) (q (q (q (w 0x12cc2884b21834a 0x1302592c21f1647 0x106a260c3070d66 0x19c1044b27893e) (w 0x2cae35984709653 0x6dc4ba868309ad 0x2cbe11b8144965b 0xc2a598c34d086d)) (q (w 0x23454b43c5878a 0x82c14782950116 0x11cc2028b169667 0x27ec004832e966b) (w 0x13bc3124b3787e2 0x55c12646258b1e 0x16842ec85f702f6 0xb1416480190156))) (q (q (w 0x206c41181f703f2 0x55e0db82f30c2e 0x208c0fc80390591 0xbcc0ab86171036) (w 0x6dc26b4039836e 0x17de1ae839882af 0x2ce61db80890731 0xba6174816505d5)) (q (w 0x265419883731311 0x11ec41386d285d7 0x228e1e788a2904f 0x2cee003802f151d) (w 0x106a59ec341099d 0x2a542654b3f887e 0x9bc1474a958682 0x2d0e34e85809683)))))) (q (q (q (q (q (w 0x2d1620d833d1325 0x9625a3c04d040d 0x2d2614a828f016a 0x82a551c08b1545) (w 0xf1c56d4b47968e 0x68c1054b4b876a 0x2a541cd4b4d8352 0xc141d84a9595aa)) (q (w 0xc141b387fa8763 0x2d4626488de969f 0x15ba3b2c1310ec9 0x18ca5a9c41b067a) (w 0x1f43ba45df8bbe 0x29de53b87768c67 0x271a524c5911491 0x163c4a049c788ce))) (q (q (w 0x1b0e00886c29283 0x24aa483c58d120d 0x118c52e492b8b1e 0x2d560df8a7a94bb) (w 0x2592587c0db161d 0x119c36f496588ca 0x276623689d88dbf 0x211a419c4651065)) (q (w 0x11941724b5788ce 0x28e62358a3885cb 0x230a3b7c58d0edd 0x164c59248c388d6) (w 0x18c617e8630964b 0x242a551c0071545 0x165c3b1490b8b1e 0x2d460b08b508ec7)))) (q (q (q (w 0x18ea414c5931051 0x1634435463b860a 0x23862c888e090d7 0x27a2187c58f061d) (w 0x51c0b649e98b22 0x2136245884c82db 0x352447c46b111d 0x2407140d588d6)) (q (w 0x163c27a40e181c2 0x13d62318a5e81c7 0x29b24f9c59313e5 0x16445624a5f8b22) (w 0x276e2cb89da94db 0x229247dc46511f5 0x164450d48a588c6 0x2b162c88aec9437))) (q (q (w 0x2a52231c4631145 0x16cc03f48a3922e 0x61451a4005800a 0x16ce1ae8b3880ff) (w 0x13d627a85450d6d 0x2a1a35bc47b0931 0x5da54ac02f0946 0x7840e44177803e)) (q (w 0xe52576c207168e 0xc142824b5995aa 0x2d760b4820a96b7 0x63a5afc4e90411) (w 0x2d865a482590012 0x2b025b1c32f0841 0x5f44664b658a7a 0x9414a4b67830e))))) (q (q (q (q (w 0x13365ad84cc96d3 0x5725adc5730f19 0x9441298af5037a 0xcc65a7833096d7) (w 0x121a500c0511401 0x28942674b6d89ce 0xc3445c44cf8952 0x18241594b6f8962)) (q (w 0xf2423842b38b92 0x1826183830907fe 0x118225dca230975 0x12fc2b54a238aea) (w 0x2dce127828e96e3 0x12ba5bac011153d 0x234c546432d865a 0x2dde1a6843a951b))) (q (q (w 0x136a5bcc5450f89 0x15542a04b7b869a 0x2df62a185408aab 0x82c5a380250121) (w 0xd61a1803496ff 0x24921a1c089013d 0x37a5c0c3950882 0x18c0f54b83805a)) (q (w 0x107c17540638a02 0x440aa41eb88e2 0x133a280c00b001e 0x440a74b85830e) (w 0x2e262008558970f 0xd3a5c5c5450fd9 0xd044b74b8d880a 0x12cc2b0496f8996)))) (q (q (q (w 0x2e461f28982971f 0x2972479c8f31281 0x9c5b44b938856 0x133626688de96d3) (w 0xa3a5cac0d90521 0x1541cc4b97830e 0x1b3c4834b99809a 0xed429146cf8b1a)) (q (w 0x2d0e5a185309737 0x2e7615b82b90a01 0x114c22a89e50615 0x2e7e293857693cb) (w 0x1c225d0c4670e19 0x1c441a4ba388da 0x440058150906b 0x201e40381fa974b))) (q (q (w 0x2d5c5d3c0ef0e4d 0x12fc5194ba98252 0x14c435085c09467 0x2e9e07f8ba69757) (w 0x260a5d6c34d0cad 0x324385493d927a 0x5c40c94baf81ae 0x2ec60db877e8327)) (q (w 0x1c45d9c46d0711 0x29de5d78a76976b 0x1bc0fc883f16ad 0x2ace559858a907f) (w 0x1fca5dbc3b90a45 0x163c3694bb9867a 0x7dc01d8a989777 0x3bc3b24bbd83f6))))))) (q (q (q (q (q (q (w 0x87c4188b248ecb 0x2efe10f82f69063 0x2f0614f813905e9 0x3400382b701b9) (w 0x87403788129787 0x153c2fc86a8978b 0x1e522fcc261049a 0x1f7a494c9290fea)) (q (w 0x7ec424877f02e2 0x2f263318792978f 0x21a6331859110d1 0x2f2e2cb85950fdd) (w 0x21e25e6c4ef02ad 0x59449848798542 0x21be43784369263 0x2f3e07f806f0251))) (q (q (w 0x83c0978a490f15 0x182c19e852308ee 0x22dc2de884697a3 0x115c5e887bb0c2e) (w 0x11dc097839900ce 0xcf459589a11446 0x211e359860b0616 0xb8a41fc1b7107d)) (q (w 0x22cc35442e185c2 0x2d22171c2650a9e 0x19a40b3454f8a4e 0x15142a6866a8d53) (w 0x740bc454d8b02 0x12a45a684ce8cd7 0x2f4609c870a9447 0x10c621883f71241)))) (q (q (q (w 0x2ae2490c08711ad 0x5dc24c4ab98362 0x8220bbc4b31352 0x17440bb4bd38386) (w 0x7220bbc59f1002 0x244c26b49319262 0x2f5e045820897ab 0x23f2505ca0b0c31)) (q (w 0x6141054bd9811a 0x2f761af841c97b7 0x2f7e041835f0731 0x2f8630b8bc10e15) (w 0x263a5f1c0fb0b31 0x172c344435d86ba 0x1ddc40f8be08d13 0xbda5f2c2d50b22))) (q (q (w 0x237a48cc5851232 0x2eea5f3c85b03c2 0x14825f4c4ef17aa 0x2fb63758beb878e) (w 0x2fbe11a82310e85 0xed44ca8307108d 0x2a4c09082c6908f 0x11cc22e83bc8243)) (q (w 0x4ec3b14bf188ee 0x2fce1cf83b70dd6 0x17342a3864307a9 0x3dc07f85310a6a) (w 0x2b14306869f036a 0x2fd616a859112ea 0x249431d84531389 0x46417a49c5876a))))) (q (q (q (q (w 0x207c30689810c2e 0x2fde22489248233 0x4825fccb7911c2 0x2f8412485fd1046) (w 0x1e2c16a85910232 0x23bc3bb87c50492 0x15cc45b8be48233 0x15d43dd41218f16)) (q (w 0x1ddc09081188bfb 0x8ac57041198f16 0x1dde0b482848243 0x23be2c284d3086d) (w 0x1d7a5f0c9ed0d65 0x1d7e09482c900ce 0x18ea5f2c0670415 0x16bc3af4bfb8752))) (q (q (w 0x2ffe2c58bfd8b8e 0x22da600c0d30b31 0x15cc3dd4c038ae6 0x208c3af4c0581fe) (w 0x17442cf475f8b7a 0x27362a189cc980f 0x1832604c4c7160d 0x164c5c74c0b8492)) (q (w 0x3036456856e971f 0x23da607c21f1435 0xce425e48f789da 0xe6225ec499093a) (w 0xdec1854c1186ae 0x7f408f82849827 0x1f0c4568bb6982b 0x2f8e07b8be2976f)))) (q (q (q (w 0x5bc0b58c178b3e 0xb145658c1505b6 0x16bc30385eb12fe 0x21b43e1416f8b16) (w 0x300216dc4ed09de 0x115c239486d819e 0x30062ba88b69597 0x168248ec1b71239)) (q (w 0x11d260ac07900ea 0xf1c4cd4475878e 0x226447782c89833 0x185c30c88230caa) (w 0x197c1a689c69837 0x3fc2b88bfd0f82 0xadc15c8742983b 0x17c4036822c8e87))) (q (q (w 0x13cc0ac85cb0b42 0x1f0a036c58513d2 0x13fc51d45cb981e 0xf1227fc5210a46) (w 0x14921dfc4ff077e 0x254a1e2c56b11ee 0x2ae16482c50156 0x15ae5ff80ff0bf9)) (q (w 0xa3c5a3802b152d 0x2fd22f8c187153a 0x23de16185810a92 0x208c4068845058d) (w 0x3fc17b86170b7a 0x254e23d8534908b 0x26c251dcb471505 0x5a424d49b1835a)))))) (q (q (q (q (q (w 0xab441180aa9507 0x6dc17b80390c2e 0x23fe47f8bf88073 0x164440f86171235) (w 0xa3a5fac78b05aa 0x1f1a136c26d04e2 0xa642f84bf597ea 0x164452482f5041e)) (q (w 0x10bc45b4bf985aa 0x28ba2fecbf50bfa 0x15cc39d83b5148e 0x125c19b855e8e77) (w 0x2884279884d0862 0x16041fb80ad048a 0x20540b980f3120e 0x200434086cd1132))) (q (q (w 0x11ec30b86190c36 0x1f145bc891b0863 0x1d043de879d0e76 0x1f1c3c582d50b22) (w 0x17f43e087bf17ea 0x1afc11281768c37 0x16043b78a491456 0x1f145bc847b0862)) (q (w 0x1f0c27788b70ae6 0x1efc2fe87c10c36 0x9dc3a087bd0f3a 0x1f1c3c582d50b22) (w 0x22120bbcbf50232 0x112427787c3124a 0x1f145bc89070b02 0x30043e088b70ae6)))) (q (q (q (w 0x5dc5fc86191132 0x164408c876117ea 0x5de3e3878b05aa 0xe4107821d17d9) (w 0x1ef43ce84ed09e6 0x164408c82770e82 0x55a01cc78b05aa 0x84448986bf0a9a)) (q (w 0x297c3078823042e 0x6dc16a85910592 0x2c9201cc039180a 0x87c2778a490d2e) (w 0x1e2c3df873b0f86 0x1f045fa81770f8e 0x115c4cd44318ae2 0x1d043de80388a9b))) (q (q (w 0x297a01cc5270f16 0xe43e1821f180a 0x1f040db84310922 0x5dc3e3878b0ae2) (w 0x1e2c16a88fe8073 0x1f1c5fa8039110a 0x13bc5058a488863 0x1f0421887c3043e)) (q (w 0x5dc01c8b790bfa 0x1e2c16a85910f8e 0x148426f88468073 0x15aa0bbc3b5137e) (w 0x286c10782d50b22 0x2d5a218cc010f16 0x171c3d584df80fa 0x83c2c587bb02ee))))) (q (q (q (q (w 0x1e2c2c88a1b0aea 0x25a0bbc4310ec2 0x1bac34680730062 0xf1c10787ab0b02) (w 0x249444c85b5073e 0x186430e89d30a3e 0x13f4224844b089a 0x238417a870b039a)) (q (w 0x15bc2a182990e86 0x15d425f87bb0ad2 0x1ef43ce850902ee 0xe43c582d50b22) (w 0x10c43b084d10232 0xedc0a184768063 0x1f437587ab012f 0x5de07f8129179e))) (q (q (w 0x10c43b080310b95 0x1f0a018cc010f16 0xadc2c08bef09de 0x83c05388450bf2) (w 0x2264225880d058e 0x306c2de88230ebe 0x164413b86170c32 0x3fc08c855b05aa)) (q (w 0xb6c50a8580839b 0x10c612e8a8085b7 0x15ae16482c7036a 0x1dc03d80a913e9) (w 0x18442d68b57101a 0x307421d844b0ad6 0x197c16d87ab069a 0x66c3af8bfd0d7e)))) (q (q (q (w 0x292417a820f0532 0x1ef43ce80ff039a 0xb542c882770e82 0xc43e080390f16) (w 0xc42bb85270232 0x113c30941cd8f76 0x5dc1e387250a42 0x16b435f87c30dd6)) (q (w 0x208c107821f043a 0x3fc1648a5f0c22 0x1d840db82d50b22 0x1f043c587bb039a) (w 0x164442741778062 0x27522b5c78b039b 0x14841e28aed0962 0x1c41888388878b))) (q (q (w 0xfd43758a2108a2 0xe7c35983c700da 0x1ef43ce8509078a 0xa6410780390e82) (w 0x292416a82f50336 0x25d434186d50c7a 0x2fe43df86d10ce2 0xc43e081190ec2)) (q (w 0x2fa2036c78b0b22 0x1b43e184ef11ee 0x207c35f82db0f56 0xa640cd87bf08f6) (w 0x292417a8bf9041e 0x3dc07d80ef0ad6 0xb542c887410f7a 0xc43e080390f16)))))))) (q (q (q (q (q (q (q (w 0x1d842b987c5085e 0x2ffa036c11902ee 0x207c30b8a49041e 0x1e2c16a859100da) (w 0x13b4596406d8ec2 0xf1c606852108f6 0x87c37582990f86 0x292453682f5041e)) (q (w 0xb542c887c5039a 0xc43e080390f16 0x1b60bb806d0ae6 0x5de4958bf31609) (w 0x1f0416a89c50f86 0x18a40bb88ac839b 0x186444c81cd0922 0x121c3e0878b05aa))) (q (q (w 0x2ac20bbc1190ae6 0x2ccc23d86bf02d2 0x83c14c87bf039a 0x5dc52482f517f2) (w 0x221445b85730f8a 0x1f043c582d50b22 0x46401c806d0062 0xb6e4a784fe82ef)) (q (w 0x83c10f8bb70dd5 0x48c248884911e2 0x208c44c82c9039a 0xb5430b86191036) (w 0x22143e081b7116e 0x12445fd85048247 0xf1c5db852105b6 0x83c10f86eb0f86)))) (q (q (q (w 0x22140918a4914da 0x1b40bb8761116e 0xc63c580390062 0x2d2201ccc1514e9) (w 0x2f443c5406d82fa 0x1acc23b40318062 0x1cba0bbc45d0247 0xbfc20b41cd8a8a)) (q (w 0x82c01e42db85f6 0x83c033816903e6 0xc46023811483e7 0x167a1e2c06f10bd) (w 0x78c42d456b8536 0x23410641e983d2 0x172e2d487768b6b 0x17021e2c21d0789))) (q (q (w 0xf3c36f45cb8b96 0x24043ac87028bf3 0x240449787048bfb 0x184e03e812a8c1f) (w 0x5f4105461b8196 0x87c365468d8466 0x1b7e0078ba48d2f 0xc6a385c36b12e1)) (q (w 0xa84371431b8c5e 0x138c504462f8df2 0x53c14744e380aa 0x1e2403986e48e4b) (w 0x1d0622481148e77 0x1d0e39680f10f9d 0x126a3acc5c71511 0x2d223afc171100e))))) (q (q (q (q (w 0x7c45ab47618306 0x1b5450d89b90b5a 0x15ba3bbc0ff05aa 0x35c3bc47bd897e) (w 0x87441f47bb8f76 0x54e0a987248f8f 0x21e2392c9030fd5 0x5ea403c595043e)) (q (w 0x1dda2e8ca650ba2 0x165c34b47778b22 0x206e189849c8d2f 0x1ed241fc03b0b41) (w 0x1ee2423c7b309de 0x214a426c7750542 0x214e3a887d90f4a 0x267a15ac5c50569))) (q (q (w 0x26f22e2c241036e 0x76c36f485f836e 0x23c60b886b6915b 0x23623acc7590cbd) (w 0x1f9a47bc73101de 0x1d6441948ff836e 0x20ce07786da8eb3 0x1f82481cae512e5)) (q (w 0x2b94473491b8626 0x32c389492f8e12 0x4a419f8b30929f 0x240e571890292e3) (w 0x266e52e888d1019 0x267e1458419095d 0x27a4dec0eb0229 0x3fc376405b80b6)))) (q (q (q (w 0x27e095812700de 0x26fe06c80db02a9 0x111a47bc8f70fd5 0x207439449d58206) (w 0x2f7443e49f5839a 0x20b459e89d11462 0x20b626783250dc2 0x1aac51a802f1555)) (q (w 0x58c3b04a098842 0x274420089fa8ec3 0x2c5c34a0b864a 0x3fc3d64a15801e) (w 0x28be3b4862c9457 0x2d22523c5730e19 0xbc0c749c39386 0x26765b0899c94db))) (q (q (w 0x3ca540c4b30c49 0x2ac63f687e71716 0x1f8c3ef854515ad 0x20343934ad78fc2) (w 0x6a42544b0592d6 0x24ac3e741838306 0xd60d78034965b 0x2b7a0d7c1ed1251)) (q (w 0x1194585492988d2 0x4862cb812095bf 0x2c8a41dc5971075 0x122c25d45938b26) (w 0x2ba62358ae88977 0x3022344c48d0d11 0x11a430d4b0b860e 0xf1609d83c488d3)))))) (q (q (q (q (q (w 0x20c230dc13b1789 0x52c34248318b2e 0x2b8e2368ae28d0b 0x13da1aac5f706a9) (w 0x119459844f78b2e 0x21a616a88689647 0x21e227ac58d09e9 0x163c36045958b2a)) (q (w 0xefe11c83be8d83 0x1712232c4651069 0x2ac43f045c588ce 0x78436f48358fde) (w 0x1be421586d890f3 0x2cc6065896a9563 0x1bca5b0c2dd0d31 0x2de60db88ff0442))) (q (q (w 0x1c325c3c4530d65 0x1b6a5d2c6ed026e 0x4c43964bb7826e 0x4cc0988bb6978b) (w 0x2ede1e384768267 0x239a5e7c3a71251 0xb7456b4bd181de 0x2f7605a80de95af)) (q (w 0x732266c4cd1199 0x2c542c28581089e 0x14f41474b158b02 0x2cc43944bed830e) (w 0x18b23dfc7bf0e22 0x2f1438a454b8a96 0x2f162d68ba89663 0x237c26681a31475)))) (q (q (q (w 0xac5b2829697df 0x2d0a5b2c1870416 0x27fa5a1c54508f6 0x2b5c39449ff861a) (w 0x2abc100839895af 0x158407489de8403 0x73437d87270db6 0xf6c4c941cd93ea)) (q (w 0x1b60b1806c93bf 0x2aa455b81a31059 0x3bc16341a38dc2 0xef2416c2dd0dc3) (w 0x2cec14b46b18d62 0x1154260830a93eb 0x2fd62ba8bf388a6 0x17cc2eb800302f5))) (q (q (w 0x55a001c14b0b92 0x6540018489091a 0xb240fe81d504be 0xe0db884910be) (w 0x93427c85d50be9 0x160c0d9836f04ce 0x43408580bf0b0a 0xb74416844f0592)) (q (w 0xa05fc72b0e26 0x170c43886831102 0x107a001c0ff0b7e 0xfa443f410d87b6) (w 0x7560b486b68367 0xe03e800309bd 0x9361cc80550411 0x2f4a12fc17d168d))))) (q (q (q (q (w 0x32c38a42678102 0x13e606c85d286df 0x2abc1cc81e711a9 0x70c1b0808b0412) (w 0xa5c05d8a348b93 0x17562f082f68ba7 0x1eb22ebc2af0e2d 0x20c4d145e1907a)) (q (w 0x56c0af82bc8be7 0x2ddc3c4415b82a6 0x20fa2fac7930f1a 0x2b7a41fc159002e) (w 0x213c46d46d78dae 0xfc41838b62909f 0x52c0a6853490bf 0x23560408a7890ff))) (q (q (w 0x254a46dc2af0e19 0x209c3c94953879e 0x107a4d1c7910f2e 0x8d412f485f90be) (w 0xc141ba835a84bf 0x26b21bac989072a 0x1aac55549ad8176 0x2bee57d878896c7)) (q (w 0xd8a5bbc9050729 0xee42f94363871e 0x2f4e1dc8bde8be7 0x184417a882b058d) (w 0x9447e461f8c3e 0x1c2b98575146a 0xba4031482b8012 0xba62c4886280c7)))) (q (q (q (w 0xc23e0c46b0f81 0x11b43d6486388d6 0x36c38d4bdf88ce 0x2f660c28bd897f3) (w 0x260a5fdc46d0f61 0x1c22504c0db1412 0x1fc5044bfd8272 0x15cc43180db0012)) (q (w 0x2ffe23687b49413 0x1fa600ca1f00c1 0xf94563407f8012 0x28240c589e10656) (w 0xb5417449e190c6 0x27862ba89e085d3 0x119c3e54a09916e 0x2f7c5fc8a08958f))) (q (q (w 0x11b439f49e193c2 0x301623387469413 0xe52604c4670f9d 0x13c1cd4c0d820e) (w 0x87c5d382e89837 0xf6c20c8c0c85d3 0x12cc1578a1e981b 0x106460d8c0c943f)) (q (w 0xba61748060981b 0x303260eca710289 0x2f7a606c3db020e 0xba44e54c1f8b56) (w 0x1504120828d041a 0x307c1be8461080a 0x11dc18e812f14e2 0x30345cc841b08e2))))))) (q (q (q (q (q (q (w 0x2f7c4f080d9180a 0x1556128855485d3 0x16c250fc589143d 0x6f436f4c1f8aa2) (w 0x1fd45a3820902fa 0x4bc0308a1f041e 0x83c5a387f49843 0x15041468061143e)) (q (w 0x11cc22e84050266 0x155460f88c71842 0xebc083841b0722 0x3034174839f076e) (w 0x30245d085710906 0x3645638bdf180a 0xa362b988b713c2 0x1d9a086c10d020d))) (q (q (w 0x14fc185866d06b2 0x2544602841f07b6 0xa3449b89e1021a 0x15cc5ef8573116e) (w 0xba62778830851b 0x56a2aac46b0f85 0x2c4c20f415b93c2 0xf2c20d466d926e)) (q (w 0x1b344d48173061a 0x1d9e23d86bf1002 0x1f32418c4670fa1 0x119c3764b1388ce) (w 0x1d9e3b389f2981b 0x1eca610c46d0f6d 0xf2c0b94c2388da 0x309e502834e984b)))) (q (q (q (w 0x5ca3b3c5450ecd 0x1a762c4857f0d3a 0x1b1c4698b2500c1 0x106a363c5890afe) (w 0x8245284b25984a 0x16bc46c8a50984b 0x11ec34d820d0e5e 0x215c42a850f02d2)) (q (w 0x215e259858909de 0x162410782211849 0x4940378a50984b 0x1a6c0b485c7041a) (w 0x1bcc61285150bfe 0x15d42c484b310ae 0x10b4158885290af 0x158412e81d309e2))) (q (q (w 0x20b416485810abe 0x20042d788990d5a 0x162424b86770cde 0x190c50e41d385ba) (w 0x1afc0da85cd0d9a 0x2d0c2c0890d048a 0x9a2216c47b0b12 0x9140608a1d0d9a)) (q (w 0x226c42986410552 0x12dc21684f309e2 0xb7423d81d30972 0x1c543f38b8b0fda) (w 0x1cb43a887a50fb2 0x56c081805110ae 0xe341c8844701d6 0x107c20d80c3061a))))) (q (q (q (q (w 0x10bc14683f507b2 0x218c27c840b0aea 0x4bc23883b7073e 0x306238810708e6) (w 0x114c21f89490835 0x1d8c3cc415b88aa 0x4bc3f787eb0df2 0x11cc060839f076e)) (q (w 0x218c2ba815b08e2 0x2b5c61288f28183 0x111c1c8810300a2 0x41c37883d90836) (w 0x1624238839f076e 0xd7c3f085750fbe 0x3043f2861502b6 0x218c14689e109f2))) (q (q (w 0xc343668b248183 0xe7c28788550d22 0x1d9c277844908e2 0x2324259847b0a8a) (w 0x2fec5ff8c231842 0xa342c488630182 0x1d8c00940c18aea 0x51408186450c4e)) (q (w 0x106c1c6844700c2 0xedc083812f07b2 0x11c427c8923073e 0x56e2ba89e110c6) (w 0x74e0838b591289 0x11040e98aad0835 0x27840ad8453087e 0x2d120adc0c1051a)))) (q (q (q (w 0x251423881d3887e 0x2214613830714a6 0x30614680c102b6 0x1a544ce8815130d) (w 0x141c287816502c2 0xe744078aaf09da 0x16242bb83610b92 0xe7c56384b313c2)) (q (w 0x302423883a9076e 0x304418854517be 0x238c0b9415b851a 0x2aaa0b0c58909de) (w 0x2c4c2e4815b0832 0xf2c1ee8c0502c2 0xe7c56384b3116e 0x2f7c6048471020e))) (q (q (w 0x304418854513c2 0x884606415b851a 0x287c03041619812 0x15dc2e489cb02c2) (w 0x11c41db839f158e 0x3014239812f17be 0x107c5d089e101b2 0x22dc1468c0902b6)) (q (w 0x814557415b8182 0x36435589a50ba6 0xffc4b483990616 0x13b436342059496) (w 0xd842e48aaf1396 0x107c06c8c051732 0x1d9c5898545040a 0x20bc4f0815b0892)))))) (q (q (q (q (q (w 0x2b1c5ef8c091062 0x9a614680c1116e 0x205448382dd0399 0x1a4c34a85c71132) (w 0x272c0b085150d36 0x107c06c8c050b92 0xedc08383ff08ba 0x1d9c5898269073e)) (q (w 0x1624259815b0892 0x2f7c4188c09158e 0x2784060828d116e 0x7365468aae82b7) (w 0x3c41d81c10c3a 0xae44e580610fea 0x15dc4e185c90532 0xe7c2ab8c090b12))) (q (q (w 0xe34239812f076e 0x301420284710836 0xd3c200841f01b2 0xa345ef882f0b62) (w 0x30445b815b118e 0x2b545c040c193c2 0x22dc31d85751342 0x56e06083b513c2)) (q (w 0xc741ad837b0ea5 0x26c40741c186ea 0xdfc18542698a42 0x249422a84530882) (w 0x512146c15b0182 0x8e402d42a9822a 0x301402dc083001e 0x36401182b7028a)))) (q (q (q (w 0xffc202841f0ada 0x1324430898908c2 0x24944b384c714e2 0x51211cc3b513c2) (w 0xe64290809b8136 0x29c411c8427134a 0xed40e08967098e 0x2494430828d02b6)) (q (w 0x17cc0a242398182 0x107c06c8c0506eb 0x15c44178a71040a 0xa3443089250472) (w 0x3041da89e102b6 0x492102c88502b7 0x1c8c57288d910e6 0x2d144b3412588da))) (q (q (w 0x2f7c2388575087e 0x8e6102815b0182 0x56c5ef8a050d65 0x30411c83c1040a) (w 0x22dc4f284708183 0x2aa20adc0c1110a 0xc9452d8a8f02aa 0x8e61cd804f040b)) (q (w 0x3044f0887d064a 0xc8c59f428d82b6 0x10b622a84530616 0x2f7c0ad80c108e2) (w 0x2d2c092415b851a 0x4bc0c38125916a 0x11cc2ba8c230186 0xc2c1ec841f08a6))))) (q (q (q (q (w 0x22141dd8bdf0782 0xa360ad83b50182 0x12a428d8b470249 0x4bc27c8a09051a) (w 0x107c061845308e6 0xeec1e0830b07b2 0x121c611888513c2 0xed45ef80c10aea)) (q (w 0x11b4374412582b6 0x22d45a58ac2851b 0x111c02780551176 0x15d40818c2300c2) (w 0x28241ec80c1024a 0x2214239812f09f2 0xeec1e0830b08a6 0xf1c1468bdf13c2))) (q (q (w 0x2f7c2b9815b076a 0x182092c15b076a 0x2ffc1cf828d0ec6 0x4bc2ba8c23024a) (w 0x1752217cbdf02b6 0x61c45a821f036e 0x2ffc060858902d2 0x2f7c2ba8c23024a)) (q (w 0x22d410f830e8973 0x12e42548b470962 0x30404e806105aa 0x4bc0928bff073e) (w 0x22140ad84f91412 0x121c21789e117be 0x15cc2398bdf0aea 0x22145ef842d17be)))) (q (q (q (w 0xf64083409d8182 0x274060815b13a2 0x68c4cf856c885b 0x27dc28a442f93a2) (w 0x1a8c2f588d303f6 0xe7c06085890d4e 0xa6460044b982b6 0x231c2b4856d0962)) (q (w 0x58425c852f0a8a 0x250c53e80671396 0x10bc23c848709ca 0x11cc21083cb025e) (w 0x20c44e88a0b040a 0x1624192842d1812 0x304092839f13c2 0x10b60ad809d076e))) (q (q (w 0x1baa217c8391281 0x12e62aa822108d6 0x1a6c3108a4900c1 0xedc1cf84b91282) (w 0x4942aa815b013a 0x1442234507825e 0xe441c688bb11fa 0x141c4578187095e)) (q (w 0x22dc060809d02b6 0x174a283c4870f82 0x10bc0b485d581be 0xe7c4f084b9036e) (w 0xf840928555076e 0x22dc04e815b020e 0x22bc0c385d4824b 0x11cc28383e1024a)))))))))) (q (q (q (q (w 0x22dc2ba81070f82 0x2740ad89e1085a 0x21ec57941258182 0x56c0608a5b13a2) (w 0x10b443d88b6885b 0x496092809d02b6 0x27406089f1020d 0x494601812502b6)) (q (w 0x3064d88760813b 0x1dd2092c8d90e39 0x2a6a0adc09d08da 0x374216c00d0166) (w 0x2cac1ec8983083e 0x10be1dd8885013a 0x2cc2168371088d 0x221404e841f1636))) (q (q (w 0x1d8c14683bd07b2 0x308c442812f00c2 0x11c42178bff073e 0x12aa146c4730aea) (w 0xa8c5d1442f8962 0x11ac08c446d82b6 0x111c0598b1a88d7 0xf6420f841b071a)) (q (w 0x41c1468471013a 0x274235828d08e2 0x2742338778851b 0x11ae12480f288cf) (w 0x205424c827901e5 0x1a4434a88010d9a 0x2b1c259847b0a1e 0xed460481a309de)))) (q (q (q (w 0x2c4c2438471073e 0x119c5ef88b70b12 0xa3441888c70a8a 0xd843a5820484f3) (w 0x9406e44ab90fa 0x108452d809d0973 0x141e45b8bdf064a 0x12b45d084b10b0d)) (q (w 0xc942338589151e 0x250a2aac8b717be 0x1ab42aa83610a0e 0x11e41e5852f0d9a) (w 0x20c445b81a313a2 0x141e1468bdf118e 0x155623382a31741 0x106c141839116b9))) (w 0xea433683dd0186 0x587820e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282282671486287056044596518944),(2,1582191371073917348503010435743750),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(17,13356179593),(21,96768768532615),(24,1753174),(26,15637487750),(28,2028404388097315963414624241598479),(30,11677712430),(45,596749970715936040035852312712),(48,778304),(49,4868357722476497293192231264583818),(54,1089972277175771305),(63,1089971726882881671),(66,792729752825897095),(75,13892821137),(77,97317584863375),(78,1499231),(79,86446239531432149898231830),(85,6368958896100940936211556945182760),(95,284378443695757439144807501387305521281158552140120090),(96,1089998118584770729),(106,1012721393541574235948188811274),(112,14362787991),(113,1657386792259280973),(121,13651113095330943262770),(130,14631010459),(131,14228791503),(134,1094492920978464918),(140,14362787926),(144,13577312602188029632529),(145,16174973088),(146,94907392157211589857370138),(153,10470162465),(167,91819019944070),(168,94018043199622),(169,828762946549137542),(170,124804368777350),(171,1630362445917470767),(172,14905419600110310195234),(173,13825204278),(174,95117554827398),(175,99515601338502),(176,8855419019270564487215),(179,194621209362531),(182,2089335797133173826439968242941962),(183,2596396045687462869207213706395682),(185,13651113095330943262802),(187,132505983516829),(188,10847144907794660253702),(189,10847144912192706764806),(191,1040428282691272873),(193,1040455771018895529),(198,8523413684433464967302),(199,1035923583082487942),(200,1035927981128999046),(201,31435871654542306642878486),(209,74962330121229603585056975),(213,1121528813870252208),(215,131951059410991),(217,8966158069548157690003),(221,10994736874783114616842),(224,5030634339535196763576511657279695),(226,95669055742090),(227,128654538801323),(228,128654404575370),(229,128654538793098),(230,8620605982891111937036053570519088),(233,8597218687773679739086),(234,13208620921142909927527),(244,1121528813870096557),(245,4746653365566767892500893800775814),(249,51680335159311),(256,584378731421040985658298343599),(258,1040449725315235974),(284,69823399119559065517736070),(285,131953275027600),(286,134705007132872),(294,7674777876554807623819),(298,101717040849042),(299,133053122248883),(300,133052988022930),(303,1085468127255666827),(307,1058442681200550027),(308,596758433233539810640071352454),(310,103916131229862),(316,1117025764200120415),(318,1558297154291458130),(324,1121529913046393045),(326,14765744223),(340,66497856779740531735527564),(345,2028399433919380983149711151349784),(346,2434136759790973803798492227059736),(365,1540282755446235158),(368,15089887047995372142626),(369,19940793260981850140194676532354359330),(370,103367400792108542938767439),(372,299615645609533278073123102752),(373,4746653366473757432139193024839814),(385,14499591248083033849922),(391,4169432579004432777248),(392,66497856824778177679360139),(394,16617114724944771795730637837180223498),(395,132505111232621),(397,14462706763836066160646),(400,936862535436583047),(403,7933036814230610911367),(406,8523413693231168536710),(408,4746653365566915461945481910894726),(415,2842911),(417,62871780364736984255660168),(420,2028466290842674116885172300431366),(423,9187568551774012473544),(425,12175328513094859710474),(426,886437913989574825051809439842),(429,9150670557827942711496),(430,1085496717511090311),(433,8043721780623295242378),(439,131948912238615),(442,8892389103250695225483),(446,995408229000396939),(447,1085485721589465289),(457,66499000698578623949652111),(470,116562259992721),(472,1085496166949920910),(473,954876934080757899),(478,14228791441),(479,1121528812594897041),(482,38689094508320955268513809),(490,12470404365078758055954),(491,12470512451469814947858),(495,28411823044005510519136270),(502,8043735295270132564114),(518,1121528813870399686),(526,116009685147786),(530,122408203798455938494070850),(531,1679563),(534,579422437386256546727319494803),(535,1040455772024938535),(536,282280555164973319511150526504),(540,1508769654561849426),(552,247616118703174372530829410332),(556,121510733349021),(557,2150183021712667094620374800023562),(561,34760011924705551143452694),(562,576510785384349713),(563,14630510646),(564,10551929466763308433433),(565,13651113095330943262775),(566,113257818611769),(570,132505916407953),(574,194620672491619),(575,136355079839911),(577,15705358563),(578,16242229475),(579,16242262243),(585,16711614569),(597,1058472920455184591),(604,100065692762255),(605,297137347494716228791800496162),(606,891425031574052344718489354278),(608,132506856513737),(614,74962293200719305290121384),(615,9150666051479267508390),(620,1914089222441615402),(623,1288079526509010976),(625,130305953980587),(634,36574249204355436173115448),(635,517282369294109227816516188389196844990498),(636,120410953146515),(639,9187564032779745624237),(640,124806650757288),(643,614091408353130929716410089567),(646,4722888963654916227154),(661,114852675747837181495312435),(665,916169330009198044934564102166),(668,16443138194),(677,123314898239734150616121410),(678,120410483171473),(679,828762948831068275),(682,119854888378425),(686,911162559004888571988586995760),(689,113643749955257344492765209),(693,960671696029278924051612762146),(701,100065692762251),(707,6288079354522922364582496204947511),(709,28992077918),(713,13577348635934797389872),(714,4464535439940503601184),(716,14351864145614343323654),(717,8486466158039661658246),(718,14499438098204019736582),(719,14315123789751604543522),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,14832853192),(724,3449143),(725,932333644021883019),(726,3514655),(727,3547451),(728,1121530463741853896),(729,1058466322848276625),(730,932341341542989959),(732,3416349),(733,3547421),(734,3383583),(738,806214709224890415),(739,3547423),(740,8855495627750747005067),(741,1292624905967648790),(742,14794739135668052885538),(743,3187043),(744,138851822372180542020913183647253517320198),(745,1089987120582672534),(747,1089937637928083513),(749,136905506611381),(751,2711851),(752,65894057804068092941434902),(753,1053968764360220736),(754,16926990832651539952484374),(755,4722789847075960176654),(757,3547439),(759,2271877479334687806636249575604240),(760,1040432681274704047),(762,856725237389638815380067057690),(763,1058466322915647630),(764,1558308699096408093),(765,3318099),(766,136351656190009),(767,279805884750263087619675389990),(768,16712106041),(770,2810167),(771,3547447),(772,1080981022718935184),(773,132505044336838),(774,576512433376870426),(775,16643465271),(777,10551960991960700026902),(781,38689094508318756245258257),(783,1059731987519132603201716748314),(784,3547457),(785,14942313105852063088706),(786,508965588745044048),(787,1080944184179867760),(788,1044962122311065775),(789,1116972981198831736),(790,15052993570294320398402),(791,9150404794861318774800),(792,262473514573395310948597170186),(793,927841582420713487),(794,3023183),(798,3514703),(802,1053922586415644778),(804,3088727),(806,3449175),(808,3514711),(810,3383643),(811,414381198463467542),(814,3514715),(816,68308736531263476317208622),(817,175926222979120),(818,1396163716999209010),(819,1288077325875019802),(821,10847144907794660253719),(822,968387733029568659),(824,3449191),(825,80273610948632),(830,8194979881215310306588647251050566),(832,3383659),(833,3416427),(834,247607957162471252242194317318),(836,277331515939561726010775109666),(837,940939013525417476617075908637),(838,824254950418817166),(839,64685206127272410331078795),(843,4169387534761486311456),(844,391846155748876313),(846,287236849716500806077986340946),(847,3416435),(848,3449203),(852,222109000056931),(855,38690090862210908685041720),(856,968388829588406417),(857,16174973137),(859,13208386729564038815782),(861,1950089428668399638),(862,1085489020191482032),(864,508965588073840688),(865,98968060395688),(869,4722789856972772868128),(870,3383667),(871,544998783139414076),(872,28186771550),(873,28455207006),(874,28723642462),(875,12802522322347705884742),(879,98967590625448),(880,172627352502301),(895,1679520),(901,262471398731836522570574807046),(909,118211392749703),(914,1117021362126258219),(921,1085496718383546573),(922,136903493353653),(925,927820692370874383),(927,927821796849270862),(928,6936682921528617173085),(929,1080983767806246939),(931,981864992377716826),(933,118211460325511),(935,74962293200719307437859016),(937,74962293200719307437867208),(940,3948013102772791779342),(943,31435871654541756417302542),(945,4169446089803314757649),(946,1288081174165692441),(947,64984227434328242588016732),(948,1842008533760172038),(949,134704336044232),(951,1441218405574549536),(955,423388397114351648),(989,981902378725490711),(990,136905372786872),(991,86446682568575981395361824),(995,3948013095077217042449),(1017,133605361377478),(1018,95667176218673),(1019,196819561537603),(1020,196819561537571),(1021,113813011112078),(1022,101716839293074),(1023,1360113478899417105),(1025,2629919),(1026,1445707159580131350),(1027,36574175430877293685628960),(1028,4722789856971967430685),(1029,10589007594799740878880),(1030,157236269940758),(1032,932357836364963985),(1033,316941062212147251711582584846),(1034,3449209),(1035,3088705),(1036,9187564044322335940742),(1037,13208332681419566997542),(1038,13872496542763753201752),(1039,27717009502),(1040,4722911475605470642232),(1041,3383611),(1042,3481959),(1043,38689869460746878073749542),(1044,4464634545523806421080),(1045,986388935453491335),(1046,21072592925),(1047,1089990971021189321),(1048,133055537627231),(1049,85771570864144),(1050,916150591401302634678472015922),(1051,11142297321521979711530),(1054,576512435457097750),(1055,16616688715104353277841031299877453839),(1056,1080949679992610877),(1057,119852807938071),(1058,455617247536043656621511278624),(1059,1080992567254687822),(1060,1360145914559586318),(1061,113812742217870),(1062,9150512902143969075257),(1063,38689094508318756245340177),(1064,208915330334773),(1065,594245071879327059109264850984),(1068,176475643133978),(1069,1121528814205984944),(1070,132506990739663),(1071,599232500292500697545736077446),(1072,16174932128),(1073,1753183),(1074,3481935),(1075,16174882976),(1076,486439341653426224),(1077,36574249204342789171839005),(1078,14351864157160289263626),(1079,28413151371721600210911258),(1080,3416379),(1081,2580767),(1082,38689611206324898136449053),(1083,80273610948672),(1084,130304208887976),(1085,121510733422799),(1086,1040449725382910154),(1087,203417369329699),(1088,3481903),(1089,133605361377430),(1091,16712106153),(1092,38689869271569852583378966),(1093,316932297130984129881297854486),(1094,2810143),(1095,3247018808625516978190),(1096,2547999),(1097,1950085030084919310),(1098,2810191),(1099,1040432131183337622),(1100,3416445),(1102,824241204979908742),(1103,3383631),(1104,3416411),(1105,576949579437753854169768378502),(1106,34760011924706101771681818),(1107,2031745),(1108,2744607),(1109,2951834874649145196561),(1110,98967926169768),(1112,7674777888649368436870),(1113,123616834470152191827386402),(1115,14631485535),(1116,1044962120432017583),(1117,1040432130981970062),(1118,23287824478),(1119,1089956879381569597),(1120,129198455414848),(1121,1288077325875019790),(1122,1085481321395232934),(1123,136354072559711),(1124,136353267253343),(1125,118211795402899),(1126,9150670557827942449320),(1127,126454307012635),(1128,576512431497592846),(1129,3481969),(1130,1085463728873414795),(1131,1040445877024571527),(1133,981851245260578873),(1134,8634058125027579117706),(1135,1085496168627437740),(1136,4280058992004488953888),(1138,38688024574644483155820570),(1139,1288077324331466777),(1140,2028404384168011861222355525255174),(1141,132506990542897),(1142,1360145914492403726),(1143,63145347830451359732031829871780257818),(1144,108203104088588605979025455),(1146,936862532081139847),(1147,11585672299650516713519),(1148,1666398390298755122),(1149,4722848418613416312911),(1150,1053938531213361290),(1151,1080992560945946667),(1152,136343804387383),(1153,62265435670816832381779990),(1154,132505379938511),(1155,1711434386572542012),(1156,981851245260513335),(1157,4169446096399176540186),(1159,1058466322848465038),(1160,1666395090623021111),(1161,3481963),(1162,1103514963975757970),(1163,96218677321870),(1164,7708108003858232458303296078577696),(1165,8855473044873370263623),(1166,4722848419710847303727),(1167,132505110683753),(1168,1040445877024596103),(1170,16175038671),(1171,1080959577744744497),(1172,12322888959833724805134),(1173,1711429987989159996),(1174,15771320384),(1175,10552465437452847923232),(1176,1117021362864873610),(1177,133056142303399),(1178,132505110650929),(1179,118211393167510),(1180,968387733030002838),(1181,936862535235461255),(1182,995413728840712327),(1183,10469507133),(1185,1040449725315760270),(1186,136905439903956),(1187,1080963428250878096),(1189,3468280647322710450190),(1190,4722789871818260496410),(1191,128649974702103),(1192,133605092679827),(1193,111829881547431942942285874),(1194,157783945461786),(1195,238050374582294),(1196,28411823044005510519111694),(1197,11806492703664302719005),(1198,1441187618644819997),(1199,131955691208861),(1200,130307833176236),(1201,1630365194696540234),(1202,12765628834750780792861),(1203,1085496168627806416),(1205,1288081172622188566),(1206,1040449725517127830),(1207,8855486620551492485288),(1208,264947581558443103175523385358),(1209,576512431497625622),(1210,27918336094),(1211,576524531226361948),(1212,70730683825120790760251596),(1213,1802321),(1214,1121530463809020113),(1215,576512432705716250),(1216,4722789852024635015190),(1217,14430126215),(1218,114363102478471),(1220,8634058125577939419334),(1221,932356183674699911),(1222,38689574254288305555890246),(1223,132505044336775),(1224,1950088878576943126),(1225,1035946125889749192),(1226,8486466158589753508040),(1227,109413756493959),(1228,136904768413865),(1229,4243161012903637942294),(1230,73148498417721920294600872),(1232,1085496168627699916),(1233,599233709660650295198338252838),(1234,1941709),(1235,1441222253865271328),(1236,13208413754460270772294),(1237,824256049930616982),(1238,116010826260627),(1239,136904701657257),(1240,1040455771153162409),(1241,1121523315976364201),(1242,8560329705974331457736),(1243,1040455772629557383),(1244,576512433376804890),(1245,136905574195431),(1246,8117414155483744403483),(1247,1022435325195247754),(1248,8671005660219757420744),(1249,75264561576132708304085172),(1250,75264524655622965469823183),(1251,190221686366282),(1252,7302553858654636807934968194465862),(1253,119858445148206),(1254,1666466566462398514),(1255,75264635376617605081743542),(1256,127008023134415),(1257,1121528814205984976),(1258,8117553796212875042955),(1259,4722789864667475001361),(1260,1288072926284955665),(1261,96718234826095207838384153),(1262,136904701305001),(1263,8966153565948933161160),(1265,38689574254288856049901597),(1267,9187564044875917402320),(1268,14020966698481915174944),(1269,1085495067505270953),(1270,1121529914053157077),(1271,1288079527045947424),(1272,1094501717474189519),(1273,14020070494803673833564),(1274,968374537145204871),(1276,8634058129426297249993),(1277,1089990971021230278),(1278,14429085719),(1279,14428987415),(1280,792729752087707787),(1281,1666466560019808338),(1282,8486488680436583743688),(1283,1121523315976626377),(1286,995415928132460742),(1287,75264524642109967228846280),(1288,12765570287955625000989),(1289,136905372541043),(1290,98967590600871),(1291,73148498413213370851410063),(1292,14020646962701393166393),(1293,51681408974880),(1296,1630361895557636173),(1297,74962256293718159898493070),(1298,127008761258150),(1299,127008022642823),(1300,15200693613226860347424),(1301,119860592492571),(1302,1310813),(1303,247613398103517356855681835014),(1304,1089998118048161993),(1305,75264524642109965081100456),(1306,1089971726278901906),(1307,136905574121529),(1308,1540294300318351379),(1309,1053939081573400742),(1310,1121523315976560841),(1311,127008022913159),(1312,136905439903965),(1313,1121529364297343197),(1314,136905439977673),(1315,16308191256),(1316,175926222913568),(1317,121510196502728),(1318,100066766545042),(1319,4219246331805963177450369021198472),(1321,136905439715529),(1322,1085496167017054313),(1323,1630361895557480459),(1324,1044962121035997319),(1325,127008023109779),(1326,12618090910408166268950),(1327,292760366876983322),(1328,111225898316026437949849648),(1329,14228775072),(1330,117269494144196338226946082),(1331,38688024574640084572438554),(1332,1094492920844198035),(1333,14765686991),(1334,1035937327380496551),(1335,14832697501),(1336,13960282269),(1337,11806492703664101392409),(1338,122105197422654854925770786),(1339,14362787863),(1340,1085463728873414798),(1341,1085463729074946190),(1342,932356186829086859),(1343,8486322025257252274310),(1344,4464621031426389426256),(1345,1612380482799722566),(1346,1044962122311000233),(1347,1049465169229701254),(1348,1288079523354746894),(1349,96218677100583),(1351,118210788909194),(1352,16242204891),(1353,1396179110161997846),(1354,128106460790951),(1355,98416425255046),(1356,16616688737389691836617105506075492358),(1358,1040432681274695830),(1359,788210208669253766),(1360,1085495065357689003),(1361,7933036814229268979851),(1362,11806492703663765823505),(1363,1040455773166289031),(1364,1040455773166624934),(1367,1062978720112394410),(1368,1116971878398484496),(1369,4722789847626051567654),(1370,1396179110161997862),(1371,127008023109782),(1372,1630414677014831202),(1373,1044962121573064870),(1374,128107534688406),(1375,128654538793103),(1376,127008760782983),(1378,51681408991274),(1379,126458467762271),(1380,1121528813870399654),(1381,14698152093),(1382,121509927714973),(1383,1022436975872401546),(1384,981851245260775511),(1385,1053963823470960778),(1386,1049465171377447046),(1388,1121528814205796553),(1389,113259361722383),(1390,13825851438),(1391,12322906976431257542726),(1392,111225898279992691517685777),(1393,576504186167099414),(1394,113260167282715),(1395,131951865233435),(1396,3209985700644520198158),(1397,1657386792527921232),(1398,1067481766359851174),(1399,113253993013263),(1400,810744701695393960),(1402,98967590600768),(1403,981843547941068864),(1404,1094503917571063974),(1405,1035945575864393792),(1406,1094503917638443174),(1407,101716571013289),(1408,995415378779332754),(1409,788225053686874250),(1410,10552519480648845754390),(1411,132506722140336),(1412,833266548525547670),(1413,136905372541104),(1414,101716571005070),(1415,968374537145409671),(1416,824254950485901447),(1417,128657491050591),(1418,940907577912458742044503670844),(1419,119860995817628),(1420,121510666248348),(1421,118211594338450),(1422,1040455770549117063),(1423,6789226075725338370219),(1424,128655277023401),(1425,12765628834750780792858),(1427,1049465722005807314),(1428,96768768688143),(1429,16175038676),(1430,114856808282388700995469372),(1431,1085464828720717980),(1432,131951865233441),(1433,7637780809464317075622),(1434,134704805445788),(1435,599232500292500700848365093064),(1436,113813010899089),(1437,14429773959),(1438,1117024664621293736),(1439,121510733471942),(1440,1103483076057931942),(1442,1049465171444646094),(1443,96768768655499),(1444,1089972277175812262),(1445,132505177284623),(1446,128104850071694),(1447,8634058125027780444298),(1448,1121528814071316649),(1449,1121514518809747640),(1450,1085496714558021774),(1451,157236269940750),(1453,16308191296),(1455,1058457524674879630),(1456,47831574618137),(1457,73148498539319109830754438),(1458,8966158051953891205255),(1459,74962293209700666021634215),(1460,101167351849095),(1461,601694174053664785228046057536),(1462,16242204843),(1463,1040432130981437511),(1464,1121530463808970936),(1465,828762948898177171),(1466,54408119017795615619891334),(1467,1085484072322023622),(1468,8855491076861515391019),(1469,13355924648408021327914),(1470,1094498968359288949),(1471,7600851288121161212048),(1473,117661100073106),(1474,74962256293718160435437736),(1475,132505984000209),(1476,134706416476340),(1478,75264672265609850461593800),(1479,13872496542763753201720),(1480,133605361377415),(1481,103367622207080622914215958),(1482,968375087236792467),(1483,1040432681274720431),(1484,114363102224523),(1485,132506722099376),(1486,1121521114201645228),(1487,15705260147),(1490,119856431841313),(1491,14631010331),(1492,10552519480648845754382),(1493,1292596872448065586),(1494,3948017612972643057686),(1495,14361747479),(1496,1053942371987087403),(1497,1504246261309030414),(1498,1504246261309030417),(1499,16174547089),(1500,1094502817254269129),(1501,28455084126),(1502,3367548648892260790728930442054176270729756678),(1503,96718788444595699669393440),(1504,11806492703664571342873),(1505,1121498024188764299),(1506,15828288285729777516558),(1507,91282533493058971835424782),(1508,1441280530733006896),(1509,136355549028417),(1510,1630365194696540207),(1511,100949475365900790123339790),(1512,1288077324331491353),(1513,1085487920612253835),(1514,1914089222441812010),(1515,932341891634380939),(1516,8634008572235994972295),(1517,824255500577259655),(1518,117659757895814),(1519,14631419999),(1520,1121529914053157073),(1521,1751936541212762118),(1522,96768768655375),(1523,75264524655624065786445995),(1524,508965588342390826),(1525,132506990280849),(1526,8966158076143683952815),(1527,74962293200719305290145964),(1528,10738704529),(1529,1085496168560697563),(1530,132506655105243),(1531,16174932061),(1532,118211393020039),(1533,126457662455903),(1534,113254932684833),(1535,131955220676703),(1538,981864992377716831),(1539,10884029392041627942946),(1540,131956025983071),(1541,4722884448507866308634),(1543,508958439301832736),(1544,1058460275534569614),(1545,130306960687304),(1546,14942159963120948363279),(1547,247607957051759260403119644678),(1548,132505916383377),(1549,936862535571259531),(1550,114362632380560),(1551,9187573055373639852232),(1552,133054732320863),(1553,128656685744223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c0a8802b0e35 0x161e1da8aaf0b92 0x272c2c3838f16bd 0x1454276820f02c2) (w 0x1ad430388d30a1e 0x16242aa85610d72 0x2b1c2598467116e 0x9e41cf83b70a0e)) (q (w 0x302446388310a8a 0xa345ef8471076a 0x2aa4526842084f3 0x2f7c04e832514b6) (w 0x13944a1438f916e 0xe3c21080dd004a 0x22dc04e832514b6 0x5842ff438f97be))) (q (q (w 0x25bc5a689cb02e2 0x30242338bdf0962 0x6c40e644e5958e 0x58414185e50c06) (w 0x3024233858902e2 0x2c3436f4161958e 0x5844e58a7f037e 0x274272856f0532)) (q (w 0x30c1868391071a 0x155c20f841b1306 0x15dc1c785b10802 0x24941cf83b7020e) (w 0x22dc13c847114a6 0x8120b0c28d17be 0x73643e897906b2 0xa042b0824116f9)))) (q (q (q (w 0x181c40a85550b12 0x12cc287869b0d2a 0x120c60f84ef118e 0xf6c06189d1158e) (w 0xebc083810d1812 0x2c4c238839f076a 0x22dc2338bdf0b12 0x5842b88161051a)) (q (w 0x13bc34e8bfa82c3 0x2ffc1e585430986 0x29145a9856d0ade 0x584224846d1192) (w 0x158213cc2991842 0x181c40a8283085e 0x27cc06186c90d8a 0x13041918bff0842))) (q (q (w 0x56c0b084490b12 0x26820adc5451846 0xa360b08455168a 0x1b343568a550ac1) (w 0x2ffc14683cb02e6 0x115422485890ece 0x308c5fd81610a8a 0x1154229830b02b6)) (q (w 0x130c0e9415b82c2 0x30840ad88c9128a 0xc2c6118279090e 0x15d40b0845508a6) (w 0x10f425c839682b7 0xc7449b841b07ce 0x114c22a809d0616 0x56e2b9816102b6))))) (q (q (q (q (w 0x1154185833b167d 0x218c0ad816108a6 0x5ce10f806082b7 0x25e20e9c43d072d) (w 0xed40e0887d06e6 0x56c5ef88b702c2 0x68c3b38ac68383 0x2c4c24381c11812)) (q (w 0x2f7c41888c70892 0x68e0ad8161116e 0xdcc1bd887d06b5 0xa363038a9284f3) (w 0x30c276857f0d92 0x12ac20f855506b6 0xed413c830b07fe 0x119c45b84490b12))) (q (q (w 0x2f7c46381610a8a 0x27f447c427982b6 0x1ab430386cd0502 0x9242aa85610d72) (w 0x151423388b70b12 0x56c6048ac70966 0x158414686b886b3 0x231c2558358851b)) (q (w 0x2f7c41781a304f2 0xd660ad8831116e 0xa341c6c15b0aa9 0x27440618ac70966) (w 0xd6408383ff083e 0x15140d182791812 0x22dc0b08589105e 0x20c4463846717be)))) (q (q (q (w 0xba403041a382b6 0x15540978b131396 0x1624357406182b6 0x7ac54b854084f3) (w 0x1845518c0507d2 0x9e42a18483013a 0x73456384b30aaa 0x13bc45b8bdf0346)) (q (w 0x231c0e08c091626 0x1d2c0b0844902b6 0x11dc0ad88b717be 0x56c5ef88b713f2) (w 0x1a6c1c686ba80c3 0x12cc2a0850f0482 0x27442778ac70906 0x30241ed84050186))) (q (q (w 0xe7c1da8107021a 0x5842c48b1300c2 0x68c463846717be 0x68a030c15b116e) (w 0x11aa030c0610ae2 0xc3424b866f0d3e 0x15b42a1840513f6 0x20c423d84670532)) (q (w 0x22dc0308a410962 0x7ea0d1c16102b6 0xc2c033837b11d6 0x107c52583ff0732) (w 0x17ac30382830186 0x5840b884990cee 0x56c45b846717be 0x258459785208383)))))) (q (q (q (q (q (w 0x29c40b08477118a 0x7ae4e5815b17be 0x20c423d81a30382 0x2a1c2588b13158e) (w 0x1d2c0e681611482 0x56c45b8bdf00c2 0x2e342d841a3813a 0x1d2c0e681610346)) (q (w 0x56c45b8bdf00c2 0x83c3af81ea8347 0xe64290830d00ce 0x119c1b9837b0c16) (w 0x259c54384b1158e 0x2f7c3a581cd02c2 0x70604e815b116e 0x2741ed8405139d))) (q (q (w 0x56c45b806102c2 0x5c40b981fa83d7 0x5ce0ad8c0908ce 0x5cc4e588110289) (w 0x150c2bf86c90bd6 0x30242d8806709de 0xc2c1b981c10732 0x2b1c24181a303d6)) (q (w 0x11242c4874b039a 0x184538847717be 0x56c5898161116e 0x13ac5cc81c482e7) (w 0xc2c0b2837306f6 0x13aa0d1c4050ab2 0xdcc1bd839904d2 0x30c18681928383)))) (q (q (q (w 0xc2c1ff841f0836 0x68c2b682990382 0x1d2c23b84671396 0x5cc2558485158e) (w 0x18452084b117be 0x68e0b0815b116e 0xdcc1bd82010a41 0x22411b8a4e8383)) (q (w 0xd400681450576 0x101420f856d01ba 0x68c0e0830b07fe 0x11dc04e8a410992) (w 0x1d2c2558a7102c2 0x22dc0308bdf02e6 0xd60b9857102b6 0x16c42028571069d))) (q (q (w 0x5840b984ab006a 0x1840ad88b717be 0x24dc3a580dc806b 0x27401a882f14d2) (w 0xd60ad88b717be 0xffc20289d10b61 0xd41da83af020e 0x56c45b8bdf00c2)) (q (w 0xe9c3b1403582c2 0x1dd43bf86e300c3 0x4fc36c409d8f02 0x4f40a086da827f) (w 0x4fe09f86fa827b 0x50637a81410e29 0x148c1a281a70065 0xa642a188e082b7))))) (q (q (q (q (w 0x15020b0c56f0ad2 0x15441ed856d04aa 0x496092877e82e7 0x12fc254819f16a1) (w 0x14dc20d41a39466 0x69e1a0833b0ad2 0x15ba0e0c9ed13bd 0x26bc25f85570576)) (q (w 0x10142a041c59376 0xcec20d41cd87fe 0x9562c688fa83d7 0x26e209ec13d027d) (w 0xf410f884111fe 0xd45e5820f0412 0x9a601a881e827f 0x1dc213cc6d71645))) (q (q (w 0x242c398428d8c1e 0x1e02174c7eb0fde 0xd663bf871d1216 0x1e4c3c4858d13c5) (w 0xd43cc878d0e3e 0xe360f2823e86f7 0x185c1c7c59105e9 0x10be1648823072f)) (q (w 0x10f621a8b2d0f99 0x115601a88991142 0x1582233ca95151d 0x26941ad446b8b1a) (w 0xffc29d8461095e 0x2382236cb190836 0x12161bd85fd05aa 0x15042a1812f0892)))) (q (q (q (w 0x2c64197849f0832 0x2a5c237857112ce 0x259c233846d005a 0x18aa236c57108de) (w 0x1cfc3a3864504aa 0x11844d2835b144e 0x107c1e583e907fe 0x95658c85710892)) (q (w 0x952255caed0a41 0x17a212ac46f08da 0x11b601a8bc7178a 0xd42368a1b15dd) (w 0x11b4597803c88db 0x11844d28521041e 0x15c412a81c113ce 0xd4237812f1632))) (q (q (w 0x15042a1848484ab 0xfa4252841f152e 0x2a3c59d814f065e 0x2c642b8844911fa) (w 0x4fc2ca446d825e 0xd45d3835905d2 0x11b456e81cb06f6 0x95409785710892)) (q (w 0x190c0cd85cc827f 0x29244f481cf091e 0xbd42c183f907ae 0xb24056c0ad0296) (w 0x226422a8617058e 0x2ea42df85bd10e2 0x149c16a8bcb174e 0x19c1bd80350ae2))))))) (q (q (q (q (q (q (w 0x15c4224840b027e 0x1eca09fc255025e 0x6dc2de87cd09be 0x164417b8a5f0c2e) (w 0x23fc14f842e8297 0xd640a5821f0e2a 0x119c47e8add174e 0x52e16a812f02c2)) (q (w 0x1e24277858f10e9 0x1e5438f878d0f26 0x2c8c39541cb806a 0xb2416e87230e4e) (w 0x2c142df88711142 0x72a174c035174e 0xb1a0a5c5710296 0x16441648455015a))) (q (q (w 0x185c44c887105aa 0x2ea4056c5bf0b7a 0x72c1acc035174e 0x149c205814b00ce) (w 0x95409f812f0ae2 0xdf4230413f8892 0x10bc1ff814b8362 0xb545d385fd1636)) (q (w 0x11241bd800d025e 0x185c48c42558ae2 0x2ea42df85bd1132 0xdec01a82d50b22) (w 0x4bc224825500ce 0x108212ac46f0ae2 0x15c44f3832f01ba 0x1c2378b1904aa)))) (q (q (q (w 0x10f212ac13f001a 0x1844411865d0d7e 0xffc0a580350592 0xb5458d814b8796) (w 0x15c45d3800d0892 0x102c0e5835900ce 0x4bc2b885270892 0xa5a09fc13f04aa)) (q (w 0x107c210853f08fe 0x1cfc5d6874684ab 0xcbe06180db0c8a 0x107c44e853f13e9) (w 0xcbe4a88571065e 0x6dc2c680bf0f99 0x2fe5d38add0e4a 0x226405f88d50289))) (q (q (w 0x16fc0d885b910e2 0x9540618b0505d2 0xcbc13b85710a4e 0x2fe01a8509025e) (w 0x132400783bf0289 0x15c44b381c10bb6 0x15c44b380bf08de 0x4fc197846f1632)) (q (w 0x1fba05fc449025e 0x107a12ac58d0b1e 0x2b458280c30296 0x102c16a835900ce) (w 0x15c45d385270892 0xcbc2b881cb006a 0x4fc05f8449025e 0x21941c487b2817f))))) (q (q (q (q (w 0x27c17485c3036e 0xf1c1cf85711696 0x12940e6413f806a 0x15c454b809111fa) (w 0x52c0068b1a8297 0x24f4224813f007a 0x107c06189930dfe 0x106c1868b19078e)) (q (w 0x2fc23b8b1707fe 0x11dc1e38133006a 0x2b40e5414b817e 0x2b601a8ba7160a) (w 0x1c8c393898d0e55 0x13bc43a41cb806a 0x2cc438987090e1a 0x72c197c0350262))) (q (q (w 0xc3406180ad04aa 0x15c420584490a4e 0x5cc05a81cc8397 0x107c20d8569093e) (w 0x52c0e5417387fe 0x106c20f8477073e 0x2c641ff899302e6 0x52e05f8b17166a)) (q (w 0x1e343c98adf0f11 0x219430b820f1492 0x16f40d88187040e 0x2c14174803d0b86) (w 0xd42b8839f027e 0x1caa09fc3c70266 0xcbc391872704f2 0x2b4598858f174e)))) (q (q (q (w 0xc34061814b027e 0xffc4c9841b083e 0x2fc23b8b17073e 0x149c224840b1632) (w 0x27c56e40ad8ae2 0x1c59d802511fa 0xfa42c580dd0b8e 0x131c20d80c3114e)) (q (w 0x259c537833d157a 0x15c4097846f0286 0x11740918035015a 0x8ac43440bf815a) (w 0x1ed43748789109a 0x1c43764123908e 0x4fe01a883d11a2 0x2f1a091c2550246))) (q (q (w 0x27c0d785c31102 0x2c840a5cadd15b6 0x15bc2b485530576 0xd42b88323067a) (w 0x9447e814a82e7 0x37450380071676 0x5cc20d83e90a76 0x11240618a6f0246)) (q (w 0x2fc09780ad0286 0xbd2091c0350ae2 0x95416a809d1202 0x52e07f878c813b) (w 0x188432e809d0bea 0xd412a858b0daa 0x15a419e8a6e813b 0x10841e58537013a)))))) (q (q (q (q (q (w 0x4bc0a18123083e 0x27605f80ad0ae2 0x48e01a813f0bc1 0x1f2a09fc03504f9) (w 0x1f343e787d31502 0x129c36a865d027e 0x106c12a83cb0a76 0x15c41a0833b034e)) (q (w 0x11dc5378035073e 0x2fc0568449013a 0x203419f813e813b 0x30c4538122817f) (w 0x259c5378abd098e 0x11dc097846f0286 0x21a20b9c45d0d66 0x1e24384822b055e))) (q (q (w 0x211c3da86e90f72 0x1f9c16a84f68397 0x1d343eb87930fd6 0xbfc1a688990c2e) (w 0x2fc32b85bf0b7a 0xb5449541cd901a 0x276437986f50dca 0x197c32a85c70d7e)) (q (w 0x30c20f83cb027e 0x1e320e6c0ff039a 0x1f3437687cf00c2 0x72e0e581cd00c3) (w 0x8ac43482991089 0x1ba43c4858f05aa 0x73642387b50f5a 0x1f9c379822b1791)))) (q (q (q (w 0x16f41a686170f26 0x30c14c880d0cae 0x2af213cc41f16a6 0x14dc05f85690186) (w 0x1842b882790796 0x29c419981cb039a 0x1124097846f0286 0x15c40568173013a)) (q (w 0x2e9445e813e80c3 0x106c12a83cb0396 0xf24199833b034e 0x11dc1de80350ae2) (w 0x117c22e844900c2 0x1862b880ad02e6 0x286a04ec0350da9 0x4d439340ad806a))) (q (q (w 0x1c7c098870482e7 0x72e09c86fa834f 0xd407a82dd10dd 0x201212ac34d039b) (w 0x9e601a8bc10192 0x179a13ec5531375 0x1af2174c03502e2 0x13244cc432f86ee)) (q (w 0x4ec09c86d88677 0x2d605a87fc8683 0xd662c785910f29 0x258a0e5c1350395) (w 0x26043b8437b869a 0x167a1c4c035051a 0x21043ca43bf854e 0xfe62fe82f887d3))))) (q (q (q (q (w 0x264a0d3c1cb034d 0x16443c641cb87fe 0x10f60158a26885f 0x25c2042c1890109) (w 0x6242574455806a 0x2b6c0fc41898656 0x117e09d89d88657 0x1652233c0350da1)) (q (w 0xd44a6446d806a 0x264c0e58b3688ff 0x28c4537448580c2 0x2c3c06c8150893f) (w 0x90447244a5852e 0x61c54e82970532 0x49e01a812689cb 0x1042095c0350255))) (q (q (w 0xd40944411806a 0x4b601a812c8253 0x10d221bc035086d 0xd42194435806a) (w 0x105601a84148867 0x104a20bc035082d 0xd421d4413806a 0xe1e01a83868877)) (q (w 0xe2a1c2c0350709 0xd4468438b806a 0x14de01a88128a0f 0x252a29dc03512b1) (w 0xd44b5453f806a 0x158601a89808aab 0x25d22bfc0350b15 0xd43694587806a)))) (q (q (q (w 0x162e01a897e8b13 0x1a2a2cac03512e5 0xd401e45b9806a 0x173601a8ac4807b) (w 0x18922eac0351421 0xd441345e1806a 0x143601a850c8bcb 0x20a22f3c0351011)) (q (w 0xd44bb45e9806a 0x17fe01a8ba88be7 0x1832301c0350d9d 0xd43b2460d806a) (w 0x184601a8bba8c1f 0x23ba30ac03517d1 0xd448e4625806a 0x190601a86c08c77))) (q (q (w 0x1b2a321c035181d 0xd40b74645806a 0x195601a8ab282df 0x26e20f9c03503e5) (w 0xd416d4657806a 0xf1601a83c485b7 0x275a30dc0350c35 0xd43bb466f806a)) (q (w 0x1a2e01a88068cef 0x1a5a1efc03507bd 0xd46054693806a 0x1a5e01a8b048d2b) (w 0x1efa04fc035013d 0xd4410469b806a 0x1aae01a89028d3b 0x268a357c035109d)))))))) (q (q (q (q (q (q (q (w 0xd42fa46b5806a 0x1ae601a883c8beb 0x2c4201ac0350c25 0x171c0934613804a) (w 0x24e421b80c30cbe 0x1e5a21bc347084e 0x169c24246bb8b22 0x1cc104803c890b)) (q (w 0x194420a407380ce 0x1b062c8878a8d7b 0x1c12363c5910ee1 0x1b3606686cb8b22) (w 0x732367c5910f21 0x265c1cd41cd889e 0x1b4e0db88368da3 0x1cea36ac137111d))) (q (q (w 0x16443c446d78b22 0x1c6e06586ca8dff 0x10a424480190691 0x126c494838507a2) (w 0x105c20a87f9092e 0x170c326867110ca 0x1c6c365880d0b82 0x15442b484b107ea)) (q (w 0xe7c239812f0626 0x1b0437f89ed0d9e 0xc1c49281c108e2 0x10ba1a4c6bb1656) (w 0xd2635d83490ae6 0xf21e8c1370dc9 0x2d2c0b483f58416 0x2094494849b00ce)))) (q (q (q (w 0x1cee189839f10ca 0x16443c989650e3d 0x1544609475f8dfe 0x1e223b0c5690a3a) (w 0x73412a8347132a 0x26540038ad2839b 0x19c54542eb85d6 0x2194412838b0936)) (q (w 0x2bec1a68b230cb6 0x7340d881b7007a 0x1b3c3c9871f01ea 0x12c417585910dfe) (w 0x29bc2b8876113ce 0x10bc1a484490d76 0x131c2b88966839b 0x7361a486bb039a))) (q (q (w 0x56a3b2c5710f25 0x29bc0a184c7063a 0x182c525841a82b7 0x3c607884368c17) (w 0x21da21bcb390289 0x5c436389510b56 0x19c424d8437007a 0x1c7c0978a890b82)) (q (w 0x1d2c23b839900ce 0x1644367871f01e2 0x12c425f860b061a 0x4bc0ad8b190ec2) (w 0x73403084770e96 0x10bc1a484490d76 0x1d7c39d865a81e3 0x1b3c258851b0ae2))))) (q (q (q (q (w 0x15444f686c10ad2 0x1acc53781c10dfe 0x10bc07883c1076a 0x3c61a484490d76) (w 0x2bd20adc88d082d 0x2b640d281e70b22 0xd120e0c3c11616 0x7020e6c0290042)) (q (w 0x131c2b4856f0aa6 0xd2435d80f10b4e 0x70616e872881e3 0x105a1a4c5a708e1) (w 0x10de39d83130c9e 0x1c222d5c5a71249 0x1ca2327c72316c2 0x10dc38881c10d32))) (q (q (w 0x70653b81190c9e 0x118221bc5c70251 0x10d2230cb2b065e 0x1baa21ac2c90af2) (w 0x5a425e457980de 0x196e038812a8c9f 0x145428981d90975 0x144e037812a8977)) (q (w 0x2e2234cc9ff1765 0x1bae4dd87bd04ea 0xaea24fc457093d 0xc345d9473b84ea) (w 0x200c4d3475f895a 0x17c401e476196ae 0xbd414c820f0ecf 0x196a3bbc2f7177e)))) (q (q (q (w 0x2d042b647bf8186 0x200c09447c1856e 0xe6a3fec0ef154a 0x36446548018106) (w 0x15b4263876a900b 0x1f45d9476b8ade 0x20264548bb2900f 0x1bda407cabd0995)) (q (w 0x3bc09448118456 0x207e0d2806c9027 0x208615b8b4116e1 0x208e003800d01bd) (w 0xfc00e81971531 0x4a40fd81f9014a 0x98c2e385eb0256 0x274c0f381aa814b))) (q (q (w 0x209e27e885a83cf 0x188417c80a505ed 0x20a62e3857e814b 0x22642c34831825a) (w 0x20ee0068a009073 0x195a41ec6210afd 0x4e438b48418362 0x6dc2c548478f2e)) (q (w 0xd8e1b88362909f 0x1e32110c2210ffd 0x32c38247ff94ba 0x215e09b870490ab) (w 0xd52431c0db10ed 0x19242b14355876a 0xb922b1cb930a8a 0x12ba172c929112a)))))) (q (q (q (q (q (w 0xf3c23f4649830e 0x21be1e7843a90d3 0x1bd219fc33f0875 0x3fc21a487580e2) (w 0x10d61a38aaf0362 0x3c42938a411249 0x1b1a442c8a706b2 0xb436580cd146a)) (q (w 0x2b542318009005e 0xd1c2178449061a 0x249452189950b4e 0x131c1da80f10a4e) (w 0xd6445386c1110a 0xe6c03385fe88c7 0x29c4430812f08c6 0xd1c219865f0b8e))) (q (q (w 0x149c52183b5132a 0x10bc07883cf0892 0x1b0444284c70b4e 0x118e1ac8925114e) (w 0x42c20b80e50d95 0x197c32c85bb0c9a 0x3d42ea82dd114a 0xd6407883cf0e3e)) (q (w 0x3962178591114e 0xc4c2248477025e 0x1bfc2938a430d9e 0x3c4360847108c6) (w 0x169a2ddc8a706b2 0x149c23885bb148a 0x16ee453835901e2 0x11c42dd8a4514dd)))) (q (q (q (w 0x229c1ac80f10a4e 0x17562c887928b77 0x3c432cc5271481 0x105a32fc359114e) (w 0x24a431c864d0e36 0x1bfc36086cf0626 0x1c6e033839f08c6 0x8c4442c1fb0079)) (q (w 0x140427e851f041e 0xc3425681690342 0x1a8c2f588651766 0x26d423c852f0d4e) (w 0x26ec2a185570ade 0x1bfc45380f10e36 0x1acc1e0839f08c6 0x13f603383590b76))) (q (q (w 0x10ba21bc4370c7d 0x3c427e83cf0aea 0x13f636088a706b2 0xa5c2b380b10811) (w 0x1b1c14a85d3146a 0x3c4293846f0d9a 0x30c1ac86b3114e 0x39407386ca8d47)) (q (w 0x1a8c239844914de 0x10bc1e782e5082e 0x19c424d81690aea 0xc4c49486390c9a) (w 0x13f425884bf0d9e 0x1b0445380f100ce 0xf041cf84630dfe 0x4fa072c3590b76))))) (q (q (q (q (w 0x702073c6371142 0x2d540d886df056e 0x1b5c1a3803d155e 0x146c0738929070a) (w 0x221c4be856d0962 0x3941e3839f1482 0x1acc2028a6f0892 0x149c52186cf0626)) (q (w 0x10bc1e784630dfe 0x1b042dd83c10b4e 0x39e453835901e2 0x14ca0e0c5910dc9) (w 0x194c32586070d3e 0x3c43668249082e 0x2bc2172c8a706b2 0x146c2ab899d16aa))) (q (q (w 0xcec2b787bd0ada 0x3c0058b748937 0x2d5a299cb5509fb 0x1b5c5d9863f0b8e) (w 0x126c15b8533007a 0x149c17286c70676 0x1acc1cf84630dfe 0x4bc07285bb078e)) (q (w 0x10bc1e780e708e6 0xd6407886c10aea 0x1b5c44940e7914e 0x147c01e86a7041e) (w 0x5a40d085330a5e 0x150c2ab847909ba 0x26ec4da87bd095a 0xc3418986cf097e)))) (q (q (q (w 0x15d421783cf01ce 0x1b0445380f101ca 0xf041e384630dfe 0x3961ac85bb0d66) (w 0xc34189840d0d9d 0x1bfc36088a706b2 0x4bc23440e788c6 0x12c432f84730d96)) (q (w 0x1754360847b092e 0x18e4338863f0b8e 0x39424380e71766 0x1bfc45380f10a4e) (w 0x118c1ac83c70dae 0x37a172c5bb073e 0x1b1c4158297085a 0x1274120824902d2))) (q (q (w 0x18e434f86710a62 0x11ec07383bb0c6e 0x10042a18a410baa 0xb9401e86b30ad2) (w 0x3942438a0f0d9e 0x16ec1e080f10a4e 0x10361ac88a708c6 0x13f41188aa114f5)) (q (w 0x2c842068bb300ce 0xf4073839f0dfe 0x121c50786cf05ca 0xf04078852701ca) (w 0x229c2b4855708c6 0xb961ac85bb0d66 0x10bc1e7843915bd 0x1b042b4854305ca))))))) (q (q (q (q (q (q (w 0x11ec073839f0dfe 0x149c2438a0f0d9e 0x175423185bb0782 0x229c1ac80f101ca) (w 0x19d431e8bb485cb 0xb94206c4b1092e 0xf1c0e0839f0dfe 0x283c367847b01ce)) (q (w 0x16ec1e08527090e 0x3c407285d508c6 0x15ba172c8a706b2 0x1b3c23d82e5081a) (w 0x118c37f80e7141e 0xf1c0e083c1073e 0x3c429384870b76 0x3942ea88a706b2))) (q (q (w 0xf645cf80f081cb 0xd6445380e50d66 0x149c522899309a2 0x3941ac83b501e2) (w 0x1c40e040e7914e 0xd641da86ff078e 0x228421a843a85cb 0x2d5c07f85bf10e2)) (q (w 0x25f407385d505ca 0xf2c1ec8401085e 0x3c42938a451326 0x1acc1da88a701ca) (w 0x196a073c12f06b2 0x30c18680711012 0x39c375841f0836 0x3940788527025e)))) (q (q (q (w 0xf1c0e0839f114e 0x39e1ac83b50dfe 0x39c2398a430395 0x39452283b50d66) (w 0xd6445380f10a4e 0x1d2c2c8887681cf 0x29142388a43090a 0x229c1ac80f10a4e)) (q (w 0xadc02d80e701ca 0x8c52084c9100a 0x51452184850c16 0x11c4202856d08ee) (w 0x39452280e714e2 0xd6445380f10a4e 0x19411b834280b7 0x64c0b28bc3007a))) (q (q (w 0x51402d86c70576 0x15b406182990046 0xc241ff8405083e 0x12c43678a7108ee) (w 0x182c1868a410992 0x3945228a43090a 0xd6445380f10a4e 0xe62011c0e708e2)) (q (w 0x118418584270136 0x29c42d3802300b7 0x11c4521848508ee 0x149c0728a4501ce) (w 0x8e1ac88a701e2 0x21ba032c14508ed 0x3fc21d409b868e 0x39e2fe828c81cb))))) (q (q (q (q (w 0x21da078c13908d1 0x2d142b441938166 0x72e21b83868383 0x2194238839f070d) (w 0x4a422a85c30892 0x9a4514428d869a 0xb9603385068577 0xbd21a1c06711f9)) (q (w 0x1a842334359907a 0x4e444543878a62 0x4e413c440d8192 0x109e134869084f3) (w 0x32c384442f8a2a 0x10de4268788886b 0x162415d88d30ab9 0xd4c2ef81ba8873))) (q (q (w 0x10ec0e8804106d6 0x197416582c7027e 0x14d435386a50b5e 0x4dc28342cb81fe) (w 0xdae09c88e686a7 0x160222ac651082d 0x87c15d44619072 0x126e432858888c7)) (q (w 0x15ba26cc4d90b11 0x162226ec5690e76 0x163c230452f9226 0x150c079446189de) (w 0x13661a684d881e7 0x10ea2aec8290251 0x20e42c245bb869a 0x7ec5bc81fc8bab)))) (q (q (q (w 0x5c0da88e88bbf 0x165409482c90076 0x161c438809d0b5a 0xe8c1d0862c8c17) (w 0x18de0d288ac8743 0x18e618986bd0139 0x175231fc22b0159 0x15142f945d585aa)) (q (w 0x88c11383be8be7 0x1e021dfc2f705ea 0x1214238464b852e 0x26401080328cbf) (w 0xd14256839b0342 0x130c18f84770ade 0xce09a895a8043 0x8fa04ccac11175))) (q (q (w 0x6865a3820d0102 0x189a1a2c1390e29 0x161a33ac0d901b6 0x113c39546a38046) (w 0x136e29784da8d4b 0x15fa297c0ff0f9d 0x9242c546bd9322 0x7de10f81f68d83)) (q (w 0x2a4a2c7c58f0139 0x10ac06684150c0a 0xc0426a87a28d8f 0xa7c38b46cb85fa) (w 0xb4460b81288d9b 0x171c069829b053a 0x15fc28382bb0c8a 0xb3c2cf46cf8046)))))) (q (q (q (q (q (w 0x1b5e08f886d058e 0x16542b08be30ad5 0x15fc2d786850dae 0x1dc03d856b8046) (w 0xbe436782d1053a 0x8c134861705ee 0x1b3e06486b88d0b 0xf7a36bc1870f05)) (q (w 0xd8a1efc29f0272 0x1f41c54363809e 0x144e09d85128dff 0x1c6e115880b13b1) (w 0xe1a39dc2310d85 0x6bc195438788f6 0x1ec44a987aa8657 0x20263d687b70f66))) (q (q (w 0x1e2a405c8a10d45 0x2723ffc7970ffe 0x1a4c3b6482b8046 0x20e642387ed0f2e) (w 0x20f603388291025 0x72a414c82916ad 0x90430641cb869a 0x79a426c0c30522)) (q (w 0xe9c5d9488797c2 0x223653187749117 0x223e15b855316e1 0xcd619a83390a1d) (w 0xc8608383211381 0x28ea287c5711469 0xe6a0becaf102fa 0x2fa449c39d06e2)))) (q (q (q (w 0x29b449d4895879e 0x2ac42bc418f831e 0x21342ca457980de 0x108e06c8422909b) (w 0x1e5a44dc3b70dc9 0x8c3c98791070e 0x22962648522870f 0x37a453c29f0e25)) (q (w 0x22c21f5c3eb07ca 0x87c47f48019002 0x22c60c0818e915f 0x22d632985c70259) (w 0x82399c3090e65 0x4c45e84021875e 0x22f62c889a6916f 0x307a12ac44f04a9))) (q (q (w 0x2dc21648c5860e 0x158e2c68562885b 0x116a3b0c5910ec1 0x2ec20f445b8292) (w 0x1ff609a87fc918f 0x2222151c2a30d8d 0x1c40046c78b22 0x165e2cb87769003)) (q (w 0xe223bbc58d1629 0x8c17b43898046 0x4ac2de86171113 0x1ad601186b49193) (w 0x17522f9c58d0be5 0x8c2e245918b22 0x175603e803c8b8b 0x2332465c20f17c9))))) (q (q (q (q (w 0x2db425748cd83c2 0x235614f835891a3 0x44e0978113034d 0x236638680c90ef1) (w 0x4240828045022d 0x2a140d4817e808b 0x45e07f85ba820b 0x44a0bfc19f1355)) (q (w 0x422022c12f008a 0x1b3c38441098096 0x2400680908227 0x16b4406878c833f) (w 0x195a2ddc09d0c8a 0xa8445e48e181fe 0x23964ab868691c7 0x44e3d681130ee9))) (q (q (w 0x1e343c484650dc9 0x32438244658046 0x23ae03e87b491d3 0x42602181090229) (w 0xc6a39dc2350e75 0x10a431883030002 0x193421d8a5d082e 0x1704225844d1142)) (q (w 0x3fc40680bf0b7e 0x2fe274820c8003 0xc0e1428605082d 0x26ec010823d08e1) (w 0x8f625f83b50e66 0x229218dc91b0f69 0x12c454145c1846a 0x6860e181a08c0b)))) (q (q (q (w 0x116a318c9270c89 0xb1c162803f039e 0x241460d837e8e67 0xdb422848a5863a) (w 0x1afc450862488a3 0x3fc134858711c2 0x23be14c835891c3 0x15fc310860112b9)) (q (w 0x1e4453087988c03 0x2baa479c0230f2a 0xb4c3c448fb89de 0x6dc3d949018e46) (w 0x242e0db86569207 0x2436386829f0f19 0x1de238dc13b0e35 0x4ec052491981fe))) (q (q (w 0x1e9401181af0dea 0x246e3ca87510fb2 0x24763c484690e09 0x1f8209ac1350e59) (w 0x1fb43e787e712a6 0x8e443e49238f86 0x2ff43c442398e96 0x24e62b9806090fb)) (q (w 0x12660ce81970931 0x2ce12980b3112d 0x216616988590065 0x6ba49dc0230afd) (w 0x25061db893d876a 0x1b920a0c1410f29 0x29f24a4c34110ae 0x816102832506c2))))))))) (q (q (q (q (q (q (q (q (w 0x212a1b0cb670415 0x28d24a5c877010e 0xbe017894d805a 0x2d6a4a5c8771296) (w 0x134447e803d0b8a 0xe6c0168765052e 0x22c22e2c087076e 0xedc46b85c5030a)) (q (w 0x171643b894b010e 0x141a3b2cbd90079 0x215e01180c310ae 0x18ec42782d9182d) (w 0x215c10982970482 0x1e3c03788490432 0x220400a87390f0e 0xa5e3c980230b12))) (q (q (w 0x60432a893d031d 0x6dc14b81690316 0x1e4c372802303da 0xe720c0c8770eca) (w 0xf3c21d8347005e 0x27432e85710f2e 0xbe3c680ff0046 0xbc01280270a1d)) (q (w 0x171443b81810aea 0x1bc052402f8f16 0x2b342394181843a 0xa5e03786f4831f) (w 0x15fa16cc3731309 0xddc16c43738302 0x29945f1836a85b3 0x1e943ec875114e6)))) (q (q (q (w 0x188410f850f8e2a 0x20ac2bf82bb0b5a 0x171601e80150046 0x1d96297836b0e29) (w 0x1884349850f0c89 0x12fc52c450f8afe 0x26dc2b98a909163 0x1c4df8a2691af)) (q (w 0xb644c4493d936e 0x4bc15d42d988e2 0x249c031845d08e6 0xa640468abf0476) (w 0x15441b3856d073a 0xb641db81070752 0x8c57c85db0016 0x296426283290316))) (q (q (w 0x24f40038009005e 0x1f3a005c8b111ae 0x249c21780638cee 0x13f211dc4b1007a) (w 0x2342da81bf0f82 0x121c52c84c50316 0x502005c9b70016 0x2c493823b085e)) (q (w 0x29642588023076e 0x24f40038009005e 0x2e1cf88b111ae 0x248411dcc1d08ed) (w 0x2e52c84c30016 0x1b4216cc0090a71 0x9c1494329820e 0x154416c8329004a))))) (q (q (q (q (w 0x21c0e68c1c804f 0x2d3c17541cd88ee 0x7341908293800e 0x41c013856708e2) (w 0x11c2013c00b0aa2 0x41c00583210526 0x29bc26385c4839b 0x15b409781450532)) (q (w 0x2342b4847708e2 0xbc08381cd010e 0x9c01880070012 0x263c2b88366810f) (w 0x21c18383090b62 0x9e013800b000e 0x22f4043c8031019 0xa4e0a18bf0839b))) (q (q (w 0x16542d68ba7013e 0x262a16cc0231056 0x16d403f88fd09d2 0xbae003808d030a) (w 0x164216cc0c305b1 0x250429084ed17ee 0xb54524850f041e 0x188441585ad002a)) (q (w 0xbc01880230afe 0xbac01e80070012 0x63c0d34027804e 0x2fe401382eb825e) (w 0x83c5ed8926804f 0x8c0d382f68643 0xca61db854d05aa 0x155c15d82991385)))) (q (q (q (w 0x11cc2d8812f0aa2 0xea41d780230616 0x4f417b44c590f6 0x1314238845705aa) (w 0xbc2bf86210652 0x2c01380070012 0x261209ecbf90046 0xca623880270882)) (q (w 0xedc190808d124d 0x2fe4017813d0652 0x271209ec0070012 0x2fe4013813d06ba) (w 0x9447a400b8016 0x4f633b87ca804f 0xf5a190c00717b1 0x17e438f432987ee))) (q (q (w 0x58c4a3435d8f2e 0x12a40d684ce898b 0x20dc60a86a88a1f 0x59a29cc1b71092) (w 0x5642e78c1505d2 0x14e410a821b0b3e 0x1e4a174c1b7179a 0x2b2229cc6f30456)) (q (w 0x8e2280ca150a02 0x155e0308239864a 0x1842ab89f11209 0x13244f5856e8acf) (w 0x1acc1e089de8993 0x7ae0f589928b6b 0x1b622e2c0c91019 0x2c9c14445cf8ec6)))))) (q (q (q (q (q (w 0x244a6428987b6 0x1aa65b688d1065a 0x1d7a368c39f123d 0x2b82101c0670406) (w 0x2dec3a646358c6a 0x2f8a3afc149029a 0x1f2e095812700d6 0x20de2398b8708ed)) (q (w 0x20460a188110f2d 0x2aa458ca73182d 0x8c13448d785da 0xa9416f835891eb) (w 0x1cbc076859914ca 0x4a406280c70526 0x171c03e8ae3014a 0x1e9c3ed81810dee))) (q (q (w 0x211c011857f0eaa 0x3b63b687970e2e 0x20641a482d90529 0x1fc400585231616) (w 0xa641578783041e 0xbd45e088390c8a 0x3b43db83b70c42 0x1e9c3ed81810dee)) (q (w 0x211c011857f0eaa 0x3b63b687970e2e 0x1bdc0768293117d 0x1d54423857f0302) (w 0x8c3b687db0f4e 0x2a421d40ed8f2e 0x27432e80f90b2a 0x165415f828081f3)))) (q (q (q (w 0x6062bf86070192 0x237a16cc2f70f2d 0x1b343c142df83fe 0x1c5c15788bc85eb) (w 0x1d5605687968d9b 0xa6415085f10f05 0x3b40568359041e 0x8223b6c2d50d76)) (q (w 0x3bc16e80ed1082 0x1d523d3c6bb0e5e 0x20f43d3812f041e 0x1e9e39786bb025e) (w 0x1f4216cc20f05b1 0xb5432b48198aea 0xe6241cc6bb0f2e 0x6c441c483d876a))) (q (q (w 0x210613588969073 0x247e1ce805511b9 0xb84230826506b1 0x211c45e42659166) (w 0x12fc5f342e18542 0x82c54a839a9243 0xe4425349278a46 0x8220d5c1ab097e)) (q (w 0x108249ec0ed1072 0x1fc24a3c8470f7e 0x175e14c85d70f7a 0x1d523b0c0710ec1) (w 0x252e1078755908e 0xc3443280731765 0x1414253858903c2 0x1edc35d894b090e))))) (q (q (q (q (w 0x1e5c2eb8760929b 0x1edc42385750fa2 0x11c41e386f7124a 0x249428b894c8baf) (w 0x1bdc1cf8b2b0612 0x175e2eb8471078e 0x216c3f8876d0f2d 0x175e4a588470bae)) (q (w 0x1b2431082e10f2d 0x13ac3c184ed0eee 0x81c1b181871266 0xb7423b8839127a) (w 0x106c3d3857701ea 0x1fc453783ff0e5e 0x290c3e88a310616 0x3b42eb8bf5065e))) (q (q (w 0x1a5a170c94b0f8a 0x27435885ad0186 0x15d45188a6f0792 0xddc237843d040a) (w 0x252c3e2884701da 0x11dc102c2e10d76 0x1e9c5188a70865f 0x8143e28575065e)) (q (w 0x127c16e872e840b 0x1fa42c388991256 0x1aec3e28449040a 0x11ca102c2e10fda) (w 0x11ca197c2050f4e 0x1fb442380ad1022 0x1e5c197820505c2 0xb8616a8596840b)))) (q (q (q (w 0x29220bbc17708e5 0x211c2ba87d1010e 0x1c5c10280cb0f2e 0x9e436b8206810f) (w 0xb5401187171072 0x1e5c0768087041e 0x21c07f8818810f 0x8c42388d4810f)) (q (w 0xcbe16a87170f06 0xb5419788ef0be1 0xcbe01180ed108e 0x16541ac82bf0ac1) (w 0xcbc3cb43638046 0x2a744cb8bdc865f 0x3b40c3828f095e 0xa6424382050816))) (q (q (w 0x211c3cb80870576 0xbd4011832f041e 0xcbc10788470576 0x22fa043c7970046) (w 0xb6418b420594de 0x211c22482050b0a 0xa7c45e42058046 0x9a430b88470e2e)) (q (w 0x251a17ac0230f2e 0x24a45d987c5061a 0x88c46b81b100e6 0x2b445e82d90336) (w 0xf1c3db86f705aa 0x211c3ed839f076a 0x185c3cb80870fc6 0x15fc2d785c704d2))))))) (q (q (q (q (q (q (w 0xbd4011809d0c7a 0x1e5c42386cc80e7 0x1fc401182690c2e 0x1afc30b8205148a) (w 0x11c43cb802304d2 0x2044565407380e6 0x204c5ab872f0fa2 0x235c0d8820900ce)) (q (w 0x83c1128229117a 0x211c07687db0eaa 0x185c2c785ad0f2e 0x1fb42bf85af04d2) (w 0x1ce17a802300e6 0x422043c04b0325 0x9b41398823093e 0x3b65cb8897030e))) (q (q (w 0x2b840c9c4b10405 0x2bd41188795074e 0x21942dc871f01da 0x21c4450889911a6) (w 0x3fc09685bf0b86 0x15c403985750f1a 0x22c04087890dca 0x2bfc061802310ee)) (q (w 0x81c1078067172e 0x3b644b88bb030e 0x4fc0f181e50e81 0xadc450801106ba) (w 0x158c09687990b7e 0x2304039878d01fe 0x4fe14c85710aea 0x1e343ff80ff1169)))) (q (q (q (w 0x1e2c09f870483c7 0x21c07680d9015e 0x22ec1038aff00ce 0x225c0618b97030e) (w 0x45388132810f 0xe040448a250722 0x139c46880730f1a 0x15c42ba86a91182)) (q (w 0x1344248878f0f0e 0x61c252878b0186 0x225c04381c30e0a 0x1e3418684f48003) (w 0x10ac039857511a2 0x1b7c15b87990ae2 0x1c14000820b034a 0x6fc0e184a50f16))) (q (q (w 0x2e5c14c8187010e 0x21e09b812a8003 0x2e743cc842b0d39 0x12bc382878b0962) (w 0x945878b03095a 0xa640008007005a 0x61c0118897172e 0x3b6011869c8003)) (q (w 0x8dc372807110ad 0xb140ec859e83cb 0x1a442d78be30a22 0x1e54134857f0b16) (w 0x12c407682b103ca 0x1e2410784ad0362 0x54015802d0c26 0x28d443b802f04b6))))) (q (q (q (q (w 0x1e1c39c802304b2 0x412081870f1e 0x26c42738afe8057 0x61c1278b49057a) (w 0x208c01540ed8002 0x156c0c380ed146a 0x3b624d888a8057 0x1a4443281930a29)) (q (w 0x83c1d382690b12 0x15d406581e28327 0xae457a8b0300ce 0x61c006824f1692) (w 0xac3cc878b0002 0xb142be853083b3 0x1a442d7869f0a22 0x11e4134857f0b0e))) (q (q (w 0x12b425781b10962 0x83c43b802d0c26 0x20842f887950342 0x28d40b18165056e) (w 0xac3cc81d904b2 0x412081870046 0x32c09f402b80e6 0x6fc581820700ce)) (q (w 0x2bd400680b90162 0x1f044ee8b4904b2 0x61c015842b0f32 0x1d6c382878b0002) (w 0x2c740d68b6a8057 0xb60c385f1040e 0x2d2412c80b5118d 0x146427540b182ca)))) (q (q (q (w 0x93c0af81a1009e 0x18a40c480b10d86 0x15c440f8001030e 0x15145d540b19176) (w 0x1b9409b87990256 0x68404087051042 0x28d45b480c3152e 0x61c361824f04d6)) (q (w 0x15c403980010482 0x64c3c440b980ce 0x1b9405a80bb12da 0x8bc5a482590f2a) (w 0x11e405c81650462 0x61c01188bb0162 0x2c62b8881f0002 0x22b412788631469))) (q (q (w 0x61c40f80b10386 0x26c2058c5710002 0x9ac0df86c309ce 0xac05885f1040e) (w 0x1d6c0c380010ae2 0xe2c27c8af68003 0x1e4c0c38789065a 0x1d6c324830d0002)) (q (w 0x1e2c06580868057 0xac0448aa90dca 0x15fc2c485c710ca 0x19c0c380230e0a) (w 0x1d6c00084871582 0x13456081c902ba 0x1f02015c001090e 0x196a043c75b030e)))))) (q (q (q (q (q (w 0x171c38280b1826e 0x1b941cc87890afe 0x21c26782370a36 0x3402a8a350186) (w 0xac10588fd115a 0x18a40c380230182 0xae3ad8001090e 0x21e283808907a1)) (q (w 0x22c3c489490cdd 0x1b9406188bb0046 0x121c08284cf046e 0x61c01582070002) (w 0x10ac36a40b58eb6 0x57c06c878b0e0a 0x8c43728af5016a 0xc343cc84cf046e))) (q (q (w 0x4140c382070c92 0x19c00084870132 0x2d63ad802b1176 0x36419680870e09) (w 0x30c03381870046 0x2e631a888a810f 0x22c04087890dca 0x156c330808710ee)) (q (w 0x12440118277016a 0x192418686290962 0x19c00084870132 0xac103820f1176) (w 0xd4a043c75b030e 0x1e24554878b0196 0x1e5437287050172 0x9ac57a873b045e)))) (q (q (q (w 0x83c0438a9d112e 0x22ec103810500ce 0x1924258830d0056 0x61c01184870c52) (w 0x225a015c0010eb6 0x22c43b825310ae 0x21e3ad802b011a 0x1c7a046cb6f0829)) (q (w 0x24e43c681090eb2 0x1c1441181370ae6 0x8c4007826d04e6 0x1b940cf8091168e) (w 0xb204cc0250f12 0x225c135873b0a7a 0x43c981ad0132 0x61c01586e5010e))) (q (q (w 0x1024595402d8eb6 0x225c41184191272 0x3c128827504e6 0x24412f8b470462) (w 0xac01688b90052 0x1b94043875b030e 0x17c4128873a8053 0x1d6c014802d972e)) (q (w 0x2d9443b40298056 0xac3ad8187168e 0x12c42138ae08123 0x26637287950046) (w 0x26445c830d01d9 0x1e543ad8023041e 0x1b9404387890052 0x1b94043819f0122))))) (q (q (q (q (w 0x60c0d28bec8053 0x76c015823f010f 0x61c014820b1176 0x250c06f40918eb6) (w 0x26602a800d000e 0x2d649c82a908e5 0x11e42b98af709b5 0x2643c480b5065a)) (q (w 0x8c0038051008e 0x9cc13681b10f26 0x94444b802d0002 0x76c048823515ea) (w 0x61c014820b1176 0xa447e875b0056 0xa6000875b030e 0x1052023c0710f11))) (q (q (w 0x11e432884db0706 0x2643c4832d013a 0x8c06187050856 0xd0c00381b10f26) (w 0xa403388bb030e 0x2463c580010eb6 0xac44b817f16d5 0x1d6c0c3820b1176)) (q (w 0x2bd4447823e816b 0x2d40488799010e 0xac0008343000e 0x19c10588bb03b6) (w 0x21e3ad81870052 0x6a445c8325008d 0x2460c380670416 0x225c2528099008d)))) (q (q (q (w 0x21c0488af504a2 0x19c45d820b03b6 0x1d6c0c386e50052 0x23945bd40298056) (w 0x24e43c68789008a 0x6c402a85731286 0x3644df80811176 0x30c13680010f26)) (q (w 0x143c23c8273112e 0x9445cb82b7030e 0x8bc1198af50056 0x116014875b046e) (w 0x27434e86510119 0x1e64022878b0856 0x30c14c82b70e0a 0x2bd41288897172e))) (q (q (w 0x1d6c011822f0466 0x69a022c0290056 0x171c095812f021e 0x1e5427784d70d0e) (w 0x21e40ee81df10b6 0x1e4c49882b7173a 0x2cc03381b10be2 0x225c05780c30002)) (q (w 0x94c252832d08f2 0x81c5a3802b10ee 0x2140c3820b0112 0x2c843ad8029008a) (w 0x1d6c00080450be2 0xa60f482e68003 0x1ca022c57100e5 0xa4c36c40478ae6)))))))) (q (q (q (q (q (q (w 0x21616e86028103 0x1b62043c54508c1 0x4bc1b9408d843a 0x24638787070dfa) (w 0x22f42c1812f1459 0x163438280e705aa 0x9a431086bf0e32 0x26638c858d0afe)) (q (w 0x11c459583db03d5 0x15c43a9409d924a 0x1841da835b134a 0x1514039809d0ae6) (w 0x19ca057c7190132 0xc1c059ca69114a 0x1841da874b015e 0x1514039809d0ae6))) (q (q (w 0x229204cc7190132 0xdd43a940af860e 0x2bc1ad8a6f134a 0x2fe443089510ce6) (w 0x1ca04cc3b50132 0xb5438c80990c06 0x149204cc4490e0a 0x1914030820f1772)) (q (w 0x180c09784ed00e6 0x121443383c10b22 0x1c642c684490132 0x160204cc70505aa) (w 0x1afc153847b0d12 0x88c113850d089a 0x9a4301864506b2 0x1b641e5870d0a8a)))) (q (q (q (w 0xf1c0f583d900e6 0x11c4595809d025e 0xb5404c8473124a 0x1bf438c858d0e0a) (w 0x1c1204cc7110a12 0xa642bf8621117a 0x7ac09780230ed6 0x26423884730776)) (q (w 0x121449c8a44816b 0x291205ac099016a 0x1c12059c3070166 0x4bc49284050c02) (w 0x1bec02d88610046 0x1d2c059834914de 0x2d44928861076a 0xed411c405b8132))) (q (q (w 0x2ce3f985668133 0xffc0598bf513f5 0x17ca059c4710836 0x21ac38240b589da) (w 0x148205cc12f041e 0x290c38c80b9016a 0x1bec386855700e6 0x2cc1918a6f0b4e)) (q (w 0x16c23884770892 0x2d61208b968167 0x1d8414c80e70a7e 0x1c4048803d01fe) (w 0x264384812f0e0a 0x2cc1e386d900b6 0x2b7a048c7190b1a 0x21437d40b98936))))) (q (q (q (q (w 0x244239844908ba 0x1cc05986b30e32 0x1c243b08704810b 0xf1c36c805b0132) (w 0xa64239812f0166 0x16c04287bd1486 0x2b241458b1a810b 0x1b62048c41f0f7a)) (q (w 0x20dc09783c70cde 0x107c04c87090186 0x1acc042870d07b2 0x1c642c6805b0166) (w 0x264243842d0122 0x107c1e085a70776 0x1acc042870d07b2 0x1c342ba805b0166))) (q (q (w 0x2e43864085810a 0x163438487130ae6 0x1c6420d830d0ae2 0x1acc04289ed07b6) (w 0x16c04c80b3073e 0x2162b8871280b7 0x213414980ef0df5 0x1c5417b822b0db2)) (q (w 0x246382802300b6 0x2ce115813b0159 0xa6434a80910e05 0x1bec0d3803301de) (w 0x185c05986d90526 0x16c38a82d504d2 0x24603987050046 0x20205cc187168d)))) (q (q (q (w 0x20638281a70276 0x289c38680c30d71 0xddc2ab40ed9722 0xa24261830b0b4e) (w 0x41616a844902c2 0x1c2436c8761148d 0x154414c8a6b077a 0x24404085690ade)) (q (w 0x1b62084c4710e0a 0xa2418783bd0456 0x11c41cf81090962 0x2440408705020a) (w 0xd62082c05b0e2a 0x1c14084c02301ce 0x13bc2408712821f 0x83c0d48511170a))) (q (q (w 0x19cc30e8b4711a6 0x43c4a88597030e 0x1c54382802305aa 0x20402d80ed0962) (w 0x4fe08280230122 0x1c4c384837b148d 0x2bf455d84790d02 0x165c0c386290c2e)) (q (w 0x1c1409f82d5021e 0x16c38a80910102 0x30c4414105820a 0xd626f80350e1a) (w 0x30c1f5880d0e19 0xd43848ab713a2 0x87c52486170b7a 0x8c07681050e02)))))) (q (q (q (q (w 0x1c5404880810e0a 0x190c382403580b6 0x3b602d87150102 0xedc044824d0ce5) (w 0x83c36c895117f2 0xb5405680b3021e 0x1c5404880810e0a 0x3b6076803d00b6)) (q (w 0x41616a8a191179 0x3b44628a6b0892 0x8c02d86170d7e 0xd404080910e0a) (w 0xe7c1de85ce81db 0x16c38a88c508e2 0xd404080910e0a 0x1184459854a821f))) (q (q (w 0x38c16a876f0746 0x1c6425980ad11f6 0x1c3c38386fd021e 0x16c38a80810e0a) (w 0x1a4430b80350e22 0x21447a80ed0e12 0xff417140858122 0x160c077810b09ee)) (q (w 0x1bec16a8a49117a 0x1214030833308ae 0x1afc07680850892 0xd447a86170b6e) (w 0x1bf404885270102 0x16c38a870f0e0e 0xdea01ac7050046 0x1a6432d405b88f6)))) (q (q (w 0xbbc32a408180e2 0x7bc16240858cae 0x1732048c249156a 0x6dc0b740e38492) (w 0x90c12382e881db 0x3b42f589130492 0x1dd2085c57f0b12 0x1e02087c6e300e2)) (w 0x9fc715019a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127005874454574),(1,282282671486287056044596518944),(2,1582191371073917348503010435743750),(5,136903090692231),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(16,136904701501641),(17,129),(19,114363102060679),(20,1121528813870096564),(21,1089998115698114606),(22,8966203114338980913327),(23,7896138809285666750528),(24,1753174),(25,1441222253865271325),(26,1761304),(28,2028404388097315963414624241598479),(30,1425454),(34,1925234),(35,1794162),(45,109412029935226482185691215),(48,1094496220117393614),(49,8855419001676365160480),(50,13959921808),(54,1089972277175771305),(57,1982578),(63,1089971726882881671),(64,100955858443749603603120145),(66,38688024516089990613311514),(67,544998784414605372),(70,648554083757973528),(72,777520040665260330118545809455),(75,13892821137),(76,132506655056079),(77,12766061192959392145434),(78,1094507216039018711),(79,10552519474048621871126),(82,71947061667895796566125446952206467086),(85,6368958896100940936211556945182760),(86,4362469408),(87,1085485721589457035),(88,1288072925815160849),(89,7583834129),(90,1040432681274695731),(92,1040432131049119883),(95,1058457524607697038),(96,1089998118584770729),(106,1012721393541574235948188811274),(112,14362787991),(113,63226281123882),(114,190221619183690),(115,16644489273),(118,316944992512378124261841559586),(120,10551929466764516515865),(121,13651694059682874056754),(124,576510785048805395),(130,114859759901063627844100128),(131,14228791503),(132,1116992767508578336),(133,316946806159515091672517435426),(134,1094492920978464918),(135,927841588460568591),(137,8043708257724751527968),(139,1558304301049856079),(140,14362787926),(144,13577312602188029632529),(145,8043708236834030223382),(146,94909310735715783997251610),(147,157232310468630),(148,157232310468622),(149,157232310435854),(150,157231907782670),(153,10470162465),(154,1080949679992610849),(158,8486484114704615989280),(159,1080963973643952151),(160,131951059927073),(165,14630256667),(167,91819019944070),(168,94018043199622),(169,828762946549137542),(170,124804368777350),(171,1630362445917470767),(172,14905419600110310195234),(173,1292580927314640918),(179,194621209362531),(182,2089335797133173826439968242941962),(185,981870486714064929),(187,16174547101),(188,10847144907794660253702),(189,10847144912192706764806),(190,8633900484195738050732),(192,4722641233236931641369),(198,8523413684433464967302),(199,13892845725),(200,1035927981128999046),(207,113259563843727),(209,75264524655623515695136942),(211,1277985),(213,75264524642109966758838415),(215,131951059410991),(217,8966158069548157690003),(221,10994736874783114616842),(224,9187577553474702426318),(226,9187564043226314350774),(227,128654538801323),(228,128654404575370),(229,32342123342444148608417806),(230,409863303976976406),(233,66801232157986431163744398),(234,13208620921142909927527),(243,1121528813870252205),(245,1035946125889773774),(249,3288653839),(251,11142342363015744405542),(256,584378731421040985658298343599),(272,1360149213027319825),(285,13960282256),(286,1121528814138876111),(298,481935193209651229),(299,133053122248883),(303,1085468127255666827),(306,67959377712739882749833610321031610400),(307,1058442681200550027),(308,3383424),(316,4722659249834464329753),(318,1121529914053157045),(326,3948013102772791754766),(329,1286289),(331,1080943082922696719),(337,4464630027628312977433),(345,2028399433919380983149711151349784),(346,2434136759790973803798492227059736),(349,576496490189815840),(357,284758249185828961998302756910),(365,188022327369750),(367,72846414752939236207714471),(368,11806956639300933394464),(369,19940793260981850140194676532354359330),(370,78623671582742),(373,1695777),(385,26297162157928486757777430),(392,66497856824778177679360139),(394,16617114724944771795730637837180223498),(397,8855473096552094556231),(400,1053956124540526727),(403,7933036814230610911367),(404,12470512455318239862802),(405,11142914397690499817514),(406,8523413693231168536710),(408,4746653365566915461945481910894726),(410,13577380161132188737607),(413,136905372393641),(415,1292583126337929242),(416,9664208929),(417,1053938531213328399),(418,131948912058401),(420,14698545352),(423,9187568551774012473544),(426,108207753172554966517997666),(428,576496490458316832),(432,74962293209700666021634190),(433,292764765795909654),(437,1288077326546059289),(439,131948912238615),(441,316942875637810693649788567569),(446,995408229000396939),(447,1085485721589465289),(450,1504246261309063238),(451,8929278100439850025010),(452,1116992767441387542),(453,1504245711217672206),(454,1080961228623446157),(455,1441187618913452064),(457,66499000698578623949652111),(459,1855518784631537696),(464,123314603015258981840576578),(470,116562259992721),(472,1085496166949920910),(473,954876934080757899),(478,14228791441),(479,64474048483590812123112580156039102481),(482,4722659249833927426065),(488,79169132437529),(490,12470404365078758055954),(491,12470512451469814947858),(495,292764215704494094),(500,131951865233469),(502,8043735295270132564114),(506,96768164479022),(508,96723215973956399202172960),(518,4722659247085215596569),(520,1540279456911474758),(521,1540279456911474710),(523,1540278906820018198),(526,116009685147786),(529,968389381894627475),(530,122408203798455938494070850),(535,576522881690370096),(536,282280555164973319511150526504),(537,1558296054712647754),(538,113255536771095),(539,1117005969499996217),(540,316949224232465717916732882976),(541,1558295504352788506),(552,269901155141203033518137425948),(554,1932092074401251350),(556,121510733349021),(557,262473513392659557448776220682),(559,1288072928499548177),(560,63779258589244),(561,4722875425365424463904),(562,981897978128629792),(563,3440768),(564,10551929466763308433433),(565,1693419988130267192),(566,544971292731113504),(570,132505916407953),(574,194620672491619),(575,576511335945879578),(577,15705358563),(579,16242262243),(585,16711614569),(588,1612345298024603689),(589,2744448),(591,1089998118249488541),(597,8892384600201830457510),(604,100065692762255),(605,4103511361042210280158765329497078970909524002),(606,891425031574052344718489354278),(608,132506856513737),(610,131953543487632),(612,136905372598441),(614,74962293200719305290121384),(615,9150666051479267508390),(620,4722852930459380867114),(621,576519582752784426),(622,136904768405672),(623,1288079526509010976),(625,130305953980587),(626,4685689757393953524971057843535898),(636,120410953146515),(638,810744151738220686),(639,9187564032779745624237),(640,9187564043223227007144),(643,70370891841550),(646,576524531696156754),(649,1288065230710161425),(661,114852675747837181495312435),(663,131956025983003),(665,8892389088408227872910),(667,38688024556625685391785998),(668,1053921485226065969),(669,2066283061724913516558),(678,120410483171473),(679,828762948831068275),(682,157232310493206),(686,70370891874318),(688,576491542320398358),(693,136123914217833421882641177194563043934214),(700,9150548910051005161487),(701,100065692762251),(708,3473536),(711,3506289),(713,13577348635934797389872),(714,70370891874326),(715,96722588789153246367678496),(716,14351864145614343323654),(717,8486466158039661658246),(718,14499438098204019736582),(719,14315123789751604543522),(720,14942159955973048975366),(721,15089733908562725388294),(722,15089887040847405711394),(723,14832853192),(724,3449143),(725,132505849684168),(726,3514655),(727,3547451),(728,1121530463741853896),(729,1058466322848276625),(730,8966203113791305687246),(732,114860719424489438063583261),(733,8043356909878238248982),(734,3383583),(736,1121528812326477993),(738,1288079524898275353),(739,3547423),(740,8855495627750747005067),(741,1292624905967648790),(742,4362485802),(744,138851822372180542020913183647253517320198),(745,1089987120582672534),(746,11677589519),(749,136905506611381),(751,91282754871981364071415822),(752,62129588469840),(753,1053968764360220736),(754,4722884455657577693222),(755,576496489652813853),(756,544999334170386520),(757,3547439),(759,2271877479334687806636249575604240),(760,1040432681274704047),(762,104580717454789893650120730),(763,1058466322915647630),(764,1558308699096408093),(765,3318099),(766,136351656190009),(767,1288149350664634382),(769,66528171753532),(770,1612416770911297606),(771,3547447),(772,1080981022718935184),(773,174242352316368503129206535781290741022738),(774,70372771119130),(775,157233853997081),(776,3473521),(778,62129588420650),(781,4722659247634904170513),(783,1059731987519132603201716748314),(784,3547457),(785,14942313105852063088706),(786,7708172342584394489531290641326106),(787,1080944184179867760),(788,1044962122311065775),(789,1116972981198831736),(790,15052993570294320398402),(791,9150404794861318774800),(792,72541969292404120854429728),(793,927841582420713487),(795,101716906614955),(796,4722830402015615115286),(797,576519580202450991),(798,3514703),(799,62126769307665),(800,62129588273200),(801,62126769430560),(802,576496490458251296),(804,1040455772025577647),(805,8855238887383789076534),(806,3449175),(807,891425033308082321392344514600),(808,3514711),(810,576487143736950822),(811,70372771053594),(812,136904768725107),(813,1288072926284922897),(814,3514715),(815,1035946125755531464),(817,175926222979120),(818,1396163716999209010),(819,1288077325875019802),(821,10847144907794660253719),(822,968387733029568659),(823,576504185160384529),(824,3449191),(825,80273610948632),(826,8855405529915917942896),(827,50032141525024),(830,8194979881215310306588647251050566),(833,3416427),(834,247611886577276425851256455200),(836,277331515939561726010775109666),(837,4464621008333423632416),(838,824254950418817166),(839,64685206127272410331078795),(841,508942496047685664),(842,576523978249003034),(843,1288149350664634390),(845,10552573555734372728864),(847,3416435),(848,3449203),(849,416),(850,1053928081825964123),(853,7600761190282103619606),(855,4722659247634904252433),(857,16174973137),(858,8929278100436763017254),(859,13208386729564038815782),(860,70374851346454),(862,576490992228941846),(864,576523977913352218),(867,4243043901718992781334),(869,199027308986435),(871,576510783773736985),(872,132498466873425),(873,11142315362309238030383),(880,172627352502301),(885,1121529364297343187),(895,1504245711217672239),(901,262471398731836522570574807046),(909,38689795547648900666179601),(914,1117021362126258219),(921,6368939089060312347606961734664232),(922,136903493353653),(927,927821796849270862),(929,1080983767806246939),(931,981864992377716826),(935,74962293200719307437859016),(943,1630431714076123171),(945,4169446089803314757649),(946,10552618593926716776513),(947,1040432681274703918),(948,1842008533760172038),(951,1441218405574549536),(989,981902378725490711),(990,136905372786872),(991,1288112511857721361),(992,136901480063142),(995,3948013095077217042449),(997,117578587792389118355488785),(1018,95667176218673),(1019,196819561537603),(1020,196819561537571),(1021,113813011112078),(1022,4722659243235649658894),(1024,936862535235518603),(1025,2629919),(1026,118211795673235),(1027,1504246261309030447),(1028,7505090787060779112545627602010162),(1029,347),(1030,157236269940758),(1031,8855486620552029077654),(1033,157232310493198),(1034,3449209),(1035,3088705),(1037,13208332681419566997542),(1038,13872496542763753201752),(1039,1089971727017304233),(1040,9187564043223428407462),(1041,14362534027),(1042,3481959),(1043,9187564045425672847533),(1044,70374851346446),(1045,428),(1046,21072592925),(1047,1089990971021189321),(1048,70370489188366),(1049,85771570864144),(1050,916150591401302634678472015922),(1051,16175030432),(1053,96768768565387),(1054,132505044336782),(1055,16616688715104353277841031299877453839),(1056,8523229028602338467990),(1057,119852807938071),(1058,455617247536043656621511278624),(1060,1360145914559586318),(1061,113812742217870),(1062,6789226048229694767130),(1063,576519579531337754),(1064,208915330334773),(1065,594245071879327059109264850984),(1066,5838995479),(1068,4722659247634568683546),(1069,1121528814205984944),(1070,132506990739663),(1071,599232500292500697545736077446),(1072,16174932128),(1074,3481935),(1076,4722884447410435317786),(1078,14351864157160289263626),(1079,12765664862997775466522),(1080,3416379),(1081,2580767),(1082,1080943082922958863),(1083,80273610948672),(1084,130304208887976),(1085,121510733422799),(1086,13825064993),(1087,203417369329699),(1088,3481903),(1090,1360182748199043086),(1091,1121529914053157037),(1092,1441187618913386528),(1093,12322933991431280402446),(1094,954863187298730038),(1096,2547999),(1097,113813212414094),(1098,4243165518152532754454),(1099,1040432131183337622),(1100,3416445),(1101,114912857161744),(1102,824241204979908742),(1103,3383631),(1104,3416411),(1105,576949579437753854169768378502),(1107,1053900591283511351),(1108,2744607),(1109,2951834874649145196561),(1110,98967926169768),(1111,8855491033430806093867),(1112,3568293472953451970429802359976174214271148038),(1115,157236001480729),(1116,1044962120432017583),(1117,1040432130981970062),(1118,175926222979104),(1121,1288077325875019790),(1122,1121529913986040021),(1123,118209513701523),(1124,2398346971950310670350),(1125,96218407903247),(1126,74962293182675219765354664),(1127,126454307012635),(1129,3481969),(1132,119858981978135),(1133,981851245260578873),(1134,8634058125027579117706),(1135,1085496168627437740),(1136,576519582350270524),(1137,1441218405574565920),(1139,1288077324331466777),(1140,4295417879),(1141,1080977167783157775),(1142,1360145914492403726),(1144,108203104088588605979025455),(1145,111230326070596803785916464),(1146,413),(1147,11585672299650516713519),(1148,1666398390298755122),(1150,1053938531213361290),(1151,1080992560945946667),(1152,113260167282749),(1153,1053955567737233451),(1154,132505379938511),(1155,1711434386572542012),(1156,981851245260513335),(1157,576519580202426394),(1158,119852807692343),(1159,1058466322848465038),(1160,1666395090623021111),(1161,3481963),(1162,1103514963975757970),(1163,96218677321870),(1164,119858981683227),(1165,15975961310915394396174),(1166,10552465399518153007136),(1167,8634058125027579355278),(1168,9187564044875917033643),(1169,7505090788874315469965556129333298),(1170,16175038671),(1171,72845455409661261185933454),(1172,12322888959833724805134),(1173,1711429987989159996),(1174,15771320384),(1175,10552465437452847923232),(1178,132505110650929),(1179,118211393167510),(1181,432),(1183,10469507133),(1184,114912857038895),(1185,1040449725315760270),(1186,136905439903956),(1188,1179681),(1191,128649974702103),(1192,133605092679827),(1193,111829881547431942942285874),(1194,157783945461786),(1199,131955691208861),(1200,130307833176236),(1201,1630365194696540234),(1203,1085496168627806416),(1206,1040449725517127830),(1213,1802321),(1225,1035946125889749192),(1229,4243161012903637942294),(1234,1941709),(1236,13208413754460270772294),(1238,116010826260627),(1241,1121523315976364201),(1242,8560329705974331457736),(1243,1040455772629557383),(1245,136905574195431),(1246,8117414155483744403483),(1251,190221686366282),(1252,7302553858654636807934968194465862),(1254,1666466566462398514),(1256,127008023134415),(1257,1121528814205984976),(1258,8117553796212875042955),(1260,1288072926284955665),(1261,96718234826095207838384153),(1267,9187564044875917402320),(1270,1121529914053157077),(1271,1288079527045947424),(1277,1089990971021230278),(1281,1666466560019808338),(1282,8486488680436583743688),(1286,995415928132460742),(1289,136905372541043),(1291,73148498413213370851410063),(1296,1630361895557636173),(1297,74962256293718159898493070),(1298,127008761258150),(1301,119860592492571),(1303,247613398103517356855681835014),(1306,1089971726278901906),(1307,136905574121529),(1308,1540294300318351379),(1309,1053939081573400742),(1310,1121523315976560841),(1311,127008022913159),(1313,1121529364297343197),(1316,175926222913568),(1321,136905439715529),(1323,1630361895557480459),(1329,14228775072),(1330,117269494144196338226946082),(1331,38688024574640084572438554),(1333,14765686991),(1335,14832697501),(1336,13960282269),(1337,11806492703664101392409),(1338,122105197422654854925770786),(1339,14362787863),(1340,1085463728873414798),(1342,932356186829086859),(1343,8486322025257252274310),(1353,1396179110161997846),(1354,128106460790951),(1355,98416425255046),(1358,1040432681274695830),(1359,788210208669253766),(1363,1040455773166289031),(1364,1040455773166624934),(1370,1396179110161997862),(1371,127008023109782),(1372,1630414677014831202),(1380,1121528813870399654),(1381,14698152093),(1382,121509927714973),(1383,1022436975872401546),(1384,981851245260775511),(1389,113259361722383),(1393,576504186167099414),(1394,113260167282715),(1395,131951865233435),(1396,3209985700644520198158),(1398,1067481766359851174),(1399,113253993013263),(1405,1035945575864393792),(1408,995415378779332754),(1409,788225053686874250),(1411,132506722140336),(1412,833266548525547670),(1413,136905372541104),(1423,6789226075725338370219),(1424,128655277023401),(1425,12765628834750780792858),(1428,96768768688143),(1429,16175038676),(1432,131951865233441),(1433,7637780809464317075622),(1436,113813010899089),(1438,1117024664621293736),(1442,1049465171444646094),(1443,96768768655499),(1445,132505177284623),(1451,157236269940750),(1455,1058457524674879630),(1457,73148498539319109830754438),(1464,1121530463808970936),(1465,828762948898177171),(1467,1085484072322023622),(1471,7600851288121161212048),(1473,117661100073106),(1474,74962256293718160435437736),(1479,13872496542763753201720),(1482,968375087236792467),(1483,1040432681274720431),(1484,114363102224523),(1485,132506722099376),(1486,1121521114201645228),(1487,15705260147),(1491,14631010331),(1495,14361747479),(1496,1053942371987087403),(1497,1504246261309030414),(1499,16174547089),(1502,3367548648892260790728930442054176270729756678),(1504,11806492703664571342873),(1507,91282533493058971835424782),(1508,1441280530733006896),(1511,100949475365900790123339790),(1513,1085487920612253835),(1514,1914089222441812010),(1515,932341891634380939),(1520,1121529914053157073),(1521,1751936541212762118),(1525,132506990280849),(1527,74962293200719305290145964),(1528,10738704529),(1529,1085496168560697563),(1532,118211393020039),(1539,10884029392041627942946),(1544,1058460275534569614),(1546,14942159963120948363279),(1548,132505916383377),(1550,114362632380560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd20aec6790979 0x149c12b415f8192 0xb5c12282c682c3 0x5be06b811882c7) (w 0x2f3a0afc15f175d 0x8c172417f80e2 0x1e4c04387948307 0xfa409a8644810f)) (q (w 0x14aa0c4c0230f2a 0x9a4306847f0d7e 0x9f428041938046 0x1f42ae41a183ce) (w 0x19dc3d641a98046 0x1d943ca41ad8352 0x766011842e837f 0x1f3a0edc0230cdd))) (q (q (w 0xb1a0eec6ed0166 0x1cca0efc0ff05aa 0x78e0cd82490536 0x7961af845913a9) (w 0x1b0412481f50d79 0xf9403941e98046 0x7d6128807283df 0x1ca101c55300e5)) (q (w 0x149c2ac42058a82 0x8be2938486844f 0xbca119c02305f1 0x149c1f842398046) (w 0x91e01185648487 0x1ca126c0230abd 0x149c1f7424f87c6 0x95e29383f284a3)))) (q (q (q (w 0x144212cc0230b09 0x8c2c0425b8046 0x9ae011858284d3 0x1ca136c55100e5) (w 0x8c28a425384a6 0xa26011850684fb 0x2452154c0230a6d 0x149c4a242b18a4e)) (q (w 0xb5e0118560857b 0x1ca16cc52713f5 0x8c23342e593da 0xba6011858885cf) (w 0x16e2179c0230b29 0x149c52142f58046 0xbe62938a5285ef 0x29ca183c527105d))) (q (q (w 0x149c51a430f8046 0xc8e293834e862f 0x1792197c527142d 0x8c286434f8046) (w 0xd6e01185e686a7 0x2f021aec0230c19 0x8c31243758046 0xdee011863a86ef)) (q (w 0x19121d1c0231089 0x8c32a43bb8046 0xf260118ae28783 0xf121edc0230cad) (w 0x8c30d43c58046 0xf96011869487c7 0x1aaa1f5c5271069 0x149c03643ef8046))))) (q (q (q (q (w 0xfc601186ae80db 0x1ca1f9c5270d69 0x8c30f43fd918a 0x10262938b62880b) (w 0x174a205c0230d71 0x43403944158a4e 0x109e293885e821b 0x9e2060c5270181)) (q (w 0x8c27242798046 0x1860308072885b 0x48a1fcc02307f1 0x149c37541238046) (w 0x29601180a4885f 0x12ea21ec02310d1 0x149c40f44678046 0xaee01182ba88df))) (q (q (w 0xca206c0230819 0x8c3fe40338046 0x1206011860a88ff 0x10e2242c0230d9d) (w 0x8c1df44398046 0x121e0118638877f 0x1362252c02309b5 0x8c41844bb8046)) (q (w 0x136e011884c89b3 0xe1a272c5271011 0x221c03943878a4e 0xcd6011833489cf) (w 0x1ca275c0230e35 0x6cc03944f58bb6 0x13de29389228367 0xd62283c0230c61)))) (q (q (q (w 0x8c47043598046 0x143e011884e8a1b 0x16ea288c0231051 0x8c08945158046) (w 0x14964a880728227 0x242a1b9c02306e5 0x8c231452b8046 0x14de2da807288c7)) (q (w 0x1ca03fc52700fd 0x8c458453d97c2 0x150601188588a7f 0x3e20c0c0230301) (w 0x8c53340f98046 0x99601182648a97 0xaa24fc527093d 0xb4039402b8a4e))) (q (q (w 0x27604e8072805b 0x212082c0230209 0x8c24d40858046 0x3b601180ec8937) (w 0x1ca011c0230215 0x1fd444240738342 0x68616983588217 0x1afa121c6090485)) (q (w 0xa7c1ac452791ea 0xb741bb82c88aa3 0xaea1bbc0f5089e 0x92416b45538bfa) (w 0xc46028831085af 0x2f522abc4bb0ee9 0x2e7a2acc2e908f6 0xc24128455d89c2)))))) (q (q (q (q (q (w 0x13844b08505088e 0x1574028800d03c2 0x94627081e10392 0x141418283790cbd) (w 0x1384271825103c2 0x14643e08b8484a3 0x18a4060820b10f2 0x71c026822f030e)) (q (w 0x24ea026c4e103c2 0x7fc49043058bd6 0x38c3c241ff9592 0x23d435f826881c7) (w 0xb7c254455d85aa 0x38c2a2855c85bf 0x92447c879881c7 0x38c17386a10ee2))) (q (q (w 0x111c02683cb03fe 0x13b45cf89610a06 0x94411784e30362 0x13840f081c700a2) (w 0x2bb428c84a8809b 0x92406b828481c7 0x138e25d87d284a3 0x784270804d0391)) (q (w 0x1e2412a871e809b 0x12ec39142558f26 0xe3a2aec44f0d4a 0x9643648621034e) (w 0xc4412a82d50aba 0x21e4138896104e6 0x7840e481c71642 0x95627681b109c2)))) (q (q (q (w 0x1c9c16e8ba707b5 0x9c4139831104aa 0x71c0d88b2110f2 0x78427081c912c2) (w 0x2c7a12ac04d008e 0xb443c84cd03ea 0x140c0e381c904be 0x2fba0fac1e109c2)) (q (w 0x1e343318271841e 0x30c210803084e7 0x19a41238283084a 0x59c2588169152a) (w 0x9cc24882df01c6 0x181c48984d708f2 0x24ec17486170d5a 0x1f243e6877911ea))) (q (q (w 0x71c0d884ed0f3e 0x78428283690a06 0x9540fa804709c2 0x155c3bf40e3809a) (w 0x30c1f6820482cf 0x59c13f82830482 0x24ec23586070a86 0x2a54250800d008e)) (q (w 0x12c428c8b4702d2 0x140c0e381b109da 0x78428283090392 0x13412a81f509c2) (w 0x1e22123c6ad01c6 0x9565e484bb0cc6 0x185c12388df041e 0x138428181b109da))))) (q (q (q (q (w 0x91e47a80e303c2 0x24ec310827104a9 0x6c427680e3048e 0x7842708503038e) (w 0x10dc25d879281c7 0x6c427681670542 0x38c14c81f509c2 0x24243bc4167809a)) (q (w 0x38c14c81f502ce 0x1faa071c04d008e 0x13b407187b909c6 0x13402384e10362) (w 0x95447a861681c7 0x24845b8820f0532 0x71c2e088790406 0x140c071850506f2))) (q (q (w 0x6c4270804d03c2 0x28dc12a416789da 0x2bb4310820f0a32 0x13b40b381911276) (w 0x80c0e480070362 0x71c2e0887909ea 0x140c071850506f2 0x59e270804d03c2)) (q (w 0x83c28c8a370471 0x6443c68aed05aa 0x244c26b847903fe 0x1f3449d82e90c42) (w 0x21e410184f502ce 0x1c1bc80e30b82 0x7240e385050a06 0x6c4276804d008e)))) (q (q (q (w 0x1eea026c1e109c2 0x1ca2071c0c3112e 0xba20b3c72b069e 0x9241c341919226) (w 0x23c43b841c78ee2 0xb5a0f0c7910f26 0x1e5438a8781053e 0x7fe124850e83eb)) (q (w 0x9a2101c4ed04d1 0x91e2a2890708a2 0x4c638181310e39 0x29bc1e181370dc5) (w 0x4c4097847308ee 0x29dc14441318e06 0x29dc20541378262 0x29dc0c142558262))) (q (q (w 0x9ce07388bc84e3 0xd62141c1310ee2 0x39c09882df85aa 0xc3416c43098ee2) (w 0x5fc1d38bb30232 0x1174566888d021e 0xa4c23986e308ae 0x1e042c7863d0f02)) (q (w 0x2cc37142d98efa 0xb640a187710623 0x124c13e42d98f02 0x154c15d86910532) (w 0xe7c040427d91ea 0x16b431e836988e2 0x43c144882b14ee 0x1b8c09889250eea))))))) (q (q (q (q (q (q (w 0xfb6038851086f3 0x9c441e44378262 0x4c421b877506fe 0x1de41a389c684e3) (w 0x1b8c415865d04e2 0x112453784570ef2 0x9c616c829306f2 0x196c53b849f06d1)) (q (w 0x9c409882930dc6 0x20ac31e85ad0eea 0x8ac098827c85b3 0xedc371839f0ee2) (w 0x9f616c83b50f02 0x9c453880210611 0x202138c2d904fa 0x9a213ec5bd113e))) (q (q (w 0xc4216cc6191132 0xc463b887810526 0x43e149810f026d 0x27209bc45700c1) (w 0x43c09b8b2b05ca 0x1372087c31104e2 0xed453884c9098e 0x43e1848311021e)) (q (w 0x1c42184c1bd17ad 0x19ac13f4311853e 0x7a426c427f8502 0xbbe177809083d3) (w 0x167c0b5821b03f5 0x1e420b5c11d10da 0x42c4458495095a 0x7642f5863d0962)))) (q (q (q (w 0x14240d7893b1056 0x42e37283a70eb6 0x86e1e683fb06a5 0xb9a1bcc30d1115) (w 0x9d4280437f8d42 0x8d411887bd1376 0x9d6150838e846b 0x1e621e6c4551055)) (q (w 0xb5449f4087810e 0x1146293892a886f 0x1fa22ac2990a9d 0x50c565445d81b6) (w 0x2bc1d98b768927 0x19cc09c8288815f 0xe74033808310ee 0xece5fc80b70186))) (q (q (w 0x30c144812f14c5 0x30c144449580ce 0x444099449f80ce 0x12c021849f025e) (w 0x12541ff84030766 0xa6410782a88087 0xd04088c153040e 0x10740a88877011e)) (q (w 0x2dc06180670086 0xa22021c3b317f2 0x10c1ce420780de 0xcfe07f833e8087) (w 0x4c1af86ed013e 0x81e1e58207068e 0xece1a083d10069 0x2dc5fc8043040e))))) (q (q (q (q (w 0xcfc40642078186 0x41a1e8c6ed067f 0x2e9c22481150806 0x202c1e5843b0866) (w 0xaac035853e822b 0x171c119812b024e 0x1e34168893b0c42 0x1e7c3a287c90e1a)) (q (w 0x1ae1d982cd022a 0x12403583b30a29 0x82410783d10736 0x2a7c1af805500a6) (w 0x81c01e80b717f2 0xf2c02183470766 0x44404740498186 0x13c20e815110ee))) (q (q (w 0x30c1d9804900ce 0x10e0218bf9016e 0xee401e84630ce9 0x21dc14c839b153e) (w 0x4e40c180b717f2 0x2dc06188770ce6 0x212a024c04317f2 0x124021c0430106)) (q (w 0x12402181528093 0x15e2021c0b717f2 0xb9c3268413076e 0x243c190803d0512) (w 0x2c01280270062 0x2dc1e580c301be 0x74c23840278086 0x27c1db84708093)))) (q (q (q (w 0x13e01e882b0b5a 0x37c02780450641 0x2dc12b8b010186 0xd02013c043004e) (w 0x9c027c1a70526 0x208c02180b7005e 0x10645c140278086 0x384013c0b7004e)) (q (w 0xf6408380488087 0x9c05b84b911ba 0x372024c0430832 0x14e05b8025004e) (w 0x2aa2035c0bf0739 0xd041fc408f959e 0xedc1cf894111e6 0x23d430b8691076a))) (q (q (w 0x1ac01e808f0b62 0xebc08383b50802 0x243c1cd839d1126 0x9c20e804900a6) (w 0x9c2bd80430832 0x120c1024027816e 0x9240234043808a 0xeec1fd82e28093)) (q (w 0x14e230845106b2 0x1bfa035c19112c5 0x15141a9408f8936 0x2ada04fc2ff0602) (w 0x1e7405fc9d1004e 0x37e097886081bb 0x18f40d88b290715 0xbf417d882b094a)))))) (q (q (q (q (q (w 0x274c3d440e18602 0xe7c04984ed08da 0x1a0c1c583850d96 0xbec41586a30c7a) (w 0x1b9c3c384d105fa 0x24e070820f046e 0x23e17e82fb011d 0x1e6c04980e1807a)) (q (w 0xdac15f86648127 0x181c383829f06ea 0xb6c32986210b8e 0x24c06e878701ae) (w 0x22f40f18a488127 0xc04488411185aa 0x1143d1411585fe 0xbf407240938126))) (q (q (w 0xdfc08a40e585fe 0xf32049c093022b 0x1120a8c2ff05f6 0x4ec15d4115822a) (w 0xe1436884d48277 0x19c44328913092e 0xbf417d82e705d2 0x1e8c04987a10602)) (q (w 0x12c442e4183822a 0xbec1738671092e 0xba448984d509da 0x1e8408a87a30602) (w 0x60c3cd82fd0126 0x60e09c87068127 0x396415865d01c9 0xbf408a806b0f45)))) (q (q (q (w 0x24e04987a50602 0x1e7a08ac12f1491 0x64602380e581ca 0x1b820d0c1a10f0d) (w 0x232c09541d385a6 0x78e31085c70466 0x1b9a102c0670551 0x6841f887210526)) (q (w 0x3a438341a18f0e 0x20ac32884110342 0x37417f82fb02a2 0x1e1a047c08f0f36) (w 0x23e3ae808f0306 0x2e6c107811508ed 0x1ea206ec787076a 0x3743d289a90ad2))) (q (q (w 0x188433887f70962 0xd4c49d82e70a86 0x64417f830105f6 0x1e6a047c08f0f42) (w 0x642047c08f01c2 0x1e9204fc7a9013e 0x1e8c1178ac900d6 0x61c0c8830105fa)) (q (w 0x1ae0498773011e 0x27c035857501c9 0x1fdc258856880d7 0xd4c17385430ce2) (w 0xbfc180806b0f42 0xaa2035c09f0322 0x3f4094408f8196 0xef4238409380ee))))) (q (q (q (q (w 0x49c401838e813f 0x1c241b587aa81bb 0x396115813a81c3 0x19c39f8a9f0ba9) (w 0x4564aa812681fb 0xd1c22383e70b35 0x24248847b094a 0x1e0447187ee8277)) (q (w 0x30c55b41518f2a 0x65411c87948307 0x13cc278857d10a6 0xd2c517812c8323) (w 0x151c0c884d50706 0x7c23d87510fb2 0x14d43da806b04c2 0xf2c061802706a6))) (q (q (w 0x1adc24b841b0842 0xccc258833d0532 0x11ec2d885690ada 0x1a7c34187e10fce) (w 0x188417386710d46 0x932096c93b0b8e 0x64625b8497066e 0x51c0a6881b0e91)) (q (w 0x81e2e3893a8343 0x153a11cc06b0629 0x108c018425796e6 0x12f2130c30d0632) (w 0x16742cc867b077e 0x95c0b4849d04c2 0x98603580a3135a 0x49e1408891024d)))) (q (q (q (w 0x1202140c49b100d 0x624019819b061e 0x24ec310879507d2 0x1ac39687d90ea2) (w 0x1e541f483588553 0x16b40f888128557 0x1cb4415818907b6 0xb363ca813507d2)) (q (w 0x73c0cd883f1025 0xaac0c485ad048a 0x20ac179835d07b6 0xfa439687d90ea2) (w 0x4d60358795026a 0x40407580a3008e 0xe3c0cd80aa8203 0x2ae31085af1112))) (q (q (w 0x6265988ae705e5 0xaae1f48ae706b9 0x1f0c023813f03e9 0xa1c1a1838a827f) (w 0x13c4269856d0472 0x241c12c85470fde 0x1f643a880a304d6 0x6e43ca82d5001a)) (q (w 0xa641ac41b98fce 0xd941b8847083eb 0x17340dc8449088e 0x20ac35f863d0aea) (w 0x34120810111ea 0x1f0c3da80470176 0x3c209fc13f0f2a 0x4fc01e882b0b5a)))))))) (q (q (q (q (q (q (q (w 0x1ed43e187150f2a 0x240068a97083e 0x2a5c46340f18176 0x4d209fc009001a) (w 0x6e6051813595ce 0x11641c94239808e 0x19245c284c311fa 0x340608629030e)) (q (w 0xd6212cc575045e 0xfac2b68299068a 0x11c12c86a30d3e 0xb541bd803d0472) (w 0x15d412087e70f2a 0x9ae05d810101e2 0x131446185cb1475 0x35c03380890282))) (q (q (w 0x103438a42db82ca 0x23f41048169041e 0x5840b281c905b6 0xdec01e826b0f02) (w 0x904023879505aa 0x3c42ba87e7001a 0xc0a078c13f0f86 0xe7418688fd02d2)) (q (w 0x1e04124813f81ae 0x15d4221859b112e 0x11c006800900ce 0xf9c3e180bb0796) (w 0x4fc3c04161816e 0x24221859b112e 0x1f0c05d83cb001a 0x4fe2ba80b707ce)))) (q (q (q (w 0xeb41cd40498092 0xd3c094830d0282 0x20ac0b482c30b5a 0x225c3f088fd0276) (w 0x1f9c09f80490f02 0x11c0068575087e 0x2dc08080bb07c2 0xdbc144404982c2)) (q (w 0x5841f387c30282 0xf2024c0490112 0x212209dc049052e 0x15d401e87e7060a) (w 0x4ec024803d035e 0x5a406b864a8277 0x19c18688ed082e 0xf2c2218399072a))) (q (q (w 0x23b401c83c0827f 0xe603582e91102 0xba43288881027d 0x2ec05b87e71056) (w 0x12401e83e70f86 0x15d41f0813b075a 0x1d4405180388093 0x9142ba87e70fb2)) (q (w 0x2de02387950b9a 0x4d445e80970281 0x2dc0b4828f0532 0x28c3ca85cd0482) (w 0x23d430b803d11fe 0x3b205bc0470aea 0x92403587d90ea2 0x11c01e80b70f02))))) (q (q (q (q (w 0x1b1a05bc5750fce 0x1c5414f80c90272 0x1f9a05dc0470f2a 0x2ae41ce413b8552) (w 0x1bd418680890412 0x3ec0b48261069e 0x66c14c84db1666 0x1d441dd8359041e)) (q (w 0x11ec3ca82d50fb2 0x1f9c3f088f50c2e 0x9641748913104a 0x2dc05d87810472) (w 0x11c08080490aea 0x89a024c795068a 0x3c413782ab12be 0x2de02380490482))) (q (q (w 0x14c405dc47b0fcd 0x1f84351869f0aea 0x78c353853081e3 0x2e5c196829908f2) (w 0xf2401e80f1030e 0x1ed438a80cb0272 0x19f2078c7950f86 0x1ec29681018b42)) (q (w 0x10a4215882501f6 0xba41798289079a 0x1d443f0831b090e 0x1ac06587b50fb2) (w 0xcb42ba822e827f 0x14a40804141830e 0x10ac41280fb00f6 0xa241e680f10852)))) (q (q (q (w 0x4fc24382e905e6 0x28c00487e10636 0x1243da87d90ea2 0x1f0c06580b7008e) (w 0x1ac3ca87150272 0x4e41e4803d0282 0x1ed400487150196 0x1e543e180470092)) (q (w 0x2c45f886f481e3 0x1ed406b882b0b5a 0x1c41ef41018f02 0x4040a187950dea) (w 0x6243c082490f6a 0x3c43c080d70e2a 0x3c63e180470092 0x2e5414c804f1179))) (q (q (w 0x185c07880b70f2a 0xa4c37a404f91ea 0x32430780b10e5a 0x1e0441585ad0e2a) (w 0x13e02487b5009e 0x1bd2058c2f105dd 0x1ed414980b787da 0x4e402787cf031e)) (q (w 0x1f0a078c7150f2a 0xb5406e80cb0a4a 0x1c54097804f0a5e 0x37614c80f10f2a) (w 0x1e0429782d504f1 0x1e5438a804f01ba 0x40606182f281bb 0x4bc027852f0522)))))) (q (q (q (q (q (w 0x37612980dd01e2 0xa7c297818104f1 0x1c543ca80dd0f02 0x37602780f1025e) (w 0x19b45cf83a91821 0xa4c37a89d90f6a 0x3433a852f01ba 0x13c3e78b5700ce)) (q (w 0x3433a84050b5a 0x4fe027852f0f2a 0x14bc20285ad037d 0x1f0c3ca82d5009e) (w 0x4043ca82d5027e 0x1e541a2804f0a5e 0x14bc12481268203 0x4bc3ca829f024f))) (q (q (w 0x1e0438a815f01e2 0x37602780dd0202 0x13c06e874305e5 0x3c60af80dd1662) (w 0x4ea080c0dd0371 0x2cc438a80a3008a 0x374080804f0e86 0x37603584248147)) (q (w 0x168a09dc06b0b41 0x1ac06a413f80d6 0x506035862281ab 0x16620b0c06b0c59) (w 0x1ac3b4416580d6 0x5b6035816c8303 0x30520c4c06b1779 0x1ac436418f80d6)))) (q (q (q (w 0x6fe0358be28373 0x1202052c06b0149 0x1ac2b541c980d6 0x826035868483c7) (w 0x12113c06b0741 0x1ac1b9400580d6 0x966035853e8473 0x8a130c06b0f95)) (q (w 0x1ac076402380d6 0x91e035824681db 0xbca035c06b02d5 0xed429b416b81d6) (w 0x14ac08f88ec84d7 0x5a40c382d5007a 0x1e542ba83170fce 0xe6208fc2e91102))) (q (q (w 0x1bd4041826f876e 0x171c3ca811f0a26 0x208c024835f1276 0x1c7c10388128093) (w 0x81e16081f8823f 0x17ac094828f9112 0x20ac49d85ad0c42 0xaa618f8800852f)) (q (w 0x18a45a3851b0731 0x20f2155c1870116 0x214415942c386be 0x93423584ed0856) (w 0xe4425885450a42 0x12bc25487990062 0x51c0d5878f1552 0x874109821902d2))))) (q (q (q (q (w 0x19c0fc88ed041e 0x6dc02382770586 0x1ab449d85eb007a 0xd7c15588f50d7e) (w 0xf144a780308357 0x2ba0fcc79305aa 0x7e4192896d07b2 0x1e4c16a83c50186)) (q (w 0x8bc155803d0356 0xf32057c35f008e 0xc40f281ab8796 0x289436d801f003a) (w 0x5a4077813b1552 0x19c42488ed14ea 0x2f4c37786dd006e 0x92c41e893b0bd6))) (q (q (w 0xb541bd852b048a 0x2f4c05786e50de6 0x11c11782ab007a 0x30c197401f86be) (w 0x20ac2d689490256 0x11c00680670116 0x15d4161801f17a6 0x5a41dd83f2803f)) (q (w 0x83418685c9041e 0xd7c53e88bb1076 0x12c028801f008e 0x7c34982cc815f) (w 0x10dc057803d01d6 0x14ac2ba879283f3 0x10dc057803d03f2 0x47a057c1a701d6)))) (q (q (q (w 0x11fc37a411f8d26 0x6bc08f87950e5a 0x19c041808b007a 0x47e21b81a7003e) (w 0x1e4c1cc839f0c81 0x10dc0d7869303f3 0x6f411f8b468427 0x22ec0c38a231366)) (q (w 0x8fe237823e8433 0x59c155c0ef07b5 0x6f411f8b4702d2 0x2f5a0b3c30d0362) (w 0x59c02b8917071a 0x8bc1af8a7d0432 0x1e5202bc0470aea 0x15c01e82130a0e))) (q (q (w 0x10dc0d3801f06be 0x15e057811f0aea 0x47c02b835f04dd 0xd7c003859a80af) (w 0x2bc1ec8a6a815f 0x11640138415030e 0xd7c04587fb03ca 0x106a08fc057008e)) (q (w 0x10220b3c1e5063a 0x11c0038167004e 0x2bc411832e82cf 0x2be023800d02ce) (w 0x28f41ca8b3d094d 0x20c2ef4167863e 0x10e439241b180ce 0x6bc0fc83c10682))))))) (q (q (q (q (q (q (w 0x15a4149839f007a 0xe6418684a30822 0x10540b481b1073a 0x7941e580270562) (w 0x24ec32885eb02ce 0x8bc06080491056 0xd7c00680310aea 0x47c057803d008e)) (q (w 0x2bc05f801f00ae 0x1dc2006c057023e 0x29fa00fc3bb07ca 0xd7c4a1800700a2) (w 0x111a024c00d0116 0x1fec2d3810707b2 0x1461af808b0732 0xeec1c7822b0c5d))) (q (q (w 0x14202bc93b0c42 0x56c33340498092 0x10dc00f405181ae 0x11c08180eb034e) (w 0x2be41d820f001a 0x169c2238a770355 0x2bc53e830d0ff6 0x12408c808b06be)) (q (w 0x29dc1e64049801a 0xf6408c839d061a 0x3422984470796 0x41c1cc40af86be) (w 0xaa2057c35f015e 0x47e02485a710f6 0x17ac0adc1af178d 0xe441da818d1276)))) (q (q (q (w 0x12401e800d000e 0x8bc057808300ce 0x59e23880470aea 0xcf42f5896702b5) (w 0xf42ba8a0d1276 0x169c04180670092 0x59c08f800d10f6 0x12c1614083815e)) (q (w 0x3ac09240af8106 0x20c49d85af0206 0x12401e8575001a 0x3240ff8712823f) (w 0x3ac02382f3023e 0x20c2ba8049007a 0x8540b1806a823f 0x2f1c3a687d70e56))) (q (q (w 0x16bc0f4811d03fe 0x2cc4023893b0bd6 0x15d4057811f0262 0x12401e800d006e) (w 0x1ae041810301d6 0xe6408183b70265 0x2be1af80830096 0x2ec438e82dd07b5)) (q (w 0x35c179411d807a 0x40c0758049023a 0x1ac4a18119015e 0x34041804b06be) (w 0x12c40ea400d8aea 0xf2024c56f04ae 0x61c410404b91fa 0x674167846680d7))))) (q (q (q (q (w 0x76415d83bb0d22 0x5fc372408391ea 0x1b62057c7910f2a 0x9403f40eb8196) (w 0x21541444025808a 0xa540d284fc80ff 0x61414a41038416 0x1c58181031612)) (q (w 0x1b92081c185004a 0x47632d871f0526 0x1c01787890aaa 0x24ec2e380ad0012) (w 0x36c061820b041e 0x1e0c280250206 0x2524004cbf1034d 0x1e0038025825e))) (q (q (w 0x295a017cae70599 0xfc16340db86a2 0xd143ca403f858a 0xd7413d82f28207) (w 0xa7c0648126823f 0x49e01d845a824b 0x1e4a092c1250e29 0x5942cf4133836e)) (q (w 0x58e124878082b7 0x1d9a0b2c8411539 0x4ea0b3c20f14ea 0x22e401e4185818a) (w 0x62e0c58aa6831b 0x8320cec0a51275 0x201a0d2c20b0c6e 0x2e9c1f241a79152)))) (q (q (q (w 0x6c614f80348357 0x10a078c0f10c4d 0x9c20d404384da 0xf2013c937063a) (w 0x151412641bd8112 0x76611b803c83ab 0x6020cec21f0339 0x6c1a7418180f6)) (q (w 0x30c202401b8032 0x7a6118803c83cb 0x15420a0c1410cd1 0x170401e41f985aa) (w 0x83609d85d88417 0x3045c2417982f2 0x13e02786268427 0x13da10ac0d71335))) (q (q (w 0x58e351869f02c6 0x1bb205bc0b70f9d 0xde408542198166 0x18f448d80a50dca) (w 0x6bc0fd81691056 0x29649d85eb007a 0x21c447a86170221 0x17e438e410b8d46)) (q (w 0x7f2088c10f0ef2 0x2a72118c149028e 0xb54029423f834a 0x1cdc3bf878100a7) (w 0x9fa136c7710ef6 0x844055426f980e 0x9ee05681b71276 0x1e2213fc76f14c9)))))) (q (q (q (q (q (w 0x7ea154c78d09be 0x8fa0fdc1fd115e 0x19c0b2c18702ca 0x16b417981290186) (w 0x8fe07f81fd9056 0x4bc158cbb71291 0xb16061842c8587 0xb1e38e85fd0065)) (q (w 0xf40b2815f0505 0x144426f80c300ce 0x24ec2d686210816 0x22f2141c2c31056) (w 0xb3649d862111b6 0x4e63c681390e19 0x4e609c82cd0f19 0xd8a166c2991179))) (q (q (w 0xb6e3bc82a111b2 0x4e614181390fa5 0x2d20cfc19f062d 0x21c40e681df0532) (w 0xb54162880d0b7e 0x21fc38540b581fe 0xf3c21e80d110de 0x1d403c8ab70062)) (q (w 0x144432e869f0186 0x3fc41586a30816 0x7f40d6803c8507 0x6b609c87891456) (w 0x134411f82830079 0x6b65cf81ad0272 0x1e243dc88e30ee9 0x60e0c1840a847f)))) (q (q (q (w 0x60c01889ef0221 0x22842d68621047e 0x6b4351882b1276 0x2d401e41118272) (w 0x1e240d6c677016b 0x1dd413c8708847f 0x1e2451582d5047e 0x247c45d423f8272)) (q (w 0x81447e42798116 0x816255868f041e 0xc84324827902a9 0xa0e05f823e84f3) (w 0x6b4162c8550815 0x1432171c2830062 0x1dfc087871d089e 0x17f40e642ef85aa))) (q (q (w 0x1c7a177c2ef01ae 0x228444c837714e2 0x1e4c4f785bf10e2 0xc426082ef0ee2) (w 0x444141804505c6 0x932088c23f076a 0x83c2588a49102e 0x8fe2a285210a3a)) (q (w 0x205452489350499 0x9a436486c50c42 0x151416a823f09da 0x26401883b515a2) (w 0x6cc13c40998fa6 0x210c10241b3864a 0x6cc01883b50982 0x1140c3802d0532))))) (q (q (q (q (w 0xf20d9c7ad0132 0x1143e681b304f6 0x1f2413b82d50132 0x4443c681390f5a) (w 0x4443c687d305b6 0x4e406f887c8133 0x7f401e40998132 0x167a088c1a901bf)) (q (w 0x4943c041398372 0x3fc08841258132 0x6ce1498ada8353 0x165c48081fd007a) (w 0x3fc49d85110c42 0x6a604c81a90f6a 0x18840af8271058d 0x7f60d4893b0816))) (q (q (w 0x24ec31082e10f9d 0xa8446c8a92840b 0x24ec30382050ef2 0x7f604c81fd0fa6) (w 0x6b604c81ad0409 0x9c438e4125824a 0xb4c05f803113de 0x15e49d80570b8e)) (q (w 0x2fc1cc809b0061 0x20ac288865d00ce 0x15c1db809b81fe 0x15e0d681fd024a) (w 0x1c32072c0e50f9d 0x212c018830d0546 0x3943768089017e 0x1de4150868b007a)))) (q (q (q (w 0x6b402b87d30f9e 0x15e012809903fa 0x171c3b885c50e09 0x1e343c4893b0222) (w 0x1bc44d40e58296 0x26e01585110136 0x102c06b80bf0061 0x39404d8771024b)) (q (w 0x15e02b80250f1a 0x26604c81a90409 0xb1a04dc15f0efd 0x191c1eb80d7021e) (w 0x2c8c07c83f7027e 0x1ec04d834d022e 0x1d7c07f85110816 0x24ec2e386210126))) (q (q (w 0x1a8c341882b0cba 0x1f4c47187788127 0x39604c893b0c42 0x26407280930225) (w 0x23f2049c057008a 0x96a04cc1651046 0x112072c48b091a 0x4943c240f980ae)) (q (w 0xb4c06881c88227 0x43c3bf871d0816 0xa9c156877b0e6e 0xc416f80ff0542) (w 0x24c07c81130306 0x2adc3dd40d1835a 0x1de415083630186 0x24c0d680d10fa6))))))))) (q (q (q (q (q (q (q (q (w 0xc02287928127 0x1e3424882770002 0x2c8c32383288007 0x35c04d813f0bea) (w 0x1ec03b8045019e 0x20ac288840b0cba 0x15c3c480030ee2 0x24c0a5878d0e72)) (q (w 0x2fc16280308007 0xe00180930f1a 0xa02bc1870131 0x67c0b24003804a) (w 0x9fc0564093830e 0x1e43d7873d037e 0x6e4130409980fa 0x6ec09d85dc8137))) (q (q (w 0xb3c114826e81a3 0x1ec0f140f985a2 0xa24112822900ee 0xabc04741138412) (w 0xf1c374821d0e12 0x10dc483408f9696 0xa092c44908ae 0x11d44a441838aea)) (q (w 0x180c47b419f825e 0x83c14c85f1007a 0x24ec1dd83590b5e 0x192401e41a9886e) (w 0x74106817a835b 0x3e413a41b9832a 0x21240dc88ec81f3 0x2bbc1e480fb01ee)))) (q (q (q (w 0x124413b802b0222 0x24ec2f587890e72 0x6242ec817a8057 0xa5c1dd8079031e) (w 0x5ec2e8803882f7 0x5ee0db82ad054e 0x54e0c3825702a5 0x3bc169811f0065)) (q (w 0x4aa0c4c8f50c2e 0x6dc055418f81a6 0x7dc3a840ab8422 0x60417941b9828e) (w 0x33c09f41818512 0xf22067c18101a6 0x59c01e813b018e 0x22f410782990be2))) (q (q (w 0x3dc38c830f015a 0x1d5c3dc811101f6 0x34e47a86170fba 0x60c22484570351) (w 0x2e401e41118006 0x30c0958b4b01fa 0x13e459583d9083e 0xabc15d820f08e2)) (q (w 0x16b4117818b006a 0xd8401e40b99056 0xf207ec0671696 0x103c0498bb3011e) (w 0x146c07e82890186 0x11c41cf83c70a2e 0x1ab40ea882b0c7a 0xc44da84b111ea))))) (q (q (q (q (w 0x34c26081110172 0x23e0018183045e 0x1fbc05cc07d0339 0x34e3ee87570f72) (w 0x16b409581b307dd 0x6fc53240fd9056 0x4ac04c82f28223 0x20ac2d688f50c2e)) (q (w 0x59e32188ea8133 0x22f40bd801d11d9 0x3dc10f87d90fce 0x59c094828f0462) (w 0x84c01e80d30132 0x185c2d685eb011e 0x124447a882b1276 0x760c1822f04ee))) (q (q (w 0x60c00e802b0f25 0x67a00ec003008e 0x240c042402b97e6 0x17ac0fd811b00fa) (w 0x30426740859276 0xf4042808f82d2 0x23b2042c22f0426 0x2145778793011e)) (q (w 0x84c49d803d0bd6 0x60c001822f0056 0x760018047003a 0x60c00184c10b55) (w 0xedc2a6402b803a 0x26dc321804e810b 0x84c01e8003001a 0xac0c1801d045e)))) (q (q (q (w 0x88404286e4811f 0x1e4c04381b7086e 0xf449d85eb011e 0x340158213009e) (w 0x60c11789b70006 0xc0238025003a 0xae21b8109003b 0x9c4073815f05ad)) (q (w 0xc023801d0056 0x97405381c88057 0x9240af8388810b 0xc023801d0ee2) (w 0x155438f40038056 0xe0128002803b 0x3e2015c2d30555 0x92423682a10d16))) (q (q (w 0x1f843ea87490efa 0xb9c2d488f50c2e 0x2660df859e811f 0x3060da84f309ad) (w 0x3dc122816d0071 0x1c94295837b01f6 0x1fac3ab87dd007a 0x167c04d85ee8073)) (q (w 0x6d40eb84d68137 0x4ec034812881a7 0x98406380c504b2 0x1a60ac859f0bde) (w 0x16b401581271025 0x92c06840e79056 0x7c40e7803b002e 0x155440981d30292)))))) (q (q (q (q (q (w 0x16bc41585ad0056 0x73c034403b9276 0x16b407f86770592 0xb5449d85af1056) (w 0xc3c45e80ad0336 0x1a2068c8f50c2e 0x306437c82390446 0xc3c06887d308ae)) (q (w 0x66c01d87310e32 0x1f743ab80ad117a 0x16b447a86170a12 0x12c43fc403b9056) (w 0xdb4388851f0d12 0x66c15784ed03ae 0x22f43018269041e 0x15143b782d5015a))) (q (q (w 0x185c35f86710076 0x142400188f505ce 0xb641c7403b89a2 0xa9403440f989da) (w 0x7b438c80698336 0x185c34180d30072 0x11ec35183590b5a 0xb54056882b11ea)) (q (w 0x1f743ab87e50fd6 0xe601d85090006 0xc40c8821b02c1 0x1c4401a847b0b4a) (w 0x23d435687130dfa 0xdb40eb82e70ce2 0xa9c1578269091a 0xd6430186bf0336)))) (q (q (q (w 0xb542a288f5015a 0xe6001803b0072 0x1f4c03d85b30f71 0x32c07f82590512) (w 0x9045ca803111ce 0x1d5c3ee82a50e66 0x24ec2d788f50c2e 0x13441ac82990336)) (q (w 0x1c10782670c56 0x42c3c28719007a 0x1be432187dd09a2 0x2b411282d50166) (w 0xcd424b403b8fde 0x28842a38161096a 0x11ec228846104ca 0x66c01d87eb09de))) (q (q (w 0x16b446988251226 0x163c30880ad06b2 0x1d5c3f287ef05aa 0x374018403b8fba) (w 0x1c4401a881d02b2 0xdb40eb87150dfa 0xa9c1578269091a 0x180c35686bf0336)) (q (w 0x151447a80ad06b2 0xc01c803b05aa 0xbcc09c82b28073 0x156402082c103a2) (w 0xb9c338849909aa 0x31c0c2403b84c6 0xb040e882f302b2 0x13542ac803b0082))))) (q (q (q (q (w 0x98c17386710932 0x29c12281c88077 0x1e32020c2f306ba 0x15d40a540a78a22) (w 0xed449b8a70818f 0x239c018829308ca 0x1e3417a871f0e0a 0x16bc32e88f50d7e)) (q (w 0x16b417980c31276 0x10dc10140d39056 0xf1c11b8c190a42 0x2bbc4ec803d0dca) (w 0x17da06ec1290f12 0x34c09280dd076a 0x1514063812900ce 0x16b447a86bf0f32))) (q (q (w 0x1c1206ec0391056 0x2e3c06382f301d2 0x1e4406e87950bd2 0x23d435687990a8a) (w 0x91a063c0030072 0x3bc15f860307ee 0x233426640dd81fe 0x1b94346823714f2)) (q (w 0x1e2457789d9007a 0x2e7c1aa812900ce 0x71c06e812900ce 0xb9c33886ad0322) (w 0xe1c2f183530f22 0x23d435f8545018e 0x20ac2d6878f0f32 0xea06ec0030072)))) (q (q (q (w 0x1e540438b8f09de 0x31c2f1879301ba 0x23d435186ad0d06 0xc3c8878f0e72) (w 0xe601c87990a8a 0x136a01dc02714dd 0xc8401e40878532 0x37601c8044818f)) (q (w 0xd62074c8db06b1 0x1d3c41e4087810e 0x3fc07487d28213 0x3a616a808705aa) (w 0x4261da83b10211 0x3a447a861704e5 0x11a074c039008e 0x123413441258072))) (q (q (w 0x21541eb4127891e 0x2a41fb813f0c8e 0x1e242fa8b2300ee 0x5c3c9814b0e72) (w 0x19743c6840b0a22 0xc9c44e40179056 0x1dc41b380310a4a 0x57c02f805911ce)) (q (w 0x1b940a180a10e0a 0x164c1cf820f012a 0xddc27785e10e3e 0x5c08487950966) (w 0x1afc2d6865d0b5e 0x24ec06180670d22 0x102c28888f51056 0x1e340a580dd0f26))))))) (q (q (q (q (q (q (w 0x3a43c887990072 0xe01281250006 0x8ca01cc4c900e5 0xb541f240598452) (w 0x16202fc52f0f02 0x1ec0c74059853a 0x3ec07b816c80e7 0x77c114843080ef)) (q (w 0xa640da88710746 0x73408a833f0b7e 0x25616a8277101a 0x22f4050c2990f79) (w 0x3764aa81288153 0x17b2036c2b900d9 0x21c0cd822d037e 0xb5405688bd0182))) (q (q (w 0x185c3a887e708f6 0x30403440e991ea 0x1a605688bd08f6 0x7b42ba87b30e12) (w 0x23d430b873d0f5e 0x426284882b0b5a 0xdec476824500ed 0x8442ba82d50f66)) (q (w 0x20ac2d682970252 0x42401e893b0bd6 0x1ebc3d886a30d06 0xf6c122811080ef) (w 0xb5405681f10b9a 0x42401e807700f2 0x1a0c39e87af0f62 0x193c14a40778d46)))) (q (q (q (w 0xa2406a80c30cfe 0xb9c338882b0b5a 0x7cc0df815c8213 0x126407d81090036) (w 0x22f423d80870532 0x15d43d982d5015a 0x19c447a86170e7a 0xa22084c50905ce)) (q (w 0x7d41484111886a 0xf2c29a8241057e 0xa2409480c3083e 0xb9c350882b0b5a) (w 0x21c07b8004824b 0x49400d82d50166 0xdc2ba87b308f6 0x1ec40f6845d0e7e))) (q (q (w 0x1627c87b50e7a 0xa642a180f910b5 0x1ef44dd823505aa 0xde3eb810a8037) (w 0x264c2d883cb1405 0x4b407987e681f3 0x18543a640f38fc2 0x262094c149029a)) (q (w 0xf9414e829b039e 0x82416a88bd0b9a 0x23d430b87510fb2 0x92441585ad00e6) (w 0x65c0a3817880e7 0x92454980f7050a 0xcdc0a0847c825b 0x46e08d82068277))))) (q (q (q (q (w 0x2261dc8089124d 0x20ca09fc293174d 0x16b41798ae50cb6 0x131c4b341419056) (w 0x50e1da834908e2 0xf20aec1c30079 0x22c01e416d830e 0x5e654f803c8117)) (q (w 0xf20bdcb390079 0x22ec01e418194f2 0x61e451803c830b 0xf20c5c2010079) (w 0x2d7c01e418f8b92 0x65e12f803c8323 0xf20cfc1ed0345 0x14cc01e41a38956))) (q (q (w 0x5f60be803c8353 0xf2016c02d0079 0x8d401e40e381c6 0x6ee184803c836b) (w 0x292035c06b0079 0x69401e40a583da 0x1e003803c834b 0xf2044c0890079)) (q (w 0x1b401e40938126 0x6fe5bf803c80db 0xf20b2c1650079 0x117401e415382a6) (w 0x16002803c8387 0xf200dc01b0079 0x64c022403d80ae 0x15d43bc844f01ea)))) (q (q (q (w 0x15e087871d05ba 0x1c1207ac8e91525 0x2d120c9c78d090a 0x7262b7856d139a) (w 0x73624784890a61 0x262040c3a70101 0x9443338019028e 0x102c49641d19186)) (q (w 0x17a0eac8e903a7 0x9dc2ba81d50c86 0xa4c04086e480bf 0x75e01281d48103) (w 0xb9c35081cd0215 0x75c085c4d10492 0x2fc407f821883c7 0x15d416a83e50356))) (q (q (w 0x40e09781d70206 0x40c0ebc05f03c6 0x18e32180628207 0xa120f1c1030089) (w 0xa6c01f81490272 0x17340b88211042e 0x4f405688bd05aa 0x9240e6810b0aea)) (q (w 0x16bc30388f50c2e 0x75417386a11276 0x62c290410b808a 0x4e627d83ab06ae) (w 0x1c344f7887303bd 0x2260ec8088827b 0x62e3c680d71129 0x75608c80c3083d)))))) (q (q (q (q (q (w 0x7b65098a050615 0x33614f80cd0d8d 0x4bc41b84370355 0x4bc0bb81e30216) (w 0x42e02281e30216 0x51c13741778306 0x2ad416882cf032a 0x24ec30383590576)) (q (w 0x92417386a1039a 0x16bc0488662828f 0x24616a86210c0e 0x2a647a86170151) (w 0x112c226813b00a1 0xf3c10a814b0596 0x13443c7878d0316 0x2fc08c83810922))) (q (q (w 0x92413b810b0aea 0x144066813c80a3 0x42c2ba80bf0232 0xbac02f824904ee) (w 0x1460bb810b047a 0x1c457481d50a75 0x1e24372824904ee 0x1ef414c842f00a2)) (q (w 0x12fc32c8471078e 0x1460eb81770216 0x42c0eb80a902ed 0x1964239405180a2) (w 0x1440978103097e 0x146022810b02ee 0x51a02fc08f0fc9 0x2ec3f0408f8622)))) (q (q (q (w 0x111c0af816a8153 0xd1c38f83cb08ae 0x178c4b1882d0a6a 0x24ec2d787950f26) (w 0x1a8c34182e70d42 0x46205dc24900a2 0x3042a4803503a2 0x181c2e3827703f2)) (q (w 0x73435186831276 0x92417386a10a62 0x16647a861700b2 0x2641f240cd88f6) (w 0x3042a4819b002a 0x2b407882d5117a 0x11ec29880cd0ea2 0x1a0c47a8617011e))) (q (q (w 0x1a8412481cd0d46 0x2ec01b800d05ce 0x12d42f0401580a2 0xd2c0678161044e) (w 0x71c4b180db0a8e 0x1e543c487930bc6 0x1a0c13b87390f22 0x1a8412481cd0d46)) (q (w 0x7240b7409985ce 0x1ec402f82990226 0x534054847b028e 0x1a8412481cd04ee) (w 0xdc02c805f85ce 0x1cc3da40598132 0x54028809900b2 0x16631f86f0802b))))) (q (q (q (q (w 0x150c08c83070b61 0x1e62039c53112a6 0x178c0e380730a8a 0x1a843c8878d0f26) (w 0x25c393409985ce 0x1cc3e782190312 0x1a84047847b0006 0x92404c803705ce)) (q (w 0x1ce0288277002a 0x139406b81a10225 0x73433882770232 0x23e17386a10492) (w 0x1e243c6805b0f25 0xa02dc7910f2a 0x14c41e585430382 0x1a8402f808f0a6a))) (q (q (w 0x16c01b824905ce 0x1a8c341801500e6 0x3cc0a8403780a2 0x54124803702c6) (w 0x1a8447a861704ee 0x56a00ac05105ce 0x125c1e9819902ea 0x36c29a8549069e)) (q (w 0x178c0e38afb0182 0x1ce43c887890f26 0x1a8c341867104ee 0xb9c3508249039a) (w 0x560128014806f 0x784369850b02ad 0x1e443ca87930bc6 0x144389405b84ee)))) (q (q (q (w 0x23d430b87e713b6 0x1a8c341801500b6 0x24ec2f582e70ce2 0xbb455a405f80a2) (w 0x9241bd81710da6 0x24ec2f5805a80e7 0x1a8c34182e70ce2 0x173202dc01500a2)) (q (w 0x17a047c249036e 0x5402d808f004a 0x3ec00c812c802b 0x94406b88c30cce) (w 0x1e2202dc1190033 0x1c7c08c80bf0102 0x9dc3ca882d0032 0x181c2e380150922))) (q (q (w 0x20ac31e893b0b5e 0x6c40a340198492 0x124413b801900b6 0x24ec30385c7002a) (w 0x8c3c94015804a 0x5439c878f0f2a 0x3b43f3401980a2 0x16e0a481b88047)) (q (w 0x9240e686430045 0x24ec2f5801900b6 0x14400a82e70d42 0x185c4538bc88047) (w 0x17e00c805111ea 0x17c0ff811b06f5 0x92449d85eb0046 0x8c00c80b1002a)))))))) (q (q (q (q (q (q (w 0x5449d86070b5e 0x1214023878c802b 0x14a00cc705002a 0x49c38987150dfa) (w 0x23d435f82d503f2 0x5400c80030ab6 0x1c4a00ac02500a2 0x24ec30385eb00e6)) (q (w 0x15141c34019853e 0x3dc1ea40238f32 0x32424285fb05e6 0x126415a81d102b2) (w 0x1524060853501ea 0xe1c3c885e30a8e 0x181c2e387390f26 0x1a8c34186711276))) (q (q (w 0x1a8412481cd0ab6 0x15f40ab402585ce 0x1e4c1c385e306f6 0x17e12486a30d06) (w 0x23c3ef80190121 0xdc08c401980be 0x9dc0e385430382 0xdc1758024806f)) (q (w 0x92429a80230796 0x14417386a10bc6 0x5240e7809a8047 0xb542e680ad007e) (w 0x142416f829b053a 0x5449d85af0b8e 0x1a8412481cd0046 0x20dc0b9402585ce)))) (q (q (q (w 0x544a481df17e2 0x4bc011893b0b5e 0x24ea011c249004a 0x6601180510032) (w 0x2432011c1e909fd 0x47c07f8019008e 0x64a012c8bd05aa 0xc02880150286)) (q (w 0xdc0238016806f 0x9200cc01900a2 0x6600c88f50c2e 0x6409782b10029) (w 0x5a40508ab48033 0x237a012c22f1592 0x12fc01284e7036a 0x24ec30380190006))) (q (q (w 0x274a012c051002a 0x8bc0ab84ed0a7a 0x1a0c012819f08f2 0x5413b87930d46) (w 0x96001801900a2 0xde25f81c5160d 0xdc01fc20f0159 0x940018277045e)) (q (w 0xde00a80510032 0xdc273803f11bd 0x6400184bf00a2 0x14f2012c025002a) (w 0x4bc23989e705ee 0x640288003004a 0x53c5644015802a 0x14440ee401982aa))))) (q (q (q (q (w 0x102012c067037a 0x14e405640378932 0x1460dd817c807f 0x57445682b702a5) (w 0x5b4036818507ea 0x594411804a80bf 0x1ce0b6822f1552 0x73c114825d01cd)) (q (w 0xac1dd835d06b2 0x15a047c0ef05a6 0x20141914057802a 0x21540e94091860e) (w 0x61c2b782990576 0x166c0c884e9041e 0x1c0bc80910062 0x15c001818f0aea))) (q (q (w 0x19c01280a68123 0x1142ba8091004b 0x142c24b409185d6 0x212c1a3830d09aa) (w 0x8ac371817b037a 0x1a8c1ad86710d06 0x1c743be847b05ce 0x156c1364099821e)) (q (w 0x1e043bf80990006 0x26600a80910ee2 0x101c143828b0179 0xbe426585b10ade) (w 0x110c220847114d6 0x5e427c859b088a 0x31c5cf800d0096 0x4a025c06d0122)))) (q (q (q (w 0x22c0de88770166 0xfc16680488027 0x1884338807f00b2 0x13e4018893b05ce) (w 0x22c5cf804f0026 0xc0258067037a 0x4e0488099018e 0xc401d810d08e1)) (q (w 0x30c38f870511ce 0x52c3c6840b06ee 0x2e641be403b8f26 0x5e453581070616) (w 0x31c29283fd004e 0xc04c80130122 0x12619888dc804f 0x16bc32e86bf0075))) (q (q (w 0x24ec41588f50b8e 0x15bc14c82bb0077 0x14402a820f030e 0x31c013859b0092) (w 0xc048804709ea 0x11c01280990026 0x102009c2eb0026 0x1cdc3b8801f0452)) (q (w 0x156c13680150ef6 0xb4c3c0800301de 0x1dfc3b8810f0e3a 0x210a00fc01500ae) (w 0x16f4012c12b16ae 0x54c14c88bd0c2e 0x11402f80670116 0x1c00080030aea)))))) (q (q (q (q (q (w 0x4c00f80bf0062 0x6f41c8823a800f 0x1c1178073035a 0x4c0018021003e) (w 0x8ac07188c88043 0x1f3c3a386ed04a6 0x22c00080b505aa 0x11c01e8067037a)) (q (w 0x31c00980bf0042 0x1e175801f000e 0x2241da810f00c9 0xc2a009c015000e) (w 0x6a415b8a130e6a 0x284c60e401f8272 0x7c0de83b508ee 0x4c003800300da))) (q (q (w 0x8640986fa803f 0x7c0018143173d 0x7a4028401f800e 0x3e0038197001e) (w 0x9e024852502f1 0x4201ec24f0085 0xf448280230416 0x1d1a008c4f504a6)) (q (w 0x9c03380110a22 0x11402384f5001e 0x1c00f80030016 0x7a4413400f8026) (w 0x1b45648501045e 0x5b4003800300d6 0x79a008c013001e 0x2e740c681a50722)))) (q (q (q (w 0xc25f806b1592 0x3c0b68011005a 0x1e17580070026 0x1d406282a502b5) (w 0x1504108821700f2 0x2ec42a580dd022a 0xb4c077870300ae 0x1dec098810f0e3a)) (q (w 0x1c00a87710e6e 0x1c2ba8062801f 0x1b9404b871e8023 0x16bc03788a105ea) (w 0x24ec28886a30d7e 0x44003878d11ea 0x4617580450aea 0x1c02380630075))) (q (q (w 0x1bd404b802e8027 0x189c00687cf0f8e 0x2c3ca81010fce 0x1c0088003001e) (w 0x10dc155871e8017 0x4cc11086e5012e 0x36003893b0bd6 0x185c006821f1491)) (q (w 0x1c008800b11ea 0x2e17580110026 0x361da8a130691 0x11245d3810501a5) (w 0x185c509847114e2 0xed4351889911ea 0x36001800b001a 0x2b43e687c90155))))) (q (q (q (w 0xec49d867705aa 0x1140a18007002a 0xbac006800b0006 0x52c0e5878c800f) (w 0xda005c0070f12 0xcc169882508f6 0xba430b808f01de 0x43c3be88f50e3a)) (q (w 0x543b887370ef6 0x203c1ec82bc801b 0x20400e400f883e 0xba443280070f12) (w 0x12008c93b0b8e 0x23c3954005800e 0x112408240138fae 0x11ec07c83c308e2))) (q (w 0x24ec31082930026 0xb9c35088f50d7e 0x7e32d86f2803b 0x1a8407c82f908e1) (w 0x2385ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(1,248),(2,39881505370039039793138854220322422816),(3,207),(4,10738606113),(5,8043262345282253488142),(6,8486321992268077449248),(7,616566683599784935083809620083),(8,968336046586855446),(9,70727916340571840472006688),(10,55),(11,8634058124472185520160),(12,9187564043220945027206),(13,9187564043215508455456),(14,22747295638928515443427187537503428258459623473184),(15,86446829827249107821133846),(16,1288115257482608654),(17,616566683599789438685986840674),(18,1288149346034122766),(20,1121528813870096564),(21,4362420253),(23,131951865233455),(24,1753174),(26,1761304),(28,1121528813870252146),(31,8633724806971932549152),(34,1925234),(35,1794162),(38,15906488491),(41,297140067983796383705699991584),(45,1360219033223684131),(48,995415378846400626),(52,33070043053145581105948851333826725697621338619929),(54,1121496923871535150),(59,596756620250782842714099032096),(65,2434168957717639150335545359745056),(66,17780452833153648756054013807327133719),(67,824194469963497498),(70,648554083757973528),(71,34156065564252600562614301),(73,69823066965544408020049966),(74,249105636377244124913928052264784340664342),(78,1085493968799195250),(79,14765686929),(81,16107331696),(82,594254743876193283555146858510),(84,8855491124144945102947),(87,100954161410884001644273728),(89,7583834129),(91,8855419019271705583648),(92,34155844108748123940339744),(104,33853612707887661302677529),(106,123623216985037856403734538),(111,1040432122323795994),(112,10552501493737053495322),(114,202317723639856),(116,4036761590889917731969210144005138084802985990),(117,79170675859472),(126,113252852039702),(130,14020966784795389992992),(132,328068593506798791529354223290670622711840),(135,12215099446),(136,927789357228883982),(139,1558304301049856079),(142,10551893429718945595414),(144,13577312602188029632529),(145,981897978128367638),(146,64986514830585133416054798),(148,15704399907),(149,157232310435854),(154,1080949680194322450),(155,995413728974577778),(159,14630920219),(160,927827294809227286),(165,14630256667),(179,8855364932641105379343),(182,127005875298350),(191,12322934004626561294353),(192,1085460978416599086),(206,34155844045687832680071182),(208,1612415116274950179),(209,8892384600201830383662),(211,1292577078822617135),(215,131951059410991),(217,113260234137615),(223,7600851283172352196654),(225,968374534259236910),(236,132503030603822),(237,43432856961041),(242,129361814499863262665064471),(245,1035946125889773774),(246,616566985831239838743653875827),(247,120410953375858),(268,981863891188006977),(289,72543592907666668718784627),(298,117659958730806),(309,1085493968463601778),(318,15237978922789741264913),(320,43985767284783),(326,3948013102772791754766),(329,1286289),(331,292760367212527630),(340,10552519508134623305760),(349,35737886392352),(350,136904768651379),(353,1974305),(358,175934276116512),(368,11806956639300933394464),(370,1121528813870293106),(372,424),(377,2147696662),(379,1121528813870358643),(395,824250001341431923),(397,8855473096552094556231),(405,11142914397690499817514),(413,136905372393641),(423,517972787932479526),(428,35738154893344),(429,35737349390365),(430,4026941466),(436,100955858466341818774847505),(459,1855518784631537696),(477,35738154827808),(497,292764765258956817),(500,131951865233469),(510,1121528264047370354),(531,569518312461471699435135221875),(535,1121528813870276723),(539,1278013),(554,824257698996314169),(559,1288072928499548177),(562,981897978128629792),(564,10551929466763308433433),(585,14698127505),(610,131953543487632),(629,4169319980767075581969),(640,9187564043223227007144),(663,131956025983003),(726,3514655),(734,3383583),(739,3547423),(759,2271877479334687806636249575604240),(767,1288149350664634382),(770,1612416770911297606),(784,3547457),(793,927841582420713487),(808,3514711),(812,136904768725107),(813,1288072926284922897),(814,3514715),(815,1035946125755531464),(833,3416427),(841,508942496047685664),(843,1288149350664634390),(845,10552573555734372728864),(849,416),(857,16174973137),(945,4169446089803314757649),(990,136905372786872),(991,1288112511857721361),(1026,118211795673235),(1031,8855486620552029077654),(1033,157232310493198),(1042,3481959),(1045,428),(1051,16175030432),(1074,3481935),(1082,1080943082922958863),(1088,3481903),(1093,12322933991431280402446),(1109,2951834874649145196561),(1115,157236001480729),(1127,126454307012635),(1129,3481969),(1139,1288077324331466777),(1141,1080977167783157775),(1146,413),(1152,113260167282749),(1161,3481963),(1164,119858981683227),(1165,15975961310915394396174),(1166,10552465399518153007136),(1172,12322888959833724805134),(1175,10552465437452847923232),(1181,432),(1188,1179681),(1199,131955691208861),(1213,1802321),(1234,1941709),(1245,136905574195431),(1246,8117414155483744403483),(1252,7302553858654636807934968194465862),(1260,1288072926284955665),(1301,119860592492571),(1308,1540294300318351379),(1311,127008022913159),(1316,175926222913568),(1389,113259361722383),(1395,131951865233435),(1399,113253993013263),(1413,136905372541104),(1429,16175038676),(1442,1049465171444646094),(1445,132505177284623),(1491,14631010331),(1525,132506990280849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x11ec01184570281 0x44002801d003e 0x3c061893b0b8e 0x1c006857500da) (w 0xa4c37840058006 0x1ec417981db119e 0x3c0618005000e 0x16001800d00da)) (q (w 0x203c21383dd0579 0x340e1806d083e 0x3e00280070006 0x257c1218b450579) (w 0x36400386970526 0x24ec2e3800f0186 0x160028003001a 0x1c1445b84930e3d))) (q (q (w 0x3e0038789015e 0xd62008c007125d 0x7614a8299086e 0x125c25882cd0add) (w 0x4c23d80110626 0x188417488250526 0x462ba893b0b8e 0xaf2009c0b30dd1)) (q (w 0x11ec24b84b112be 0x2094432817f0de6 0x1c009831305d2 0x740618140803f) (w 0x1bcc1a78169003e 0x44009831302fe 0xba44328031001e 0x15d4002893b0b8e)))) (q (q (q (w 0x3e0018007001a 0x20a008c2930d35 0xe9c090888b0672 0x44378822b00e2) (w 0x3c3c887490f62 0xba443288d30ab6 0xc002893b0b8e 0x239c382400f800e)) (q (w 0xb4c37d40138296 0x1a5c5d380cb010e 0x7649d85c70526 0x171c018800d0026) (w 0x1600780051276 0x86407f82d5010d 0x1c006800508ca 0x1c40744005801e))) (q (q (w 0x1ed43ca812500f6 0x1c17489130fc2 0x543c085750152 0x1efc37a400d800a) (w 0x4d40b48293062e 0xc418d8a39069e 0x28c2ba87e7001a 0x543c087e10f6a)) (q (w 0x20ac328893b0b8e 0xfa2006c007000a 0x14bc05b80870526 0x1e043ca87b5001a) (w 0x160038015000a 0x18404f400d808e 0x1b8c12a800f87fa 0x246438e82d309d6))))) (q (q (q (q (w 0x43c3ba87790006 0x1c00a87710f02 0x2a009c00d000a 0x1e24372879300e2) (w 0x1d8c3d9400b800e 0x79404a401f8dd2 0x3fc08b834d0cba 0xb5437686ef0de6)) (q (w 0x292413e86168047 0x2c00f80230456 0x11c44bd81eb0796 0x1140038061001e) (w 0x2e009800d000a 0x7200bc007002d 0x5c009c013001a 0xc022800b0062))) (q (q (w 0x14a005c005001a 0xfc09480b30dde 0x156c00680170016 0x2e0028003008a) (w 0x1ed400788750519 0x4c05b400f8f9e 0x1f9c297800f0062 0x11400587950f6a)) (q (w 0x3400280070006 0x1e3c0528788800b 0x2204195814915b6 0xa5c003800505d2) (w 0x1414981af15b6 0x204c38f400b800e 0x2402006c00715de 0x87c34980e50172)))) (q (q (q (w 0x2c017800d00b6 0x20ac46988810b5a 0x16002800705d2 0x212005c0070551) (w 0xbcc1ae83590452 0x23c07782d306b6 0x1dec3c0810f0e3a 0x3e00a87710e6e)) (q (w 0x83c26284550575 0x5b40038093037e 0x4e002800f0002 0x447a861705c1) (w 0x4a00bc005001e 0x14bc57380470526 0x5c007800501be 0x3414980a4800b))) (q (q (w 0x1ce43c7878915de 0x1c002882b0b5a 0x3940b3819c801b 0x234c006821f00b6) (w 0x1c00282e91102 0xbc149891a801b 0x34003893b11d6 0x1f40104005800a)) (q (w 0x4bc004400d88d2 0x25240024009800a 0x27642f740058012 0x171c0e7819b04ba) (w 0xac1ac83bb06ba 0x2607782d31276 0x1c72007c0610139 0x1cdc3bd87750012)))))) (q (q (q (q (q (w 0x142848007002a 0x1b9422b83688013 0x171c3c4829308ca 0x1c17488651276) (w 0xf1c585865e8027 0x3bc4ec86e503b2 0x1e2400280130e3e 0xc003893b0b8e)) (q (w 0x32c45b811c8027 0x24ec2e380130062 0x4e00387050f12 0x4c00a810f0011) (w 0x1eb403b809c8013 0x1ebc08280d10892 0x1428480070e7a 0x5e47a86bf0c2e))) (q (q (w 0x4dc00ec4c70cb1 0x1400384710cbe 0x48c0618426803f 0x7ac1ec88050386) (w 0xa4c00f86b304d6 0x2faa010c005000e 0x5140f681d9134a 0xc0028007106e)) (q (w 0x2e9c21b80868047 0x2400980210046 0x11c00740098006 0x2600280070012) (w 0x43c38e88b70e05 0x424515400f802a 0x1400387b101c2 0x8649d85c70062)))) (q (q (q (w 0x1bc437780690de5 0x171c47a86170db2 0xe944e440239276 0x24a4189867f08f6) (w 0x1c4406a870f0e26 0x117c32d80fb0196 0x14284802300e2 0x1a8c341893b0b8e)) (q (w 0xba441281a110ca 0x18140d140238062 0x441e385230626 0x20942ba802303b2) (w 0x171c007802105d2 0x156c00280311276 0x8e07581228023 0x6040ec804d17d5))) (q (q (w 0x9403380710046 0x156c00380210022 0xc449d85c7001e 0x28ac0704011800a) (w 0x4fc0114021800e 0x9416a8071010e 0x3c00880470042 0xc003893b0b8e)) (q (w 0x2600480310026 0x1acc595801d0cbd 0x3e002800707b2 0xa042ff839f003d) (w 0xd4005801700fa 0x1084186882b0b5a 0x2400380fd0186 0x3c0f7400b8006))))) (q (q (q (q (w 0x3f4061841f0016 0x2e00380090006 0x442007c0071239 0x16b4003892f0366) (w 0xa4c04640119056 0x1f40068469052e 0x3c008882b0b5a 0x24006c82b0b5a)) (q (w 0xc2004c00b0062 0x43b8400b801a 0x6002801b002a 0x1ef42de8299072d) (w 0x18cc38e82d31026 0x1c00a8771021e 0x22aa006c001000a 0xa4186805d137a))) (q (q (w 0x106c37281450032 0x201420382b70a02 0xcec217839f078e 0x11c459587bd1376) (w 0x3417b8a3f08e6 0x240038789000a 0x24000800b0006 0x69c374400d8006)) (q (w 0x30c18683e30256 0x2d2c14c841f0836 0x1ef4217839f078e 0x400382f708e2) (w 0x3400280030012 0x2400180010016 0xb9435980388003 0x1400480030002)))) (w 0x50586 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h29 h31 h55 h59 h61 h62 h76 h79 h95 h96 h97 h108 h112 h114 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1158,(R u98 Z2151 98),Z3575⟩,⟨Z329,(R (R Z1364 u31 31) u59 59),Z2525,Z3801⟩,⟨Z651,(R u34 (R u1 Z1669 1) 34),(R (R Z2800 u114 114) u126 126),(R Z3922 u76 76)⟩,⟨Z951,Z1958,(R u62 (R Z3199 u61 61) 62),Z4046⟩⟩,⟨⟨(R u65 Z115 65),Z1192,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3619⟩,⟨Z403,Z1401,Z2624,Z3837⟩,⟨(R u15 Z737 15),Z1779,(R (R Z2909 u119 119) u128 128),Z3947⟩,⟨(R u82 Z998 82),Z2014,Z3325,Z4091⟩⟩,⟨⟨(R u1 Z213 1),Z1235,(R u125 Z2310 125),Z3697⟩,⟨Z471,(R u29 Z1455 29),Z2679,Z3874⟩,⟨Z794,(R u98 Z1837 98),(R Z2962 u123 123),Z3995⟩,⟨Z1059,(R u112 Z2054 112),Z3463,Z4119⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1297 18),(R Z2380 u126 126),Z3745⟩,⟨(R (R Z561 u76 76) u79 79),(R u62 Z1513 62),(R u125 Z2735 125),Z3900⟩,⟨(R u82 Z906 82),Z1894,(R Z3093 u59 59),Z4023⟩,⟨(R u82 Z1109 82),Z2097,Z3536,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1179 u95 95) u119 119),(R Z2166 u108 108),Z3582⟩,⟨Z336,Z1370,(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1739 98),Z2859,(R Z3928 u76 76)⟩,⟨Z962,(R Z1983 u55 55),(R u63 Z3235 63),(R Z4067 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),Z1200,Z2232,Z3635⟩,⟨(R u1 Z421 1),Z1410,(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨(R (R u15 Z748 15) u31 31),Z1791,Z2920,Z3955⟩,⟨(R u82 Z1009 82),(R u112 Z2039 112),Z3333,Z4099⟩⟩,⟨⟨(R u65 Z227 65),(R u29 Z1248 29),Z2329,Z3716⟩,⟨(R u15 Z518 15),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2691,Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,(R u62 Z2972 62),Z4005⟩,⟨(R Z1074 u93 93),Z2060,Z3488,Z4125⟩⟩,⟨⟨(R u15 Z302 15),Z1311,(R u63 Z2399 63),Z3773⟩,⟨Z575,(R (R (R Z1549 u93 93) u96 96) u126 126),(R u125 Z2746 125),Z3906⟩,⟨Z917,Z1905,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4029⟩,⟨(R u82 Z1120 82),Z2106,Z3542,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1184,(R Z2191 u59 59),Z3595⟩,⟨(R Z348 u79 79),(R (R Z1390 u95 95) u123 123),Z2594,Z3826⟩,⟨Z719,Z1752,(R Z2881 u55 55),(R Z3934 u76 76)⟩,⟨Z967,Z1991,(R u63 (R u62 Z3268 62) 63),(R Z4073 u96 96)⟩⟩,⟨⟨Z159,Z1212,Z2277,Z3661⟩,⟨(R u65 Z440 65),Z1414,Z2647,Z3860⟩,⟨(R u15 Z778 15),(R Z1796 u97 97),(R (R Z2934 u59 59) u61 61),Z3959⟩,⟨Z1023,Z2043,Z3341,Z4108⟩⟩,⟨⟨(R u65 Z237 65),Z1265,(R Z2351 u48 48),Z3722⟩,⟨(R u15 Z525 15),(R u29 Z1502 29),Z2700,Z3883⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,Z2994,Z4009⟩,⟨(R u18 Z1081 18),Z2077,Z3495,Z4130⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1325 82),(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3787⟩,⟨(R u15 Z622 15),Z1623,(R u62 Z2761 62),Z3912⟩,⟨Z935,(R u98 Z1932 98),(R u127 (R u125 Z3161 125) 127),(R Z4035 u96 96)⟩,⟨Z1132,(R Z2115 u97 97),Z3547,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1188,Z2211,Z3615⟩,⟨Z384,Z1394,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u15 Z725 15),Z1766,Z2898,(R Z3938 u76 76)⟩,⟨(R u18 Z974 18),(R (R Z2008 u111 111) u119 119),Z3317,(R Z4077 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),Z1224,(R Z2301 u61 61),Z3683⟩,⟨(R u65 Z449 65),Z1429,Z2656,Z3864⟩,⟨(R u15 Z783 15),(R u34 Z1802 34),(R u125 Z2945 125),(R Z3987 u96 96)⟩,⟨(R u29 Z1043 29),Z2047,Z3452,Z4112⟩⟩,⟨⟨Z275,(R Z1286 u93 93),Z2362,Z3737⟩,⟨Z554,(R u62 (R u29 Z1507 29) 62),(R (R Z2724 u55 55) u61 61),(R Z3895 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,(R (R Z3016 u114 114) u126 126),Z4014⟩,⟨(R u18 Z1094 18),Z2091,Z3505,Z4145⟩⟩,⟨⟨(R u15 Z317 15),Z1343,Z2488,Z3793⟩,⟨(R u15 Z631 15),(R Z1631 u31 31),Z2776,Z3916⟩,⟨Z940,(R u98 Z1943 98),(R u62 Z3193 62),Z4040⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z3561,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1161,(R u98 Z2152 98),Z3577⟩,⟨Z330,(R (R Z1366 u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3803⟩,⟨Z653,(R u34 (R Z1729 u2 2) 34),(R (R Z2801 u114 114) u126 126),(R Z3923 u76 76)⟩,⟨Z952,Z1971,(R u62 (R Z3200 u61 61) 62),Z4047⟩⟩,⟨⟨(R u65 Z118 65),Z1196,(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨Z406,Z1404,Z2630,Z3839⟩,⟨(R u15 Z739 15),Z1780,(R (R Z2910 u119 119) u128 128),Z3949⟩,⟨(R u82 Z1000 82),Z2017,Z3327,Z4093⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1236 29),(R u125 Z2319 125),Z3703⟩,⟨Z512,(R u29 Z1464 29),Z2681,Z3875⟩,⟨(R u112 Z818 112),(R u98 Z1841 98),Z2965,Z3996⟩,⟨Z1065,(R u112 Z2055 112),Z3464,Z4120⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1299 18),(R u63 Z2394 63),Z3756⟩,⟨(R (R Z563 u76 76) u79 79),(R u62 Z1515 62),Z2736,Z3901⟩,⟨(R u82 Z907 82),(R Z1900 u97 97),(R Z3094 u59 59),Z4024⟩,⟨(R u82 Z1113 82),Z2100,Z3538,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1180 u95 95) u119 119),Z2170,Z3589⟩,⟨Z342,Z1375,(R u34 (R u18 Z2557 18) 34),Z3814⟩,⟨Z694,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2872,(R Z3929 u76 76)⟩,⟨Z963,(R Z1984 u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4068 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),Z1202,Z2233,Z3639⟩,⟨(R u1 Z423 1),Z1411,(R Z2643 u119 119),Z3854⟩,⟨(R (R u15 Z749 15) u31 31),Z1792,Z2922,Z3956⟩,⟨(R u82 Z1010 82),Z2040,Z3335,Z4103⟩⟩,⟨⟨(R u65 Z231 65),(R u29 Z1254 29),(R u62 Z2335 62),Z3718⟩,⟨(R u15 Z519 15),(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2696 u114 114),Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,(R u62 Z2977 62),Z4006⟩,⟨(R Z1075 u93 93),Z2064,Z3489,Z4127⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1316 82),(R u63 (R u15 Z2401 15) 63),Z3774⟩,⟨Z618,(R (R (R Z1550 u93 93) u96 96) u126 126),(R Z2749 u119 119),Z3907⟩,⟨Z922,(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128),Z4030⟩,⟨Z1126,Z2109,Z3543,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1185,(R Z2193 u59 59),Z3596⟩,⟨Z362,(R Z1391 u123 123),Z2598,Z3827⟩,⟨Z720,Z1763,(R Z2883 u55 55),(R Z3935 u76 76)⟩,⟨Z969,Z1997,(R u63 Z3269 63),(R Z4074 u96 96)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1214,(R Z2297 u61 61),Z3670⟩,⟨(R u65 Z443 65),Z1415,Z2652,Z3861⟩,⟨(R u15 Z779 15),Z1799,(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨(R u29 Z1025 29),Z2044,Z3385,Z4109⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R u112 Z2356 112),Z3724⟩,⟨(R u15 Z529 15),(R u29 Z1503 29),Z2710,Z3884⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,Z2995,Z4010⟩,⟨(R u18 Z1083 18),Z2080,Z3496,Z4131⟩⟩,⟨⟨Z310,(R u82 Z1328 82),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3789⟩,⟨Z625,(R Z1628 u31 31),(R u62 Z2762 62),Z3913⟩,⟨Z936,(R u98 Z1936 98),(R u127 (R u125 Z3162 125) 127),Z4036⟩,⟨Z1135,(R Z2116 u97 97),Z3553,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1189,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3616⟩,⟨Z387,Z1395,(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨(R u15 Z726 15),Z1769,Z2904,Z3943⟩,⟨(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),Z3318,Z4079⟩⟩,⟨⟨(R u1 Z206 1),(R Z1232 u96 96),(R Z2302 u61 61),Z3684⟩,⟨(R u65 Z452 65),(R (R Z1441 u76 76) u96 96),Z2671,Z3866⟩,⟨(R u15 Z785 15),(R u98 Z1826 98),(R u125 Z2955 125),(R Z3988 u96 96)⟩,⟨Z1046,(R u112 Z2051 112),Z3458,Z4114⟩⟩,⟨⟨Z276,Z1288,Z2364,Z3738⟩,⟨Z558,(R u62 (R u29 Z1509 29) 62),(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨(R u82 Z901 82),Z1887,Z3071,(R Z4019 u96 96)⟩,⟨(R u82 Z1103 82),Z2093,Z3521,Z4147⟩⟩,⟨⟨(R u15 Z318 15),Z1344,Z2499,Z3794⟩,⟨(R u29 (R u15 Z632 15) 29),(R u34 (R u1 Z1663 1) 34),Z2782,(R Z3918 u76 76)⟩,⟨Z941,(R u98 Z1948 98),(R u62 Z3194 62),Z4042⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3563,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1167,(R u98 Z2160 98),Z3578⟩,⟨Z332,(R (R Z1367 u31 31) u59 59),(R (R Z2538 u97 97) u114 114),Z3806⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1735 98),(R (R Z2804 u114 114) u126 126),(R (R Z3925 u76 76) u96 96)⟩,⟨Z960,(R Z1979 u55 55),(R u62 (R Z3201 u61 61) 62),Z4048⟩⟩,⟨⟨(R u65 Z125 65),Z1197,Z2226,Z3632⟩,⟨(R u1 Z417 1),Z1406,Z2636,Z3840⟩,⟨(R (R u15 Z745 15) u31 31),Z1789,(R Z2911 u128 128),Z3950⟩,⟨(R u82 Z1007 82),Z2018,Z3328,Z4095⟩⟩,⟨⟨(R u65 Z225 65),(R u29 Z1242 29),(R u125 Z2322 125),Z3704⟩,⟨(R u15 Z513 15),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2682,Z3876⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R Z1850 u108 108),(R u62 Z2966 62),Z3997⟩,⟨(R Z1070 u93 93),Z2056,Z3465,Z4121⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1303 18),(R u63 Z2396 63),Z3763⟩,⟨Z569,(R u62 Z1516 62),(R u125 Z2743 125),(R Z3903 u96 96)⟩,⟨(R u82 Z910 82),(R Z1901 u97 97),(R Z3096 u59 59),Z4026⟩,⟨(R u82 Z1114 82),Z2102,Z3539,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1181 u95 95) u119 119),Z2172,Z3591⟩,⟨Z345,Z1381,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z695,Z1746,Z2875,(R Z3930 u76 76)⟩,⟨Z964,Z1985,(R u63 (R u62 Z3265 62) 63),(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1205,Z2243,Z3641⟩,⟨(R u1 Z426 1),Z1412,(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1794 u97 97),Z2932,Z3957⟩,⟨(R u82 Z1011 82),Z2041,Z3337,Z4104⟩⟩,⟨⟨(R u65 Z232 65),Z1259,(R u62 Z2337 62),Z3719⟩,⟨Z522,Z1500,(R Z2697 u114 114),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,(R u62 Z2978 62),Z4007⟩,⟨Z1076,Z2067,Z3491,Z4128⟩⟩,⟨⟨Z307,(R u82 Z1319 82),(R u63 (R u15 Z2402 15) 63),Z3784⟩,⟨(R u15 Z620 15),Z1617,Z2753,Z3908⟩,⟨Z924,(R u34 Z1922 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4031⟩,⟨Z1129,(R Z2112 u97 97),Z3545,Z4162⟩⟩⟩,⟨⟨⟨Z88,Z1186,(R Z2195 u59 59),Z3613⟩,⟨Z363,(R (R Z1392 u95 95) u123 123),Z2604,Z3828⟩,⟨Z722,Z1764,(R Z2884 u55 55),(R Z3936 u76 76)⟩,⟨(R u18 Z971 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3271 63),(R Z4075 u96 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1215,(R Z2299 u61 61),Z3680⟩,⟨(R u65 Z446 65),Z1420,Z2653,Z3862⟩,⟨(R u15 Z780 15),(R u34 Z1800 34),(R (R Z2938 u59 59) u61 61),Z3982⟩,⟨(R u29 Z1032 29),(R u112 Z2045 112),Z3395,Z4110⟩⟩,⟨⟨(R u65 Z239 65),(R Z1282 u93 93),(R u112 Z2357 112),Z3733⟩,⟨(R u15 Z530 15),(R u62 (R u29 Z1504 29) 62),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,Z3001,Z4011⟩,⟨(R u18 Z1087 18),Z2086,Z3498,Z4141⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1329 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3791⟩,⟨(R u29 Z628 29),(R Z1629 u31 31),(R u62 Z2767 62),Z3914⟩,⟨Z937,(R u98 Z1937 98),(R u127 (R u125 Z3164 125) 127),Z4038⟩,⟨Z1141,Z2117,Z3559,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1190,(R (R Z2218 u108 108) u111 111),Z3617⟩,⟨Z399,Z1399,(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨(R u15 Z729 15),Z1777,(R (R Z2906 u119 119) u128 128),Z3944⟩,⟨(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3319,Z4081⟩⟩,⟨⟨(R u1 Z207 1),(R Z1233 u96 96),Z2307,Z3686⟩,⟨Z455,(R (R Z1446 u76 76) u96 96),Z2673,Z3868⟩,⟨Z789,(R u98 Z1828 98),(R u125 Z2956 125),Z3993⟩,⟨Z1052,(R u112 Z2052 112),Z3460,Z4116⟩⟩,⟨⟨Z281,(R u18 Z1290 18),(R u112 Z2368 112),Z3739⟩,⟨(R (R Z559 u76 76) u79 79),(R u62 (R u29 Z1510 29) 62),(R u125 Z2731 125),Z3898⟩,⟨(R u82 Z902 82),Z1892,Z3091,Z4020⟩,⟨(R u82 Z1107 82),Z2094,Z3524,Z4149⟩⟩,⟨⟨(R u15 Z320 15),Z1355,Z2511,Z3799⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1666 1) 34),Z2783,(R Z3920 u76 76)⟩,⟨Z948,(R u98 Z1949 98),(R u62 Z3195 62),Z4044⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3572,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3579⟩,⟨Z333,Z1369,(R (R Z2539 u97 97) u114 114),Z3809⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1736 98),(R (R Z2805 u114 114) u126 126),(R Z3926 u76 76)⟩,⟨Z961,(R Z1982 u55 55),(R u62 (R Z3202 u61 61) 62),(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),Z1199,Z2231,Z3633⟩,⟨(R u1 Z420 1),Z1407,(R (R Z2641 u119 119) u123 123),Z3841⟩,⟨(R (R u15 Z747 15) u31 31),Z1790,Z2912,Z3951⟩,⟨(R u82 Z1008 82),Z2021,Z3331,Z4097⟩⟩,⟨⟨(R u65 Z226 65),(R u29 Z1247 29),(R Z2324 u111 111),Z3706⟩,⟨(R u15 Z517 15),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2690,Z3877⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R u62 Z2971 62),Z3998⟩,⟨(R Z1071 u93 93),(R u112 Z2057 112),Z3467,Z4122⟩⟩,⟨⟨Z300,(R u18 Z1308 18),(R u63 (R u15 Z2398 15) 63),Z3765⟩,⟨Z572,(R (R (R Z1548 u93 93) u96 96) u126 126),(R u125 Z2744 125),Z3904⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1903 u97 97),Z3112,Z4028⟩,⟨(R u82 Z1115 82),Z2103,Z3540,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1182,Z2179,Z3594⟩,⟨(R Z347 u79 79),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z718,Z1751,(R Z2880 u55 55),(R Z3932 u76 76)⟩,⟨Z966,Z1988,(R u63 (R u62 Z3266 62) 63),(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1211,Z2276,Z3644⟩,⟨(R u65 Z434 65),Z1413,(R (R Z2646 u119 119) u123 123),Z3859⟩,⟨Z777,(R Z1795 u97 97),(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨(R u82 Z1012 82),(R u112 Z2042 112),Z3339,Z4106⟩⟩,⟨⟨(R u65 Z233 65),Z1264,(R u62 Z2339 62),Z3721⟩,⟨(R u15 Z524 15),(R u29 Z1501 29),(R Z2699 u114 114),Z3882⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z2989,Z4008⟩,⟨(R u18 Z1077 18),Z2076,Z3493,Z4129⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1323 82),(R u112 Z2476 112),Z3786⟩,⟨(R u29 (R u15 Z621 15) 29),Z1620,(R u62 Z2755 62),Z3910⟩,⟨Z934,(R u34 Z1924 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4032⟩,⟨Z1130,(R Z2114 u97 97),Z3546,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1187,(R Z2196 u59 59),Z3614⟩,⟨Z378,(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨Z723,Z1765,Z2897,(R Z3937 u76 76)⟩,⟨(R u18 Z972 18),(R Z2006 u111 111),(R u63 Z3273 63),(R Z4076 u96 96)⟩⟩,⟨⟨Z194,Z1218,(R Z2300 u61 61),Z3682⟩,⟨(R u65 Z447 65),Z1424,Z2655,Z3863⟩,⟨(R u15 Z782 15),(R u34 Z1801 34),(R u125 Z2944 125),Z3983⟩,⟨(R u29 Z1038 29),(R u112 Z2046 112),Z3451,Z4111⟩⟩,⟨⟨Z244,(R Z1283 u93 93),(R u112 Z2359 112),Z3735⟩,⟨(R u15 Z531 15),(R u29 Z1506 29),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R u18 Z891 18),Z1881,Z3007,Z4013⟩,⟨(R u18 Z1089 18),Z2088,Z3500,Z4143⟩⟩,⟨⟨(R u15 Z315 15),Z1341,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3792⟩,⟨(R u29 (R u15 Z630 15) 29),(R Z1630 u31 31),(R u62 Z2768 62),Z3915⟩,⟨Z938,(R u98 Z1942 98),(R (R u125 (R Z3175 u93 93) 125) u126 126),Z4039⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),Z3560,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1191,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3618⟩,⟨Z402,Z1400,Z2623,Z3835⟩,⟨(R u15 Z735 15),Z1778,(R (R Z2907 u119 119) u128 128),(R Z3946 u96 96)⟩,⟨(R u82 Z997 82),Z2011,Z3321,Z4083⟩⟩,⟨⟨(R u1 Z211 1),(R Z1234 u96 96),(R u125 Z2308 125),Z3688⟩,⟨Z460,(R u29 Z1453 29),Z2678,Z3873⟩,⟨Z791,(R u98 Z1829 98),(R u125 Z2957 125),Z3994⟩,⟨Z1053,Z2053,Z3462,Z4118⟩⟩,⟨⟨Z288,(R u18 Z1293 18),(R u112 Z2370 112),Z3741⟩,⟨(R (R Z560 u76 76) u79 79),Z1512,(R u125 Z2734 125),Z3899⟩,⟨(R u82 Z903 82),Z1893,(R Z3092 u59 59),Z4022⟩,⟨(R u82 Z1108 82),Z2096,Z3525,Z4153⟩⟩,⟨⟨Z323,(R (R Z1363 u31 31) u59 59),Z2512,Z3800⟩,⟨(R u29 (R u15 Z634 15) 29),(R u34 (R u1 Z1668 1) 34),Z2795,(R Z3921 u76 76)⟩,⟨Z950,Z1955,(R u62 (R Z3198 u61 61) 62),Z4045⟩,⟨Z1156,(R u98 Z2148 98),Z3574,Z1156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
