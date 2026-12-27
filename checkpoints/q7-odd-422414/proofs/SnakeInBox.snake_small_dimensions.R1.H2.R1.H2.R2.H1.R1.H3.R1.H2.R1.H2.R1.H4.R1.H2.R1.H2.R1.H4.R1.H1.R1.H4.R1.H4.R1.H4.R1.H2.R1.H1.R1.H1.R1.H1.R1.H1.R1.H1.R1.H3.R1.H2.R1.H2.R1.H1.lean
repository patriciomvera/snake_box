import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2570633 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128653330300956) (lf 141838208024582) (lf 141838208024582)) (lf 96218878664843) (lf 129207314768011) (lf 64329148555315)) (node (node (lf 3154239495) (lf 133057014022256) (lf 3154239495) (lf 3154239495)) (lf 106114751783081) (lf 16443416725) (lf 16980549869)) (node (lf 963853893275631750) (lf 101717107957927) (lf 139103053766869) (lf 3211577)) (node (lf 88521156264080) (lf 12550774941) (lf 1117024664621220008) (lf 3342701))) (node (node (node (lf 11208351879) (lf 1490998) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 1062970472097464460) (lf 2007157)) (node (lf 792721505079361672) (lf 1466419) (lf 122609976631447) (lf 3227907)) (node (lf 7969822190145161560200) (lf 66524279136297) (lf 194621209362531) (lf 3195205)) (node (lf 56628003266567) (lf 1581121) (lf 1071986469458493610) (lf 3252619))) (node (node (node (lf 1812062219) (lf 1572928) (lf 1812062219) (lf 1812062219)) (lf 1360112928808026126) (lf 63228026216531) (lf 139104664576181)) (node (lf 46732801122323) (lf 133603213615283) (lf 12691900403601361141784) (lf 3473695)) (node (lf 120407060603027) (lf 101717107875993) (lf 128108608413863) (lf 3490135)) (node (lf 1035927981531660455) (lf 14228750536) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 112710479093899) (lf 136354072559706) (lf 112710479093899) (lf 112710479093899)) (lf 35737416622121) (lf 1089988771796639890) (lf 136905641238713)) (node (lf 3691175955) (lf 12148170901) (lf 122610379350227) (lf 3440943)) (node (lf 121506840682645) (lf 32439015923739) (lf 66528037642281) (lf 3408231)) (node (lf 12416524425) (lf 15638012103) (lf 1080995317913796782) (lf 105563317338136)))) (node (node (node (node (lf 9799024774) (lf 100067235512366) (lf 9799024774) (lf 9799024774)) (lf 129204227498123) (lf 1679437) (lf 1666395641519685682)) (node (node (lf 79174434898054) (lf 138554706460786) (lf 79174434898054) (lf 79174434898054)) (lf 132504104607919) (lf 48934106488855) (lf 3129472)) (node (lf 48932092846103) (lf 828762948696850582) (lf 139103053766813) (lf 3473723)) (node (lf 434221) (lf 16980123829) (lf 58830516477995) (lf 3457393))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 1450157) (lf 183623408467982) (lf 68727329415253)) (node (lf 3422773267) (lf 63225878454323) (lf 999917878962176150) (lf 3350935)) (node (lf 3959660571) (lf 66524279119897) (lf 16242229475) (lf 3244363)) (node (lf 10847144912192706764806) (lf 175930450911280) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 5033385995) (lf 133053792796736) (lf 5033385995) (lf 5033385995)) (lf 131403519221927) (lf 12470404365078758055954) (lf 1117027414004367540)) (node (lf 99516339658901) (lf 133603213598867) (lf 119311441666201) (lf 3195173)) (node (lf 120409073868947) (lf 136902151184565) (lf 1071984270166999238) (lf 3391835)) (node (lf 3825541159) (lf 6912794631) (lf 132507057627309) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 1966192) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446959) (lf 6241820755) (lf 136905574121656)) (node (lf 5838659591) (lf 1482901) (lf 122610245001371) (lf 3244337)) (node (lf 14832345229) (lf 172627285327898) (lf 136905372803303) (lf 3539303)) (node (lf 1400875) (lf 15638012041) (lf 70926084186161) (lf 126454038577176)))) (node (node (node (node (lf 4764852231) (lf 126455514972206) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 761933) (lf 134706483585203)) (node (lf 1187857) (lf 132503030833297) (lf 1540279456911376406) (lf 8658067569)) (node (lf 119307817394327) (lf 100617260679318) (lf 995415378645057692) (lf 3375425)) (node (lf 1482925) (lf 16980025501) (lf 1630361895557480490) (lf 3391859))) (node (node (node (lf 110512261111943) (lf 119859250413626) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 598033) (lf 66528305913909)) (node (lf 12013707411) (lf 63225610002451) (lf 1777753) (lf 3547567)) (node (lf 3959644179) (lf 66524279021593) (lf 1612345848116297798) (lf 3162451)) (node (lf 100616656707719) (lf 12953460897) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 13624270987) (lf 1753174) (lf 13624270987) (lf 13624270987)) (lf 1071953480082866342) (lf 133605092925651) (lf 70926621122665)) (node (lf 1237015) (lf 1089973376486105234) (lf 977398781112287384) (lf 3326245)) (node (lf 981886983818403986) (lf 136902151184537) (lf 1071983720075411622) (lf 3539291)) (node (lf 7046897705) (lf 117661167575174) (lf 1135037413930401964) (lf 126453501706256))) (node (node (node (lf 3154255887) (lf 128658296356966) (lf 3154255887) (lf 3154255887)) (lf 62125695672337) (lf 14564368595) (lf 1121530463204868280)) (node (lf 100615582834835) (lf 31339772796951) (lf 990912328639266970) (lf 3326259)) (node (lf 19193348118) (lf 12550758555) (lf 136904835915945) (lf 3342697)) (node (lf 32438747488267) (lf 7181279307) (lf 132507192107241) (lf 138548666662936)))) (node (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 15906480331) (lf 134156727763122)) (node (lf 6493974569610265067656) (lf 132504104607889) (lf 122610110881991) (lf 8657969217)) (node (lf 7969714099905612644488) (lf 66524279136309) (lf 14967070935) (lf 3506497)) (node (lf 56628003282983) (lf 1135012671697354908) (lf 131407411962027) (lf 3539315))) (node (node (node (lf 756688309946753158) (lf 131953878499386) (lf 756688309946753158) (lf 756688309946753158)) (lf 26941189316623) (lf 50033618231379) (lf 139104933028083)) (node (lf 12013756563) (lf 11289920815357093109778) (lf 48934106505241) (lf 3375389)) (node (lf 6107389979) (lf 136901614297269) (lf 131407277777123) (lf 3359063)) (node (lf 127005875364007) (lf 178126521466952) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 7453250302387237781643) (lf 1785946) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 133605092909203) (lf 13872528070710125199416)) (node (lf 3691192343) (lf 7852204085) (lf 1558296054712647754) (lf 3244331)) (node (lf 1279072873654468628) (lf 9150449853405433594008) (lf 62129454243881) (lf 3514795)) (node (lf 15637749927) (lf 7047028807) (lf 16175194287) (lf 136349106503696))) (node (node (node (lf 122891) (lf 138553901154406) (lf 122891) (lf 122891)) (lf 91882494649641645356941328) (lf 16443449557) (lf 1711438235534524524)) (node (lf 118209782161559) (lf 1396146674501828646) (lf 68725718605853) (lf 3424567)) (node (lf 88521223381137) (lf 12953542813) (lf 136904835670185) (lf 3457387)) (node (lf 10994520702001000833034) (lf 12175328519691929477130) (lf 132507124990128) (lf 105563585773596))))) (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 129204361732267) (lf 119860459298954) (lf 63228563054643)) (node (node (lf 385039) (lf 136355548954736) (lf 385039) (lf 385039)) (lf 97318524493969) (lf 9003002018649834406036) (lf 16980549853)) (node (lf 963870386017198226) (lf 101717107957911) (lf 121510733455517) (lf 3359035)) (node (lf 105563922071704) (lf 16980074669) (lf 1925227) (lf 3285391))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 1417387) (lf 614415) (lf 68727597867123)) (node (lf 1812127763) (lf 32439284441139) (lf 118211661586583) (lf 3260675)) (node (lf 1269787) (lf 66524279136281) (lf 194621209395299) (lf 3227973)) (node (lf 56628540137479) (lf 175926222979120) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 2885804043) (lf 126456722931776) (lf 2885804043) (lf 2885804043)) (lf 97318524510375) (lf 50033618214931) (lf 139104933028053)) (node (lf 29139004497941) (lf 102816619585683) (lf 136903762043093) (lf 3490079)) (node (lf 102814874558603) (lf 136901614297257) (lf 131407143526599) (lf 3539287)) (node (lf 1035923583082487942) (lf 1630279) (lf 130307900154029) (lf 83572547584016))) (node (node (node (lf 95118293082253) (lf 138553095848026) (lf 95118293082253) (lf 95118293082253)) (lf 26941189333009) (lf 1089990970819895442) (lf 136905641107641)) (node (lf 5838659603) (lf 16443154611) (lf 121510733439179) (lf 3457327)) (node (lf 10805813389) (lf 1414162721943142426) (lf 13282160193960348811304) (lf 3424615)) (node (lf 15637881001) (lf 13490512009) (lf 1974385) (lf 117657945423896)))) (node (node (node (node (lf 1105927) (lf 105564793733166) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 630859) (lf 1666395090623021106)) (node (node (lf 95667176464522) (lf 138555109113976) (lf 95667176464522) (lf 95667176464522)) (lf 132503030849681) (lf 47834326425623) (lf 1958111)) (node (lf 101715094462613) (lf 101167352135846) (lf 139103053717661) (lf 3506491)) (node (lf 160532187676712) (lf 12953428125) (lf 1630362445917470794) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 925773) (lf 68727329415221)) (node (lf 5570256915) (lf 63225475784723) (lf 972895731106496662) (lf 3449251)) (node (lf 6107144219) (lf 35737953443865) (lf 16242262243) (lf 3440975)) (node (lf 100617059377319) (lf 1441222253865271344) (lf 68726792478797) (lf 3219847))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 96218744414351) (lf 12470512451469814947858) (lf 1135041812513849524)) (node (lf 117108525703317) (lf 837769598330101906) (lf 136903762043033) (lf 3227941)) (node (lf 120409073868939) (lf 136901614280857) (lf 1071984270166999206) (lf 3440987)) (node (lf 7046766631) (lf 127008023060679) (lf 139104127393965) (lf 105562780467216))) (node (node (node (lf 918828892453707914) (lf 1982578) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 7852433491) (lf 136905573990584)) (node (lf 5838921751) (lf 2007221) (lf 999920078253867210) (lf 3162419)) (node (lf 8117288054694580748428) (lf 1414162721943142426) (lf 132506789404873) (lf 3178857)) (node (lf 32438747504683) (lf 1044953874296258696) (lf 70926084153393) (lf 128653061865496)))) (node (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 837765199746654346) (lf 893005) (lf 133605898215603)) (node (lf 3288473615) (lf 106114751733905) (lf 1540278906820018198) (lf 8658067521)) (node (lf 101715631349909) (lf 1515577) (lf 1135028616763703452) (lf 3408193)) (node (lf 12081004712) (lf 16979959965) (lf 131407546245323) (lf 3424627))) (node (node (node (lf 92919001391241) (lf 1523770) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 925713) (lf 13724918087124272185396)) (node (lf 10403111059) (lf 63225878437907) (lf 66526426882133) (lf 3383707)) (node (lf 6107127827) (lf 94300641436780481642561560) (lf 1612345848116297766) (lf 3277139)) (node (lf 127005875314855) (lf 106115288670369) (lf 13429734148749316948012) (lf 3539325))) (node (node (node (lf 11476885643) (lf 128657222615126) (lf 11476885643) (lf 11476885643)) (lf 1071953480082866318) (lf 133605361361107) (lf 70926621122649)) (node (lf 30238247673875) (lf 1482805) (lf 1117012018828214424) (lf 3162407)) (node (lf 981886983818403978) (lf 136901614182553) (lf 1908841) (lf 3244381)) (node (lf 11879653543) (lf 126457260597382) (lf 1135039063399170220) (lf 128652524994576))) (node (node (node (lf 139279) (lf 131956831289446) (lf 139279) (lf 139279)) (lf 35737416572945) (lf 14832804051) (lf 2072701)) (node (lf 118207768879251) (lf 31339772698647) (lf 999919527894007962) (lf 3391797)) (node (lf 19193348110) (lf 102816283967642) (lf 136905372803273) (lf 3359083)) (node (lf 58827831894059) (lf 7181393995) (lf 132507192074417) (lf 95667980976156)))) (node (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 3288703019) (lf 15906611405) (lf 1099011914909499570)) (node (lf 792713258540826760) (lf 7084346957107568115856) (lf 122610110881943) (lf 3162371)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 14967062742) (lf 3522881)) (node (lf 56628540153895) (lf 1135012671697289372) (lf 129207851638955) (lf 3277173))) (node (node (node (lf 900812294115631238) (lf 136351925076026) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899417126) (lf 63227757764691) (lf 136905641320661)) (node (lf 14161240211) (lf 102816619602099) (lf 66526426882073) (lf 3359007)) (node (lf 50031738707987) (lf 106115288719529) (lf 128108608643271) (lf 3408215)) (node (lf 127005338427527) (lf 1679561) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 86321394720907) (lf 126458467762266) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622125) (lf 133605361344659) (lf 13872528070710125068344)) (node (lf 5838675991) (lf 11363716797751741530132) (lf 1558296054712647706) (lf 3309867)) (node (lf 10537361549) (lf 9150449853405433495704) (lf 66527500755017) (lf 3162467)) (node (lf 12416589993) (lf 860233) (lf 16040943847) (lf 138548129792016))) (node (node (node (lf 3154239499) (lf 131957099724906) (lf 3154239499) (lf 3154239499)) (lf 106114751783085) (lf 14564368533) (lf 1711438235534524508)) (node (lf 118209782145171) (lf 1396146674501828630) (lf 68725718556701) (lf 3473719)) (node (lf 106113677893785) (lf 16980123835) (lf 1117024664621465768) (lf 3539307)) (node (lf 10994736874783114616842) (lf 129207314784459) (lf 132507124957360) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 102815948431499) (lf 128656552321162) (lf 1666395641519816786)) (node (node (lf 96216999387275) (lf 138554572243056) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849705) (lf 1761367) (lf 16980484317)) (node (lf 963870385950048390) (lf 101717107859607) (lf 139103053766861) (lf 3391803)) (node (lf 105563922071696) (lf 16980074653) (lf 59930565173291) (lf 3375473))) (node (node (node (lf 11208417415) (lf 128655075131446) (lf 11208417415) (lf 11208417415)) (lf 11611234445) (lf 581647) (lf 66528306159701)) (node (lf 3422740499) (lf 63225610018867) (lf 122609976533143) (lf 3293443)) (node (lf 1946378259) (lf 35737953542169) (lf 133606435250403) (lf 3293509)) (node (lf 10846928735012546469894) (lf 1441222253865271344) (lf 1071985919098699946) (lf 3424633))) (node (node (node (lf 5033287691) (lf 128655746220096) (lf 5033287691) (lf 5033287691)) (lf 97318524510351) (lf 63227757748243) (lf 139104933028021)) (node (lf 46731190542357) (lf 133603213631667) (lf 119311441764505) (lf 3522847)) (node (lf 120407060603019) (lf 136901614297241) (lf 131407143526567) (lf 3211609)) (node (lf 1035927981128999046) (lf 6912811079) (lf 139104396091597) (lf 95667175669776))) (node (node (node (lf 112711552868493) (lf 1884262) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688745) (lf 1744981) (lf 136904835801273)) (node (lf 47832446984211) (lf 1515701) (lf 122610245066955) (lf 3506479)) (node (lf 14832378013) (lf 172627285393450) (lf 13282196222757367775272) (lf 3457383)) (node (lf 15637749897) (lf 15638143177) (lf 70926084186217) (lf 119856968712216)))) (node (node (node (node (lf 1543626759) (lf 119858445107246) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 6241755211) (lf 134706483716307)) (node (lf 95667176464518) (lf 106114751766673) (lf 1540279456911474758) (lf 1949918)) (node (lf 119307280507029) (lf 101167352135830) (lf 139103053652125) (lf 3522875)) (node (lf 1417385) (lf 16980123821) (lf 1630362445917470762) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (lf 1417357) (lf 630801) (lf 68727597867093)) (node (lf 5570453523) (lf 32439284424723) (lf 999917878962077846) (lf 3482023)) (node (lf 32437539397651) (lf 66524816023593) (lf 1892455) (lf 3457359)) (node (lf 96218610196615) (lf 12953526449) (lf 68726792478765) (lf 3375485))) (node (node (node (lf 10403045515) (lf 138551351017536) (lf 10403045515) (lf 10403045515)) (lf 131403384971431) (lf 12470512453668838203410) (lf 1135043461982617780)) (node (lf 954862087250813074) (lf 1089973376620331187) (lf 136903762026649) (lf 3260709)) (node (lf 837755303000948874) (lf 106115288604825) (lf 1044962122311188646) (lf 3473755)) (node (lf 3825606697) (lf 118210990497927) (lf 1135039063399415980) (lf 119856431841296))) (node (node (node (lf 1171471) (lf 2031736) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 6241853525) (lf 1121530463204868280)) (node (lf 47832446984199) (lf 1499191) (lf 999920078253867162) (lf 3277107)) (node (lf 1812127759) (lf 12550824107) (lf 132506789404841) (lf 3211625)) (node (lf 58827026571307) (lf 1663051) (lf 7584161841) (lf 131951596797976)))) (node (node (node (node (lf 4764917767) (lf 136351119769646) (lf 4764917767) (lf 4764917767)) (lf 1053937981860438154) (lf 7315628109) (lf 134156727894226)) (node (lf 88520417992841) (lf 132504104607913) (lf 122610110882003) (lf 8658034801)) (node (lf 101715094446217) (lf 35737953558581) (lf 1135028616763637916) (lf 3440961)) (node (lf 1368103) (lf 864793395117523100) (lf 130307900334251) (lf 3473779))) (node (node (node (lf 110512261177481) (lf 126456320278586) (lf 110512261177481) (lf 110512261177481)) (lf 26941189349415) (lf 7583899665) (lf 13724936101522781667380)) (node (lf 12013723795) (lf 11289668611578937106450) (lf 48934106603545) (lf 3211543)) (node (lf 3959644171) (lf 106115288719541) (lf 1612345848116068390) (lf 3293523)) (node (lf 127004935774343) (lf 106115221553312) (lf 13429788191944845393964) (lf 3359103))) (node (node (node (lf 13624369291) (lf 131955757547606) (lf 13624369291) (lf 13624369291)) (lf 1071953480082833550) (lf 133605361377491) (lf 70926621024345)) (node (lf 47830433718291) (lf 3825639475) (lf 1794139) (lf 3211559)) (node (lf 981886983751221386) (lf 7084382990303170461848) (lf 66528037642343) (lf 3342685)) (node (lf 12416524455) (lf 1646665) (lf 16175194347) (lf 131951059927056))) (node (node (node (lf 3154255887) (lf 133056342933606) (lf 3154255887) (lf 3154255887)) (lf 62126769446953) (lf 16443416787) (lf 70926889558125)) (node (lf 100615582834823) (lf 30239992635415) (lf 1810525) (lf 3359031)) (node (lf 19193315342) (lf 12953542837) (lf 136905372803241) (lf 3391851)) (node (lf 58827026554891) (lf 6107521035) (lf 132507124990184) (lf 100066027552796)))) (node (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 14832738445) (lf 1099011914909499570)) (node (lf 792721505079378060) (lf 8855301943827497320616) (lf 119311441649815) (lf 3187075)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 1859683) (lf 3547567)) (node (lf 30239724199943) (lf 1135009372759752860) (lf 1071986469458690250) (lf 3309941))) (node (node (node (lf 900812294652502150) (lf 138550948364346) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899417102) (lf 63228026200147) (lf 136905641320629)) (node (lf 14161436819) (lf 100617462112403) (lf 66526426865689) (lf 3408159)) (node (lf 85232590957988797898440714) (lf 106115288719513) (lf 128108608643239) (lf 3424599)) (node (lf 127005875298439) (lf 1745097) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 95117487743115) (lf 128657491050586) (lf 95117487743115) (lf 95117487743115)) (lf 26941189365777) (lf 1089990970954121427) (lf 13872528070709319761976)) (node (lf 47830433718279) (lf 12416622771) (lf 1558296054712582170) (lf 3359023)) (node (lf 14832345243) (lf 9150449853405299277976) (lf 66527500754985) (lf 3309923)) (node (lf 11879653513) (lf 7047159881) (lf 16040943791) (lf 100065759117336))) (node (node (node (lf 3154239495) (lf 136355146301546) (lf 3154239495) (lf 3154239495)) (lf 97318524526737) (lf 16443482325) (lf 1711438235534458972)) (node (lf 118209782145159) (lf 1396146674501730326) (lf 68725718491165) (lf 3506487)) (node (lf 106113677893777) (lf 12550840477) (lf 1080992019110232232) (lf 3178861)) (node (lf 10994736881380184383498) (lf 120410282221707) (lf 132506990739632) (lf 1277980))))) (node (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (lf 129205167038635) (lf 128657491845258) (lf 1666395641519816754)) (node (node (lf 96216999387271) (lf 136355683172466) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783057) (lf 48934106587159) (lf 139104597410012)) (node (lf 1253401) (lf 100617327796375) (lf 121510733389981) (lf 3440955)) (node (lf 105563922038928) (lf 12953493661) (lf 59930564976683) (lf 3441009))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 5033746447) (lf 66528306159669)) (node (lf 5570224147) (lf 32439150206995) (lf 999917878962176198) (lf 3326211)) (node (lf 1946378251) (lf 66524816023605) (lf 15705358563) (lf 3342661)) (node (lf 10847144907794660253702) (lf 175930450911288) (lf 1941613) (lf 3449251))) (node (node (node (lf 2885902347) (lf 131954281152576) (lf 2885902347) (lf 2885902347)) (lf 97318524477583) (lf 63228026183699) (lf 136905641074869)) (node (lf 86321931657363) (lf 133602945163411) (lf 136903762043081) (lf 3178789)) (node (lf 120409073885339) (lf 106115288703129) (lf 127008828350631) (lf 3359067)) (node (lf 1384489) (lf 6912925767) (lf 139104396091565) (lf 100065222246416))) (node (node (node (lf 112711552966797) (lf 1917034) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 5973385299) (lf 136905574121688)) (node (lf 3691175943) (lf 16443187381) (lf 122610245066907) (lf 3522863)) (node (lf 14832345237) (lf 172627285393434) (lf 13282196226605859799080) (lf 3506535)) (node (lf 8560118009301034123400) (lf 14564270217) (lf 62129722695729) (lf 1245208)))) (node (node (node (node (lf 2617368583) (lf 1425454) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 7315497035) (lf 134706483716275)) (node (lf 95667109314694) (lf 132504104607917) (lf 1540279456911474710) (lf 8658067577)) (node (lf 101715631349911) (lf 101167352037526) (lf 1135028616763703500) (lf 3350935)) (node (lf 1482921) (lf 16980123805) (lf 1630362445917274154) (lf 3359091))) (node (node (node (lf 92919001325703) (lf 117660227125306) (lf 92919001325703) (lf 92919001325703)) (lf 1941677) (lf 925769) (lf 68727597867061)) (node (lf 10134659219) (lf 63225878470707) (lf 999917328870719638) (lf 3514795)) (node (lf 50031738724379) (lf 66524816023577) (lf 57731273482279) (lf 3490127)) (node (lf 127005338443943) (lf 12953526433) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 120410953392339) (lf 2039929)) (node (lf 954862087519248530) (lf 1089971177462849682) (lf 136903761928345) (lf 3309861)) (node (lf 981870491076804746) (lf 136902151184553) (lf 1071984270166769830) (lf 3490139)) (node (lf 7046832169) (lf 127008023044231) (lf 1080994218401956012) (lf 1179664))) (node (node (node (lf 25839664226315) (lf 2064508) (lf 25839664226315) (lf 25839664226315)) (lf 62126769446957) (lf 7852499029) (lf 136904768684216)) (node (lf 84023517546404981246148614) (lf 31339772796967) (lf 999920078253801626) (lf 3309875)) (node (lf 157231907782670) (lf 12550824091) (lf 136904835915977) (lf 3309929)) (node (lf 58827831877675) (lf 6107537483) (lf 13577380161132188991536) (lf 136349643374616)))) (node (node (node (node (lf 4765048839) (lf 138550143057966) (lf 4765048839) (lf 4765048839)) (lf 1053944578930204810) (lf 14832738507) (lf 134156727894194)) (node (lf 97317584773257) (lf 132503030800529) (lf 119311441748119) (lf 8658034753)) (node (lf 6789122479188201341064) (lf 31339772813337) (lf 1135028616360984732) (lf 3473729)) (node (lf 30239724216359) (lf 1135012671697354924) (lf 131407411962059) (lf 3506547))) (node (node (node (lf 110512261243017) (lf 128655343566906) (lf 110512261243017) (lf 110512261243017)) (lf 26941189349391) (lf 1728595) (lf 13724936103172250435636)) (node (lf 14161207443) (lf 11289920813158069854226) (lf 66526426882121) (lf 3244315)) (node (lf 6107127819) (lf 101717107974297) (lf 1612345298024710182) (lf 3342675)) (node (lf 100617059360903) (lf 696397) (lf 13429788193594314162220) (lf 3383707))) (node (node (node (lf 13624500363) (lf 138552827412566) (lf 13624500363) (lf 13624500363)) (lf 1071952929991475342) (lf 120410953375891) (lf 13872528070710125199448)) (node (lf 1677910023) (lf 7852171315) (lf 50033349713947) (lf 3162411)) (node (lf 1286173) (lf 9150449853405433594024) (lf 62129454243913) (lf 3318163)) (node (lf 11342766217) (lf 5973286983) (lf 16175194343) (lf 133050571571216))) (node (node (node (lf 3154239499) (lf 136354877866086) (lf 3154239499) (lf 3154239499)) (lf 62126769446929) (lf 14832836821) (lf 14020102025498824900700)) (node (lf 118207768879239) (lf 11437233557518980268054) (lf 68725718605909) (lf 3408183)) (node (lf 157231907782670) (lf 12953542829) (lf 132506789159081) (lf 3441003)) (node (lf 58827831861259) (lf 7181262859) (lf 1085498367919587504) (lf 102265050841116)))) (node (node (node (node (lf 10134610055) (lf 119858981978166) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 15906480269) (lf 133605831098546)) (node (lf 792721505079378056) (lf 8855301943827363070096) (lf 122609976631495) (lf 3195139)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 63229100089443) (lf 3178821)) (node (lf 56628540203047) (lf 1135012671294636188) (lf 1071986469458690218) (lf 3342709))) (node (node (node (lf 1138699) (lf 119859653066816) (lf 1138699) (lf 1138699)) (lf 1360113478899384334) (lf 63227623530515) (lf 139104664576213)) (node (lf 7748434236364146507923) (lf 133602945179827) (lf 66526426767385) (lf 3440927)) (node (lf 102814874558611) (lf 136902151184567) (lf 131407277777095) (lf 3473751)) (node (lf 819750800968704134) (lf 1745101) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 95118293049483) (lf 131956025983066) (lf 95118293049483) (lf 95118293049483)) (lf 62125695688749) (lf 981902380739747986) (lf 136905641238745)) (node (lf 47832447000599) (lf 1482931) (lf 1558295504352788506) (lf 3408175)) (node (lf 10805813397) (lf 1531963) (lf 66528037642313) (lf 3342691)) (node (lf 15637815465) (lf 14564270279) (lf 16040911023) (lf 102264782405656))) (node (node (node (lf 122887) (lf 138554169589866) (lf 122887) (lf 122887)) (lf 132503030849709) (lf 14832803989) (lf 139104664527069)) (node (lf 819738705199775878) (lf 1396146124410372118) (lf 12839352759550854397980) (lf 3522871)) (node (lf 106113677861009) (lf 16980074677) (lf 1117020816129196200) (lf 3244397)) (node (lf 102816082665643) (lf 129206375243915) (lf 1990771) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203a446c455094d 0x202a447c7cf04d6 0x1f2a405c26b04ee 0x1f1640587c504d2) (w 0x1c4435dc7b70d75 0x22463d386e09017 0x155443648938ec6 0x1edc388489590ca)) (q (w 0x226609c8170912f 0x1c6238dc6b10e35 0x226e36183ab0d5e 0x1c5444ec7a70f49) (w 0x1e943d38786913f 0x1e9609c88328f0f 0xf02450c5250a91 0x1edc36e44c98992))) (q (q (w 0x22962aa86569147 0x229e42d81391069 0x22a635987b50d11 0x1c0a455c7b70f69) (w 0x1d5c36747038f6e 0x22b61dc818b0e4a 0x14dc457c6ad0ec9 0x22ce0ea830c9163)) (q (w 0x22ac3d148b58622 0x229445bc6891157 0x22ee3d186589173 0xc3236ec8970db9) (w 0x7642c048bd8626 0x230621083c0917f 0x95a362c6b10d89 0x67c11d48c3841a)))) (q (q (q (w 0x3d40db830e918b 0x232613483aa918f 0x1abc465c7bf0d11 0x1e2c36048cd8d86) (w 0x34418648cf8dc6 0x14dc0ca831091a3 0x235607b84ac91a7 0x8f246bc13902e5)) (q (w 0xb2400448d983e6 0x1bae3d486ea91b7 0x23760c582b70d8e 0x193246fc31f05f1) (w 0x18bc33c48e185ce 0x15842f748e38d1e 0x1e1c2f748e584ca 0x1a3c2d485550cba))) (q (q (w 0x239e13f85f68f0f 0x23a612980510b41 0x5d2475c8cf02e5 0xb7416548ed81b2) (w 0x23c6381871091df 0x17d2479c17b1081 0x1e8439148f58b72 0x1d4e27f83b90ea6)) (q (w 0x19ba47bc1b90a95 0x18e430c48f98996 0xea4405817491f7 0x23fe1a3819291fb) (w 0x1eb2480c5730ccd 0x1e2c39649038d66 0x241614a83b48e5b 0x1be2397c7590e5d))))) (q (q (q (q (w 0x1ec438946ab8d56 0x51400449078f5e 0x1edc3a349098282 0x2436357870a9217) (w 0x1af4487c7b10e09 0x2436486874e9223 0x244e419838510dd 0x2248ac69310dd)) (q (w 0x1eb248bc13f0286 0x8a41ce49199216 0x1eec344491b876a 0x23fe1a688fe8f77) (w 0x942264c4c50991 0x1ab4371491d8372 0x1c5e38b823f123f 0x5460a9800702a1))) (q (q (w 0x196a0a9c7b70de9 0x1eac39046f5913e 0xd9a3a2c3b90e8a 0x1abc37e49218542) (w 0x1cf2491c6c305fa 0x124435f873d8f4e 0x1ce63db8738924b 0x1ef2493c6ab0d7d)) (q (w 0x1a2437189298f16 0x1b9a496c23f1257 0x80412946e78d62 0x24c60dc8310925f) (w 0x1eba499c5050781 0x1abc36149358f62 0x24e6265866a926f 0x21b249dc1d90325)))) (q (q (q (w 0x24f64108841063e 0x62c38087ab0d91 0x24fe14081928e03 0x23fa4a0c27b0325) (w 0x1abc372494386ee 0xee2357c6c3047e 0x1aa436849458e3e 0x18e433546a98316)) (q (w 0x250614089408da3 0x19ac337863d1275 0x251e10580089277 0x8341284949901e) (w 0x253610685a09297 0x185a4a7c90f0ded 0x14942cf49518c72 0x255638b83a892a7))) (q (q (w 0x212a4abc7b10e91 0x199a4acc6930d1e 0x1a64425495b8c72 0x1cb4360495d8d2a) (w 0x2586347886c92bf 0x17e24b1c69510d9 0x1a5c43649658b8a 0x15b42a749679082)) (q (w 0xe340c94969835e 0x25b6457873e92d7 0x33a37cc8910df1 0x59e174847f02ce) (w 0x1b8c35686c102e9 0x224616f830a8dc7 0x5d24b7c9410492 0x54402c4971924a)))))) (q (q (q (q (q (w 0x1cae3d3872a92e7 0x22460dc88911281 0x25d60dc85df0a9d 0x1ed24bbc1b904ad) (w 0x1ed634483a9112e 0x14d244bc20b04ad 0x226c0ba49798aaa 0x25ee28f88669137)) (q (w 0x2162170c2e1019d 0x8fa4bec7fd0256 0x7642fd497f8dc6 0x6ac14082549303) (w 0x26163ac87be9307 0x23340ba46c38d86 0x258e4b18868930f 0x262607882c30619))) (q (q (w 0x1e224c5c3e50bf5 0x13e442c46ad8d5a 0x16823c4c7fd10de 0x1dca4c6c223045e) (w 0x154c2fd47738f6e 0x263e0f983688f6f 0xd661ad818f06b1 0x1e4a1adc2670755)) (q (w 0x13c04c49918f4e 0x7540e0404b8096 0x207c0cf885a9327 0x265e22783c0932b) (w 0x19723c7c9030f1d 0x1c441d349038f46 0x266e47883669333 0x1be4120499d874e)))) (q (q (q (w 0x267e3d4869a8df3 0x26860c580010d8e 0x1e424d1c1ed03ea 0x7cc12049a58f62) (w 0x1e443d88760934f 0xee1f3803a9353 0x26ae43e831f1089 0x1b7611e86dd0751)) (q (w 0x24d6c2a10611 0x182234dc69d0d36 0x253c17f469d8c46 0x85a4a7c2af06ca) (w 0x1ec436f49af8442 0x1fba382c7051363 0xda24d9c31d063e 0x63c1ce48f191e2))) (q (q (w 0x7cc40a49b5831a 0x1ac438649b79076 0x1c36311867a8d63 0x1eb24dcc19f0a6d) (w 0xdcc41949bb8e06 0x16924dec2a1055e 0x167a4dfc05300aa 0x10cc43449c18b4e)) (q (w 0x13c02885a49387 0x240e2aa8902938b 0x1a1a4e3c5b90b3d 0x140449949c98b72) (w 0x1e424e5c4eb1267 0x52427647919362 0x273e3c58778939b 0x94a4e8c2eb0d0d))))) (q (q (q (q (w 0xd9a4e9c2230452 0x1ec43ba49d5855e 0x11824ecc6f713af 0x1e9c3bb49db88ea) (w 0x18142c587938f26 0x277e1f381e693bb 0x17d24f0c6b106c9 0x26c43ba49e38ad6)) (q (w 0x26c60cf82f88eeb 0x1cc24f2c2590bf5 0x279e38f87318f52 0x79a4f4c5530a61) (w 0x1f524f5c3e307c2 0x8cc134881304ce 0x27be2d4867c93db 0x13ca4f8c3231095))) (q (q (w 0x1e9c3b149f388aa 0x27d623b83c08f4f 0x15fa4fbc1d707d5 0x27e62fa85f903be) (w 0x27ee23c83e70781 0xd724fec3df0781 0x11cc1e049ff831a 0x19bc173864a9403)) (q (w 0x12ec32d4a038cce 0x210c28f8844940b 0x19ac0f1857c940f 0x77c3374a098cce) (w 0x28364e7858e9417 0x70a507c91f0479 0xc44508c30d03aa 0x285612c83b49427)))) (q (q (q (w 0x19f250bc2e50769 0x1c7a359c6b30f5a 0x267e1dc8001133e 0x28662ef85dd0a4d) (w 0x286e15182ad1341 0x1a0c50ec2eb0c99 0x288628e8616943f 0x288e3e6843310bd)) (q (w 0x19a2512c2c50621 0xb141b94a278aa6 0xcd40e1830a9453 0x8a41da4a2b831e) (w 0x28be23c8686945b 0xf02518c5790ccd 0xf7c1e84035806a 0x144c1df85149467))) (q (q (w 0x145622a84a88a27 0x28d628283fb09dd 0x185246ac4c911a9 0x114c2768a3788fa) (w 0x266e4cd83a89473 0x28ee2bc84c70ccd 0x28f633381e30cd5 0x28fe25783df0951)) (q (w 0x13b24a9c5db12a5 0x5c2520c4f3082e 0xb1430f4a4381b6 0x291e15e830c948b) (w 0x5ca524c7b10d79 0x29361b38a4b9222 0x196e34488ab0cb5 0x255c3dc48ab8c46))))))) (q (q (q (q (q (q (w 0x294634484d9149f 0xfbe1f783f5133d 0x290c529c91106d1 0x1542024a438252) (w 0x5d252ac4ed09d6 0xe9a52bc2fb124e 0x1bd41d34a598d26 0x106c2e846f58d2e)) (q (w 0x16441b0860a94b7 0x1364359874694bb 0x1d1e14a85f68d67 0x17ea52fc5a90b15) (w 0x29243a44a618ad2 0x4e426e88990e93 0x110c21c899e9493 0xfcc09584dc8873))) (q (q (w 0x17d41158a5a8887 0x1e2c3a64a638bf6 0x4a40b847798ef2 0x27400c803c8f17) (w 0x1b0c0b94a658142 0x299e04186c38d12 0x185a534c5bf0b39 0x23340b84a6b858a)) (q (w 0x29be49382fa94db 0x5c2538c073130d 0x16c02c4925924a 0x29d61088a2894e7) (w 0x29de0d9856d0a95 0x1ec453cc7b90d11 0x29f633c8a7b8f5e 0x1d0253fc06d130d)))) (q (q (q (w 0x26162488689130a 0x233444c4a81878e 0x2a1653d86769507 0x2a1e0d88341061d) (w 0x1ebe3d787b10f71 0x2612393c7270771 0x24a43b247b981d6 0x241c33e47658d12)) (q (w 0x1d063ac8740920f 0x1ebe34487af0cf9 0x1f02494c21111b5 0x1a241b589858d62) (w 0x1bfe38e86fe9513 0x1c7634482fb0f82 0x2a2e25380270951 0x129a546c6ff05fd))) (q (q (w 0x70a547ca8b07a6 0xc2c1868a91804a 0x1ef63de86889527 0xc2c186818f1521) (w 0x2a5607581709523 0x1efe3df86910d11 0xc8c54bc8b70cb9 0x1d6c3d4871e9533)) (q (w 0x1554298471f8772 0x2a760ed830e9537 0xc3254fc33b0615 0x176c3464aa1816e) (w 0x152c0ea866e9547 0xafc30b4aa58ae2 0x1c8c1dc4aa78c7a 0x2aa607582fa8e47))))) (q (q (q (q (w 0x15242a5802907a1 0x152445f85509557 0x2ab62b48666917f 0x1a1a557c33f061d) (w 0x198c1864ab18c72 0x2ad609c836a9567 0x15f255bc345061d 0x4e426e4ab983b2)) (q (w 0x1c9639283b89577 0x185255ec3fb09d5 0xb8c3264abf8a3a 0x159a560c6150c3e) (w 0x72e29885370396 0xee2561c5d50d19 0x1d643a749e793ce 0x1d660a584f28e9f))) (q (q (w 0x27e24c2c9850d11 0x32c2414ac58baa 0x167402b84028907 0x26141b34ac78b3e) (w 0x1cae39587629593 0x1d8e1e180d10955 0x293e3448a4f09b5 0x154c2fb4acb825e)) (q (w 0x2b3e1118212959b 0x15a42fa4ad186da 0x2b560ca853295a7 0xc2a56bc07302e5) (w 0x19aa56cc30d004a 0x2c41704adb867e 0x27ce28c89f285c3 0x21a250fc47d143d)))) (q (q (q (w 0x1a544524add8d32 0x2a1e07a8a86914b 0x2242472c69511c9 0x1a4c3da4891875a) (w 0x1a96352800095bf 0x2353c6a70001 0x1a84000469f8d3e 0x635180008d43)) (q (w 0x62a351c6c70315 0x1b2c0c546c78d92 0x1b2e366818a8d93 0xb6a0c5c6cf0315) (w 0x1c841dc42db8de6 0x1a263e086888773 0x1d6a16dc7b105b5 0x1ea436946cd8f52))) (q (q (w 0x1b4e3d486d68d9f 0x1b1a34fc7ab0d3d 0x1eac1dc46c78f56 0x1a863d086a08773) (w 0x1c8a364c7a10d91 0x1e0c00046d78f42 0x1b2e3c186ca8003 0x1a92379c7570e69)) (q (w 0x1d5c39246a58eae 0x1bc638786f08e43 0xe92353c70f0d4d 0xeb44b7470f8d26) (w 0x1c964b685308e47 0x1cd625b84b30e41 0x137c249816d0851 0x1ef44ab873d0e5a)))))) (q (q (q (q (q (w 0x23ba3abca790f76 0x8c1e9475b8606 0xc8c06c871c8f07 0x4e41f984de8f43) (w 0x1eae4ab8a788f53 0x17e23d8c3f314a1 0x2f430b47c18836 0x1574456496d88be)) (q (w 0x29ec33d496f8ab6 0x1405b8a1294a3 0x2b86111821494f7 0x1c05d8ae386e6) (w 0x2b9e454871095cb 0x1bba574c74902e5 0xff42774aeb8d4a 0x2bbe094836695db))) (q (q (w 0x5d2578c3c70919 0x1cd40c54af380e6 0x2bd60958a948e6b 0x28da57bc5c513f1) (w 0x11d430f4a3788e6 0x257c0b94af98c2e 0x175c3464afb8852 0x17ec11585d095fb)) (q (w 0x273c3de4aff8bea 0x2c0e3a484de9603 0x1a9a2e7c22f0b9d 0x2c160ba80e901c6) (w 0x4bc33e891909b9 0x1eac2214b0789f2 0x2c2e27c84429613 0xea255fc437157d)))) (q (q (q (w 0x2dc22f4907920e 0x2c3e28e861e961b 0xeaa588c04f0429 0x292c1b44b1395ce) (w 0x2c5635387369497 0xa8458bc4370c31 0xa8421b8b0e9633 0x28861508a20961f)) (q (w 0x298a58dc7ab09b9 0xa8445e4a638ad2 0x2c7e21b848e963b 0x13b2590c1d30615) (w 0x2c8e2478123086e 0x29b2570cae11451 0xfcc3594b2581b2 0x2b9c52c46b38b52))) (q (q (w 0xd241a78192964f 0x2b9e57383a69653 0x1822595c5bd0bf1 0x89c2e94b2d8542) (w 0x255c26f4b2f8b4a 0x2cce01080089663 0x1812468c2a111a1 0x1c843b74b358c42)) (q (w 0x2ce63538770966f 0x1b0a59dc9a50c09 0x273c39f4b3d80e6 0xf1c28f848d0b16) (w 0x2b5a59fc44107e6 0x16bc4564b418252 0x173c34345af8b62 0x173e32186868b63))))) (q (q (q (q (w 0x2d0e21b83ed09d5 0x17da5a2c4370951 0x18843354b478b7a 0x29ee05e8a7a9693) (w 0x1d2a324c2eb0c91 0xf0c2574b4b9322 0x2d3e01184ae969b 0x112a324c6490d0d)) (q (w 0x14341e049e793ce 0x8a42fc4b518a16 0x18fc228848296a7 0x1e0635487808907) (w 0x19da517c477145d 0x2dc2314b558b52 0x16ca5abc4ad094e 0x15ac2a44b598efe))) (q (q (w 0x15225adc3cb0bae 0x176c4504b5d8796 0x2d7e14c85fa9143 0x176c5b0c5250b39) (w 0x197416c863496c7 0x18fc22886148c6b 0x18d631a865696cb 0xc3a5b3c6410c2d)) (q (w 0xbc415a4b698366 0x16ec1fd859c96d7 0x2dbe1c3819296db 0x5f45b8c2990769) (w 0x23d62ea88f496e7 0x162a5bac3c30959 0x1dc2206c415081a 0x14643464b778d52)))) (q (q (q (w 0x29e449a870c96f3 0x2d563118b5496f7 0x13c20a2c14513e5 0x4725bec14b0802) (w 0x188430b4b7f85c2 0x15441f0854a9703 0x2e1621284909707 0x2a4632688e11521)) (q (w 0x14945b08417158d 0xdcc16f82ce970f 0x2e2e1f288f49713 0x12325c6c0c7017d) (w 0x2f45724b8f886e 0xcb413a83a495cb 0x19ec317862d0b5e 0x81c2e943a58cfa))) (q (q (w 0x2bfa5c8c5a50b3a 0x2bfe1dd85d70ad6 0x18225a2c0d11689 0x17143244b93886e) (w 0x2e5620284ee8c93 0x295423080070176 0x2e66162830a972f 0x33a5c0c51d1701)) (q (w 0x2be08f8121015e 0x141e28385030781 0x1b6636486d903f5 0x1a1a5cdc029037d) (w 0x2e6c2a44b9d8b8a 0xb741684b9b8a96 0x298a5cfc311061e 0xc4c1d54a638bae)))))))) (q (q (q (q (q (q (q (w 0x2e8e2dd85f49743 0x2e9622280e30925 0xf025d3c5730781 0x84a5d4c4c70986) (w 0x15bc5ae4bab80a6 0x15241ef8aaa96bb 0x2e8638d8ba0975b 0x2ebe26784cd0781)) (q (w 0x280a5d8c3510769 0x64a5d9c3bd0ae6 0x16fc1e04bb585ca 0x2ee61a8866e976f) (w 0x2eee2568541061d 0x19a24d6c3131359 0x29a25dec6450672 0xdc42d14a6987f6))) (q (q (w 0x1a2c1fd8a350b7e 0x176c2944a6994d2 0x1eec4c88604977f 0x2f0e0ed85fa9783) (w 0x12aa5e2c2c30621 0x19ac18784750a82 0x2f1e1a280f90cde 0x12aa5e4c3390cd5)) (q (w 0xbac3254bcb886e 0xc4c5a4867a979b 0x2f3e1a1866e9693 0x76c3374bd18ae2) (w 0x16e42ea85750bee 0x2f56019811e97a7 0x15225ebc0271465 0x26443dd4bd98932)))) (q (q (q (w 0x2ace559861697b7 0x2e6a5e4c63d1791 0x116c30f4bdd954a 0x2f864998ab097bf) (w 0x13aa5f1c0d902e1 0x2ac25f2c41b0832 0x1c7c2904be78a0a 0x14645f28ba88e3f)) (q (w 0xb0430c4be988aa 0x2fa45f34beb8c7a 0x18c04c4be79752 0xf042e28ab097d3) (w 0x2fbe229893317db 0x18525f8c22f1769 0x14742d1496d92da 0x2fd61628a9297e7))) (q (q (w 0x1a325fbc00301fd 0x77c2be4bf98bc2 0x2ff6310866897f7 0x19aa5ffc12302e5) (w 0x190c5044c018c8e 0x15a40e14c03877a 0x190c1e04c058aea 0x302614885f8980f)) (q (w 0x2f76337834517b9 0x173e49985cf0781 0x1aa2605c3bd0a21 0x14ca606c26f04ea) (w 0x5d20cdc55d0336 0xb5446e4c0f81d6 0x304e20b89f49823 0x2c6a58fc0d1163d))))) (q (q (q (q (w 0x3ec2544c158272 0x18ec30a4c1788b2 0xf0260dc4511833 0x30762dc8b8b145e) (w 0x17e260fc2df0595 0x15b43a34c21845e 0x309616483729847 0x2f72500c4171401)) (q (w 0x1e725eec68b0ad2 0x7dc2c8479d8e42 0x15241f288be984f 0x19261df86489853) (w 0x30ae2b883530cdd 0x1c4432e85ed0755 0x17b63dd88a9113a 0x1bd2616c441091d))) (q (q (w 0x22a44814c2f8c46 0x30c648683689207 0x19aa619c2a10615 0x3645244c358c8a) (w 0x30de06c8a569493 0x2c2a61cc67f0ccd 0x1cea61dc12b15d2 0x2ba4221473b9676)) (q (w 0xd3c3374ae98256 0x30f623c864a9677 0xbac3344c3f8cd2 0x310e09784da9883) (w 0x22622c93d0cb1 0x1682623c025016e 0xcbc4144c49841e 0x313610683729897)))) (q (q (q (w 0x15862af85610b5d 0x1a9a627c0a911b9 0xe9a628c131026a 0xb6433d4c53864e) (w 0x9843514c55874e 0x23c41d44c5784b6 0x4cc09b86a491e3 0x316e19283a698b3)) (q (w 0x317612d82610315 0x185262fc2df06e5 0x952630c47908e2 0x14946304c63810e) (w 0x319e0c2811698cb 0x2372634c27f04a5 0x26bc12b40ad815a 0x36c4b849af84aa))) (q (q (w 0x31ae0d7854a92e3 0x100a586c4711619 0x31b62d2859f0832 0xed231ac79d0c69) (w 0x31be149879d869a 0x2840f283e914c9 0x31c60ec81c494cb 0x2cbe5b08525165d)) (q (w 0x185a5b0c3e50781 0x297a639c2c10c7a 0x6bc1284abf957e 0x31de1ba819298eb) (w 0x8b40344c7986ee 0xd340c9406982d6 0x31f6095817298f7 0x24f463fc4cb0fcd)))))) (q (q (q (q (q (w 0xa242fc4c81863a 0x321649984ec9907 0x14ca643c195047d 0x26a43024c898f4e) (w 0x19b6310866c9353 0x17e2645c6e7190d 0x297c4374c8d84fe 0xf0423b84ec991f)) (q (w 0x8a416f839e9923 0x325618383729927 0xb2a64bc0b50011 0x326630f861505c6) (w 0xf4a64dc5ad0cf1 0x327625784a907be 0x10cc3e74c9f88ae 0x328e22a861e9943))) (q (q (w 0x115430a82e30c3d 0x3294165861e994b 0x82c5c44ca788aa 0x32465208c909953) (w 0xda2655c1b9061d 0x7cc4334cad8e0a 0x32066408820995f 0xb3a658ccaf1065)) (q (w 0x174a659c37306ea 0x1c141b24cb58836 0x32de1e583c08e0b 0x63c0ea82d10619) (w 0x268265ccb9f0386 0x181265dc1a10332 0xabc3044cbd8a3e 0x33064d28608997f)))) (q (q (q (w 0xbe2661c6e70475 0xf842564cc5855e 0x1d411f4cc787ca 0x332e3418bcc9993) (w 0xfec277841b0b45 0x333e11785d2999b 0x2dd2382c7050481 0x8c2a84b758962)) (q (w 0xf2c6484cd18042 0xea2669c4af0952 0x9c2a84cd584ce 0x118423984ee99af) (w 0x180433c4cd98eb2 0x6546194cdb8b1a 0x1ac411d83651867 0x67c4324cdd8dce))) (q (q (w 0x338630c886a99bf 0x338e1e084531909 0x19e2672c5690a95 0x147c3034ce78b52) (w 0x33ae31c8a6a99d3 0x19a2676c5730be9 0xb2a5b0c8ef16c2 0xb7c2d18cef86da)) (q (w 0x33c62df8687082e 0x1a1c271836d0b45 0x169434584ee89c7 0x164c272868c99e7) (w 0x1a141b78cf299eb 0x23bc2718cf506da 0x2ea41f2896d0cd2 0x185405e8cf10782))))) (q (q (q (q (w 0x138e63086390c2e 0xb74678c3830325 0x138c3358a3d11de 0x18e430b8615017a) (w 0x167c20c85a489c7 0x33d621987c899e7 0x902371c6e30481 0x63c677492b9256)) (q (w 0x185405e83e50afa 0x20c4c34cef8c2e 0x1a4467cc0d919ef 0x21a4410886f0fce) (w 0x24b60cf892c99f7 0x208267dccfb101d 0x132c67d4cdf99be 0x1a2c2718ccd12da))) (q (q (w 0xf941e08cf30bba 0xf1c4b84cfb98c2 0x33f6075848e92e3 0x2f40c7836f0595) (w 0x15f46778cfb0c2e 0x168a677c3e50c2a 0xd4c0c985c3040e 0xb741dd83fb09a2)) (q (w 0x2f447783c119f7 0x1b4081802a99ff 0x123439f872d0852 0x219442884b1078e) (w 0x1a3400485dd1326 0x10dc1f684e50802 0x26c44074103817a 0x1d0c37f88211327)))) (q (q (q (w 0x12c41e38d01891a 0x2e442ee886510a2 0xf7c26783e70206 0x138c22a8cfb19fe) (w 0xc4c63084370542 0x2f4677866911de 0x1eea081c6170c2a 0x1aac434886f0d22)) (q (w 0x177441088651326 0x40c4b684950d1a 0x138c67786690626 0x318430b86150542) (w 0x20e409488028207 0x33be09487fc9723 0x170c2b882df0325 0x13945b18b2f175a))) (q (q (w 0x2a8c2ed849512da 0x318430b861509c6 0x226e06c889a965f 0x19a2081cb2f0205) (w 0x15e44c58b2f83b6 0x31cc10381930782 0x2db42728b610b4a 0x2b0c2ea849512da)) (q (w 0x185405e8c610206 0x16f42cf41038c2e 0x3ac52b4b618baa 0x33ee34c888496c7) (w 0x81c67fc22f0b3d 0x19ac16e819311de 0x185405e8103147a 0x295c4104d038c2e))))))) (q (q (q (q (q (q (w 0x344189880f0106 0x282466385dd0542 0x23bc1038b610bb6 0x28f433582dd0326) (w 0x199c30b8615017a 0x3416681868b0206 0xc4c4108b6310a1 0x1774682880f0106)) (q (w 0xa84081866b1a06 0x333c2cf41038c2e 0x27843444b6399e6 0x7e435286da93c3) (w 0x340e111821683f3 0x1345994d0584a2 0x64a599c25304a2 0x3d41884d0783fe))) (q (q (w 0x17646464d09836e 0x185c57c88e0991b 0x34362ec82509a17 0xdca687c5d90bf5) (w 0xc041ab4d118446 0xf42689c1d505ba 0x14942a843d19706 0x345e292854a9a2b)) (q (w 0x34660ed81d504a1 0x1a1a68dc3c30aa1 0x80c4d74d1d845e 0x171c6464d1f84ae) (w 0x80c2e0859e9a43 0x7541274d238bba 0x286430b4d2583b6 0x2c1e1f98b069a4f)))) (q (q (q (w 0x17da694c2dd0621 0x1d7c2904d2b8b72 0x116464e4d2d8d52 0x34c61e184289a5f) (w 0x10162798a410809 0x31b2699c1b70621 0x176c2a74d358bba 0x17542eb85269a6f)) (q (w 0x34ee28f88229a73 0x34d269ec05113e5 0x17744614d35841a 0x34fe10685a49187) (w 0x21a258bc621162d 0xf944ef4d419942 0x350e1068d1893bf 0x3fa6a2c34f0769))) (q (q (w 0x318a6a3c4a91516 0x21c1274d49835a 0x7c01282549a97 0xc2c64b868b1a9b) (w 0x17746344d4f861e 0x354e1018b609aa3 0x19ac6aac3e51571 0x2ae43374d578cd2)) (q (w 0x355c3258479077a 0x356634886789573 0x1a2c113822b04a1 0x95402782169ab7) (w 0x7540c68d191abb 0x15542f74d5f83b6 0x358e30785289ac3 0x2dae16a80a516d5))))) (q (q (q (q (w 0x278a6b2c2eb1391 0x15cc2fe49e38bae 0x15a42eb85f69acf 0x53602a814c9ad3) (w 0x17ea6b5c1db0bf9 0x126c1874d6d8aea 0x35c61f984dc9adf 0x14c2395c72b0a61)) (q (w 0x141e949a99352 0x16326b9c46316ae 0xf7c4504d7583e6 0x15c42a548a187ca) (w 0x152c0ef82549aef 0x334e28c8cd29af3 0x19ba6bdc1e3061d 0x35f62b78b830602))) (q (q (w 0xe661cc81910735 0x21ba1cdc22f16a5 0x24544204d7f92c2 0x360619f830a922b) (w 0x22c628f88b10f79 0x19ba58dc12f1635 0x12ec3f34d83867e 0xed26c3c86d1b0b)) (q (w 0x2f41684d898676 0x363617186111b17 0xc2a6c7cd8710a1 0x177c4bb4d9185c6) (w 0x926124868c92ef 0x129e25383e1151d 0x9426c9c7610a65 0x2d4168404f809e)))) (q (q (q (w 0xc2a6cac30f0616 0x177434642498492 0x10dc3a78c429b2f 0xbc07b811e9b33) (w 0x23a610788e89b37 0x952027c04f04a9 0x64a6cec1df03b2 0x19bc6c74d9f8692)) (q (w 0x6bc0c94da18962 0x1a326d2c5271b47 0xa4c0c94da78bbe 0x233463e4da9851a) (w 0x2c3624b8b0c9b57 0x2232665c47d1995 0x17545b6488d8a32 0x25362ee894c96db))) (q (q (w 0x31ba569c5d715a5 0x36144284dad82fe 0x308e2eb8c229b0b 0x25a26d7c6930751) (w 0x1a3c38649698bae 0x27be34889ee8e1b 0x354263ac5df18e9 0x17546954d518406)) (q (w 0x34ce07e8d329a57 0x314a241c4c50905 0xe8464044c58d1e 0x23a62ee88e898a7) (w 0x22e2640c1d91af5 0x1a3c45548b98d2a 0x2f1e2618bc69157 0x31525d1c5d51745)))))) (q (q (q (q (q (w 0x17643464c558d26 0x36c63478a7c9af7 0x22e04580030119 0x2d52046c50b0905) (w 0x1a4c47844838d2a 0x23c60038ca88a17 0x2e1a5aac5d51655 0x1a4c4f04b878bb6)) (q (w 0x2a663478a989953 0x36ce57c864d0c2d 0x2e7a5a7c01f169d 0x340c1274db5836e) (w 0x36de28f85329a07 0x17e46dcc22f0325 0x13c11382169b77 0xeec2e84dbd84a2))) (q (q (w 0x37061e385349b7f 0x370e036819504a9 0x32726e2c2df0619 0x140e14dc7886e) (w 0xf4c2564dc985a2 0x37366de85f89b97 0xc3a6e7c5d90bf1 0x36fc2bf4dd1803e)) (q (w 0x36fe0dc8d568aff 0xc3a6e9c2010011 0x2e0c2c04dd59b7e 0x155444545818a96) (w 0x24cc5764dd790f2 0x15c1094aed99c6 0x1592671c59f0b3a 0x14ac2a4456596ee)))) (q (q (q (w 0x37662a2861696ef 0xc326edc1d31b29 0x174a6eec66905c6 0x221a6efc59f19e6) (w 0x21f26f0c8750aaa 0x15426f1c8710aaa 0xfcc2c843d187a2 0x379e2e385f89bcb)) (q (w 0x17e26f4c0b3029d 0xfa401e4deb94b6 0x37be20f806a9bdb 0x17e26f8c0f90619) (w 0xb146854df38baa 0x1de63bc85909a17 0x37d66d981b30a4d 0x17ea6fbc2c51732))) (q (q (w 0x154c2fe4df98aee 0x10d621a85ae9bf7 0x37f65fa81d31731 0x192a6ffc2bb0325) (w 0x10cc3ed4e0188ea 0x1e3e3c786088fb7 0x380e44286231101 0x20a2702c1ab18f1)) (q (w 0x369c2934e078c46 0x382e28f8a9a9c13 0x187a706c5550cb1 0x115430a4e0f8176) (w 0x384e22a8a8a9c23 0x385609381250d4d 0x94a70bc7410925 0x37fa70cc5d90516))))) (q (q (q (q (w 0x38761b98e1b8702 0x168a70fc08704ad 0xdca5dfc5a1177e 0x388e1868e218166) (w 0xb145cc80250619 0x6c46ff830c9c4b 0x30343934e27804a 0xf7c4fa4e29885e)) (q (w 0x1c9a4fac4a9095e 0x11dc3354e2b8856 0x846e84e2d8c86 0xb1415d864a9ba3) (w 0xdcc02689d28c97 0x38c60db82569c5f 0x388a719c229009d 0x17744e24e238586))) (q (q (w 0x8ac2cf4e359186 0x15fc2fd4e379bbe 0x38e607d830c8aff 0x37fa71dc1b90615) (w 0x38f6186830f0366 0x19ea71fc68f16f5 0x1eb458bc4db162e 0x390646588a90e9e)) (q (w 0x360a721c2950bf5 0x391e2ba8e45987e 0xa54724c56d0bf5 0x39361408c749c97) (w 0x62a727c1491665 0x30f43374e518c5e 0xd3c2b88e538cd2 0x39361068e4c9cab)))) (q (q (q (w 0x16bc2b084b70cad 0xd3c3344e578d1e 0x396e15782fa9cb3 0x39761728d190325) (w 0x367e3348e591b3d 0xce472fc3430325 0x232c39784289cc3 0x14c02b89f29cc7)) (q (w 0x39961aa866a80a7 0x399e1a081ab061d 0x39a617281d50325 0x64a735c311061a) (w 0xaf41854e6d8676 0x39c609487fa9cdf 0x181a739c17311ae 0x1e4e28f8d750f26))) (q (q (w 0x1e4411d4e75855e 0xe244b547918c0e 0x7cc09488009cef 0x1af4487836506ce) (w 0x1a042fe4e799ce6 0x39dc14a85750cd2 0x39f631c86689cf7 0x216273fc51f10b5)) (q (w 0x4e47384e8187e6 0x35d44ec82f89ce3 0x171c0c949d9833e 0xabc28f89d89d07) (w 0x2e6e2eb8b9a93b3 0x159c207846b166d 0x182c30383d9039e 0x8ec29985370b22))))))))) (q (q (q (q (q (q (q (q (w 0x247c28f81f313b2 0x269437d89cf115e 0x67c15782f90dee 0x271e2ea89c68def) (w 0x2e6a4eccb291cf5 0x3643f14b378ad2 0xe344ec47e381d6 0x20640f9882493b3)) (q (w 0x39ee09587f69737 0x20be3ef80db105d 0x1f8c3ee80db1039 0x67c06c87e8903b) (w 0x8f446788d69d0b 0x1a22744c0711d0f 0x67c43b4cc39986 0x175c2a54e8b9052))) (q (q (w 0x29044fa84ec9d1b 0x267a4fac51908aa 0xf944464e8f8822 0x14ec2534e9187c2) (w 0xf046098a37111a 0x13b452089f31d22 0x1ef2748c4550a32 0x33543e74e938d22)) (q (w 0x20c2144cd59082 0xbf274bc3c71d2b 0x4a45f14e9981d6 0x3a760e982569d37) (w 0x237c29986211441 0x227435587a70cb2 0x3a7e11482509443 0x1c44750c2690751)))) (q (q (q (w 0x3a9618e83a69d47 0x7ea753c2ad05fd 0x7ee1b28367008e 0x62a20fc41f0ba5) (w 0x22754c1c905b2 0x2cea755c0f301ee 0x19144b34ead8ae2 0x20c4bf4eaf922a)) (q (w 0x5d2759c2591d63 0xc340688eb58106 0x3ae606c87e69d6f 0x16ca03bc0770d49) (w 0x3ac42845b3882a 0x110465f4ebb8a32 0x18cc378879e997f 0x211a378c2d7056e))) (q (q (w 0xa723e2c9ed0f8a 0x1a5c441429d83b6 0x16a46ba49ed8d32 0x3afe00382ca9d7b) (w 0x2eaa760c31f1625 0x16742d18a690bba 0x2eae162861894d3 0x85650c85990429)) (q (w 0x13724ffc19113fd 0x6e46ad4c319862 0x3b160d682549d87 0x4e4763c07102e5) (w 0x3b2e45b86589d93 0xb643198c0d0f3d 0x3b3e20085a49d9b 0x3b460de80f5061d))))) (q (q (q (q (w 0x1602769c5ff1b29 0x38ba76ac54b1b3a 0x1d942994e2f8416 0x3b5e10782528ecb) (w 0x3b661638aa10c3d 0xf4276dc9cf0b19 0x26141b44edd99a2 0x3b8609a869a9dbf)) (q (w 0x17e2771c5690cd1 0x6bc6bb4ee58b76 0x2d663648b589aef 0x3a4a773c0d1130d) (w 0x64a774c5a91db6 0x3bb61428eeb84fe 0x17ea777c96f0a65 0x94c0108ef198e2))) (q (q (w 0x4e45644ef39a1a 0x187c57c845e9deb 0x19f42c384dc88bf 0x24d44ab8b168b0f) (w 0xed41c58c7a962f 0x3be60bd8ef7870e 0x31d277dc06d04a9 0x1a443444efd9aba)) (q (w 0x3c061c389409dff 0x24440bb4ef99df2 0x3a4a782c3691e07 0xd243354f078d5a) (w 0x39c34d4f098c7a 0x3c361c981929e17 0x31c0824f0f8722 0x3c4e34b8ec09e23)))) (q (q (q (w 0x46c08b801b0075 0x2b5a01dc2e505d2 0x9dc1d487110d76 0x3c560108c7085d3) (w 0x5ca270c4e10c31 0x1aec5f14f178d76 0x363c32d4f198e22 0x18de23586369e37)) (q (w 0x15d478ecbaf0cdd 0x2e4a78fc3530b8a 0xabc5644b938c42 0x3c8e12c8b129e43) (w 0x15cc4c58c390bf1 0x3c9634a8e0c9873 0x3c9e38589371d35 0x2b7a794c0e702e9))) (q (q (w 0xf642b34f2b84d2 0xf02796c5330a6e 0x3cbe2fc898b0836 0x5d2798c13906cd) (w 0x5b417f4f3385e6 0x2e0433c4f358482 0x4c47704b819aea 0xdae781836a9dc3)) (q (w 0x3c2a79bc5a90bdd 0x148c2994f0b81c2 0x6740cb8a1a9e73 0x2caa79dc1eb03e2) (w 0x7cc4f04f3d851e 0x3d062dc8df29e7f 0x18de30386370c15 0x8fa7a1c52509c5)))))) (q (q (q (q (q (w 0x15c46cf4f4584b2 0x1de03e80769b3f 0xb2a7a3c1eb0475 0x1dc3ae4f49817a) (w 0x2f6c3034f4b8a42 0x3d36041824097b7 0x5da797c4771e5d 0x14ac2a64f4f919a)) (q (w 0x14941e84f519a6e 0x88411585a09ea7 0x17ec2e48ba69eab 0x321c1874ba78bf2) (w 0x23f438880d11146 0x7cc1b24c878752 0xa5c14881929eaf 0xd940548c109eb3))) (q (q (w 0x353464b4f5b86d2 0x6e4655830b009e 0x3d7628f8ee89a9b 0x3d7e6ab82e31571) (w 0x1c0c44c88d106cd 0x4e41d487110d76 0x353e0278d4e91a3 0x36f27b0cb6d0b9d)) (q (w 0x3c40044f63832a 0x39f41f28bfa9ecb 0xf943354bfb8da2 0x3d9e5de86450afa) (w 0x2b3a7b4c1df11e9 0x2d9a02bc59d00ae 0x1e042db4acf857e 0x2d9e13487b48f03)))) (q (q (q (w 0x3d027b5c2291e81 0x133c3374f6d84b2 0x16427b7c3450ade 0x3cb27b8ca7913ae) (w 0x3dd63548f738ee2 0x3dde16f82e50615 0x17da7bcc3c50a61 0x4e45334f7b83c6)) (q (w 0x3dfe04188d69efb 0x3172056c2d50159 0x6ac6ca4f8180ee 0x654068830e9f07) (w 0x1aec7bf4f8582ea 0x32b446c4f878e22 0xec1844cad83e6 0x2a4a01dc2df031e))) (q (q (w 0xc2619f85690512 0xae27c4c31f074d 0x1cc6074aeb95d6 0x3e3600d811c9f17) (w 0x146a7c7c4850a35 0x31640c54f91828e 0x3e5638d83a89f27 0x353a7cbc2670f69)) (q (w 0x1b447e4f99836e 0x3e761e1854e9f37 0x3872493c9271d31 0xe7a7c8c1ff1f22) (w 0x4f27cfc3730446 0x303a09ec6a10d6e 0x7a437146b78106 0xc341b9819501a2))))) (q (q (q (q (w 0x1a9462e4fa18616 0x186421b8cfc9f47 0x21ac38886210e72 0x1bd661783a70dea) (w 0xe9c38886bb1f15 0x210448a8821127a 0x30be038897e8e73 0x2524068819504ce)) (q (w 0x2a1c4c4830d0616 0xdf41c081930682 0x2dec4354cfd86e6 0x21a25bdccfd058a) (w 0x179c40782591b9e 0x19e466a83a90b4e 0x22a43d687111082 0x33f4162886b0c46))) (q (q (w 0x195c43688410f9e 0xb144358623116e 0x21b442087cf19fa 0x105410f8734916f) (w 0x13143d686790752 0xcb45bd87358e22 0xb1443586231152 0x22a438883a719fa)) (q (w 0x21043e7886d116e 0x18247ca8798916f 0x203c311844104ce 0x389446382a110d6) (w 0x5ca5bdc0f5061a 0x1c41ad8cd59016 0xcdc0c98f91101e 0x21645438b7b0626)))) (q (q (q (w 0x50c09f81470012 0x245439c88b70246 0x21bc4368841090a 0x1e3c386413f8f9e) (w 0xb1443586230882 0x4fc0c247398542 0x1c9c27e870c827f 0xb4c25984b70572)) (q (w 0x47cf86f50dda 0x48c0928e150542 0x3a6417d8041001e 0x54c49a8c0f152a) (w 0x296438887130d76 0xd7c410893d01d6 0x21043fe886d122a 0x20c7d042b990de))) (q (q (w 0xc3407a89490deb 0x195a3c7c98906e6 0x395c39a8869159a 0xcb412c84fb0b4e) (w 0x13141d4867b0cf2 0x1c443d187ad14b2 0xb1443586231152 0x1ff448a878f0e6b)) (q (w 0x2c9a3c7c86f1082 0x24543c788b78626 0x21aa3c7c86f1082 0x1e2442c870d162e) (w 0x2435e814b126a 0xc3406880f502e2 0x2b364c4812310de 0x1cd643787fd0e6a))))))) (q (q (q (q (q (q (w 0x1cd41898b2710dd 0x4fc0bc82b90f1e 0x4fe48a884110da 0x65411c8255101d) (w 0x2baa15cc25900da 0x118427847358152 0x2c9e67b880e95d7 0x2a525bdc2730755)) (q (w 0x386a537c0eb14de 0x19a4088830f03b2 0x23f270ac3450cd6 0x11045274f8b8106) (w 0x3e4603888fc949f 0x16827d2c52519e5 0xf1c4dc45c38b86 0x3ea618a86a29f4f))) (q (q (w 0x203a7d5c2b91519 0x83470f4fad93a6 0xf042bc866e9c3f 0x8bc1148d689f5f) (w 0x261c7d587b49f63 0x38647af4fab8d12 0x4443354e198372 0xd147cf830d05d6)) (q (w 0x82c70c82569f3f 0x81c2e14e19810a 0x3ece56988648b87 0x20840758a710f9d) (w 0x3e461338f909f6b 0x208448a80eb14e1 0x3ac67b4fb78f9e 0x3eae0758faa9f73)))) (q (q (q (w 0x1cd443385ad19b5 0xc540f4820d0316 0x296412986a50636 0x1b403f8079024a) (w 0x1c443d689cf04b2 0x1ef43da898714da 0x3ee44078fab1152 0x3ac43787fd06be)) (q (w 0x24544108fb702f2 0x3d400441259082 0x262467e830d0286 0x30f45058d4e99b7) (w 0x50c70e8e150356 0x203c46380091292 0x336c16282bb1f2e 0xd144c48841122a))) (q (q (w 0x1f3c0c28125027e 0x19e42c286069417 0x1b6c62e81fd05b2 0x65409382410d4a) (w 0x96c1878a5902e6 0x1eb449b86e71322 0x34407480e30e22 0x232c34487bb0f6a)) (q (w 0xd7c0418cf71152 0x1616162886b0542 0x203c4638e190011 0x262443782c50b0a) (w 0x1e2433d4585868a 0x1af4310814b126a 0x48c0b8866b0012 0x3e7c068811101ea))))) (q (q (q (q (w 0x262448a8585061a 0x21040bc87fd068a 0x49409f8a0b10de 0x4fe1b68250824b) (w 0x37fa505c2951ad9 0xbac0c94cdb86ee 0x38560ec830e99fb 0xddc4c1c9830325)) (q (w 0x38660368071101e 0x37fc0d58281027d 0x15c40c9413f86ee 0x119c3a284c09f3f) (w 0x10c421684910926 0x282c63b442d878e 0x3ed4348896110d2 0x4940bf886f06ee))) (q (q (w 0x37fc50588688983 0x65411f837704d6 0x3443de830f123e 0x203c15d8e1919ee) (w 0x282c6ff413f827e 0x4fc348886906ee 0x2704433413f90de 0xf1c1b688b10cf2)) (q (w 0xddc71e88650a52 0x261c068830f032a 0x21b431188a90f5a 0xcf470c813f1afe) (w 0xb14435886f0576 0x2b6c0ec8cfc827f 0x3e844a447459772 0xdd45668e1906e6)))) (q (q (q (w 0xcf44c4830d01ea 0x4443a28d7f10da 0x4fc186830b06ee 0x5fc3e784c1067a) (w 0x153a092c12502f6 0x20c407413f8ae2 0x1d1623e864a8983 0x13424e0c69110d1)) (q (w 0x19ac334847707ca 0x386613e8252959b 0x247c7a64fa183fe 0x8f237dc2ff0df6) (w 0x2141294fab8106 0x26cc62587dc9f6b 0x26cc4f887e08fbb 0x27c61038b609367))) (q (q (w 0x9525b0c0db1d69 0x952625c2830356 0x19aa7dbc1ab153a 0x25b27ddc6450696) (w 0xa446f34fbd8c72 0xe0c1bf81929f7f 0x3bc34f86b49f83 0x1ad61338f9481df)) (q (w 0xc341a083370325 0x3f167cb87ce9f87 0x22c27e3c3850309 0x2ac27e4c19f078e) (w 0x17da270c63909c2 0x3f2e3458575052e 0x20847e6cebb19ed 0x3f3e40784850a36)))))) (q (q (q (q (q (w 0x1b727e8c4b11479 0x17d27e9c26700ea 0x3c7c7e54fd58aea 0x1a644348fc11faf) (w 0x3f3c7e38fd99082 0x1ada7e7c68b024a 0x3f6e1d387110d76 0x3f6a4f1c9e31d15)) (q (w 0x259c4208821127a 0x3f3e4078fcf1fb7 0x1a2c7eec4010b41 0x21a41348c869fbf) (w 0x21040418fc11fae 0x3f3c1a28385030a 0x3f643458125101e 0x1a2c0928385030a))) (q (q (w 0xd0419b8cf0990f 0x3f860688cf69fb3 0x3f961b78fe3861a 0xf1c4588ecf10cd) (w 0x38f40ca88650a52 0x3f9e435868b061e 0x3fae1b68fe99fc2 0x2a1c37a8009058a)) (q (w 0x26241c18fc11fca 0x321c4b38fcf101e 0x3f647c7868b024a 0x321e34581251f9e) (w 0xb8247ec8fd108d 0x4ac42f4f8f8902 0x1a6c3be4fcf9006 0xd6c799823e9fcb)))) (q (q (q (w 0x99c38d86e70d8a 0x210441087cf0d12 0xd6e48a880f0106 0x299a799c3d30955) (w 0x21447f6c51912fa 0x321c1ad81791fdf 0x2b9a1adc915101e 0x3f1c1ad4ff1863e)) (q (w 0xde01b811c9fe7 0x3efa741cf1f1d05 0x25f43614f1f8d16 0x3c7c0c94fbf8a32) (w 0x1a644348fd71feb 0x132c0418fbb1f7e 0x3efe0bc88511082 0x379a7fbc68b0bf1))) (q (q (w 0x34c42554ff98d16 0x3efc4b38fee9ff7 0x203c1ad8ff302f2 0x3e340e1435b990e) (w 0x7642658bc70196 0xd1447c80f9061e 0x614335864b0197 0x321c4288df10996)) (q (w 0x3e367e3835b068a 0x12aa643cc8710a1 0x70c5e3854108c6 0x7647c7811d005a) (w 0x23e4162866b061e 0x14646f884cb01f2 0x26247c68179190e 0xc3a1adc35b068a))))) (q (q (q (q (w 0x3f841874bc79916 0x259c7e2880e9917 0x3c5a7c6c84106b6 0xc3a78bc7110246) (w 0x36ac42c49819302 0x3f167f6880e9f7f 0x1a2c1a082971301 0x3f0e6ff8fc29303)) (q (w 0x321c1ad89671f89 0x2b7a1adcf8d02f2 0x3ee43e3882b04ce 0x2082643c91510a2) (w 0x23d44334f8d9f72 0x247c43288d90ad2 0x99c4bf86c1033e 0x1f3c75d8869181e))) (q (q (w 0x20cc7c686991042 0x321c428851b0106 0x203a4bfc35b101e 0xa842704c879f1a) (w 0x27541b385b910d6 0x1af40f9890f10ce 0x20c094878b1e0a 0x20843fe8ebb10d2)) (q (w 0x321c48a88330d32 0x203c4bf81790a36 0x2142270c35b10a2 0x2104270880f1fb6) (w 0x1a240688bc689c3 0xa84564497f930e 0x321e041897e978f 0x1b0a7c6c07112fd)))) (q (q (q (w 0x5e47dcc7fd0252 0xa6e0ef829a9f8b 0x3b7a7e3c1b31b29 0x8dc46b4fdb83e6) (w 0x232c56f8edf126e 0x3b8462b4fed8272 0x1b1419381731fdf 0x33dc3448ae701d2)) (q (w 0x99c7e287ce9fe7 0x203c41980830f6a 0x30240c94fc586b6 0x17da604c68b1d06) (w 0x15d46ca8ffd83a6 0xe4474181931562 0x245434585090726 0x19ba7ffc967068a))) (q (q (w 0xc2c56c8111180a 0x2932800c345061a 0x3ffc3fe8a4d8252 0x20cc407851b0106) (w 0x21a480082a106b6 0x13847e289670d32 0xc4c18744e19082 0x3f1611f83ab032a)) (q (w 0x3ffe4108f3b06cd 0x6547ff80f9156d 0x208407c8fc4956f 0x2adc4b3886d1d82) (w 0x243c48f8711047e 0x1af436086bb1d0e 0x1f3c09c8f7f04ce 0x203c041883310b2)))))))) (q (q (q (q (q (q (q (w 0x2ade270851906b6 0x132c7dd8bd31811 0x245434c886912ce 0xda40f988671196) (w 0x3dfc35e8937121e 0x5e4419885912fa 0x14641ad880f156e 0x19ba1adc84109c2)) (q (w 0x3ac40f44e18ad2 0x37fc549484f909e 0xc002814e956f 0x45c23d82e09813) (w 0x3d456c847b823e 0x88404c4fff805a 0x37440c98e1d00c6 0x400e1be802d150e))) (q (q (w 0xdf4802c3810325 0x40261718192a00f 0x2b64187801b08f5 0x30fc5e7447b81ea) (w 0x64c019804b03be 0x552025c345040a 0x2062102c003000a 0x15cc3374c3f8272)) (q (w 0x19ba805cbaf0782 0xa6c2fa500d8aea 0x64a14dc68b0bf2 0x32408b500f8af2) (w 0x19ac8078c06a023 0xd145d78fbb0cde 0x1b440ec8d94980f 0x64c80ac66f2027)))) (q (q (q (w 0xb440ec8e7ca02f 0x5ac086830d061e 0x64c543800900c2 0x1862868345202e) (w 0x64c18781d7022d 0x18603080c701e2 0xc3c0c9801b2021 0x182086c0f5150e)) (q (w 0x4344848391068a 0x1861a28393180e 0x171434382eb0729 0x4367fc8c070a0a) (w 0x23e24dbc9b710f9 0xf4a808c3530aea 0x405e20184ab0006 0x406619b82bf1be1))) (q (q (w 0x207a064c0c90235 0x2e844bf4ff19fe2 0x25925d0c0830d12 0x3e7443249658d16) (w 0x12c40e9842d0922 0x3f5c33785f70f9e 0xe0c0c983530aea 0xdfc434873d1d06)) (q (w 0x303c48a86990d7e 0x2084075808319ee 0x214440781070d16 0x12c7f4442d90da) (w 0x400c162818d0012 0xe141be86f51c36 0xd144c48851028e 0xe0c7f5404b901e))))) (q (q (q (q (w 0x52c37a8585058a 0x12c3fe8fff0012 0x21443458f970f9e 0x12e40783451312) (w 0x14141fe8be115d5 0x301c0a583bb077e 0x11ec1c18e830012 0x1a641bf838510d2)) (q (w 0x262428d804b122a 0x21b41ad842d068a 0x1a5c1348ec08097 0x16161a08b68885b) (w 0x3a5c62b86cf0351 0x11c02484c50482 0x55c1c2813d10de 0x98404184d506be))) (q (q (w 0x3f9c004413d901e 0x1bd423d82c506da 0x1e3c7ec8f1f1312 0x9a43e78869027a) (w 0x5cc5d086b50246 0x1cbc38d86e71042 0x3aec07480e3126e 0x33dc465868901a2)) (q (w 0xd6c345851b0106 0x21440258697101e 0x4f637c82fe8097 0x2d9a35ac6931fd9) (w 0x9641d146f58d32 0x24cc8058c390626 0x1be634585050a02 0xe440c98e831fa9)))) (q (q (q (w 0x219a3c7c68b0726 0x21ac0f986391392 0x1ff409489d51e0a 0x243c38886f90f1e) (w 0x1a6435e86bb10d2 0x33dc607891512ce 0x1be641080eb0106 0x315433c8f3f0b65)) (q (w 0x1df435182d905aa 0x3a41d381731dc2 0x98449b871b0f5a 0x22a467b8f2b04b6) (w 0x21bc5d088cb0d12 0x2e822d9c083122a 0x20c4b3886d1fe6 0xd9c619823e8f1f))) (q (q (w 0x434487891f04b2 0x5cc43486bd0d82 0xd143fe81290dea 0x20c2d9878f00c2) (w 0x12c419851b0df2 0x12e1ad880f10a2 0x1861b28c330481 0xe9a086c9150f69)) (q (w 0x5cc62c818b062a 0x33dc49b871b01ce 0x16ce04188cb0d12 0x1644214851d1a35) (w 0x16ca37cc68b1d02 0x2454086825b04c2 0x203c025851910b2 0x244c3fe45b39042)))))) (q (q (q (q (q (w 0x2726339878f98fa 0x247c11f819f1f65 0x3eec74189c90d82 0x259c34c84cb10d2) (w 0x20c28c88590f6a 0x24dc3c749c99042 0x19cc04188591196 0x3f5c7dd8ff48f1f)) (q (w 0x2bac4b3878e95d7 0x21a43e789650992 0x272412c826904ce 0x203c02585190b66) (w 0x1e3e325866a8b67 0x37c24e4cba1101d 0xd14065866b0c96 0x6c60240cb8996))) (q (q (w 0x23e4434811f061e 0x259c34c84cb068a 0x16cc4e4801b81f2 0x3012325c35b0096) (w 0x23e4065830f08f6 0x7f2065c0f9068a 0x4c21482411d02 0x315c62c86d3002a)) (q (w 0x5cc262813718ba 0x24dc397871b0dce 0x2164465868919ee 0x21bc28c825b0106) (w 0x3e44c0447b90da 0x6c065847a9303 0x203c325826910d2 0x20cc2d9804b06b6)))) (q (q (q (w 0x1f3c4c08fc31e3e 0x192c134826710d2 0x12c40785b301f2 0x7542a540cb9066) (w 0x21ba23dc68b03c6 0x146442c80cb0d6a 0x2c4a2d9c80f0096 0x24dc46b464b927a)) (q (w 0x21947a1886a8d6b 0x2084496864b1e42 0x64a325ccad10ce 0x3eec4348bd31ed6) (w 0x192c4b386990996 0x4e40418cad10ce 0x2e82325c51910b2 0x203c1ad864b0036))) (q (q (w 0x6e2d9804b0196 0x3df21adc9371efd 0x146442c8aeb12ce 0x9a443489650992) (w 0x6c13387cf04b2 0x203c02580cb0b66 0x12e5d68bdc8037 0x3b72065c033022d)) (q (w 0x1a2c63645b38d16 0xf1c3db85348c97 0x40324b2c19f0f6f 0x18f4335498186a6) (w 0x2bae0cf8dc09393 0x19ba4b2c25912c9 0x1a2c61049e993d2 0xabc220860a96cf))))) (q (q (q (q (w 0x2e866b18d5696d3 0x5aa603c0811341 0x379a610c397045a 0x15c2cf4c338452) (w 0x3d2430b40578d16 0x18f47714c398c2a 0x15a4345804a98db 0x346e6018fae8097)) (q (w 0x19a2199c7010665 0x132c5ee47018c7a 0x6c420404b8096 0x2ad60f98ab48037) (w 0x2aea5eec0d1164d 0x15a3bcc1f30ef2 0x246433b4dc18b82 0x88611081928cef))) (q (q (w 0xdec4194e1b83be 0x3a5e0cf8db69d07 0x16443bd86b11569 0xabc0f9851f07e6) (w 0x216475d86fa9d83 0x3b764be81728df7 0xabc37d8ec11041 0x3a0c410819f03e6)) (q (w 0x6c433886b10ca 0xabc79f4f1f901e 0x164426b860a9ed7 0x26440f982af1512) (w 0x135e53c89d70f76 0x2ee433484cd1799 0x3e761bb8192899b 0x2c2c41983790ff9)))) (q (q (q (w 0x14644ab885909ae 0x3f2428f885114f2 0x2084435886510de 0x3c7c407801b10ce) (w 0xabc76086fa89af 0x181a37dc19f03e6 0x7a433a8123137a 0x13e42c8858b1ae2)) (q (w 0x3d141da467587e6 0x146442881250106 0x275c4d2867510b2 0x1d9c3b086e70e9e) (w 0x1ff42a985330ed2 0x1bec4198379099a 0x2194437819f0a3e 0xd44433882110d6))) (q (q (w 0x1a2c78f84d71afe 0x5ca266c80f0036 0xe3c3fa84d78252 0x3dac41946758106) (w 0x21ac410880f10ce 0x1ff40418c7c8df7 0x1d847e688588ec3 0x1a2436286fb06f2)) (q (w 0x1bee407801b1042 0xdaa3b0c35111f1 0x65437c436b8252 0x247c39689cf0482) (w 0x13540418ab50e12 0xdac3fe46f983e6 0x216475d8083071e 0x21ac15781f30df2))))))) (q (q (q (q (q (q (w 0x1a44025886886d7 0xdac025c86f1afe 0x6c43388211066 0x1bec266852b101e) (w 0xdac1bd804a86d7 0x6c29584cd0df6 0xdae14781928097 0x152a266c3890325)) (q (w 0xd341da81df03a6 0x4a452546f98d16 0xb7c17586168df7 0x128424a811a8ecf) (w 0x2014094898e937b 0x7cc43d4a4b9076 0x31ec1da4ec19072 0x3c7c14a81929e3f))) (q (q (w 0x285c1c68c7a9e3f 0xa3c2664c7b876a 0x3b7a7a2cc7b052a 0x3bdc6bf87fd0252) (w 0x32b277bc8331762 0xe1c03a87fd0252 0xa3c14c81930f9e 0x3d1477b8259052a)) (q (w 0x1bea7a2c83303e6 0x7cc0bd87fd0106 0x3dae1498ca08df7 0x20cc37d8c7b10d2) (w 0xa346504fb390ce 0x31ec1c48fb30326 0x21a443388330df6 0x1d9c28e8ee898f7)))) (q (q (q (w 0x3f2614681929f67 0x3bdc7d98ca118de 0x3d144348c7b10de 0x6c41981f30df6) (w 0x12e433804b101e 0x1bee1ba83771e3d 0x6c63dcc6f1941 0xdd437d88691f3a)) (q (w 0x12a37dc04b0036 0x216277bc01b06f6 0x49442885191876 0x1ff40418ef710de) (w 0x219c02586fb02f6 0x12e407801b0d16 0x1bee07c8b7f1be1 0x2dc24bfc97f101d))) (q (q (w 0x20c4bf4b7182fe 0x7cc030497f901e 0x1b0448f86bd121e 0x1c160f9870480c3) (w 0x2d060bd8b410ff9 0x32b40c9838719dd 0xed41148259052a 0x1f3c03a80611682)) (q (w 0x38525bfc33d16e2 0xdd4428819301f2 0xed41bb81250bf6 0x31da61dc33d0d16) (w 0x30ec656c28f052a 0x203c5bf883306f6 0x2d025bfc8670036 0x5fc3e7808300c2))))) (q (q (q (q (w 0x3bfa61dc33d076a 0x31bc73b886f19ba 0x9640f9833d02fe 0x328443388331876) (w 0x12c5bf88690036 0x5fc6504c3b901e 0x31da70ac01b076a 0x32840bf8c6f051a)) (q (w 0x2dfc4348c3b1c2a 0x12e00d804b067a 0xda41b38f3b047d 0x1af4360890f123e) (w 0xe1c3fe812915ae 0x208441981930f9e 0x203c5b882950106 0x6c1da82590452))) (q (q (w 0x64c63d8868851b 0xa341da82290712 0x181c4354b7f8036 0x377c754851d0a4a) (w 0x7ac0ce86a50e3a 0x4d4098836103d2 0x26440bb823d047e 0x1a243dd89370dce)) (q (w 0x1a2c28d8ebb1196 0x1a44041892d10ca 0x21bc419882110d2 0x1d9c37c8192833b) (w 0x4e4790886b0a4a 0x21940ce851910b2 0x21a43488083125a 0x2dfc410883310de)))) (q (q (q (w 0xed41148259051a 0x67600d880f0096 0x2caa146c3b11e81 0xf2429b46f98d16) (w 0x1d9c291852510ca 0x286c354839d0ebe 0x8fc12c82630df2 0x7ac1518f3b10d6)) (q (w 0xda41b389d503e2 0x20cc4108583051a 0x1e9c48f8d410f9e 0x1af435f86c1121e) (w 0x1ff43e78b410252 0x5ec0bf80831066 0x6c407804b033a 0x1a2c79e8192833b))) (q (q (w 0x6741a3834d0096 0x6405042638036 0x263404e8051011e 0x1a2c0bf8193045a) (w 0x6741a3834d0096 0x98c6a0409d8036 0x3f246a0409d813a 0x2741a68263068e)) (q (w 0x282a04ec19d0036 0x14647df419d8d16 0x6746bf87fd10a2 0xddc09283750326) (w 0xde4041868b076a 0x27465689431e82 0x67600d880f0096 0x27604e8c790035)))))) (q (q (q (q (q (w 0x274131cdad1a81 0x64a04ec01b033a 0x8a40c9419d8df2 0x67616f819d051b) (w 0xed48008d7f130d 0x34473b880f0106 0x27419e819d061a 0x654759801b0096)) (q (w 0x674186830b01a2 0x12c04e880f067a 0x3ac4407419d8036 0x5da37cc0d104b2) (w 0x1be41864177919e 0x64c7bb82df032a 0x8a400d809d067a 0xc3456c8f648df3))) (q (q (w 0x5fc0ce8d40919f 0x27419e86f9076a 0x2d043e7419d8036 0x250e14a8d408df3) (w 0x36b419e817b076a 0x2dfe20080089657 0xe746d68f411a81 0x6c025809d1656)) (q (w 0x250c0ce818f031a 0x250e00d819d1b5a 0xdec1b685fb1bbd 0xb140e981d90a52) (w 0x3e46f8830f0b0a 0x2cae19e818d0d16 0xa541da812510a1 0xdec595833d0d16)))) (q (q (q (w 0x3f7c20f8058824b 0x494004814b0422 0x146c5bf818d06f6 0x2a1c19e89891656) (w 0x6746d6808b1286 0x6e00d804b013a 0x12e3458bd91549 0x365202ccb2d0619)) (q (w 0x22e0d985711cfa 0x20ea04ec3c710e5 0x8fa092c8610272 0x964643419d9f0a) (w 0x250e19c8c34883f 0x2a9c15f85251525 0x2cb636281709657 0x2dfe149817d1a89))) (q (q (w 0x2f66149817d0769 0x35c41d8c591ca1 0x30d60ba817311ae 0x74c0ef8b991c89) (w 0x241261dc33b031e 0x3ddc6ca49058676 0x31ee3a48d7098df 0x1cf45914cad82e6)) (q (w 0x64a591c7bb14da 0x20064008e158716 0x2dba728c17d1459 0x31844b64ea98716) (w 0x31842bc84d092db 0x2b82759ce7d0da2 0x2cc6128a450b32 0x6cc080800714f6))))) (q (q (q (q (w 0x2e64712868d061a 0x16e46714a7b858a 0x34e46854ae18baa 0x3bde57e868d17ea) (w 0x13ca77fc01f1449 0x3f1c29440b38166 0xa464e4f1f831e 0x2b0279dc30f095e)) (q (w 0x11f452a4f3d98c2 0x39b2470c8e1077e 0x151c2574f45866a 0x3e7669c861e9f0b) (w 0x2dba20cc4190bf1 0x125c30f4fb39ca2 0x63c6fa8a9e9f7f 0x3ec07e8008953f))) (q (q (w 0x3f265518a929beb 0x2202525ca4b10f9 0x8fa7e6c8851156 0x2f46694fd78106) (w 0xc4405c8b9f0622 0x7cc43f4cd3973e 0x63c7e34fd9907a 0xcfc1bb8ab69f8f)) (q (w 0x3f367e68882956f 0x391e19d818f1c8d 0x134a7efc0830e09 0x12bc1ef854316ca) (w 0x2c3430a45438952 0x134a7f3c6390da2 0x12be25484af07be 0x2ada7f4c6391aad)))) (q (q (q (w 0x12745194feb9c8e 0xa845c0449d804e 0x29e479f87ad13ae 0x4ac4184a339152) (w 0x3c45234b818fee 0x3fb62b48d82948f 0x263a4c2c9851495 0x3652525c6bd121e)) (q (w 0x2f465c4ff39572 0x12b4254830f0052 0x365265cc0f91be2 0xb7c6e4ca931b92) (w 0x380c6744ff59526 0x339a674c88110f6 0x21e443a88710c46 0x6cc0c9487590e6))) (q (q (w 0x339e07c9019061e 0x2eee07c8bbb11f1 0x1fea5aac28f16a9 0x339a3fdc78b1132) (w 0x31e2673c33d071a 0x40065cc8fff8366 0x8f2801c5a91509 0x84400448eb91d6)) (q (w 0x40364f7885ea017 0x3faa80dc6231171 0x7946f64feb95fa 0x8c61188dee9bdb) (w 0x1f126f7c5191c25 0x175c53b47c58466 0x23de2ef88f694ef 0x3e62709c68b1f6d)))))))))) (q (q (q (q (q (q (w 0x15c40254f998d16 0x377619c8ddc8097 0x232272ac18f1ca9 0x286472e48c98d32) (w 0x35362ef8d4c9cbb 0x3582184c5750611 0x1a2c6a74d618d2a 0x391e4ec8e469a9f)) (q (w 0xea735c2231cd5 0xd0c80a403b85ca 0x22e1a1808a9f6f 0x37da722c33f1c89) (w 0x1a641d24df7831e 0x387e2ee8e1e874b 0x22a7dbc18f1f6d 0xa445d3408b831e))) (q (q (w 0x29a62df8a68a02b 0x21ca80ec05119b1 0x2e52674c88319d2 0x10142308473077e) (w 0x21547018a04972b 0x64a80fc7ed1106 0x190c2685021844e 0x36261498d88a047)) (q (w 0x362e1868d8b1e75 0x16a44335025875e 0x195c2b08678a04f 0xca444e893509f6) (w 0x22ac3dd8a791c7e 0xcc421a50298c46 0x19742f7862f0c5a 0x16a451944358cae)))) (q (q (q (w 0x223c038819c8cbb 0x5fc519c2330f9e 0x2d843f3502b867a 0x40be34486c5205b) (w 0x1a2448f86c52056 0x1dc0ba502b8f7a 0xc3415a80d10dde 0x181c22282a105aa)) (q (w 0x1a2436282ed1782 0x40c618987bb1322 0x40c428f8afd10c9 0x40c6435885106be) (w 0x16b421d82a912dd 0x35d45e086070b56 0x1ef44e786230a3e 0x330a4b7c7bb1322))) (q (q (w 0x3a340ca85fb04b2 0x7cc4b788650bae 0x195c2a990311066 0x14ac454865b0f46) (w 0x21ac311885110ce 0x1624b7cac310de 0x261c4c880d1090e 0x5fc3e780710f76)) (q (w 0x188c4b78d8f067a 0x21ac815886910da 0x1ff202cc85110de 0x36c09487e711e6) (w 0x10dc50f8baa92df 0x4a42478b231066 0x232c536874112fa 0x5f43e74b238ffa))))) (q (q (q (q (w 0x36c4c38b2300e2 0x1644288d8f0fce 0xb1409488329647 0x34449b830d02e6) (w 0x1c4815c9871196 0x5fc47987cf0ffa 0x1641d08b23067a 0x1ff40948e8280b3)) (q (w 0x36c3f388f31647 0x24dc1d0898702e6 0x16442880831196 0x261c4b7817280b3) (w 0x21924b7c8cb126e 0x20ca741c8671546 0x1c4434896f1fd6 0xe8411987cf1466))) (q (q (w 0x24dc3de891f067e 0x5fc8164feb9196 0x16446589371fd6 0x24dc5194feb90a2) (w 0xcfc3de88cb123e 0x1647f589d910d2 0x36c5918a6c9467 0x28cc0bf817d0fce)) (q (w 0x29ea519c8511fd6 0xc341bb893b0222 0xb145cc90011526 0x1c44b74a7b867e) (w 0x20cc42883a10f9e 0x8cc02c8a3314f6 0x3fae06d878a9647 0x5fc0be87e70ffa)))) (q (q (q (w 0x20cc46589371646 0x28cc428823314f6 0x175c4f2405980b2 0x241463c49e58ad2) (w 0x2a5c4558dd69467 0x21bc3c48e3e94f7 0x2142591c86d10d6 0x7247eb5001a05e)) (q (w 0x13ec72b85610cb2 0x64c16983870ffa 0x1c3433c8d411b12 0x214443788690c46) (w 0x247c45487ad0f46 0xed411482590f7a 0x21b402c9001067a 0x2dbc3fe470d90d6))) (q (q (w 0x24dc1da878b0452 0x22ac06d88cb0626 0x28cc6c787e71066 0x21b4428886b10de) (w 0x3f5e3868059120a 0x344816c9370f15 0xe1c01d88cb0ffa 0x241451981931066)) (q (w 0xcf41da822916e2 0x1c3602c870d1fae 0x8a41ba8c3b0325 0x63c16f8fc89467) (w 0x3e7c7f94c3b873a 0x219c61d83871c8a 0x20cc3448cdd03e6 0x8a412c82331466)))))) (q (q (q (q (w 0x164386833f076a 0x63c0ef8e449877 0xbac18486689f3f 0x37227e4c33f05be) (w 0x30ec7e48e450ad2 0xcfc1da8a331f3e 0x1c3602c82330e1a 0xe341da8ddb0325)) (q (w 0x164386838906f6 0x30ec19d896a9877 0x64a386c70d0712 0x64a61dc38d120a) (w 0x238c6964ddb866a 0x219c2d48ebd11ca 0x186c58f831091cb 0x219c79f8832963f))) (q (q (w 0x20e479f887a9a5b 0x2a4c6ec868c9f3f 0x3f2615f82eb1eee 0xeb612c83ad190d) (w 0x33da7ebc3771e89 0xed47eb833d105e 0x1e1a417c059075a 0x219443688671b0a)) (q (w 0x14b4472886c8f0f 0x22a43d687850f0e 0x201a3c3ca7913ae 0x215c7ec87f11486) (w 0xc4c2ff878691cb 0x376c1c588e50432 0x1c347eb882f0676 0x1641d683b5067a)))) (q (q (q (w 0x3b045c883688f0f 0xcec6ed838b0f0e 0x3f5c4178a79121e 0x1e1e02c83ad076a) (w 0x7cc1b488e3189d 0x19f2471c5a91e7e 0x157c2b0872109fa 0x18bc3168a970316)) (q (w 0x20043f58a050976 0x1eb43d188e310a6 0x157e53c890f1152 0xcec0c9838b1309) (w 0xb5c62745619fae 0x1fc45028f3f06d2 0x157c42b887f1fb2 0xbb4132825f0ac2))) (w 0xcec1898a170bfe 0x243c45487a3067a 0x1641da8fd714f2 0x2d78e1a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,14966702233),(26,954875282531164297),(27,65289410679062857111486612),(29,6752323570481449058448),(37,9187519004481060266153),(39,1071953480082833547),(41,1094495120404078731),(43,8707921672963121168558),(44,67103279064370811086307375),(48,86747216783386328040857614),(52,544755278406032920444406988938),(59,222654258888719),(69,9335174024610325127337),(70,9335146994218279608473),(78,1080990361923018823),(86,34457448275268036261675048),(87,534854176828936409132123234440),(89,8191340772507713200275),(100,65288783476248604570755222),(101,55616823422429918951276689),(119,25993897478173524536410118),(129,9187577560622870315190),(134,138551350534192),(146,1117012566838542363),(158,16624574905800796888285198),(159,9187550532425552830630),(162,8966104026352293486731),(166,914332989407846546),(168,119859250954395),(169,3383607),(179,14832279698),(187,166577756618766),(197,222104838832168),(205,13208413748962376736809),(206,91284451747277604525563918),(229,891425031574052344718489616454),(252,17531121683048928624328710),(253,94911671576630320557309996),(258,119859250946183),(266,1076485117055426698),(272,98967926169768),(280,130302598029450),(292,8191183131675737858223),(305,131954348728473),(326,12081045672),(333,72846488499392480382648464),(334,8855301948225745174700),(348,130845172359183),(363,23021416398907524614772575113010684475397516959791),(365,15385107005820423782420),(368,116560246309013),(372,576522879072682001),(388,75264524651099022461124785),(409,36270136028414079079350296),(428,1116998273120780440),(429,235851351547951),(437,1085473625149415592),(460,138551351525532),(461,16175186093),(466,940931148534689195368192213057),(470,869295345275764783),(476,216059672625224),(488,8781690634858845749382),(503,3357685765020355543046),(514,8634076146023963771018),(518,1630361895557636173),(524,1085498365838975152),(527,828762948629430319),(534,544997681681326127),(538,511845826933355506030479619962059104657425),(540,27506272503542194532073478),(545,1558304301117038621),(559,8966135553199758000274),(573,1040455773703315625),(577,114852565094406983399596124),(590,14564253847),(595,8597218688323234226386),(599,74961592138866218084008086),(608,1425423),(610,1441220608355999797),(612,119311441690777),(614,139101174333608),(619,157234122432526),(624,1121528813870317752),(625,9335174031210683580598),(643,121510733349021),(645,4611978784841981575194),(649,138553297944732),(650,8966117539351138853014),(673,42041866005990771028660504276531085462),(690,36271648864101102147436584),(703,41875712501565594377366083961204605096),(704,74962256325246109491724454),(706,1040432130579177622),(707,7708172342585058639872490431930394),(727,37783101318056363772248104),(728,9335151511563212128460),(729,8523413698179507732623),(737,8781708637711678005421),(743,9335174027361318961352),(758,4722911480552870125624),(794,62476312257366017395436919340032163912),(795,921139219441970303187357696050),(804,9335169527061703000269),(805,8670987650769452613770),(813,576527280542253112),(814,73446966471083675018027055),(822,1121523865061097589),(826,86447531024242070625108015),(827,12802616916633994494044),(836,3539072),(845,213856219643910),(846,13651153631026661179442),(847,216055242899462),(848,218254266155014),(849,213308745809960),(850,222652312666118),(851,224851335921670),(852,224853617901608),(853,3449143),(854,3481969),(855,1292559484488826894),(856,3547451),(857,38690238422652148918214738),(858,235851351547918),(859,157236001693743),(861,3383583),(865,8590147598),(866,3547423),(867,216057524879400),(868,218256548134952),(869,220455571390504),(870,3187043),(871,3186983),(872,1139547611231617208),(873,3186987),(875,218258695880776),(876,32038452888361113923944458),(878,4722659243236857823246),(881,211692274780913678),(883,3547439),(885,3186995),(888,36272091640008663909163026),(889,3318099),(890,7583834159),(891,2434173912501107104681488659439663),(892,10552406893410900901947),(893,534855084556336815274632355976),(895,3547447),(896,1121529913448792245),(897,3383611),(898,3947868971642804027406),(902,73148203404930227521978415),(903,1441220604597829680),(907,1445681871819423758),(909,3547457),(910,576491542320398358),(911,4206317070399232901192),(912,222656742391880),(913,1076466426096001199),(914,1544791853705740358),(915,224306009833544),(917,1508763056686776390),(918,3481935),(919,3514703),(920,3187027),(922,34456525915544701768908806),(924,463044889653476986965084299351),(925,1544798451580813394),(926,3449175),(928,3514711),(930,9298262516566905512115),(931,8892402629997260972201),(932,2842911),(935,3514715),(937,3431499767861029175324),(939,4722776358269995270214),(940,8191340772507713495179),(941,837771247530205330),(944,1121523864994062489),(945,972895731105456151),(946,576517933821083686),(947,16309305525),(953,3383659),(954,2973999),(956,32342381650910975959195695),(960,37480832969660159670714408),(961,126457260597391),(963,343045836792533031481207146396893017669679),(964,138553096110173),(965,157234122432534),(967,623997043402050974995499638963),(968,287236849347309189185243791398),(969,287236849716500806075570077743),(974,869291496448458905),(976,576527276448301081),(978,12482994203),(979,3449191),(980,1558304301049856059),(981,2842752),(983,70377133670492),(984,576519582350270546),(986,8590467120),(987,108207753258106314390429734),(988,576509136654090295),(989,3440768),(990,3473536),(991,28723617905),(992,1085498366912733360),(994,1080969473349263407),(1005,138548129792113),(1006,1116992773347090489),(1009,117657945169943),(1021,1288149350664855574),(1029,2629919),(1038,117659959230487),(1047,67103279064370808871141423),(1063,981902378725490711),(1082,7707939644316302170567715534610534),(1094,1094495120471548102),(1095,95667176218673),(1096,1040437629077037231),(1097,2941231),(1098,136354877808745),(1099,8781492448434473517195),(1100,157236270161942),(1101,38688024556629534756249614),(1102,3449209),(1103,3088705),(1104,1094503917571219657),(1105,3383599),(1106,13872496542763753201752),(1107,1035947773545725979),(1108,3383424),(1109,563016481593032760),(1110,3099395317540793450536),(1111,3481959),(1112,4722884455657577693222),(1113,824256599686439062),(1114,100617260703894),(1115,101713416527937),(1116,544999334170386520),(1117,15200693644017212915768),(1118,100617260548153),(1119,74962256325246109491986630),(1120,8707854111270720045196),(1121,1058448728514674830),(1122,11142297321521979711530),(1123,828762948495417479),(1124,1441214007528063023),(1125,3506304),(1126,2351232),(1127,828762948696744074),(1128,55617339787114704177422384),(1129,108205613165563492789141574),(1130,8191322754810400415879),(1131,157236270161934),(1132,11142315338119512449038),(1133,1094477525801844870),(1134,34456378341592113233592338),(1135,11437526296992653131814),(1136,623996742240606326048964624569),(1139,8892402629997260824749),(1140,1062978716488294539),(1141,216198623455821838),(1142,157233853964302),(1143,837771247731761298),(1144,8929066404873044705419),(1145,88521223381056),(1146,139104396075240),(1147,1044962122311065775),(1148,1121523864993988761),(1149,1139547611231568050),(1150,72542633303124383126175758),(1151,106115288629401),(1152,1121530463808848073),(1153,4722911480553876947000),(1154,1085473625350676640),(1155,4722929492202868973616),(1156,120407060603014),(1157,3383643),(1158,2842939),(1159,3416379),(1160,2580767),(1161,10537107514),(1162,16913006721),(1163,102814874558598),(1164,3121499),(1165,76169447916704787734986908),(1166,8781690611216795689130),(1167,3481903),(1168,172635338530842),(1169,1292563883072208918),(1170,396364600662245398),(1171,1292580925569687590),(1172,8966176068551625236614),(1173,576486593645559822),(1174,4722830383871055749134),(1175,8781442908839042203787),(1176,1040432131183337622),(1177,139103053766856),(1178,3416445),(1179,3514655),(1180,1121530462063755417),(1181,9187573042176412975271),(1182,136352328237113),(1183,869293696008708268),(1184,106114953126063),(1185,1139547609419407541),(1186,213310893555784),(1187,842269349062525062),(1188,842267148361449518),(1189,8781708627814328426662),(1190,1062978718233223343),(1191,4243016879570600378390),(1192,1139547611231699122),(1193,1094504467595583658),(1194,4722659243236857790478),(1195,3416411),(1196,136352327803005),(1197,1139547611231748312),(1198,136352327802993),(1199,2744607),(1200,16644055165),(1201,16644964481),(1202,886437914690078155915361919023),(1203,16644571265),(1204,1085494517078286505),(1205,139101174399144),(1206,9003105606939157668054),(1207,5940428100319830302734),(1208,463919145969459214),(1209,539802914745270831757384581259),(1210,1044962120432017583),(1211,1040432130981970062),(1212,13208413754460270542886),(1213,128650578813027),(1214,14631010331),(1215,828762948428103728),(1216,1121528812863299737),(1217,71938207534540587382702222),(1219,8590114830),(1220,842274297670213779),(1221,1085498366644265136),(1222,130857655943341),(1223,1414189110826229786),(1224,3449203),(1225,11437765008663691845682),(1226,8486484158686758821927),(1227,986406530055766216),(1228,226507985788984),(1229,4722659249284373151770),(1230,4722659249284775821338),(1231,3099395317538511470598),(1232,1918659564040838266886),(1233,32340684347767820887670790),(1234,3416435),(1235,11142315338119445266446),(1236,35063091988392191936053318),(1237,9150639008432972570679),(1238,824250001340702771),(1239,71939720181062681064751242),(1240,11437445227251558137903),(1241,1116998270905163831),(1242,138550948733084),(1243,9150639005139001606187),(1244,13208332681418425950255),(1245,3121467),(1246,67405547493827958780666004),(1247,1071985919098314891),(1248,16107184253),(1249,1966097),(1250,1071985919098216587),(1251,1139543212648317098),(1252,1121529912375050421),(1253,9335052420824927125704),(1254,8191345281055680061587),(1255,3481963),(1256,139104060407989),(1257,130853629173902),(1258,1414193508872806426),(1259,3416427),(1260,139104932995265),(1261,1103514963975757970),(1262,35063092006408789468790858),(1263,8006792252681929171110),(1264,70372704010282),(1265,614091105973948924137363071015),(1266,136905372786737),(1267,34457559077345613054541842),(1268,108208048306936699987705926),(1269,7416487435123968778406),(1270,136355549028417),(1271,1711436585461702748),(1272,1085496717980688557),(1273,1094495120404332698),(1274,1094495120403939478),(1275,8560262138234951508135),(1276,9150670558927857172680),(1277,134704738697353),(1278,119311240364231),(1279,1116998273120706712),(1280,121510196502728),(1281,9298280542513307254996),(1282,113643749955257344492765209),(1283,8634112159971199967296),(1284,9187577558973267247304),(1285,1121528814339891369),(1286,1914089222441615402),(1287,1914056233065988110),(1288,69519986937908557633470598),(1289,8486326530506415587462),(1290,106115221422129),(1291,106115020226720),(1292,16040878255),(1293,17833685210871661313736710),(1294,138555110105300),(1295,16645005533),(1296,69955552220664109067963232467118645286),(1297,131956026245210),(1298,1094477526070509718),(1299,136905573728361),(1300,1094477526070542490),(1301,69520355895311878990446726),(1302,106115221528736),(1303,139104060383445),(1304,1121530462131003561),(1305,9298280515572252205233),(1306,9335110969269954388122),(1307,133605831188693),(1308,8966135555399117086874),(1309,1121530462063894697),(1310,136905573990569),(1311,999917328870744214),(1312,999919527894032538),(1313,391845605993062425),(1314,1094498968359362743),(1315,828762948898070675),(1316,3394610777814538313753),(1317,1292591920887226394),(1318,32438948700174),(1319,4722884447410435317786),(1320,70377133736028),(1321,157783878352922),(1322,8634076146574324023500),(1323,252231819058135054),(1324,175930249584696),(1325,1135037413930541228),(1326,7505387856700126030729720984199195),(1327,13356005721448725102666),(1328,1121528814340202672),(1329,9298280541963685781725),(1330,8596975459854200217740),(1331,8590319642),(1332,626468692609219500911581560987),(1333,1099011914909311159),(1334,8590147606),(1335,391843957598208026),(1336,8590114833),(1337,61057026490673648194666635),(1338,8966176068551893532811),(1339,1085494518957400233),(1340,3408000),(1341,5111781307897664034773888894959672),(1342,70377133736044),(1343,9597616150),(1344,576517383058546710),(1345,70374851567638),(1346,576529479565672540),(1347,100616656593031),(1348,576493191252230170),(1349,999917878962176135),(1350,1950088878576943126),(1351,8486502191785355919560),(1352,623996742240588306150480822446),(1353,8486331036855090659496),(1354,157236001693722),(1355,576527279736946744),(1356,4612231011162810408985),(1357,13208413754460270772294),(1358,824256049930616982),(1359,623996742166819333808791634089),(1360,950360688727310483),(1361,15772475614),(1362,9187550532427432263849),(1363,1121529913046130869),(1364,1396163716999209010),(1365,8781695141208057888968),(1366,1121530463808970968),(1367,1121502422369616022),(1368,1139547611231781084),(1369,75264598406563314047271062),(1370,11585037213481465954351),(1371,75264118642582117221253288),(1372,623997044361407791257462669479),(1373,1558296054712582203),(1374,8670969634721743126733),(1375,896342341883292443312474710090),(1376,9298276039463033012434),(1377,16175161566),(1378,9150670557828278436040),(1379,8781713157805590659276),(1380,70372704010266),(1381,4722780864068645773341),(1382,9187577548526832779416),(1383,1139544311555612853),(1384,98417969029258),(1385,136905372827879),(1386,1612380482799722594),(1387,19193348113),(1388,101167352135815),(1389,1121530462130938039),(1390,16107184193),(1391,8389140528),(1392,76473450479738993033724076),(1393,8633918497494601515146),(1394,1053958323832209555),(1395,8590467128),(1396,481935743770664974),(1397,13208337187767973240879),(1398,76473524208164645364777099),(1399,172627285393437),(1400,1540287703315832914),(1401,19193315345),(1402,1288079527045947421),(1403,76473708761184222754480328),(1404,133605831123122),(1405,40686628061198),(1406,16175128798),(1407,1135039612953878729),(1408,2973824),(1409,1292583126337929242),(1410,1842129483595890698),(1411,38690238400134150713991197),(1412,576519582350270493),(1413,1558314197728321565),(1414,119861331779735),(1415,133597307232307),(1416,1053937981860438159),(1417,70373106712624),(1418,186368428949510),(1419,1032515441575166157706788298778),(1420,134156726722611),(1421,4722780864068108902429),(1422,100615380738099),(1423,6937188272638624844730749277634647),(1424,828762948696940713),(1425,1135043461781340316),(1426,70372435378201),(1427,11677990934),(1428,136902151184556),(1429,616567590478459443214514765992),(1430,29058351126),(1431,1121530463204548777),(1432,1878051077896093722),(1433,8781442908838840983698),(1434,1666466560019808338),(1435,75264524642109965081100456),(1436,198463056855046),(1437,1121523865061171369),(1438,8590147601),(1439,34760602292582301121052759),(1440,10552406893410900205585),(1441,999920078252826699),(1442,999917878961135639),(1443,8892402629447505019053),(1444,114857140314786375599358009),(1445,3039579),(1446,999917328870326343),(1447,999917328870269063),(1448,139103053611165),(1449,132507124990125),(1450,132506923311277),(1451,73148203422957272563351750),(1452,33853944816841031007174696),(1453,1085494518957662409),(1454,9187550532427432255689),(1455,1085498367650832529),(1456,157236001628185),(1457,9298240007917839073450),(1458,1139544311555875029),(1459,132506117865645),(1460,111829881506892948957519927),(1461,1378133375638200343),(1462,1085496717980950733),(1463,106114416181405),(1464,1085473625417654417),(1465,1085473625417687185),(1466,999917324843294791),(1467,8929296117045168758982),(1468,15973703895),(1469,11806492703664302792721),(1470,8670960626972128403595),(1471,1121502421430018193),(1472,981886983817609243),(1473,1071983720075436198),(1474,1540279456910983183),(1475,8966180598543021744346),(1476,8929066404872709161106),(1477,1139543212648243401),(1478,63475173277808086433841299),(1479,1540347076943732806),(1480,1080966175620202523),(1481,1666466566462398514),(1482,599233709365912283561411625098),(1483,599233709365916789913845137612),(1484,1094477526137757862),(1485,8633913996085943459883),(1486,1139544862318362829),(1487,8929061901822569136274),(1488,75264487744118767924699303),(1489,132506923630797),(1490,1540294300318351379),(1491,9187564047073665220781),(1492,136903762043084),(1493,1099011913835569335),(1494,8781695141208057913558),(1495,136903761952921),(1496,1121502421899804825),(1497,9298280542513911234761),(1498,12416549032),(1499,1139541013624946888),(1500,1121523865061171353),(1501,616563963221529386191005606041),(1502,1139547610493149365),(1503,1090000867967975594),(1504,576524531696156754),(1505,1085498367650767017),(1506,842273746773524627),(1507,98414881103898),(1508,1121529912375042229),(1509,972895730300797011),(1510,138554908754132),(1511,1121523865061089449),(1512,1121523315305275561),(1513,9335174030111171870889),(1514,65288783422205408773849233),(1515,119311374540951),(1516,869295894494945425),(1517,576524531696156722),(1518,11678179456),(1519,1094498968963268755),(1520,9335174031210750632136),(1521,157233853972505),(1522,1067475172176052429),(1523,9335174031209609765079),(1524,53199119357155448965939336),(1525,1121529911972421813),(1526,76473745663681218024734920),(1527,76473745663681217957617864),(1528,15906316456),(1529,1062978718233084003),(1530,73450729886136926427529384),(1531,819738705199775883),(1532,1080992568866226350),(1533,76473745663680668939780273),(1534,136904768422005),(1535,19194404878),(1536,1121515068766748853),(1537,9335174029561080512725),(1538,9187564044322335940742),(1539,15717769847113483013971978),(1540,119857237680263),(1541,995415378108162204),(1542,1842034374364004401),(1543,157236001693710),(1544,34456489031063754745643026),(1545,121510599155912),(1546,576511335945814075),(1547,8966117537701804040339),(1548,1121529913046376658),(1549,1121529913046393045),(1550,1139543212648243404),(1551,102266796662930),(1552,5111711971772808855189187672096916),(1553,1085497268072095913),(1554,1094477525197996179),(1555,13355924648406880313355),(1556,74962256325246109492125894),(1557,1121523315305160857),(1558,12618090910408166268950),(1559,216198623187353617),(1560,3394610777814538207258),(1561,139104396099757),(1562,47524931347443925933548625753591193614),(1563,252231819058159630),(1564,9003105606937009897652),(1565,9335137974922383884448),(1566,1135041812513890484),(1567,837769592356388891),(1568,136904768422069),(1569,12765561280206010277917),(1570,931005870027791523546487750760),(1571,116009685147786),(1572,8781713157803979694219),(1573,8781474434036165386382),(1574,1058448728716075162),(1575,34456378341592113233592347),(1576,224854087524358),(1577,977399328853729337),(1578,14020966716625669070901),(1579,1747432393037717551),(1580,222657211752454),(1581,1441222253865246745),(1582,1819489987075645487),(1583,102816485294234),(1584,133605831155925),(1585,8781442908838572466311),(1586,1094503917571219669),(1587,475424591429361582716973351048),(1588,8892402596458196713614),(1589,8781695141208057569449),(1590,9187573055923462537397),(1591,1089973376754573478),(1592,1049465169229701254),(1593,1121529913046163637),(1594,1040428282691272873),(1595,106115422847144),(1596,12953542824),(1597,1292591923102179354),(1598,157236269916174),(1599,136903762042904),(1600,128105386942614),(1601,1085498367919268015),(1602,9335052420824927109274),(1603,828762945340440623),(1604,1896072624640639014),(1605,828762947891232815),(1606,132506990272685),(1607,13356577678601401155658),(1608,8191340776356541169818),(1609,1135012671227568284),(1610,6899906535768877908119),(1611,98416425255046),(1612,8966135548799832473746),(1613,14020102025498824892461),(1614,8486502191235264069766),(1615,69521425968616430548181126),(1616,1179761),(1617,1094498968963571890),(1618,1094498968963571893),(1619,73450582456316567458594962),(1620,562985691509047338),(1621,1040432681274695830),(1622,481935743770640398),(1623,128646820257835),(1624,128655343083563),(1625,73147133372170714242826386),(1626,1135039063399309484),(1627,1040449725651321031),(1628,40213812376413212409443425865071706265),(1629,31131758528153741401669642),(1630,13651113095330943262802),(1631,111829918476942290041921591),(1632,1878064824006098994),(1633,576487143736950822),(1634,11437499272096421175334),(1635,1049460773398061206),(1636,1360113478899384337),(1637,16443654365),(1638,71032730830600308289519770),(1639,138554573168844),(1640,1071983720074961031),(1641,599232802560849078357547335830),(1642,21542158350),(1643,8781690634855624401031),(1644,4908892835657731691631724427624587),(1645,869297544702091432),(1646,130873009199293903900368938),(1647,126456051392551),(1648,134154512908402),(1649,71939794188743396533059756),(1650,9187564047074940698790),(1651,76473524248694842518331545),(1652,7505115550093248009750285254524978),(1653,9335174031210079281335),(1654,1121528814340243657),(1655,10469466139),(1656,139100771745960),(1657,1071985919098724522),(1658,102264245985338),(1659,8590319638),(1660,70372435550233),(1661,1135039056150757441),(1662,16443080872),(1663,1071985919098462378),(1664,3691829382131362203385991015104562),(1665,70729023428980979499384970),(1666,71939720181063231424741514),(1667,842272098110234792),(1668,824256600088977543),(1669,76171477315281164759933111),(1670,1085464278964977830),(1671,132506721845423),(1672,102816283992218),(1673,1116998273120755879),(1674,8966189605742276296870),(1675,8966189605742343676070),(1676,1071958427885191337),(1677,626472924366146531820909822121),(1678,139104597278893),(1679,71937949244090909535092874),(1680,139104395583661),(1681,1139539913509036205),(1682,833262149740863630),(1683,1099011915781652655),(1684,833266548525547670),(1685,1139543212648366256),(1686,1053944575976423471),(1687,73450730043779953600913542),(1688,183631797108750),(1689,968374537145409671),(1690,8670987648018593210506),(1691,1058473471284658342),(1692,16175194339),(1693,8486321992267675230262),(1694,8966104026349072146571),(1695,8781708649256550097071),(1696,1966224),(1697,8781708627814932406441),(1698,1121502421899878560),(1699,67103352950441142543122578),(1700,8781442908838773792903),(1701,6494042137350181625991),(1702,1040432681274704047),(1703,8228076619823022727334),(1704,1085496714558021774),(1705,1085496717980590253),(1706,1080992019110371495),(1707,9187577558973266985127),(1708,1711436585663078508),(1709,1067475718978773158),(1710,589330187723269991831885406374),(1711,8781704123665549222057),(1712,13577348635934797389872),(1713,134705611301043),(1714,1139543212648267957),(1715,1121528814205739184),(1716,1121528814205984944),(1717,1085497268139139241),(1718,1121528814339752105),(1719,8228225256203448934566),(1720,1558304301117038618),(1721,4908912643605202259445476209877192),(1722,13355929156955920621615),(1723,9187550532427431927977),(1724,71939609680742224103784590),(1725,16175055023),(1726,616566079173800141666003640499),(1727,16913465473),(1728,1121502422369714342),(1729,1121523865061171383),(1730,117657945710681),(1731,136349643120727),(1732,869295344739156113),(1733,4908912643605091443856000754811030),(1734,134704335896755),(1735,136353804386393),(1736,1103483076057931942),(1737,1873554626503786534),(1738,8929061902373466046630),(1739,15772401839),(1740,15828256725347812728861),(1741,65289927187896921448718471),(1742,1071984816164249742),(1743,9187577554022981533865),(1744,1044952773643403353),(1745,1040430481714544807),(1746,8634098642579275219111),(1747,15503966383),(1748,106114953126033),(1749,70374851321870),(1750,106114214731921),(1751,175930249584688),(1752,68727597858924),(1753,9298276039463032750258),(1754,73146875099735434166681735),(1755,13208386729564038815782),(1756,15906275496),(1757,1085498364161032360),(1758,71939831077705953421156518),(1759,75264635363083714307678375),(1760,76473229078276062605328557),(1761,1071953480081793039),(1762,101167352160406),(1763,8486502191231237406803),(1764,599232499111769452597506064552),(1765,69521425955105635021537414),(1766,72846562335905072721289382),(1767,132506990280879),(1768,101167351849095),(1769,788225054022451334),(1770,75264635363083714307678358),(1771,9298276032309361516649),(1772,9003105614086855344295),(1774,1121523862846480534),(1775,76171182144862937689718954),(1776,9150675058121249792105),(1777,9150639029324163661929),(1778,1630361895557619754),(1779,1139543212849234093),(1780,981870491076845706),(1781,76171219038350535017496748),(1782,128103306305670),(1783,1094495120471548039),(1784,968375087236792473),(1785,132506990764208),(1786,118209782145162),(1787,623996742166819330510323900585),(1788,1085498365570318505),(1789,132506990280809),(1790,73450729886136926427553966),(1791,842273747646120104),(1792,1135041812513841332),(1793,9298249016208954138736),(1794,869297544702058663),(1795,9150404784419448447030),(1796,128658095980719),(1797,108203325485551235583762502),(1798,113643749955257346237980728),(1799,1094498966211616915),(1800,1099011914909573335),(1801,8228072111824878878862),(1802,106114953052317),(1803,1932092074401251350),(1804,8781438404139701903502),(1805,128105185681579),(1806,6899906535768945041562),(1807,8670811983992216232071),(1808,842270998262898835),(1809,842274297670353043),(1810,1094477526137757831),(1811,6899911046515666509959),(1812,4169342504812862144561),(1813,224307956056136),(1814,1139547609755197624),(1815,8781492450084345192587),(1816,8781474434036232470663),(1817,1071952930192801931),(1818,8670987630975357599883),(1819,76171182144862937689759914),(1820,968375087236792467),(1821,1040432681274720431),(1822,8523238036351483216022),(1823,68727597850716),(1824,73448811159008440918695962),(1825,1085498367650832553),(1826,76171514204269011489185972),(1827,9187568552321285021865),(1828,1085498367583584425),(1829,1085498367583723689),(1830,8671010152272834715817),(1831,71939166783244619765596315),(1832,869295894763380881),(1833,9298280542513306992820),(1834,9298280542513239957673),(1835,62476251402708055010567876863376916520),(1836,1121530463204679849),(1837,11437499272096421175318),(1838,1022418831984132266),(1839,1121498024323219628),(1840,136901614297260),(1841,70373710807054),(1842,616567892008974100318041473176),(1843,824254950418882710),(1844,12416549031),(1845,100617260720278),(1846,869296445190471852),(1847,828762948898177171),(1848,119857236893723),(1849,1288149350664855566),(1850,287236849716500806075570118703),(1851,16980123816),(1852,70730203930465924903460878),(1853,837755298705260571),(1854,1139547611231748280),(1855,8486484121854260568154),(1856,14630608971),(1857,14899036262),(1858,8486186851289478258711),(1859,3357573160184586780686),(1860,3357573160184586780689),(1861,9150620988537844391975),(1862,1085495069049110694),(1863,3431472739662302363654),(1864,1094502817254269082),(1865,28455182449),(1866,183623408468015),(1867,108203104088588605979025455),(1868,1396163716999208998),(1869,1288061932712206361),(1870,8781447412438468468878),(1871,1071952930192834726),(1872,1441222257086570543),(1873,1855553422804656175),(1874,1441222253865263129),(1875,11437247068317056942099),(1876,12953387165),(1877,118207768879242),(1878,1121523315305357481),(1879,134703060787329),(1880,26391433494550),(1881,626472924476808980763803721880),(1882,19193520150),(1883,1288130660780097583),(1884,10200997911),(1885,122610243788823),(1886,109412398870107956040917039),(1887,837769598330101899),(1888,8855491099955487432747),(1889,8744797145060078903469),(1890,8781442908838773768327),(1891,157233317101585),(1892,1288079525166833681),(1893,576527280542384184),(1894,297140974715081595626671513649),(1895,8781708649257690808459),(1896,1040432681274515591),(1897,6863017558368784269427),(1898,614090803816416128956676489358),(1899,8781708621766947094667),(1900,1094498966614499475),(1901,1914089222441812010),(1902,157244793782286),(1903,70372703944730),(1904,213858971246598),(1905,1121530463808970936),(1906,1085498367852257456),(1907,10134487054),(1908,563012083009732650),(1909,1085466478122492072),(1910,132503232192687),(1911,7261402250730260869058943500255270),(1912,72846562317888475188486278),(1913,72846562317888475188551850),(1914,70374851567666),(1915,5111781311830842367585241552765096),(1916,106114617417881),(1917,1071953480082833423),(1918,4827792911429812183138106617438374),(1919,8965959893569615552647),(1920,106114751783069),(1921,173174826385422),(1922,265735469504053262),(1923,24764194929),(1924,1121529912375124149),(1925,213858702778378),(1926,139100301885597),(1927,16979919005),(1928,64684246671374755394920582),(1929,66524816007216),(1930,1049465169229701263),(1931,21543215118),(1932,176475307458585),(1933,74961296707188076745490488),(1934,1121523864255791257),(1935,8929246551057766998185),(1936,576523978181894170),(1937,97315369525304),(1938,13872496542763753201720),(1939,1418666321905950745),(1940,157233853874183),(1941,68727060570159),(1942,891425031574052344718489354278),(1943,1085498366912831664),(1944,172629432950834),(1945,69521204589670402100478086),(1946,767614100285683728870908674075),(1947,111225898334040836727963696),(1948,108211921663782136115421222),(1949,69521425950599285541626006),(1950,9298276039463033053394),(1951,576519580135342127),(1952,139104396075184),(1953,9335174031210683621558),(1954,106115288719532),(1955,11142099159290017587238),(1956,950361788171845811),(1957,4206317070396749398031),(1958,166029410254886),(1959,70370489188366),(1960,1089998668676251814),(1961,73451025250240728497700998),(1962,1071985917487882413),(1963,1414189110826254383),(1964,132503232192657),(1965,777460801234050365134383431720),(1966,4612203994514123972650),(1967,623997044361407791257462661287),(1968,626472924403067052012930293960),(1969,71939831077705953421156391),(1970,824242854582894726),(1971,626472924366146514227314466984),(1972,1139543212647915689),(1973,106114751733873),(1974,139104396075057),(1975,1121523314298642585),(1976,576519582752784426),(1977,1010267275345448851108805279782),(1978,7261399777570449922909246547361830),(1979,12282405030),(1980,1612345848116297801),(1981,8892402629994106716329),(1982,70374851567663),(1983,157236270161967),(1984,2398310943704054120463),(1985,73146875104243433854066857),(1986,69823841904471627846181014),(1987,176477723648047),(1988,1441222257623441463),(1989,576496489652936726),(1990,6789226048228889583633),(1991,134702188167317),(1992,576496489585623057),(1993,3357541632787702046726),(1994,238052857880624),(1995,70373106638865),(1996,8228076619823022727303),(1997,644085119820627990),(1998,1094507216642916530),(1999,72544183090844153504219183),(2000,8781492448434943303822),(2001,19646963250823611354791942),(2002,8966189605742276354218),(2003,13208332681419566800943),(2004,14314966166514163875880),(2005,166029477404714),(2006,130853494702126),(2007,9187451442788792991913),(2008,136905372786861),(2009,869295894427836561),(2010,8781442908838840901771),(2011,9335174016363987919017),(2012,85770497384462),(2013,1139547609419391129),(2014,76473745663672971553325268),(2015,8966135552650069295255),(2016,16980074664),(2017,6899906536868456636566),(2018,6491118844266153752437046743785486),(2019,8929264565456276480169),(2020,73450434724720398302560424),(2021,9187564045974891733137),(2022,76171477310785256679997496),(2023,1080983767806246939),(2024,136905573605465),(2025,576496489585786897),(2026,1121528814340243625),(2027,106115422953655),(2028,9298212957725321977899),(2029,576519580135317530),(2030,8781713157805120503947),(2031,481917599077490726),(2032,10134487087),(2033,828762948696539183),(2034,200662080110598),(2035,76473745663672971553079447),(2036,76473745663680668939780263),(2037,1288077326143430681),(2038,9187564043225643098295),(2039,19647221518752543628550150),(2040,8043600141646411022401),(2041,5111783787408652625982233968566452),(2042,73148498426729669506482344),(2043,132506990665904),(2044,1139543211842601133),(2045,100953275899650757286772750),(2046,8892402629997260775591),(2047,1040437629345521831),(2048,117657945767983),(2049,4722929496602325114972),(2050,102816418168989),(2051,12550733981),(2052,134702188298408),(2053,1058448728246075526),(2054,114856808282398597606768730),(2055,1121524413810245804),(2056,1121528812796190873),(2057,5132066194291335560398244335222953),(2058,9187564047073665196177),(2059,4665494015986939928317479913848982),(2060,1094492919233421465),(2061,4612231017211802476632),(2062,4908892835657731624059587538313355),(2063,62478827583202574600462077227852234808),(2064,130304208887976),(2065,76473745672675222737191064),(2066,40213812376412909366331782414600511638),(2067,128651249983597),(2068,316950433453550349459057254425),(2069,8965946382768182370318),(2070,235849203818518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570633,get4 s2570633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a454b81cf11b9 0xda410c84bb0c5e 0x3e7c0c987ed140a 0x220c44288551d82) (w 0x1e8c487878705ae 0xbb441788a914f2 0xcec1898a170bfe 0xeb41da8fd7067a)) (q (w 0x2a5a16bc70d00b2 0x21b42afcd85112a 0xeb41da833d0626 0x158616b8aa300b2) (w 0x1a6c22683f51635 0x35406e86f309fa 0x12340c586a3115a 0x156c317862d0922))) (q (q (w 0x2a5c32d873d0aba 0x12ec1e387bb1006 0x1fb443982190716 0x221442a88390326) (w 0xb5c55185611106 0xc4c19d833d1fae 0x1641d68a17076a 0x64a06ac70d0bfe)) (q (w 0x8a438682331f92 0x1644828059076a 0x65458f40dd81aa 0x7cc15086211986) (w 0x219c6c28d2d1e36 0x1eec39e886d10a2 0x18bc6278ede85af 0x7cc10c8a97039e)))) (q (q (q (w 0x361469682d71e36 0x21b443788670326 0x3bdc2ff82ed0a4e 0x2b0c1198059120a) (w 0xc4c417870d01aa 0x2bf406e833d066a 0x8cc2f040d581aa 0x1646c48d4081bb)) (q (w 0x30ec06a838912d6 0x16602c80d50712 0x216206ac281101d 0x21b443788510e72) (w 0x5fc044901d0f12 0xdbc1278dd10202 0xc3c161837906da 0x203c0d58d950616))) (q (q (w 0xcec02c80d5031e 0x1a342ef880e81ab 0x6ac2ee894a85af 0x12ee1618008875b) (w 0x6e427ec5df0b01 0x21a480d88648ac3 0x3782316c86f10d6 0x1ff2386ca9714f6)) (q (w 0x21ac43487e72052 0x356239ccd8f10de 0x21a443386230b52 0x22a43d6886f10d6) (w 0x3502400c86d0f0f 0x21b4754873902fe 0x15fc2fc40d581aa 0x20be6bd880e8aff))))) (q (q (q (q (w 0x35606a88e380b2 0x39b2472c28118f1 0x285c1da898586ee 0x23941da4a0591ca) (w 0x354502880e94f7 0x1ce44364a0580b2 0x1ff481688328e73 0xe7401d80d11196)) (q (w 0xee143827b0e72 0x1c367e6870d10d9 0x1c3239cc5dd0b3d 0x177c128470d9b1e) (w 0xcf4111870d0372 0x285c1da839d0626 0xa045b7803b8076 0xe2c736470d84f6))) (q (q (w 0xec3868a17076a 0x35402c880f140a 0xa2450b81928077 0x373a386c905101e) (w 0x1c34147880f045e 0xee02c80d50076 0x286406ac3751b65 0x281634682c5101e)) (q (w 0x92254bc941101d 0xec4078a97057e 0x3fac3f3424980b2 0x21443fe88cb126e) (w 0x24c4b74a979066 0x21443e787e7086a 0x21bc54b817d19ea 0x1e8c3c283a10aaa)))) (q (q (q (w 0x21944368d8f1152 0x24c6b0443590d2 0x164502843492df 0x16a44b744358076) (w 0x1f3c3fe88672056 0x22a43c2886510de 0x21b4434817b02fe 0x203c6cb83af086a)) (q (w 0x203c6d3803b00b2 0x9241da443580b2 0xc4c2af4249886a 0xed2124c86d0492) (w 0x924434455f9e02 0x177c0278d048493 0x1a324b7c8910372 0x92419e83b50e46))) (q (q (w 0x203c6cb843512de 0xee01d8059140a 0x342c2ec8a9f1525 0x2b0c293868d058a) (w 0xee471803a8493 0x1f5221ac1b91b99 0x2b5418547239f1a 0x9646d4872291c7)) (q (w 0x188c44a8eca8e47 0x42445d496f90de 0x225467b88b91152 0x21b443787e70c46) (w 0x22ee435886910ca 0x21ac434896f10d9 0x22ee45d880e92df 0x356162852701a9)))))) (q (q (q (q (q (w 0x364a502c0831e9d 0x204427c8555162e 0x20344098815102e 0x48c0a58a050fe6) (w 0x36cc53a81430a3a 0x28ac004819501a2 0x38945cc8e39061a 0xb1406a83771e8a)) (q (w 0x93a06ac03b1176 0xdb406887f394fe 0x64a406c30b061e 0xdd440688118356) (w 0x13ba406c37711ca 0x203406a481386de 0x2036189896e81ab 0x200206acfd701a9))) (q (q (w 0x35419e8df1058a 0x9644bf48018076 0x223c6434817867a 0x5fc40788bb90d2) (w 0x20046cb8817076a 0x372206ac0d5067a 0x1f52400cd9503a6 0x2d3429a481794e2)) (q (w 0xb440ca8307017a 0x261a168c2df1b2a 0x3440ca8535084a 0x1554168830d0616) (w 0x3bba4bfc7bb0f4e 0x2f041858469032a 0x16b428f82a10552 0x20e471f86790b56)))) (q (q (q (w 0x2204701887b19d2 0x26943d3887512fe 0x22a453c87bb0f5a 0x1e9c16888e28b57) (w 0x21e46eb851f0f76 0xb46444888510fe 0x14cc2ac85571159 0x10340f78c6f032a)) (q (w 0x19f42c6862b0c52 0x1eb445789cf0cf2 0x22a474985a90a3e 0x220c43b883b10fa) (w 0x35416885ab110e 0x27ba168c80d0076 0x9c461a45ab8f12 0x1f3c42c81c70126))) (q (q (w 0xe2c0be81930fce 0x16a433c85ab02f6 0x24c1c387888127 0x27bc33c86211c22) (w 0x16a46b08259076a 0x1eb443788670076 0x1a2445486c50f0a 0x219416880d50a4e)) (q (w 0x216c3108e108127 0x9c633e84f90cf2 0x1e22049c09310d1 0x188470889ef1c2a) (w 0x22a43d187ad0cb2 0xc4c16885270076 0x1554049833b066a 0x1ffa2d5c86f10ce))))) (q (q (q (q (w 0x22a43d682711c2a 0x16ac43c88710b52 0xcd416885270076 0x2382138c0930676) (w 0x3b7a2d5ce1108aa 0x217c27c812f0b0e 0x1eb443d88850b56 0x161e53c89571152)) (q (w 0x64c2c3838b1005 0xcd419d82711072 0x354293803b0126 0x33da049c86d05a2) (w 0x12c465c87e70212 0xec407862d12de 0x4260498d9701aa 0x9c63fe80832055))) (q (q (w 0x24c0848d97101e 0xb466cb880e8213 0x34c22c3c80d0211 0x80c12945ab87da) (w 0x1d740cc8f388cfb 0x18bc39387210d52 0x22bc3d1842b0cb2 0x3a4c45484bf097a)) (q (w 0x1f9c44a89030432 0x310a0ccc8650326 0x1c0c48583671632 0xc4c2c181988e43) (w 0x17fc19d833d066a 0x161c6cb880f0212 0x42643788690126 0x35622c3c18f1f05)))) (q (q (q (w 0xca425f84bd0b5e 0x1f9c31686230662 0x22a43d6896f10d6 0x2504400432982f6) (w 0x42419483b5070e 0x21bc434880d01aa 0xca60be88ba81ab 0xed41c38f6b0325)) (q (w 0xed451683870e46 0x21a2194c80f0652 0xcd419e833b0332 0x4242c183290626) (w 0x3546cb880f0bfe 0x24e436886f0126 0x3560498aa30f0d 0x31e2084c33b1f8d))) (q (q (w 0x66655182c5153e 0x2a8c419865d10cd 0x11542754329901e 0xcf627c8b168663) (w 0x24c06a81990651 0x1c447540d590d2 0x369c06a886e8333 0x13c6fa40938126)) (q (w 0x24e049886c81ab 0x22ac2588fe10951 0x10dc1508eb70626 0x24dc4d286050c0e) (w 0x232c53c86230a3e 0x203c432886b10ce 0x24c01d8ac310de 0xca60498afd10da))))))) (q (q (q (q (q (q (w 0xa840978ca310b1 0x219c0f98f3f1dbe 0x203c29388330ffa 0x24c124803b1586) (w 0x27d442c45af8652 0x3440b98ec90246 0x1c44658987126e 0x16bc0be88330f9e)) (q (w 0xec1948249101e 0x3aa42d7403b8126 0xee049803b120a 0xea124c1391495) (w 0x24c6bd809315fa 0x24e19d85868077 0x4092194c37b0075 0xca440780591fc2))) (q (q (w 0xed22d7c03b0712 0xe242d78e6d1002 0x16be194803b071a 0x2ad2316cb211525) (w 0xebc138465d8542 0xec2d7880f071e 0x9c420f83b484e3 0xcec73b4271901e)) (q (w 0x942138c03b04e2 0x24c73b441f9aba 0x16be01d82710652 0x344419878b0ff9) (w 0xcec0d5830f071e 0x2b3c4b588cb126e 0x9c46cb85af0a4e 0x203a138c03b0652)))) (q (q (q (w 0x65466945af9d6a 0x235c12080d110b2 0x24dc373808319ee 0x20cc0f988cb0d12) (w 0x9247bf4723901e 0x1ff409483688493 0x247c11e888f02fa 0x5d435e86c1121e)) (q (w 0x216422a854301a2 0x1a3467380830492 0x3a0c41981f30e46 0xca4407805910d2) (w 0xca601d82710a5a 0x1c8e1c4810912d5 0xe244478d8912d5 0x34422a85428ebb))) (q (q (w 0x20c124817510b2 0x1d7446c86e5126e 0x1c8c3468ce70106 0x1644348e831066) (w 0x14b4194837b101e 0x9c46d3803b04e2 0x38e201dc27115fa 0x6ac02740598586)) (q (w 0x94c5998d3c8653 0x21476b405380a6 0x26c02d81828a87 0x58c04d405b813e) (w 0x28445124163813e 0x3ec5094723858a 0x2f45cf475d8586 0x34945cc47878622))))) (q (q (q (q (w 0xe0c02681930356 0xb14105837306fe 0xdcc0f486dc901b 0x31c0bc811690b7) (w 0x12be08384ae822f 0x177443ac20f1d9d 0x22262288618910f 0x22ee10682c306e5)) (q (w 0x2f7a470c50909d9 0x17742a148e3858e 0xef42388dca8a87 0x1d74004446388c6) (w 0x22ee45d80088ebb 0x210c42488b11089 0x118e2318c9c92df 0xf024bfc32d16f5))) (q (q (w 0x3df44074a0595ee 0xca614283289423 0x28ae5708223138d 0xa14525c1ab04a1) (w 0x16f46464a9f8bb2 0x2a8605e8aa0956b 0x2b561ef83e30239 0x2b862bb803507d5)) (q (w 0x2b9a46ec21b11b9 0x2e470748bd917a 0x2c6e28f8de495ef 0x27d258fca370a1d) (w 0x2c741b34b2181f6 0x1c6638c870b074e 0x341a58ec1db053d 0x2d3612a825703b6)))) (q (q (q (w 0xdca5b7c0290959 0x18fc4444b7b8416 0x2e7e22c861e9113 0x52c66c4bdf858e) (w 0x3ec64f4c35800e 0x313e1fe84ea9877 0x1bea643c195009d 0x52c27746fb868a)) (q (w 0xf841e943fd87fa 0x23241348716991b 0x313e6278a548e2f 0x26a264fc2690bdd) (w 0x67c46f4cb98a3e 0x33662388a5499a7 0x339e4138cd310e5 0x17ec1f581dd0071))) (q (q (w 0x3a340e98d6c8073 0x2b1a59bcb370ad2 0x26cc40d4cf58b72 0x1a5434788849367) (w 0x21fc6b888629a0b 0x1eae3d58d709a0f 0x341c26d900d10b9 0x2172683c93512ae)) (q (w 0x1c440f986bb1efe 0x349634983a90a16 0x21342d48691160d 0x211c3fc883f108a) (w 0x341e6838712960f 0x34f634786911105 0x1d246acc13909b5 0xa646f54d5d9132)))))) (q (q (q (q (q (w 0x3a045244d858716 0x292641088670fce 0x27ba6c9c1f31d0d 0x219c7408abb1232) (w 0x30c26d4c86910b2 0x3645414dcb825e 0x375e5e38e409b9b 0x376e43086931fe1)) (q (w 0xfcc46b87491575 0x4e41338d248e93 0x20c3a488450fa6 0x7cc3498fd28e93) (w 0x1d2442e883f0f9a 0x217678c8ea48e93 0x143a490c921162d 0x1362692c3bb077a))) (q (q (w 0x7cc7ab8591161e 0x1dcc485870307e6 0x242e31e8aac8ee7 0x203a587c2951a89) (w 0x375a3a4c5d90e92 0x21046ed8de18272 0x96456f88409bb7 0x28dc287841b0bf2)) (q (w 0x24546ed8a630a4e 0x2b5a3a4c4f50e92 0x67c4954c7b98f6 0x21c16380089257) (w 0x149420d8b1e9bb7 0x1c0c4904b1f970e 0x2aea381c7110e26 0x1b144ab88d70846)))) (q (q (q (w 0x248627a868914f2 0x219a6f5c859122a 0x17646c247ab8f56 0x3dfc56b880f0f9e) (w 0x219c6b887510d8a 0x144c6c2c13909ea 0x106c5624e0f9bd6 0x105c7aa87c09c2b)) (q (w 0x15d428781931c83 0x2b6c5e48d8308fa 0x27240c94e6d8baa 0x1f0414a828f0766) (w 0xa8461b43b38baa 0x11f433586190626 0x357421b83b30a1e 0x1f3c3f3807301b2))) (q (q (w 0x144c27a817d02f6 0x3aa21d9ce6d1042 0x258428983b3161e 0xece6f58e0f1242) (w 0x258600280b51e65 0x5f42fe8bb114c9 0x272620e841b0532 0x2f3a1d9c3b310b1)) (q (w 0xecc4374bb18aea 0x375e0978dd68767 0xe926f5c4590595 0x29e438d8935085e) (w 0x217c69e84f50d12 0x2d43ad43a590c2 0x16a433b8d709c1f 0x39b61a28df08cef))))) (q (q (q (q (w 0x24664f789191ae1 0x3a0e3488693108d 0x3a1e333853b0c29 0x1474358865d0c2d) (w 0xfcc6b887790ea2 0x2704490465d8272 0x222a1d9c8590766 0xecc43747799a0a)) (q (w 0x248613482d08767 0x2c7c27a8afd1b51 0x3a3681388689a0b 0x3d5a754c9151bc1) (w 0x10dc15084d9121a 0x19ec31086150c2e 0x219c1f987730f5a 0x36a442c84f5105e))) (q (q (w 0x341448a84f50a4e 0x34162ea8f2e8ee7 0x964682892110d1 0x210409c87031b5e) (w 0x1dcc48a84f510b2 0x13d460a47738766 0x21a2490c86707e6 0x216449086911b0a)) (q (w 0x2162490c7730a26 0x208260acd7f1bc2 0x5f46504d859b9a 0x64c5bf8ca09bc3) (w 0xcfc6f08387145a 0x1f9c56188691b0a 0x203c0f48e889d6f 0x35ec3e785a104b2)))) (q (q (q (w 0x21a44e485d51a0a 0x105c42c8eb70d22 0x106c4908c150996 0xecc23b85130a1e) (w 0x1d223b9c77309ea 0xa2c13f81932032 0x13d46d48f2f12d2 0x134c00d84990d16)) (q (w 0x125456085271a4a 0x1d261d984770ee6 0x385475483a5107d 0x6c77c8749163e) (w 0x349428984f509a6 0xecc23b87730a1e 0x149c32f8614874b 0x297a3a4ca630bea))) (q (q (w 0x1d246d4492187e6 0x125423b850f0836 0x1dcc1d284f50d16 0x32a442047498766) (w 0x17d432f86190542 0x25a634585a103d2 0x203c1868d631ba9 0x20841d382690626)) (q (w 0x4e442e87030a16 0x216442087e710d2 0x126c27a891512d2 0x167458f83a50996) (w 0x304c3a485a103d2 0x106c3458d25092a 0xecc23b87730a1e 0x1c0e7bf88588a17)))))))) (q (q (q (q (q (q (q (w 0x8f43728969926e 0x964144880f0106 0x2e8418649c99a0a 0x36125d0c33f061e) (w 0x21643f388690d22 0x7a428589c91742 0x1d2458f859d0b42 0x304c20d83a50996)) (q (w 0x1a2c24d8d250a1e 0x21bc1d984770ee6 0x25744f68846874b 0x142e1e688d48767) (w 0x1ff474081f31b95 0x3a0455d474990ce 0x2d430f477390ce 0x255c3b948d59932))) (q (q (w 0x257627a877394f2 0x24dc26e84231ce5 0x4e453c88cb12ae 0x27b64b389c989ea) (w 0x4625d0c2231d3d 0x144260ac0c701e6 0x2e1c292841b16ca 0xc7c19780ee970f)) (q (w 0xe9c05383f500fe 0x1c6c6ac8abb11ae 0x1a245368957126e 0x210409c8a791196) (w 0x13d4242896710da 0xeec60543f590b2 0x2b162dc8ac49577 0x2f2c6ac4c0b9576)))) (q (q (q (w 0x232c541874f01a2 0x2b2e56587fc9797 0xd9c1508e0912a1 0x203c6b887510d62) (w 0x21643fe8749025e 0xe941fa84f510ce 0x185c22c875a9a0b 0x15bc6638527094e)) (q (w 0x1b441af8d0516a2 0xe941fa86390cce 0x17544c683948eb7 0x2aec5048a0105ca) (w 0x1b44551863906be 0x3446ae88589a0b 0x10dc6828b51198e 0x13d43ad8aa3094e))) (q (q (w 0xe941fa86390cce 0x1c8434c89988eb7 0x21043fe88690272 0x383c47d499990b2) (w 0x15a44cc4cc78942 0xc4c31c866709ea 0x8a43e049998da2 0x185c28882dd0326)) (q (w 0x26642938a0916ca 0x18e451e86d11576 0x197442c49998d16 0xb74786465d90ce) (w 0x2d442b785270c2e 0x199c3688a3d1332 0x1d6c1d283f50c72 0x105c50090169333))))) (q (q (q (q (w 0x2e1c1728193131a 0x18e451e86d11576 0x1a645e54a018d16 0xf8442c884110d2) (w 0x26645008b510ae6 0x1b44333875b198e 0xd7c27a83f50c72 0x197440743e1874a)) (q (w 0x19721fac4f51af6 0x37ac693475b89ea 0x203c6d3868d151e 0xd7c4b1803b0eb6) (w 0xe941f083f50712 0xf841d2838f1576 0x308c1b587c087eb 0x32bc407475b8bae))) (q (q (w 0xfd650f83f49333 0x10dc42c89631595 0x2b0c55d8b87151e 0xe3c1d283f509ea) (w 0x17da1fac3a507c2 0x12ac29d85471b7a 0x222416f82cb016a 0xa243e08511146e)) (q (w 0x1d6c288453b8d16 0x1d6e31f867f0c82 0x14ec500c80f0cba 0x187a29dc35f09ea) (w 0x14ec2938c9912c2 0x280229dcabb06be 0x14443e08a050512 0xf8427a853b08e6)))) (q (q (q (w 0xfd455d83a50d16 0x28065c38ac48a77 0x14ee55d83a50a76 0x2162502c9631391) (w 0xe3c29d89631392 0x149a29dc3e1074a 0x1f042888a37086a 0x27e221ac68b0512)) (q (w 0x197455d867f0eb6 0xd7c27a8435101e 0xe9450083a50d16 0xf8429d8a051576) (w 0xf841c7885907ea 0x28f473b43f5874a 0xe941f083f50c72 0x35ec3a4880e87c3))) (q (q (w 0x2e1c70a43f589ea 0x240c43244359576 0x19764f688588a77 0x2e2c450853b10d1) (w 0x21043f3832f0ee6 0x13244b384b110da 0xf8432e8b510a1a 0x14ee42c84f5074a)) (q (w 0x6a32ece811b95 0x144426987c10512 0x11dc1fa868b1576 0x14ec1c7853b07c2) (w 0x258c4ae43f5874a 0x143421a43f587ea 0x14747bc4435983a 0x1e8c3d386150c6a)))))) (q (q (q (q (q (w 0x22a43dd862108d6 0x225420484371172 0x2e1c2888acb10ca 0x12c433985ff09ea) (w 0x21a44b1886d08ee 0xe941f083f5086a 0x21641d2853b071e 0x149c24a8da687eb)) (q (w 0xd9c15089510c32 0x1d440f986b1101e 0x3a040978d711862 0x10d631c88670ffa) (w 0x4e47988b1909b5 0xe9427a84348a77 0x2d4442c83e107ea 0xf841fa84c7074a))) (q (q (w 0x18646cc870a886b 0x64c0f482df06d2 0x17542ba85a1131a 0x18d6097863911ea) (w 0x21a456e8e290751 0x56406180c50c6a 0x4bc39087110d72 0x18e43f387fd1082)) (q (w 0x255c29d40c38996 0x203c38186bd121e 0x1b406c8f04818b 0x16846ce882103d2) (w 0x3146cb85dd1a9e 0xd3c73e8bfb1fd2 0x1f9c3fe8193025e 0xe2431c838d13b2)))) (q (q (q (w 0x105c42c84cb0186 0x2e1c28884090836 0xfd41d2847709ea 0x131c5a8843507c2) (w 0x30e1d283e107ea 0x2132062c0d9164d 0x5664ac888b0d2e 0x1ec44eb8621157d)) (q (w 0xe961f98a792006 0xf865128b6f0e45 0x21fa1facd3d0ef1 0x2f8a21ac8070886) (w 0x15d455b44438256 0x20c495453b9b06 0x1f440cf87c68c6b 0x210c495881a8d73))) (q (q (w 0x175c72447218106 0x1dce0b285128eb7 0x3fea3bcc0c31065 0x29c421b872d01a2) (w 0xfcc03987b10f7a 0x35c23e3c8670f9e 0x255c073862f1f26 0x12c432d826d04e6)) (q (w 0x1f1c7898a7914e2 0x219c3e78821127a 0x13d4136c84110da 0x82c72e4273922a) (w 0x3e4685800913fe 0x34cc1888b9901f6 0x21ba317c2c50372 0x298c3bc862f04e6))))) (q (q (q (q (w 0x18be0dd8c6284e7 0xdb400484590c31 0x64c0d78c75009e 0x35a41c0837d143e) (w 0xa2c317838114b6 0x144c3bc85d704e6 0x48c63d427390b2 0x9b413382c510b6)) (q (w 0x21bc43388410f9e 0x298c4078083122a 0x9cc06184f51066 0x4dc62a8fa284cf) (w 0x24d438880ab01ce 0x22a43d88cf7195a 0x20840418f1314f2 0x13d4433884110da))) (q (q (w 0x21bc139880f122a 0x6f407e8a2484db 0xa5c0f080988cb7 0xdcc0c98b111bee) (w 0x5741be81690702 0x1dcc289826d058a 0x298c3bc826704e6 0x1ec4433409990b2)) (q (w 0x2b0421b815902d3 0x149c51b84f50a4e 0x3bb43e042678132 0x17643bc8c730a1e) (w 0x99c04c8527146e 0x314c150899284db 0x1eec547861f0d56 0x21944108169086e)))) (q (q (q (w 0x5a648a85271082 0x206a086c2590219 0x4340418843125a 0x5a434585f904b2) (w 0x106c48a8d2509ea 0x2642938a370a1e 0x2aca086c26d101e 0x2ec48024169961a)) (q (w 0x4341628a4502d2 0x144c133877918e6 0x26642c80990a4e 0x264086c3790ef1) (w 0xe9443440998a26 0x2892133c86f10ce 0x2eac0d9826d8942 0x177c0d7813e84e7))) (q (q (w 0xf3c0dd8550827f 0x177c6bb41bb8bbe 0x1dce746886e874b 0x1f9c13480831135) (w 0x2104410886918a6 0x1f1e06c8eb48f63 0x5a616281691489 0x99c7418cfb1099)) (q (w 0x20cc1bc84f50132 0x26642c85130186 0x2532133c8ed0fbd 0x3bc23efc41b082e) (w 0x216e1428d0d035a 0x222e2ee8ab50326 0x220c4238f89104d 0x2a6c3b182fa91db))))))) (q (q (q (q (q (q (w 0x1aac4328821127a 0x21b40ac87bb0f4e 0x564454871111da 0xa84160888b06f2) (w 0x11dc5d586190a3a 0x143c239847d146e 0x144c1068b1f0fbe 0xdca0acc7790132)) (q (w 0xa8412081e902ba 0x209c673819f0106 0xc7c510476390e6 0x11cc23b8a8e9117) (w 0x23b470a850e91db 0x256604c8b1f1a4a 0x1aac38e8e8505f1 0x25763ee88210f76))) (q (q (w 0x210c40d89b31361 0x25763dd86ab12ba 0x11cc23e86190542 0x256400d8e150a1e) (w 0x35fc6928159101e 0x144c1bc8099163e 0x16646d949598ef2 0x26c60ae837306fa)) (q (w 0xbe4745842d0ec5 0x1ef448f87bb0d56 0x366c0b0811c885b 0x3aac017842d0626) (w 0x84410389290326 0xa8454786130b46 0x17b443941618582 0x203c17c89931d16)))) (q (q (q (w 0x1aac0b08c530962 0x203c150895d0f76 0x35fc410868d1362 0x7a45f9853282c3) (w 0x206c3908555033e 0x58442388431096 0x203c6bf87bb0f4e 0x23b4287841b082e)) (q (w 0x2c7c69287790a26 0x5860ac89590132 0x1c4442087dd074d 0x58400d8d7f1152) (w 0x144c3bc837902b2 0x6c480c819282c3 0x37d41f08a2509a6 0x170c2d082110eba))) (q (q (w 0x143c20d84171362 0x2c7c692851311da 0x2eaa216c2c50132 0x39aa2f6c47308fa) (w 0x10b434585a10942 0x2eac28784170836 0x26458f85ed1522 0x1de40ac8161058a)) (q (w 0x1884528886e82b3 0x209a0b0c9151412 0x1ec2216c873033e 0x245427a81610996) (w 0x18345044161901e 0x2b0c0b0475d951e 0x143c3bc87df02b2 0x2646928b1f11da))))) (q (q (q (q (w 0x21cc31a882682c3 0x1ec64e0886e8ec7 0x586289810d02c1 0x11f45f58a3d2009) (w 0x1f7c2878ba908e6 0x208467c87e69253 0x2fac51e8e6492b3 0x3eaa4aec47308fa)) (q (w 0x1f0412c86890dce 0x106c20b85a103d2 0x264e48a895d0a1e 0x2fac14d8fcb0325) (w 0x2ea424a85c30836 0x203c4c9868b1826 0x349428989290036 0x5640b0868b1066))) (q (q (w 0x282214dc0c30132 0x34942878ba908fa 0x203c48a895888fb 0xa6c23e87df0036) (w 0x2c7c0ac80c31066 0x144c08681610132 0x4362ea8e408187 0x1f040868e611bf9)) (q (w 0x168a086c7df0baa 0x1d7460b80fd2016 0x574514416187c2 0x1a340b081690b32) (w 0x105c20d8d250a26 0x17b4287810d0fbe 0x2640ac8b1f0186 0x389402c900a821b)))) (q (q (q (w 0x1a2c2d085c31cc2 0x143c20d8417021a 0x2640ac87790bda 0x248c75a40998186) (w 0x4360418cac8187 0x259c3fe8b0910cd 0x2620acc4f510b2 0x364061415d970e)) (q (w 0x1c540cf888a8187 0xc7c4648865112a 0x2620b0c86910da 0x1e0c25541699816) (w 0xbec0ca80d11186 0xe9c388815311be 0x11dc150886d063e 0x1f7c28884731112))) (q (q (w 0x203a0a9cabb0132 0x20844b3815302c2 0x5640ae877902d2 0x228c7d541539082) (w 0xe140a941598e22 0x1de41bd80990ef2 0x76c5fd41538132 0x29940f08e7c82c3)) (q (w 0x60c0b08d410142 0xe0c20e84cb0326 0x2d9463985111412 0x1de46bd8da70a4e) (w 0x2640a98abb0c72 0xa6e23b895c82d3 0x64c2ba8d6b1cf9 0x143e0508d4088fb)))))) (q (q (q (q (q (w 0x15c473e829d03c2 0x3f045fc829d8306 0xdfc1c1841d08fa 0x1de414d85110d0a) (w 0x5a60b4809902a6 0x1b4451e834b19e1 0x18e43bc81690996 0xa720b4c09902a6)) (q (w 0x126430a8527027e 0x64c23e8a3d092a 0x1a141bf8383083a 0xa6e31c829b0a22) (w 0x3eec14eca3d19e1 0x1de40b4829b0996 0x5a604c81530c72 0x21940cf8add12a9))) (q (q (w 0xa6e3e288211082 0x350223ec5d51fa9 0x20c14d459994ca 0x166473e81e10142) (w 0x132c0c1847d02c2 0xe0c20e8193147a 0x23b4288868506fe 0x1de46cb880f1576)) (q (w 0x54c0b4815d0c72 0x125447d415d8132 0x16840c9836d147a 0x1a141bf8383082e) (w 0xa6e34586390a22 0x11cc23b8beb0539 0x1de40b4815d0536 0xdec04c81530c72)))) (q (q (q (w 0x1de41c280990ef2 0x287c53541538132 0x5a63468d3902bb 0x7841a081830a1d) (w 0x37640c98b9903b6 0x264341837f0706 0x144420e868d058a 0x54c3bc81690bda)) (q (w 0x576293815c82d3 0x5a60a9877902d2 0xdfc678868304e5 0x1de404c816902ba) (w 0x2643bc838502a6 0x21a41348f8a82bb 0x134c1f080d11082 0x64a0b4c80f0766))) (q (q (w 0x40646f881838682 0x2e1c28887df02d2 0xe0c2f682c51576 0x1de40ae80991586) (w 0x2643bc838502a6 0x28940d8872282d3 0xdfc10881931bea 0x106c20b87df0b42)) (q (w 0xe0c2f68b870a22 0xe14345809902a6 0x2640ae877902d2 0x5741bd877882bb) (w 0x2c34186415d8132 0xe0c73086d102d3 0x1de431c82c51756 0x26604c815302ba))))) (q (q (q (q (w 0xc4418982a11339 0xc320a9c1b91956 0x5760c98dff05ca 0x5740d58d19061d) (w 0x7c12b42738d16 0xa6e16183070012 0x38ca14ec01f1c61 0x36c49243b38d16)) (q (w 0x106e129880e87c3 0x3002239c5751675 0x1c94246450f8692 0x166615f81928a23) (w 0x4f20b4c1690c35 0xa3c5d3413d833e 0x18e44808bec8b43 0xf1c39584288b47))) (q (q (w 0x17b64ab8b0a8b87 0x28f230dc07f0e69 0x2ba43fb47158c76 0x3fd2392c831106e) (w 0x840e2472b956e 0xda44868c428ebb 0x343478a82528ef3 0x5c444c8e7a8f07)) (q (w 0xddc7238c768f83 0x1f7e0ca8f2c8f8b 0xc4c12c8d4d101d 0x22261d48ea1074e) (w 0x228e19c8d910cd5 0x93a476c2bd1c71 0x23ee105814b192a 0x30ea480c4f513dd)))) (q (q (q (w 0x1764634490d8a32 0x51e0a38e1c9247 0x249600180070201 0x24a623480ab133d) (w 0x2ab24acc5d714c1 0x36bc2da495d8c86 0x7442b245b583e6 0x1c6c3738fc48acb)) (q (w 0x56e0ad84209327 0x13fa1f3c3e70079 0x7cc54444ff8eaa 0x26c634b8ae68eab) (w 0xa6c18749c1865e 0x177410681ab0616 0x272604489d28537 0x3e82050c22d0141))) (q (q (w 0xb0c710422d810a 0xecc1808e2e93db 0x2d2c26f49f98d16 0x36fc1274a018c16) (w 0x28861a1830c940b 0x29467f38be70da1 0x146a530c3370619 0x90c4b94a638292)) (q (w 0xb947bb88cf048e 0x1104670424385be 0xbc42474247886e 0x1ac439e83a306ce) (w 0x310c3a8874b0e36 0x6c1218821048e 0x13d412c8851159a 0x1ff442c812f05be))))))))) (q (q (q (q (q (q (q (q (w 0x90e172866b0962 0xc34294859d1491 0x90c49c849b0132 0x38b460983c1083a) (w 0x216417282df0cd6 0x24cc5a888330326 0x1a1c7e08c3309ea 0x33b456989150bf2)) (q (w 0x21a434585f50aea 0x90e4b388410d32 0x15d412186450519 0x259c34585f90bea) (w 0x210434c8869122a 0x15d459785fa8487 0x3eec0c942478d16 0x19aa1d1cbaf1302))) (q (q (w 0x4a4537441d85ca 0x33bc1f0474b855e 0xdfc1e383911066 0x21441728ee310ca) (w 0x3abc20e84b11752 0x171c2e283a30fce 0x2454121869910d2 0x21424b9c84112ce)) (q (w 0x219403a84b112e2 0x203c33787cf098e 0xa5c1e0852b0a96 0x18e40e9828503b6) (w 0x15d412385fb0c86 0x16e434589730326 0x171c2e283a30fce 0x90c420869910d2)))) (q (q (q (w 0x2602121c967122a 0x2f0c3374247975e 0x137a4b9cba90747 0x191420e4a658882) (w 0x28611480a094df 0x2ace2fa81df0bf1 0x16da55dc51f10f9 0x90c3464abf9fca)) (q (w 0x2b2e6a88192958b 0x2b7643486991081 0x2082574cc330325 0x2194433886b0dee) (w 0x2c367e089149613 0x1ff4220812f0ef1 0x15d4586477990d6 0x2c665da866a9623))) (q (q (w 0x2c7e1a9834b0325 0x21aa58cca3d1631 0x7cc432858d0a3e 0x2ba2593c83310ce) (w 0x20e259dc91513a2 0xd2c3384b4b855e 0x39845844b6f9d5e 0x2ea428687489613)) (q (w 0x13d442c8967122a 0x111c1598a008e93 0x7dc0f78abe888f 0x4ee09d844683ef) (w 0x1ec00784451671 0x236411d848d0396 0x1ddc373873d0f4e 0x193c0f98b270ef6))))) (q (q (q (q (w 0xd7c56e85e312ce 0xf1c433886b0a3e 0x18e44b6444590ca 0x245442c8b3f10d6) (w 0x111e42889670962 0x19fe31c867f172d 0x2f40c9834311dd 0x24544a8861505ba)) (q (w 0xc4c58488ef92ce 0x178c4b3864f0cd2 0x203c69c85d50bae 0x25b64198add0bb2) (w 0x2b742ea8685172d 0x3402500c243122a 0x185453582a1086e 0x25b41898a0112a2))) (q (q (w 0x90c2e3867f0cd2 0x17544b384b1122a 0x21441e385d91a72 0x280656e85d710ca) (w 0x2c264b38b2f1619 0x2c2431c8683172d 0x17544b389150486 0x8a44b64b0d95ba)) (q (w 0x20cc2228639164f 0x28042fe8259161a 0xf942638851088e 0x24541dd83bd07aa) (w 0x219469c89670962 0x203c2ea88670bae 0xf5656e8ac50bb2 0x1a1c68e85f112d9)))) (q (q (q (w 0x111656e89151266 0x111c5d487491739 0x34e44b38915088a 0x175443385d710ca) (w 0x20cc56e85d9101e 0xa843168820888b 0x171473a87930bfa 0x197c33183c110d6)) (q (w 0x111431086430c72 0x21944b389151066 0x203c2ea88670bae 0xf5456e8ac50bb2) (w 0x2041e2899e888b 0x8ec11f853703ea 0x1ddc21e86e70f4e 0xfcc2c589dd0ef6))) (q (q (w 0x2c4d140818a3e 0x20c00481c711d6 0x2b8c7e081230292 0x20442c893307fa) (w 0x219c12182b1054a 0x96448a84090baa 0x203c2eb8865033e 0x162a005cadd0bb2)) (q (w 0x273c11f8537084e 0x1e643ca86e7115e 0x20840cf800b0c0e 0x147c2ec880f0c5a) (w 0x175443385d710ca 0x204a005c25915ba 0xfb41f988591266 0x181c3ca89cf0b16)))))) (q (q (q (q (q (w 0x147c2fe800b0542 0x198c1e0886b0b8a 0x188432186390cbe 0x21944b389150486) (w 0x2b142ea88670bae 0x2e22283d515ba 0x20656e85f31611 0x2b744b38b110bf9)) (q (w 0x111c23b8cd887fb 0xff42e28ba90782 0xf54222800b0102 0x34e44b389150486) (w 0x175443385d710ca 0x1de2005cadd158a 0x7cc3a488511f7a 0x1434282883310b2))) (q (q (w 0x1a1c1fe83c109ea 0x259c2fe865f07ca 0x203c2ea88671a72 0x169c5178add0bb2) (w 0xf5648a8ac50016 0x2b742f98081164d 0x67c15787908103 0xff4400882087fb)) (q (w 0x964407883303e6 0x109e432886b0a3e 0x8f4222c0750f9d 0x3d6430387990dce) (w 0x111e12c8add0542 0x10dc42884c71395 0x18147d383ed10b2 0x26943d385911bca)))) (q (q (q (w 0x8ec36f86e113ae 0x111c3168821033e 0x9642ec880f0486 0x147c33186450c42) (w 0xf54040863910d6 0x175c4328967122a 0x2b7456285d510ce 0xa942098780888f)) (q (w 0x147c2f186730c0e 0x203c0f6886510d6 0xe0c0c981c71042 0x18e43318427088e) (w 0x17642ea88670c42 0x2043228add0bae 0x259c562800b07aa 0x111411f400b922a))) (q (q (w 0xa5c00587990dce 0x20841c1819f0326 0x109c12c880f10ca 0x259c32286390cc6) (w 0xf540408621122a 0x175c2ec85d510ce 0x672005cac515ba 0x1e6437386c5088a)) (q (w 0x18b41508f590c0e 0x198c435851f0016 0x20431086450c72 0x219c40783d504b2) (w 0x175c2ea85d910ca 0x2b744b38915158a 0x2063ee89b28017 0x149a0cec73b0919))))) (q (q (q (q (w 0xabc17f43d58a72 0x109e25386668827 0x8a42fe4447955a 0x1436341866688ef) (w 0x190c22ecd7308b9 0x245447786d08be3 0x2cea2f9c9670016 0x167467a841708fa)) (q (w 0x11f64b389150baa 0xee4457876d0395 0x19541ee83f10f2a 0x26a40ce89dd0c0a) (w 0x20ba0cec51f078e 0x72e56e82430106 0x14041e085730a19 0x2c56e89670a0a))) (q (q (w 0x2b0c5cb4501922a 0x90c1dd83bd0b46 0x2c4b38501122a 0x171c23b450d95ba) (w 0x245423bcbbd0326 0x2b7400589671762 0x23d42e2867e8b47 0x2ab44ae856915a6)) (q (w 0x124c5a184288cab 0x1afc360873d0e5a 0x2bea33fcc0f01d6 0x13ac64283ed0246) (w 0x1d262dc8f608e77 0x1da427786c517fd 0x147c2e1853107da 0x21ac294874910ce)))) (q (q (q (w 0x168c2a9873b17de 0xf1c33f88210a1a 0x2c242865510ca 0x90c0e5896715ba) (w 0x3722286c9150a02 0x274433081930706 0x2fbc1e085c5173a 0x168c2b484a7089e)) (q (w 0x35ec0058bb10a02 0x2454121896715ba 0x168c2b984768b47 0x259c56e800b1762) (w 0x11de2868851122a 0x48c25685ab09dd 0x1cb40ba817301a2 0x168e3cc87950d8a))) (q (q (w 0x245468e8a3d0325 0x2c33582e50016 0x21945e9897a8b57 0x90c1c18afd0326) (w 0x259c56e800b122a 0x295c5a286088cab 0x10dc4e68d468cff 0x19540c9860506a6)) (q (w 0x19fc15788330706 0x168c23b88210626 0x1884121800b0396 0x16ac31c886b0c8a) (w 0x2454280850d10a2 0x32f4433447792ce 0x21942948749086e 0x19bc2708573094e))))))) (q (q (q (q (q (q (w 0x2c0e585a315ba 0x18e443586210486 0x140428688510b56 0x11de23b8967122a) (w 0x48408f80251e21 0xd4c01988f903ce 0x14062ba8bb1052e 0x72c286cc0f1041)) (q (w 0x259c56e800b1762 0x21641f988668b47 0x1b04396842911ea 0x72c48a83c70b46) (w 0x259c56e857508ee 0x2a945e9852a8b47 0x16ae2ba895b0bae 0x16ac42885a310c9))) (q (q (w 0x24540058add12ce 0x5d44af84288b47 0x208443380d907e6 0x2d5c3f383c310b2) (w 0x28f4337864306a6 0x72c12185a317a6 0x15d44ad8bb108ee 0x24544b3800b15ba)) (q (w 0x168c78789148b47 0x164420681f68b57 0x275c1e4813b0b16 0x1af46568afb0a3e) (w 0x17cc739813910d6 0x219c293883307e6 0x6447578d6506fe 0x72c2f189150ce6)))) (q (q (q (w 0x21942d5847710b2 0x4ee4b38add0ad2 0x214454785f10d0d 0x219c1f9851f0b86) (w 0x2ac4435852908fa 0x219409d81930b8e 0x90c2a985730ad2 0x259c56e800b122a)) (q (w 0x11dc42c85a30396 0x11045ab88508277 0x90c57d83c309be 0x4ec4ad886b10b2) (w 0x255c48a89670016 0x16ac4be81730d7a 0x26320fbc1cb08ee 0xfb41f988670baa))) (q (q (w 0x171c343864303ee 0x21644b38add122a 0xabc61b41f788ee 0x1f9c41088330626) (w 0x2dbc5de837f0ce2 0x21ac0fb81931d5e 0x2c48a813b12b6 0x4ee2d181cb12ce)) (q (w 0x7de4b3800b0ccd 0x13741f6898d1631 0x1af443389570baa 0x2d444be8173195a) (w 0x2c48a81f70ae6 0x21640e5896715ba 0x1a0c09d84f508ee 0x261c005c13b122a))))) (q (q (q (q (w 0x1fec3e088308277 0x1f9c4be885c8397 0x7de00588411042 0xd0c121c1ab1a9d) (w 0x11f627c8dd688ef 0x1a2c2c085b31af1 0x13e61018e1889bb 0x232a2d1c68b1f49)) (q (w 0x122c21445ab8016 0x35f20b7c72f02de 0x330453c448b8d16 0xbac16f86188b87) (w 0x1a2c1018cfe8be3 0x191621b85f08be7 0x19561878bd70cdd 0x1ef233fc79d18f1))) (q (q (w 0x24dc2d5472d941a 0x11fe23f80ce8e77 0x1c023a4c2e51881 0x6c26847018692) (w 0x16a43488a7c8eef 0x9a40ac88c88ef3 0x23240418cd482b3 0x1e467f482508ef7)) (q (w 0x1d76129875d04a1 0x2532167c0bd059d 0x19ba3cac5bf07f6 0x180c26f479d8a7a) (w 0x3cb23e0c3f31bca 0x30f427047fb85de 0xfcc39648019dc6 0x204e0058ae68e5b)))) (q (q (q (w 0x2682477c9a30481 0xda4021800d03de 0x232c49b8a6d02e6 0x38aa021ca79121e) (w 0x76c11048f5885e 0x25363118a84922b 0x192a4adca2d0015 0x534276495d8a4a)) (q (w 0x6ac7e0414d89d6 0x5760d5815c89d7 0x22141b788b70619 0xddc423800b09d6) (w 0x3d7c67448b782ba 0xe9c189830d0542 0x1eec34489910e36 0x22dc51485290e72))) (q (q (w 0x8bc111800b108e 0x13ac0dc815d06ee 0x2c19f83f482bb 0x22de0ae830e89d7) (w 0x259e423800b074d 0xb941288d190519 0x259c19f803a92db 0x1a2c18988a90e22)) (q (w 0xdec275496792da 0x353a4b3c9670016 0x258c01d496d930a 0x57415d894112da) (w 0x1e024c2c15d155e 0x204c423499f881e 0x22dc18989851353 0x26a20aec15d0622)))))) (q (q (q (q (q (w 0xb940c9833b0626 0x22dc0ff8966916f 0xc2c182c15d060a 0x259e0058a6c916f) (w 0x48c45b81ab18f2 0x22de0ae80d106e6 0x9c6138837b07e9 0x101412c806d11f5)) (q (w 0x259c7e787b5130e 0x182c6748437070a 0x57406887bb1322 0x177443d88730a3e) (w 0x9c4423800b1102 0xdbc150868b0bbe 0x23f21fac8b7058a 0x1b412c89410016))) (q (q (w 0xc1c1fa825704a2 0x57406888b70576 0x3f043d1901e87eb 0x6ac19788a900b2) (w 0x2b6418587ed0012 0xdb44418305119e 0xfd410588470016 0x311c2938a4480b3)) (q (w 0x82c1068b990372 0x1641ba8982916f 0x57418288b703fe 0x9c409d405987ea) (w 0x92c1228d4f1a9a 0xc14068805900da 0xc2a02cc3f502ba 0xfd402c824d06da)))) (q (q (q (w 0x12c44f44059860a 0x147c3dd8a810f4e 0x311c30f424b878e 0x92c44082c51732) (w 0x3442ef8a1910e6 0x93602c830502ba 0x389445b89ed0011 0xf42138c30502ba)) (q (w 0x92c43981b919ae 0x164182815d01a2 0x9c4440852b090a 0x37d442a887b049a) (w 0xa74004424d82ba 0x5742ee820d13da 0x9c4005824c84e3 0x9c667e8dbe849b))) (q (q (w 0x57464b830b0356 0xfd6182805906ee 0x22de4a0836d049d 0x9400f830b0576) (w 0x934182815d07ea 0x9360058a78803f 0x200c6278b0b10bd 0xde44428e011a9e)) (q (w 0x1d3c126837b1282 0x147c3038797134a 0x21cc2948e3510f6 0xaec1508881003e) (w 0x2e6466586210616 0x127409f43f5860a 0x4440c0413f97a2 0x21409d83791a8a))))) (q (q (q (q (w 0x19a40ef824f00da 0x34409f83f50cd6 0x16400f820b02ba 0x2c3f9413f860a) (w 0x4fc6ff83770452 0x7c105815d01a2 0x205a09fc3050616 0x57400f80d1010a)) (q (w 0x17b435e43f58016 0x64c1c18171110a 0x50c42f82eb1006 0x23ec6df887b0246) (w 0x34412985dd06e6 0x7c1058059060a 0x4fc0d5815d060e 0x8a4138401f87ea))) (q (q (w 0x6ac02c8305003e 0xddc138401f827e 0x16409f81ab003e 0xc7c416401f860a) (w 0x4e441c40599076 0x10545ac413f90be 0x208449e82fa82bb 0x8bc3428a5a84e3)) (q (w 0xfd61c68d7e860b 0xed22f6c2af1511 0x2bba342c33f1466 0x6ac4b647979222) (w 0x64c1408c79031e 0x22401c37506ee 0x205e345804f1f32 0x2c1058f9b04ad)))) (q (q (q (w 0xc3c068868b0f96 0xc2c161881704b2 0x2ff43ec48818356 0x2c4c4d2832f0c0e) (w 0x1f4c3e8851f049a 0x9c14d87c312ea 0x77c4408009118e 0xb0c3eb881704b2)) (q (w 0xc2c5cc830f0542 0x9e0d587cb0016 0x9c18988130f95 0x4a478140279006) (w 0xf942be429b95de 0x19e423786328f87 0x18ce45487ad0f5e 0xd9a01ac0350135))) (q (q (w 0x5cc07380791436 0x1a2435886c514da 0xd9a3e5c3a10016 0x3b847d4480382da) (w 0x286c4018a6d0e3a 0xe8400586890d62 0x57610f815c9007 0x205e1d0800b0f69)) (q (w 0x3843e581890085 0x2c34486c502e2 0x7341d341898742 0x10123e5c3a10016) (w 0x2206003814915ca 0x226a47dcf691e81 0x74c461489b863a 0x23f610685dd04a6)))))))) (q (q (q (q (q (q (w 0x25608e80950235 0x261a4b6cded0135 0x1b4068837b0f62 0x25d61628cdb1c8e) (w 0x15f41de83e50f1d 0x1e3e15d82c51ca6 0xaec54f8eeb1a19 0x26162ee8d3e9307)) (q (w 0x3f824d4c51f17b5 0x391c55b49b38016 0x9c219801e9397 0xa741108c4b050a) (w 0x12ec6e882bb1f32 0x1f9a013c3030d16 0x25c6432885112e2 0x33da4eec9b3101d))) (q (q (w 0x1ec467b49e98016 0x27a43e2837b1403 0x9c40782c501a2 0x28361bd87b0804f) (w 0x2b324bdc97b10c9 0x11c433547458e8a 0x29b2230ce0108c2 0x13b409180d10f62)) (q (w 0xb1416182bb08c2 0x12ec07a80fd0e8a 0x259a517c0270606 0x13b40918a2f0f8a) (w 0xb0c162874508c2 0x3d407e80d10576 0x118601383030976 0x13bc4ed85930d0d)))) (q (q (q (w 0x1a0c566459389da 0x2e522c9c36f0b26 0x1a34230859306de 0x3d418182c3058a) (w 0xdbe25d802701fa 0x21ac428824b10cd 0x230c34685df10ca 0x34400589b3101e)) (q (w 0x3f41818dd1060e 0x9e16280270976 0x214442c897d149d 0x1ec41bc878910d6) (w 0x1f141b782c506f6 0x12ec01380fd058a 0x92e0c68fc0804f 0x1f4c3eb89a90fa1))) (q (q (w 0x2c14b813b00e2 0x17142fe413b93b2 0x203a0f3c1e713f6 0x18840f382850276) (w 0x64c2ba8bb10cd2 0xaec16282a10496 0x4ee181830701a2 0x33920f3c20b1305)) (q (w 0xb14295813b0bae 0x3074270413b860e 0x16e45df852907fe 0xb1409d8211138e) (w 0x40209dc303004e 0x2772125cba9175e 0xc1c0f388011396 0xc0c162813b004e))))) (q (q (q (q (w 0x1dcc64f413b8576 0x79e005884110d2 0x8a40c982831a81 0x203a14bc2bb0276) (w 0xc1c15d8975116e 0x1fcc14b880e86df 0x82c005830701a2 0x9e1b7880f004e)) (q (w 0xa5e43d8cad10bd 0x4ec01380d11401 0x1186252855086df 0x3ad435d8ea31081) (w 0xdbc1bd88690016 0x9e09d802701a2 0x4ee75a895f1d29 0x50e0a581430f11))) (q (q (w 0x1fc41b7c2691e6d 0x214a2c9c7ed0fd6 0xdbe42b885506de 0x846345821116c5) (w 0x16e61a185751ca5 0x16e40c9822916cd 0x2ae23a2c2c50576 0x9cc1d989f90372)) (q (w 0x9c15d82c50416 0xaec72f830e8f8b 0x38f47af47d3804e 0xb143e983010faf) (w 0x1e340f347d3804e 0x9a400587f39326 0x20c14b48018106 0x14643c488011f9e)))) (q (q (q (w 0x2d8400d8592852f 0x203c005829706de 0x1a243c288410d8a 0x9c00585531152) (w 0xddc15d82c51ca6 0x70c729853d0422 0xc15d82c50602 0x1f143e98381031a)) (q (w 0xe9c42042978e8a 0xc4c1b7c8a90e22 0xa5c187833f09d6 0x394a14bc0270e8a) (w 0x1f5c18744eb8a7a 0xb140c983430b72 0x21422c9c0270576 0x16e628c8cf701b6))) (q (q (w 0x292a3a2c7e71646 0xaec34581930502 0x6c3a2880e8577 0xb141b683790576) (w 0xaee1bd8d7f06ee 0xaea3a2c20d0e71 0xaee1bb837b0b26 0x1b8a3e2c3751021)) (q (w 0x1ac0f4803500da 0x24940c083bb1c46 0x18ec1bc84d10202 0x394c5e786690936) (w 0x31dc0c781d903a6 0x65456c8685101e 0x1f1400d830d01a2 0xcfc15d8d8106ee)))))) (q (q (q (q (w 0x35fc5ee47d386f6 0xddc3e987c506f6 0x3f5c15d830d0616 0x1a2c5bc80988577) (w 0x6ac19d8d4e8fa7 0xafc530433b8502 0x200634589d28faf 0x17e235ac6b51195)) (q (w 0x35fc46548539d86 0x17e43df886890ab 0x1ff403684d7126e 0xe2c11789d310de) (w 0x20cc13d868b071a 0x3fe46bf48578576 0x13946248c46916f 0x1a2c3b385f10a4e))) (q (q (w 0x14dc59687688ecf 0x1f9a4afc86512f6 0x21d40f488cf1486 0x21ac294895f0b3e) (w 0x214409483c70ece 0x1ff4419868b0a32 0x21947bb8195070e 0xb7c18680d11c76)) (q (w 0xaec19d8193066a 0x320c6ab476790ae 0x11f459148758d16 0x1d9c42c88751afe) (w 0xbac43787fd1c76 0xe241c382df1eee 0xcec0c983351066 0x29c23b3c8570576)))) (q (q (w 0x2b6c6bf487581a2 0xbac0c081111196 0x2bcc49b8389070e 0x215c19d81930f9e) (w 0x12c456d495f81a2 0x29b41e38d7f07c2 0x21400488ed10a2 0x243c1b481e904a6)) (q (w 0x2194094878b0d7a 0x35343fe87e705d6 0x5f40bf83891f32 0x20cc345895f050e) (w 0xcec0c983350576 0x1f0c0d110ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1572993),(13,14966702233),(15,1080966727188471920),(19,1121499123834839191),(26,64080595503883872638189708),(27,65289410679062857111486612),(28,4888650044064419849602861156663430),(29,1117014766332076160),(33,38689574096640875436392466),(37,9187519004481060266153),(39,1071953480082833547),(41,601710798259604159010306146443),(43,8707921672963121168558),(44,9150449853946866901047),(45,58034933280043013631991944),(48,86747216783386328040857614),(52,544755278406032920444406988938),(59,222654258888719),(64,1116998272919207993),(69,9335174024610325127337),(70,9335146994218279608473),(73,8929093428670369226921),(74,65288783350142316842197135),(76,133605495619799),(78,1080990361923018823),(80,95118494408840),(86,34457448275268036261675048),(87,534854176828936409132123234440),(89,8191340772507713200275),(97,252231818856939545),(98,95666102001689),(100,65288783476248604570755222),(101,55616823422429918951276689),(106,71939019191277631579668631),(110,1080995317913796655),(119,25993897478173524536410118),(129,9187577560622870315190),(132,8929264569304701395113),(134,481935743770812442),(139,55616380669045303061651592),(146,1117012566838542363),(157,40686628233238),(158,31131869222130632009891854),(159,1080983769819512859),(161,1135009920837574749),(162,8966104026352293486731),(163,8080516178031825715357),(166,67103500542408130997485714),(168,119859250954395),(169,571983612963129092403693576218),(172,508942495779250218),(173,8707854107422428995739),(174,33853944816850376856051752),(176,76473745663680668939722921),(177,792719855811936392),(179,14832279698),(180,604188189753717388217981264050),(183,129667846083137943130816526),(187,166577756618766),(193,833266548458487961),(196,3947895998188907462682),(197,222104838832168),(204,216198623455821841),(205,13208413748962376736809),(206,21436154476305854987908401283939860562),(221,1040455773166362759),(229,1288149352678916118),(243,111230473644551600002105391),(251,981890284098125976),(252,17531121683048928624328710),(253,94911671576630320557309996),(258,119859250946183),(264,76171182131347190804078731),(266,1076485117055426698),(272,98967926169768),(278,8781492448434943303819),(280,130302598029450),(289,8228076619823022727337),(291,1121528812057993369),(292,58829979476015),(293,9187455941986816770182),(294,3408064),(305,131954348728473),(307,10552375363259330912270),(310,73450471757835527735664806),(312,11438098323972840374294),(313,67404514350054094482522262),(326,12081045672),(331,76171514118675878886400139),(333,265739867751890958),(334,8781474434036232544391),(348,130845172359183),(349,122608500039863),(359,1089987120515678387),(360,15772401710),(363,15503966254),(365,15385107005820423782420),(368,116560246309013),(372,576522879072682001),(386,15906717917),(388,75264524651099022461124785),(404,8892402600856377434251),(408,8966117539901095993546),(409,36270136028414079079350296),(413,1004408832058056873),(414,1032515441575166157706720682010),(428,1116998273120780440),(429,235851351547951),(437,1085473625149415592),(439,12885950520),(460,138551351525532),(461,16175186093),(465,9187564047075007725737),(466,1121523315976298665),(470,8670811988390934077609),(473,1004398935782244491),(476,216059672625224),(488,8781690634858845749382),(490,131407344902371),(496,8228117152219601838231),(499,977373488317800582),(503,3357685765020355543046),(506,136352395272321),(510,2353044271366085089298874074783786),(514,8634076146023963771018),(518,1630361895557636173),(521,11437499272096353927190),(524,1085498365838975152),(525,1071953479747092526),(526,136905573990581),(527,71939720181063231424790694),(531,75264635318068610969821394),(534,8855473083357954695207),(538,104581381609606656260014171),(540,27506272503542194532073478),(545,1288079524898250777),(546,9664061455),(547,75264635367608206870896850),(558,599232500440088166436014022856),(559,8966135553199758000274),(560,71939609680768615469858967),(561,599232500440088165882096926854),(569,1121528812863496361),(571,9187482952041386860713),(573,1040455773703315625),(574,8965694149300729634845),(575,995394484165582994),(577,114852565094406983399596124),(581,616563963369134864528970277043),(590,14564253847),(595,8597218688323234226386),(599,74961592138866218083991577),(605,842273747645841542),(608,1425423),(610,1441220608355999797),(612,119311441690777),(614,139101174333608),(619,157234122432526),(622,614090803558139192279955792038),(624,1121528813870317752),(625,9335174031210683580598),(629,623997044361367257211548893351),(636,8781708621217057087630),(638,74962256293718159898509478),(639,15052962048396000591900),(640,616566985314505794458559389841),(643,121510733349021),(645,8191322754810601742471),(646,157242377297934),(647,1121515068766822581),(648,31435871780660690543067206),(649,138553297944732),(650,8966117539351138853014),(669,616566985831226315848868618414),(673,1058442681200550027),(687,869295894897623197),(688,74962256293718160435437736),(690,36271648864101102483046444),(703,5111781311226268831380319266767016),(704,74962256325246109491724454),(706,1040432130579177622),(707,8929061902373466005673),(713,9298280512273448853676),(716,1094475326778867880),(720,9187564047073665360045),(721,8966176092743834116266),(725,3506368),(727,19194560534),(728,9335151511563212128460),(729,8523413698179507732623),(730,60486364449180741304786930597185814571),(732,1004423122017181721),(737,576524531696025650),(743,9335174027361318961352),(758,4722884429266077171738),(760,16309174453),(761,1058470172212715693),(781,34456525915544701768949770),(790,8486331036855090684078),(791,8781690607368437637255),(793,112434824153659314663161908),(794,576517380843626538),(795,921139219441970303187357696050),(802,16308936787),(804,9335169527061703000269),(805,8670987650769452613770),(810,75264192524140601371189414),(813,8966158069546815512711),(814,65890405186610261322448925),(822,1121523865061097589),(826,86447531024242070625108015),(827,316950433269073898224441057306),(830,8781708621766947348622),(831,869297544232173721),(834,9298280515572252205216),(836,3539072),(845,213856219643910),(846,13651153631026661179442),(847,216055242899462),(848,218254266155014),(849,213308745809960),(850,222652312666118),(851,224851335921670),(852,224853617901608),(853,3449143),(854,3481969),(855,1292559484488826894),(856,3547451),(857,38690238422652148918214738),(858,70374851567630),(859,157236001693743),(860,8486322008206566809616),(861,3383583),(865,8590147598),(866,3547423),(867,216057524879400),(868,218256548134952),(869,220455571390504),(870,3187043),(871,3186983),(872,1139547611231617208),(873,3186987),(875,218258695880776),(876,32038452888361113923944458),(878,4722659243236857823246),(881,211692274780913678),(883,3547439),(885,3186995),(888,36272091640008663909163026),(889,3318099),(890,7583834159),(891,2434173912501107104681488659439663),(892,10552406893410900901947),(893,616559429491433382307091914888),(895,3547447),(896,1121529913448865973),(897,157244792987695),(898,3947868971642804027406),(902,8892199938872944361518),(903,1441220604597829680),(906,1121529912375287977),(907,4169256925423617753102),(908,129361814882706616601763866),(909,3547457),(910,576491542320398358),(911,4206317070399232901192),(912,69520318997290987234385962),(913,73450729886136376067539078),(914,70730204065627242857185294),(915,224306009833544),(917,616567288062577631766661939368),(918,576520133112717354),(919,3514703),(920,3187027),(922,34456525915544701768908806),(924,1062978719843737770),(925,2351296),(926,3449175),(928,3514711),(930,1062978719843836079),(931,8892402629997260972201),(932,16712007861),(933,4243142982560129671197),(935,3514715),(937,3431499767861029175324),(938,4722848400468722704410),(939,4722776358269995270214),(940,8191340772507713495179),(941,132506654736553),(942,71939572589096243238879400),(944,1121523864994062489),(945,72544035498877165318299690),(946,576517933821083686),(947,1062972120559444143),(953,138554573144173),(954,2973999),(955,8228225255655572308142),(956,68727262290027),(957,508942495779250202),(960,37480832969660159670714408),(961,596759038619039029267589882026),(963,8929174493463661822102),(964,138553096110173),(965,157234122432534),(967,5111783786803820587637561634480296),(968,42041886288400677170076260665316991146),(969,287236849716500806075570077743),(970,9335110967619747274927),(971,157783878418461),(974,9187519005030346064039),(976,576527276448301081),(978,12482994203),(979,3449191),(980,1558304301049856059),(981,1053912687723634714),(983,70377133670492),(984,16913399937),(986,8590467120),(987,108207753258106314390429734),(988,576509136654090295),(989,3440768),(990,3473536),(991,28723617905),(992,896373164769245056595105497114),(993,1080992019110371496),(994,7121285486199264608423),(995,157233854144537),(997,175926222921769),(1001,133605629862103),(1003,1094475326912929942),(1005,138548129792113),(1006,1116992773347090489),(1007,891425033308082321392344514600),(1009,117657945169943),(1017,2810220604970916169242509564654204608055730190),(1021,59822521210098784730594229708680224808),(1024,122607291965582),(1025,160950038792278780000107315206),(1029,2629919),(1030,9335146978823103701131),(1032,824257699600760999),(1033,12885434424),(1035,532528),(1038,117659959230487),(1047,16175054894),(1063,981902378725490711),(1065,596759038545220528325115895981),(1066,28724658424),(1067,1004408832058056877),(1069,72846562317888475121402025),(1070,576496490122526745),(1082,10134487057),(1088,8634076146022420430995),(1091,1058470171944280203),(1092,11806956639301940420673),(1093,8539496120686536751460355525763110),(1094,1094495120471548102),(1095,95667176218673),(1096,1040437629077037231),(1097,2941231),(1098,136354877808745),(1099,8781492448434473517195),(1100,157236270161942),(1101,4722659247085215490062),(1102,3449209),(1103,3088705),(1104,1094503917571219657),(1105,1121515066753458342),(1106,13872496542763753201752),(1107,1035947773545725979),(1108,3383424),(1109,563016481593032760),(1110,3099395317540793450536),(1111,3481959),(1112,4722884455657577693222),(1113,824256599686439062),(1114,100617260703894),(1115,9150670550677492965505),(1116,544999334170386520),(1117,71031291808897980798419078),(1118,824256598411051073),(1119,74962256325246109491986630),(1120,8707854111270720045196),(1121,1058448728514674830),(1122,11142297321521979711530),(1123,828762948495417479),(1124,1441214007528063023),(1125,3506304),(1126,2351232),(1127,828762948696744074),(1128,55617339787114704177422384),(1129,108205613165563492789141574),(1130,8966135548799832473751),(1131,157236270161934),(1132,11142315338119512449038),(1133,1094477525801844870),(1134,282266651374322594358569009170),(1135,11437526296992653131814),(1136,9335052420824926757018),(1137,1094498968963309715),(1138,106115422888111),(1139,8892402629997260824749),(1140,1062978716488294539),(1141,216198623455821838),(1143,6125552635188981368508883293814790),(1144,8929066404873044705419),(1145,88521223381056),(1146,27381342292),(1147,1044962122311065775),(1148,1121523864993988761),(1149,139104396075177),(1150,1058448728514699406),(1151,106115288629401),(1152,1711489362825191531),(1153,4722911480553876947000),(1154,1085473625350676640),(1155,4722929492202868973616),(1156,120407060603014),(1157,9187573055923462799541),(1158,8486488680434569994374),(1159,3416379),(1160,2580767),(1161,10537107514),(1162,101716906614955),(1163,102814874558598),(1164,4612194984015327617050),(1165,76169447916704787734986908),(1166,8781690611216795689130),(1167,3481903),(1168,13356005721448725102683),(1169,1085463729074946190),(1170,117657945956491),(1171,1292580925569687590),(1172,28110587807869520008265734),(1173,4722830383870988599310),(1174,4722830383871055749134),(1175,8781442908839042203787),(1176,1040432131183337622),(1177,139103053766856),(1178,3416445),(1179,3514655),(1180,1121530462063755417),(1181,9187573042176412975271),(1182,136352328237113),(1183,869293696008708268),(1184,106114953126063),(1185,1139547609419407541),(1186,213310893555784),(1187,842269349062525062),(1188,842267148361449518),(1189,8781708627814328426662),(1190,4722929499351238410332),(1191,4243016879570600378390),(1192,1139547611231699122),(1193,1094504467595583658),(1194,4722659243236857790478),(1195,3416411),(1196,136905372786864),(1197,101166680899713),(1198,73450914551757489952866442),(1200,69521204589670402100715667),(1201,16644964481),(1202,886437914690078155915361919023),(1204,235859874373679),(1205,139101174399144),(1206,70426422931092962672738438),(1207,599233709660938544266187636774),(1208,1035945572240654350),(1209,75264524673638463222415529),(1211,1040432130981970062),(1212,13208413754460270542886),(1213,128658296430691),(1214,14631010331),(1215,11806492734451232350225),(1216,1121528812863299737),(1218,1058470170803527855),(1219,8590114830),(1220,842274297670213779),(1221,1085498366644265136),(1222,130857655943341),(1223,1414189110826229786),(1224,3449203),(1225,1072111387911986405949902807054),(1226,8486484158686758821927),(1227,986406530055766216),(1228,128654537875499),(1229,4722659249284373151770),(1230,4722659249284775821338),(1231,37480832969659609914900520),(1232,1918659564040838266886),(1233,32340684347767820887670790),(1234,3416435),(1235,11142315338119445266446),(1236,4722888963655520280626),(1237,9150639008432972570679),(1238,824250001340702771),(1239,71939720181062681064751242),(1240,8120705080),(1242,138550948733084),(1243,9150639005139001606187),(1244,13208332681418425950255),(1245,3121467),(1246,67405547493827958780666004),(1247,1071985919098314891),(1248,8120705049),(1249,1966097),(1250,1071985919098216587),(1251,1139543212648317098),(1252,8781438404137957015686),(1254,8191345281055680061587),(1255,3481963),(1256,139104060407989),(1257,130853629173902),(1258,1414193508872806426),(1259,3416427),(1260,139104932995265),(1262,12886327447),(1263,8006792252681929171110),(1264,70372704010282),(1265,614091105973948924137363071015),(1266,136905372786737),(1267,34457559077345613054541842),(1268,12885286934),(1269,7416487435123968778406),(1270,842273747041968275),(1271,1711436585461702748),(1272,1085496717980688557),(1273,1094495120404332698),(1274,1094495120403939478),(1275,8560262138234951508135),(1278,119311240364231),(1279,1116998273120706712),(1281,9298280542513307254996),(1282,5050924178590775604089392517693582),(1283,8634112159971199967296),(1284,9187577558973267247304),(1285,1121528814339891369),(1286,131954348875905),(1287,1914056233065988110),(1288,95666102296635),(1289,8486326530506415587462),(1290,106115221422129),(1291,106115020226720),(1292,16040878255),(1293,17833685210871661313736710),(1294,138555110105300),(1295,16645005533),(1296,1121496924475957398),(1297,131956026245210),(1298,1094477526070509718),(1299,136905573728361),(1300,1094477526070542490),(1301,9335137998015013798062),(1302,106115221528736),(1304,1121530462131003561),(1306,9335110969269954388122),(1307,133605831188693),(1308,8966135555399117086874),(1309,1121530462063894697),(1310,136905573990569),(1311,999917328870744214),(1312,999919527894032538),(1314,1094498968359362743),(1315,828762948898070675),(1316,70730204047610645324718139),(1318,32438948700174),(1320,76473745663672971351752855),(1321,157783878352922),(1322,8634076146574324023500),(1324,175930249584696),(1326,7505387856700126030729720984199195),(1327,13356005721448725102666),(1329,1004420377198420115),(1330,12765664862997775466522),(1331,8590319642),(1332,626468692609219500911581560987),(1333,1099011914909311159),(1334,8590147606),(1335,139104932790453),(1336,8590114833),(1337,61057026490673648194666635),(1338,8966176068551893532811),(1339,1085494518957400233),(1340,3408000),(1341,869297544769167520),(1343,9597616150),(1344,576517383058546710),(1345,70374851567638),(1347,100616656593031),(1349,999917878962176135),(1350,1950088878576943126),(1351,8486502191785355919560),(1352,623996742240588306150480822446),(1353,8486331036855090659496),(1354,157236001693722),(1355,963872585308897408),(1356,4612231011162810408985),(1357,13208413754460270772294),(1358,824256049930616982),(1359,1085468127255675049),(1360,116010826260627),(1361,15772475614),(1362,9187550532427432263849),(1363,1121529913046130869),(1364,1396163716999209010),(1365,8781695141208057888968),(1368,1139547611231781084),(1369,132507124990121),(1370,132506923163821),(1372,623997044361407791257462669479),(1373,9150638968851158327395),(1374,8670969634721743126733),(1375,307042983687456023622700843014),(1376,9298276039463033012434),(1377,16175161566),(1379,8781713157805590659276),(1380,70372704010266),(1381,8892389088408227872910),(1382,9187577548526832779416),(1383,1139544311555612853),(1384,98417969029258),(1386,7416487435122425118868),(1387,19193348113),(1389,1121530462130938039),(1391,8389140528),(1392,596752388752150814567853006993),(1395,8590467128),(1396,1139543212849266856),(1397,13208337187767973240879),(1398,76473524208164645364777099),(1399,172627285393437),(1400,1540287703315832914),(1401,19193315345),(1402,1288079527045947421),(1403,133605830647955),(1404,133605831123122),(1406,16175128798),(1407,1135039612953878729),(1408,2973824),(1409,1292583126337929242),(1410,1842129483595890698),(1411,623994323983066653078063677499),(1413,1558314197728321565),(1415,1121528811319795872),(1417,70373106712624),(1418,186368428949510),(1419,1032515441575166157706788298778),(1421,13355960682153648021546),(1422,8855301948225745158288),(1423,136901614207129),(1424,8966104026351018393747),(1425,1135043461781340316),(1426,70372435378201),(1428,136902151184556),(1429,616567590478459443214514765992),(1432,1878051077896093722),(1433,8781442908838840983698),(1434,1666466560019808338),(1435,75264524673637914204618926),(1436,198463056855046),(1438,8590147601),(1440,10552406893410900205585),(1443,8892402629447505019053),(1444,114857140314786375599358009),(1445,8855274888140710928435),(1446,71937986182618902122774670),(1447,999917328870269063),(1449,132507124990125),(1450,132506923311277),(1452,33853944816841031007174696),(1453,1085494518957662409),(1454,9187550532427432255689),(1455,1085498367650832529),(1456,157236001628185),(1457,9298240007917839073450),(1458,1139544311555875029),(1459,132506117865645),(1460,111829881506892948957519927),(1461,1378133375638200343),(1462,1085496717980950733),(1464,1085473625417654417),(1465,1085473625417687185),(1466,999917324843294791),(1467,8929296117045168758982),(1468,15973703895),(1469,842270998598467723),(1470,8670960626972128403595),(1471,1121502421430018193),(1472,981886983817609243),(1473,1071983720075436198),(1474,1540279456910983183),(1476,8929066404872709161106),(1478,63475173277808086433841299),(1479,1540347076943732806),(1480,1080966175620202523),(1481,1666466566462398514),(1482,599233709365912283561411625098),(1483,599233709365916789913845137612),(1484,1094477526137757862),(1485,8633913996085943459883),(1486,1139544862318362829),(1487,1094498968694833299),(1488,130853629173926),(1489,132506923630797),(1490,1540294300318351379),(1491,9187564047073665220781),(1492,136903762043084),(1494,8781695141208057913558),(1495,136903761952921),(1496,1121528812863414441),(1497,9298280542513911234761),(1498,12416549032),(1499,1139541013624946888),(1500,1121523865061171353),(1501,616563963221529386191005606041),(1504,576524531696156754),(1506,842273746773524627),(1507,98414881103898),(1508,1121529912375042229),(1510,138554908754132),(1511,1121523865061089449),(1514,65288783422205408773849233),(1516,869295894494945425),(1518,11678179456),(1519,1094498968694874259),(1520,9335174031210750632136),(1522,1067475172176052429),(1523,9335174031209609765079),(1524,53199119357155448965939336),(1525,1121529911972421813),(1528,15906316456),(1530,73450729886136926427529384),(1531,819738705199775883),(1537,9335174029561080512725),(1538,9187564044322335940742),(1539,15717769847113483013971978),(1540,119857237680263),(1542,1842034374364004401),(1543,157236001693710),(1544,34456489031063754745643026),(1546,65289927079803932852248712),(1548,1121529913046376658),(1549,1121529913046393045),(1551,102266796662930),(1552,5111711971772808855189187672096916),(1553,1085497268072095913),(1554,1094477525197996179),(1555,13355924648406880313355),(1556,74962256325246109492125894),(1557,1121523315305160857),(1558,12618090910408166268950),(1559,216198623187353617),(1561,139104396099757),(1562,73148203427459771806474379),(1564,9003105606937009897652),(1567,837769592356388891),(1570,931005870027791523546487750760),(1573,8781474434036165386382),(1574,1058448728716075162),(1575,8634076146574324023435),(1576,224854087524358),(1577,977399328853729337),(1579,1747432393037717551),(1580,222657211752454),(1581,1441222253865246745),(1582,1819489987075645487),(1583,102816485294234),(1584,133605831155925),(1586,1094503917571219669),(1587,475424591429361582716973351048),(1589,8781695141208057569449),(1590,9187573055923462537397),(1591,1089973376754573478),(1592,1049465169229701254),(1593,1121529913046163637),(1594,1040428282691272873),(1595,106115422847144),(1596,12953542824),(1598,157236269916174),(1599,136903762042904),(1600,128105386942614),(1602,9335052420824927109274),(1603,1071953480082612263),(1604,1896072624640639014),(1605,828762947891232815),(1606,128108541304966),(1607,13356577678601401155658),(1608,8191340776356541169818),(1609,1135012671227568284),(1611,98416425255046),(1612,8966135548799832473746),(1613,14020102025498824892461),(1614,8486502191235264069766),(1616,1179761),(1617,1094498968963571890),(1618,1094498968963571893),(1619,73450582456316567458594962),(1620,562985691509047338),(1621,1040432681274695830),(1623,128646820257835),(1624,128655343083563),(1625,73147133372170714242826386),(1626,1135039063399309484),(1627,1040449725651321031),(1628,35063092001903540909523014),(1629,31131758528153741401669642),(1631,111829918476942290041921591),(1633,576487143736950822),(1634,11437499272096421175334),(1636,1360113478899384337),(1637,16443654365),(1638,71032730830600308289519770),(1639,138554573168844),(1640,1071983720074961031),(1641,93696215596106098189680687),(1646,130873009199293903900368938),(1647,126456051392551),(1648,134154512908402),(1649,71939794188743396533059756),(1653,9335174031210079281335),(1656,139100771745960),(1657,1071985919098724522),(1658,76473450493254742402875596),(1659,8590319638),(1662,16443080872),(1665,70729023428980979499384970),(1667,794833676403340975669575827482),(1668,824256600088977543),(1669,76171477315281164759933111),(1670,1085464278964977830),(1671,132506721845423),(1672,102816283992218),(1673,1116998273120755879),(1674,8966189605742276296870),(1675,8966189605742343676070),(1676,1071958427885191337),(1677,626472924366146531820909822121),(1678,139104597278893),(1679,71937949244090909535092874),(1680,139104395583661),(1681,1139539913509036205),(1683,1099011915781652655),(1684,833266548525547670),(1685,1139543212648366256),(1686,1053944575976423471),(1687,73450730043779953600913542),(1688,183631797108750),(1689,968374537145409671),(1690,8670987648018593210506),(1691,1058473471284658342),(1692,16175194339),(1693,8486321992267675230262),(1696,1966224),(1697,8781708627814932406441),(1700,8781442908838773792903),(1701,6494042137350181625991),(1702,1040432681274704047),(1703,8228076619823022727334),(1705,1085496717980590253),(1706,1080992019110371495),(1707,9187577558973266985127),(1709,1067475718978773158),(1711,8781704123665549222057),(1712,13577348635934797389872),(1715,1121528814205739184),(1718,1121528814339752105),(1719,8228225256203448934566),(1720,1558304301117038618),(1722,13355929156955920621615),(1725,16175055023),(1727,16913465473),(1728,1121502422369714342),(1729,1121523865061171383),(1731,136349643120727),(1732,869295344739156113),(1733,4908912643605091443856000754811030),(1734,134704335896755),(1735,136353804386393),(1737,3948013091778749390862),(1738,8929061902373466046630),(1739,15772401839),(1742,1071984816164249742),(1743,9187577554022981533865),(1744,1044952773643403353),(1745,1040430481714544807),(1746,8634098642579275219111),(1747,15503966383),(1749,70374851321870),(1750,106114214731921),(1751,175930249584688),(1752,68727597858924),(1753,9298276039463032750258),(1754,73146875099735434166681735),(1755,13208386729564038815782),(1756,15906275496),(1757,1085498364161032360),(1758,71939831077705953421156518),(1759,75264635363083714307678375),(1760,76473229078276062605328557),(1761,1071953480081793039),(1762,101167352160406),(1763,8486502191231237406803),(1764,599232499111769452597506064552),(1766,576510784042360857),(1767,132506990280879),(1768,101167351849095),(1769,788225054022451334),(1773,73448995856160250357997706),(1774,1121523862846480534),(1775,76171182144862937689718954),(1776,106113677893745),(1777,9150639029324163661929),(1778,1630361895557619754),(1779,1139543212849234093),(1780,981870491076845706),(1782,128103306305670),(1783,1094495120471548039),(1784,968375087236792473),(1785,132506990764208),(1786,118209782145162),(1788,1085498365570318505),(1789,132506990280809),(1791,842273747646120104),(1792,1135041812513841332),(1793,9298249016208954138736),(1794,869297544702058663),(1795,9150404784419448447030),(1797,108203325485551235583762502),(1798,113643749955257346237980728),(1799,102266997989527),(1800,1099011914909573335),(1801,8228072111824878878862),(1803,1932092074401251350),(1805,128105185681579),(1806,6899906535768945041562),(1807,8670811983992216232071),(1811,6899911046515666509959),(1815,8781492450084345192587),(1819,76171182144862937689759914),(1820,968375087236792467),(1821,1040432681274720431),(1823,68727597850716),(1825,1085498367650832553),(1826,76171514204269011489185972),(1829,1085498367583723689),(1830,8671010152272834715817),(1831,71939166783244619765596315),(1832,869295894763380881),(1834,9298280542513239957673),(1835,62476251402708055010567876863376916520),(1836,1121530463204679849),(1837,11437499272096421175318),(1841,70373710807054),(1843,824254950418882710),(1844,12416549031),(1846,1121514516997619865),(1847,828762948898177171),(1848,119857236893723),(1849,1288149350664855566),(1851,16980123816),(1852,70730203930465924903460878),(1854,1139547611231748280),(1855,8486484121854260568154),(1856,14630608971),(1859,75264635376620353927921863),(1860,3357573160184586780689),(1861,9150620988537844391975),(1862,131957099831405),(1863,3431472739662302363654),(1864,1094502817254269082),(1865,28455182449),(1866,183623408468015),(1867,108203104088588605979025455),(1868,1396163716999208998),(1869,1288061932712206361),(1870,8781447412438468468878),(1872,1441222257086570543),(1874,1441222253865263129),(1875,11437247068317056942099),(1877,118207768879242),(1878,1121523315305357481),(1880,26391433494550),(1881,626472924476808980763803721880),(1882,19193520150),(1884,10200997911),(1885,122610243788823),(1886,109412398870107956040917039),(1887,837769598330101899),(1888,8855491099955487432747),(1890,8781442908838773768327),(1891,157233317101585),(1894,297140974715081595626671513649),(1896,1040432681274515591),(1897,6863017558368784269427),(1898,614090803816416128956676489358),(1900,1094498966614499475),(1901,1914089222441812010),(1902,157244793782286),(1903,70372703944730),(1904,213858971246598),(1905,1121530463808970936),(1906,1085498367852257456),(1907,10134487054),(1908,563012083009732650),(1913,72846562317888475188551850),(1914,70374851567666),(1916,106114617417881),(1917,1071953480082833423),(1918,4827792911429812183138106617438374),(1919,8965959893569615552647),(1923,24764194929),(1924,1121529912375124149),(1925,213858702778378),(1926,139100301885597),(1929,66524816007216),(1931,21543215118),(1934,1121523864255791257),(1935,8929246551057766998185),(1936,576523978181894170),(1937,97315369525304),(1938,13872496542763753201720),(1939,1418666321905950745),(1940,157233853874183),(1941,68727060570159),(1942,891425031574052344718489354278),(1943,1085498366912831664),(1944,172629432950834),(1945,69521204589670402100478086),(1946,767614100285683728870908674075),(1949,69521425950599285541626006),(1950,9298276039463033053394),(1951,576519580135342127),(1952,139104396075184),(1953,9335174031210683621558),(1954,106115288719532),(1955,11142099159290017587238),(1956,950361788171845811),(1957,4206317070396749398031),(1958,166029410254886),(1959,70370489188366),(1960,1089998668676251814),(1961,73451025250240728497700998),(1962,1071985917487882413),(1963,1414189110826254383),(1965,777460801234050365134383431720),(1966,4612203994514123972650),(1967,623997044361407791257462661287),(1969,71939831077705953421156391),(1970,824242854582894726),(1971,626472924366146514227314466984),(1974,139104396075057),(1975,1121523314298642585),(1976,576519582752784426),(1977,1010267275345448851108805279782),(1978,7261399777570449922909246547361830),(1979,12282405030),(1981,8892402629994106716329),(1982,70374851567663),(1983,157236270161967),(1984,2398310943704054120463),(1986,69823841904471627846181014),(1987,176477723648047),(1991,134702188167317),(1992,576496489585623057),(1994,238052857880624),(1995,70373106638865),(1998,1094507216642916530),(2000,8781492448434943303822),(2003,13208332681419566800943),(2005,166029477404714),(2006,130853494702126),(2007,9187451442788792991913),(2008,136905372786861),(2009,869295894427836561),(2010,8781442908838840901771),(2011,9335174016363987919017),(2012,85770497384462),(2013,1139547609419391129),(2015,8966135552650069295255),(2016,16980074664),(2017,6899906536868456636566),(2024,136905573605465),(2028,9298212957725321977899),(2029,576519580135317530),(2030,8781713157805120503947),(2031,481917599077490726),(2032,10134487087),(2033,828762948696539183),(2036,76473745663680668939780263),(2038,9187564043225643098295),(2039,19647221518752543628550150),(2041,5111783787408652625982233968566452),(2043,132506990665904),(2046,8892402629997260775591),(2047,1040437629345521831),(2048,117657945767983),(2050,102816418168989),(2051,12550733981),(2052,134702188298408),(2055,1121524413810245804),(2056,1121528812796190873),(2057,5132066194291335560398244335222953),(2058,9187564047073665196177),(2060,1094492919233421465),(2064,130304208887976),(2065,76473745672675222737191064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21944368f071ac1 0x3ddc17588911aae 0xed4437886904b2 0x169c11983890e1a) (w 0xcec0c983350ece 0xf846e2470d90ae 0xcec0c983350e1a 0x1ddc5e7433b90ae)) (q (w 0x174c0ec83bb077e 0x40405a8a0b0616 0xcfc19d801b0d16 0xeec4c585d287c3) (w 0x19a4722863b09a2 0xf8418781d9179e 0x64c19d801b0d16 0x1c438243e1867e))) (q (q (w 0x15c43388330f9e 0x7643348e450c1e 0x288418782a1032a 0xcfc15d833b101e) (w 0x1d9e43a87ce8e1b 0x1c3450588578f62 0x64c5bf868b07c2 0xc3a1f0c2bb073a)) (q (w 0x6c4505885790ae 0x1a2c1ce8b7f07c2 0xf8619f81930576 0x74c149829510ad) (w 0xa4e19f819307c2 0x1ec41ce8b7f0ecd 0xa4c0c9849b1762 0x223c74443e18576)))) (q (q (q (w 0x21a442c87cf03d2 0x1a2c2e68ddf1066 0x35b415d833b101e 0x183c1ce8b7f0e1a) (w 0x7640e986691c8a 0x14641f08a21061e 0x64c15d868b0526 0x5846ca4293867e)) (q (w 0xf86045816183a6 0x374455882310135 0x4040c08acd03ca 0x126c31c8e7d124a) (w 0x36041878d95016a 0xed47db833b0036 0x64c4ec83e1071e 0x406149833f0576))) (q (q (w 0x604035808f0069 0xcfc1c783b5124a 0xaec7db84d10776 0x1e6201ac33b0036) (w 0x7cc79f85e919ba 0x219c3c9897b0c0e 0x20cc434886510d6 0xa8415d833b101e)) (q (w 0x276401a8a2100d7 0xd615d833f0116 0xd424d806b1425 0x190c3408f1f00ae) (w 0x6c46ab8fe90c42 0x3edc04583e10202 0xcec0c9829313b2 0x1ff201ac33f0576))))) (q (q (q (q (w 0x20c06d838b0536 0x1f9c407851910a2 0xaec419833b0036 0xd9c1ad870a80d7) (w 0x20cc03588590272 0x1ae15d833b101e 0x219c02b895309d5 0x1e2c35e890f131e)) (q (w 0xe34111822f0252 0x20cc407838b0ffa 0xcec0c68a930576 0xa8418680d10616) (w 0xd619f803500d6 0x20ca035c38d0f61 0xe2c045c0831f72 0x258c5364101901e))) (q (q (w 0x2f1c1864231806a 0x4a4118829381a2 0x3d140c98bd90ffa 0xd44b188330202) (w 0x21a465082bb0676 0x4242928a768203 0x64c1fa86888463 0x40403088670462)) (q (w 0x2d8436280831066 0x1f9c15d880f006a 0x1464428833b0036 0xa3c45b86888463) (w 0x2d8436282311e8a 0x363c3f3810112e2 0x20c28c88510036 0x8c619d880f006a)))) (q (q (q (w 0xa641adc8b71195 0x219c0ec8d2a87c3 0xda415081f30616 0x64c5b989b506ce) (w 0x40414c83e11e8a 0x1af448789370272 0xd411888591efe 0xaec19d880f1066)) (q (w 0x6041c7885487c3 0x24dc0808193120a 0x6c11888591efe 0x203c01a83e11066) (w 0xd6a1f0c2bb0676 0x3dfc49b83e1051e 0x203c01a823110b2 0xcec15d88330202))) (q (q (w 0x20c0308f7e8203 0x203c419885910ce 0x40419a833b0576 0x8c61c4810080c3) (w 0x1caa1adc18f1655 0xcd40c7835b1dc6 0xaec508883286b7 0xd6c6bf88590676)) (q (w 0x8c419d810105d6 0xbac080406180c2 0x1464800880e86b7 0xf8619d801b00c2) (w 0x3b8c56d84b112e1 0x146419a835b1afe 0xcec00d810100c2 0x2664419406187c2)))))) (q (q (q (q (q (w 0x20c1c48060866b 0x18619d8101101e 0x18408083890f61 0x24c47178de887c3) (w 0x9f440743f58bbe 0xf6e1ed856489d7 0x2f222b2c33918d9 0xce415f863d02d2)) (q (w 0xc6688d1e82d3 0x17360dc85df07a2 0x37fa2f4c37b0d09 0xc3c18683770356) (w 0x64c0d5841e8c87 0x31bc11485988d0b 0x360419f8d89076a 0x1cae3cb878a8e1b))) (q (q (w 0x3c243808d551b01 0x3ec40c94767857e 0x35fc01d47939526 0x1e664828e768f2f) (w 0x29b20ccc1290331 0x1f1418542938526 0xcfc1bb8643004e 0x9e013830e8c87)) (q (w 0x3bfa3e2c33f1b02 0x88c4f648558042 0x28a41118e6890af 0x215c10a8a4490eb) (w 0x85600389ed016e 0xb1418688750621 0x28642a2872290af 0x854188885715ee)))) (q (q (q (w 0x212210ac2c5000a 0x2c42288431352 0x295423a8b968a8b 0xa143ad44758c92) (w 0x19244cb8a549093 0x9c18548759266 0x22461e38b8e804f 0x9a45bc5751a1d)) (q (w 0xfaa476c1b10686 0x3e1429343cd879a 0x6a482cca308aa 0xf84005495f9c76) (w 0xca62ec832887c3 0x1852198c5190661 0x176c68b49678c72 0x260e2eb8e4a92eb))) (q (q (w 0x19224cbc337148d 0x1448646498a0a 0x266634c8ea0921b 0x2a317c5df0c5d) (w 0x177c63547998f32 0x142e1dd850a9353 0x1d124bfc69712fd 0x17a43864745845e)) (q (w 0x26ce1fd8a688e1b 0x14ea37dc4cb0df5 0x1a44359453b9fda 0x1e0e2ec87828d67) (w 0x2b824b0c0bd12c1 0x5e428049b5877a 0x1a6634c88888a03 0x21622dac21d0b69))))) (q (q (q (q (w 0x1a5c44548899492 0xe8400583a88d2f 0x5d435d87111117 0x153424e8bce9397) (w 0x15c40d98343061e 0x8342ee82528a9b 0x1a5634a890293b7 0x33d2481c00b12dd)) (q (w 0x1a3c4a6496f8baa 0x1a4e34987ae8d1f 0x14a4a6c3391ecd 0x175c59b4053800e) (w 0x19de348867693db 0x37ba390c00b0e41 0x52c5bd49f98996 0x280612c8efa93f7))) (q (q (w 0x1442508c5770bf9 0x169c0ce86510ca6 0x2e5c4bd868708ca 0xf1c2f1886708ea) (w 0x35fc324885110ca 0x28440c9419d90d6 0x11963cc838d0762 0x1ac4576812306d1)) (q (w 0x24249874308ca 0xc2c18680d10362 0x1a041c683af0326 0xf1c21b87990c22) (w 0xda232cafd10ca 0x124c2588d8f01a2 0x64c3858741091a 0xebc1e08365019e)))) (q (q (q (w 0x2e74150838f071a 0x35ec19a84650c2e 0x6742298acf11c6 0xf1c21b88330f32) (w 0x2b0c293885110ca 0xde57e803b1afe 0x4bc1b489690e15 0xe3c41983350ffa)) (q (w 0x2b0c6bd880f06f6 0x67642c80610f2e 0x15dc24b84a313ed 0xdc43a8d8b18de) (w 0xdec57e864914aa 0xe340c98799075e 0x11961f089630712 0x238c0a68455006d))) (q (q (w 0xdec57e852708ca 0x3d041f08963071e 0xde4b187990762 0xdc118c2310075) (w 0xe1c00d8a96806f 0x146415d81010676 0xde01b8d7f0f2e 0xafc58b86bd1ce5)) (q (w 0x21640978b230106 0x1e243fe886f1066 0x40419d880f070e 0x4be6bf87970576) (w 0x4bc118819d12c5 0x23ec10b4037806e 0x64c1948a9f06f6 0x1843cb8d210712))))))) (q (q (q (q (q (q (w 0x6764b18230825f 0x1f9c0ce85b90a25 0xcec40783870036 0xdc4b1803b0202) (w 0xe243cb403b90da 0x1e5a0cec03b00c2 0x8c601d806106f6 0x1843cb819d12d5)) (q (w 0x197442c419d8076 0x1194508893288cb 0xa541c783050ffa 0x20cc19a8867033a) (w 0x1e5c09782311586 0xdc27a803b00c2 0x19f4407403790da 0x288a01dc06d0106))) (q (q (w 0x1a44437412f98fa 0x582118c38d033b 0x5860c78037067e 0x3682182c94d0325) (w 0xdec4b884b12026 0xc140c78ca102fe 0x14b42428037067e 0xe240b08192860b)) (q (w 0xcfc18285e9076a 0x8c40ce852d006e 0xc160d5880e8463 0xcd60ca8193047e) (w 0xcfc2b88e7d0211 0x21941bd8109806e 0x582232c3890326 0xe240c981618212)))) (q (q (q (w 0x11940ce4475876a 0x1a44437838d0462 0x14d41e489a0833b 0x86c15482b3007e) (w 0xcd443580090bd6 0x21947f48025032a 0x42471c830d0616 0xda40c982a1038e)) (q (w 0xcfc1c4838d06ce 0x247c41987b1006e 0x1afc360890f0f4e 0x214426b81290d7a) (w 0x6760ce8a0d1066 0xc3a118c2eb15b5 0x24c0d58a1914a2 0x1cc40787cf1896))) (q (q (w 0xdc19f88510106 0x21bc1c684cd00da 0x3acc04942b38d22 0xe246a681930a4e) (w 0x1f3c6cb817f050e 0xcfc0418073101e 0x21bc1c683e1006e 0xdc19f8474866b)) (q (w 0xbac6df84c088cb 0x256c232891b1eee 0xcfc1598485066a 0x21ba159c691006e) (w 0x674159833586f6 0x13420abc1570d22 0xc3c08883e514a2 0x149c3688e7d18c2))))) (q (q (q (q (w 0x64c08480930356 0xdc19f838d1b2e 0x55e0ab88688213 0x1ec40cec38f0ff9) (w 0x854346415782ae 0x1f3c4478cc8842b 0x55c045880e8567 0xd4084837b071e)) (q (w 0xcfc1da838906f6 0x58473b408b806e 0xaca045c37b0116 0x11f448f87fd1ca2) (w 0x2ae45fa88331d26 0x21bc4348191031a 0x6540ab808b101e 0x3d7a084c037067e))) (q (q (w 0xdc19f8a930b32 0x37841ce41618116 0xd41da8009042a 0x63c0e981b11572) (w 0xdc19f810902c2 0x2ca01ac08b10d2 0x1a3418685270b2e 0x241638aa111c6)) (q (w 0xd6c0c781b11572 0xdc19f8d570116 0x5f457787fc8167 0x29e448f890f0566) (w 0x20cc084ca2d1d26 0x2a4c0b082a10f1e 0x65401a88590166 0x21bc4348037067e)))) (q (q (q (w 0x322c0ab808b101e 0x55c4078037067e 0x1f3c0be870c806b 0x20c14d87fd0866) (w 0xc3c150883301a2 0xdc19f8d810f8a 0x64a059c80f10d2 0xb0c15e88330212)) (q (w 0x203c43788690542 0xcfc0ca808b02ae 0x6f40048fe3006e 0x203c01a80b30366) (w 0xd60ab8037067e 0x42601a833b1b2d 0xb8c45187c30cd1 0x22c19f8ff30126))) (q (q (w 0x360401a833b1b4e 0x340a049c0370f8a 0xcfc6e881091282 0x369c04987670f8a) (w 0x2401b80350676 0xcfc6c0830f016a 0xcfc76c4093806e 0x24c0db8009006e)) (q (w 0xd419d8da70a4e 0x4241758ab88213 0x369c19f8d570116 0xd404980370676) (w 0xd601a833b1b2e 0x52c35e833d10b1 0x34453a8eb50246 0x164c34687230bc2)))))) (q (q (q (q (q (w 0x63443787fd1572 0x55c40781c3031e 0x9c01a80030116 0x17a40be82bb067e) (w 0x9c7028d41006e 0x26a049c037067e 0x1744b68d8307ce 0x355c0d582eb0326)) (q (w 0x5fc01a80850006 0xdc19f8287076a 0x8041ce405d9a82 0x5f402e8f77049e) (w 0xcfc1438085076a 0x350401a808b006e 0x1cac3fe405d8126 0x1c3415080d102fa))) (q (q (w 0xdc19f8d81061e 0x2dfc1ce409b9066 0x26c0e1818f031a 0xdc6a0809300ba) (w 0x17601a80030116 0x3534049c2871a81 0x17401b833f0166 0x20c35784d68137)) (q (w 0xcfc0d98fb30ffa 0x6e440788331a82 0xdc04d819500ba 0x40424d82308167) (w 0xa8418689251546 0x135c35e890f15de 0x9641da817f0106 0x3ecc3fe88330166)))) (q (q (q (w 0xcfc01a81b31a82 0x26c0dc880f006e 0x1804378403580ba 0x27bc33c812d09f6) (w 0x24d44c78f571d7a 0x3d32059c90f13ae 0x219c0f980b30dbe 0x3ecc3fe80351d1a)) (q (w 0x193c17688331a82 0x6cc0ca8037067e 0x6e4407886f10d2 0x22c0ab805d0136) (w 0x1747ff809a806b 0x18b42fe4035806a 0xcfc1dd8aff0ba2 0x17601b803513b2))) (q (q (w 0x9642fd8f9d1799 0x17426884971d62 0x3014088866908f2 0x2b0c71382330a76) (w 0x17a4013819500c2 0xddc2c9830d01a2 0xdc19f803513b2 0x26e32180368117)) (q (w 0x22e04d808b101d 0x134204dcac30069 0x1d6c02e85271f7e 0x4443c98e45031a) (w 0x19a46c1874908f2 0x27641868025180a 0xdc19f83b5006a 0x219c7ef8832804b))))) (q (q (q (q (w 0x65411980250542 0xd4030809b0116 0xd40308ac2804b 0x159424e8b7680bb) (w 0x18b418485d71fda 0x64c01b833f061a 0x26e01a828f052a 0x154c432897b0a65)) (q (w 0xb8c6ee886b1dc6 0x17404d83070b32 0x1d411f86e10f4e 0x654119833f0f9e) (w 0xa540c9829904b2 0xdc0128035051e 0x1c2c49b8eb4804b 0x36041508f570137))) (q (q (w 0x20cc19f830f01a2 0x9601280370116 0x1840128ac310cd 0x1b143c54025806a) (w 0x21ac4bd85330ed2 0x1ff42a980d1154e 0xe1c3a4830d032a 0x219441982df1eee)) (q (w 0xa246a6805d0a4e 0x22c012880f006a 0x35b46dd8037067e 0x9440782890bb2) (w 0xd9a012c037006a 0x3e443e440358136 0x70c18780d1006a 0x61c0b58123040a)))) (q (q (q (w 0x2a4c150800b0a32 0x203c01288410036 0x21ac4bd8764806b 0x34b4407403790ca) (w 0xa84012800b17ea 0x17547d8818d1526 0x65401b405d8736 0x175402e8dc9004e)) (q (w 0x9400585530736 0x17f47d8818d0322 0x8bc6e7822f0452 0x61c03440378452) (w 0x243c657836880bb 0x1862030c1730d7a 0x18ec743408b9c1e 0x6a434f86d48137))) (q (q (w 0x4fc05187170026 0x2ce35d8eb502e6 0x1c441b489991d81 0x39cc35e86bb121e) (w 0x182080c8331ce2 0x14643c487251ce2 0x1c9439d8e7280c3 0x42601285190f12)) (q (w 0x1b4443e832f0fd5 0xe9c24d81f30626 0x21041f0871906d2 0x24dc4878711004a) (w 0x39c473986bd0d76 0x203c08485191066 0x187c6a685268213 0xa8425082590626)))))))) (q (q (q (q (q (q (q (w 0xd9c38c83a9074e 0x243c388884107c2 0x39cc35e86bb126e 0x146401288331ce2) (w 0x9444441118212 0x1c94096c7891082 0x34d44e288fc82af 0x64c2b689a882c3)) (q (w 0x3afc6d942159aa6 0x80c3a28d2312ba 0x149410a81930ac2 0x8c61088d34842b) (w 0x16ec2fc8e1b0be9 0x74c3ad429b99e6 0x16f40c9856d12ea 0x1a2c1df8519158e))) (q (q (w 0x14645638b65199e 0x12aa159c68b077e 0x27141e9825317ba 0x8ac113864b0006) (w 0x2d9460d8d7f0ba6 0xefc28c8ac708a2 0x31841de82b30d16 0xf4c7f084aa844f)) (q (w 0x35fc325822b8006 0x8ac10942bb8a32 0x8ae1198d7f0576 0xc0c15dc0230955) (w 0xca412a8d4f0012 0x8ac40782850356 0x114460d8b65058a 0xef457c82b312c2)))) (q (q (q (w 0x89c2de819318c2 0x146434583bf158e 0x1f9406c881e8457 0xf4c07f84aa857b) (w 0x6c1b6864b0006 0x64c1158c9902c2 0xacc4b082270b7a 0xef428c868b158e)) (q (w 0x114457c8c61077e 0x1f9c3d0886c844f 0x472159c8210457 0x740118029169a) (w 0x9c200ec0f70956 0x35fc34486ff06f2 0x19ec21a88628053 0x12ac06880290f12))) (q (q (w 0x1a2c00d801d07a6 0x1d3c45487ad0542 0xacc6bf85191196 0x306c6bf82a11932) (w 0x114430a84810c42 0x2be44b08b65044e 0x20ca014cc61077a 0x35fc138c8591dea)) (q (w 0x306c01482c50587 0x2d9428c8af90542 0x203c04181088053 0xe8428c81568213) (w 0x2be4150827082af 0x2d9428c8c1b1afe 0xc263bc886884e3 0x2c2c3fe90051092))))) (q (q (q (q (w 0x8ac465801b0e9e 0x21bc43388591042 0x188460d8d7f0542 0x146411384510c2a) (w 0x2be413882c50052 0x30a4255402996ca 0x16c41e086110796 0x12aa113c7d30d16)) (q (w 0x2b02115c6150cbe 0x61468989bd0706 0xecc116837705c2 0x6c014868b200a) (w 0x77c63a42718326 0x8b46a0433b9352 0x64c1388fb1045b 0x1a2c00d820b0676))) (q (q (w 0x2102138c2c90012 0x1c441bb800b1d4a 0x40144be81710d76 0x1f9c06c85190326) (w 0xcf6162882104e2 0x24dc2d7820b0675 0x21b419182fb0dfa 0x1f9c06c833d0096)) (q (w 0xa84410800904e2 0x1f9a138c2c9058a 0xddc42042fb8f8e 0x1afc35582f7063a) (w 0x20843f380d905f6 0x15440ca81b50326 0x6c407868b079e 0xa8416282710376)))) (q (q (q (w 0x26fc103895c836b 0xe043c441bb8d16 0x21bc43488670cee 0x19342b481bb10b2) (w 0x64c68881230706 0x18842a4855103b2 0x6d430f8617093e 0x6d601485190d16)) (q (w 0x1c7a0ddc2230b45 0x1d344e78921085e 0x3a0433b84df09ee 0x21a409c81bb10ce) (w 0x102442c883310de 0x2d744a885690782 0x14b401485190bfe 0x185c3108437036a))) (q (q (w 0x15442a481d90326 0x6ee345861f093e 0xeec2e58b53117d 0x258c53c42718d16) (w 0x137c1e089570ad6 0x219c09c8e8104e2 0x1a2c2a488591066 0x15442a481d90326)) (q (w 0x146421b849f0d16 0x9c410a8dc084e3 0x7640c981bb1b66 0x187c24f85490aa2) (w 0x6d401485190d16 0x82411789528377 0x85600d81088413 0x217c43d82491071)))))) (q (q (q (q (q (w 0x20c4aa82690bf2 0x6541f08229045e 0x6f400482091082 0x6e440781b30326) (w 0x116416580250aa2 0x14640da81bb093e 0xc1c11342098d16 0x171c2e585c10b02)) (q (w 0x852138c18d0d16 0x88c1148953123a 0x1a2c31c82710726 0x1984252830e84e3) (w 0xb2e345854b0aa2 0xbde24c85410cdd 0xbdc115c22b0a91 0x1a2c16583070602))) (q (q (w 0x118418742cb8c2a 0x9c40c9847b0366 0xa434582cb0c9a 0x82430a81bb036a) (w 0xb2e4b182b284e3 0x64c2b681e5023a 0xbee2a586390542 0x6342e58b530b01)) (q (w 0x2e0c1e0863905f6 0x64c1c6835685f7 0x154424c82fb03c6 0x2c4014868b0a96) (w 0x6d41388c99016a 0x82430a86390376 0x11ec4b58d1285f7 0x2ba42b68ffc8677)))) (q (q (q (w 0xcf65ad83c10b8a 0xb2e0d7801b0595 0x1f741d3880b1ce5 0x2244208833012a) (w 0xcec1c689d300da 0xeec1c988bf0932 0x64c0df8d23044e 0xbec19e89630596)) (q (w 0xa428c868b0c72 0x1c00286150542 0x9c464c80b50162 0x2560dd81b50412) (w 0x55a113c68b0455 0x274c1c5806d0f12 0x19da115c5190d16 0x20dc41c87f70256))) (q (q (w 0xd52095c831107a 0x2c1a165c1bf0456 0x1e240958e71133a 0x5e44e442fb8f62) (w 0xb2c5dc82fb1842 0x6fc3e985190d16 0x80c4ae42cb8626 0xb2c2e488e685f7)) (q (w 0x6fc2a082f705f6 0x6fe24c85190d16 0x26bc04480650841 0x101c3e9868b1ab6) (w 0x20c08040658a32 0x4063c4812b160e 0x1e24080808302ad 0x8a40b141018a32))))) (q (q (q (q (w 0x19c0b5838b030e 0x203c047803d0202 0xf63e980650036 0x15a401e822312b9) (w 0xf0411381bf0a96 0x2b040258b5d0326 0x2bdc05880b5012a 0x9c464c8005000e)) (q (w 0xa8410486150c42 0x146434581b50376 0x8bc563403d8052 0x1a2c0c6857d0776) (w 0x219431a88208097 0x377c0f487b100cb 0x1464345880f0096 0x3734419404b807a))) (q (q (w 0x23e42c88210fce 0x4063d880958a32 0x55e0c982030eb9 0x58e28c82310201) (w 0x5ae3458e1b1c6d 0x33a0abc68b02ad 0xba20dacf8f173e 0x23cc41987cf0272)) (q (w 0x5e43d8885910d2 0x3aac08e811f036a 0x8c4081802902c6 0x7640f2804f0a32) (w 0x1984025816b02ae 0x40c345803d0cbe 0x1a2c48a8e368097 0x5ac47c810082d7)))) (q (q (q (w 0x58a0b5c5190462 0xd4c0b141bb91f2 0xf40b581570376 0xf40f4806482c7) (w 0x23a0b5c80f0f62 0x6c0b5864b0422 0x1ec428c804b02c6 0x8c4568864a8097)) (q (w 0x36cc3268c390422 0x12e01485190096 0x81c0b1c8ed0325 0x29ac32580091522) (w 0xe5a0b5c211058a 0x2f7c0b581bb804a 0x1464014803d0096 0x5ae3458b630446))) (q (q (w 0x6fe7398b8102e5 0x8c40f2c5f3072d 0x12c012816b0a32 0x5ae01281e48097) (w 0x29ac00488ed0c99 0xc41e641e597be 0x15d401483c11752 0xa6c56385bd0326)) (q (w 0xc628c804b0d16 0x82622c82c90c3d 0x240188d7f00c9 0x84c0f481e50412) (w 0x64c01e80290c96 0x1a2c14d8ac70b7a 0xc6025880f0a32 0x125424f89b50071))))))) (q (q (q (q (q (q (w 0xa41e085770036 0xa6c56385bd0326 0xc345804b0a32 0x25cc56040318062) (w 0xa41e085770062 0xa6c56385bd0326 0xc628c804b0d16 0xa461c88b70c99)) (q (w 0x64c0188161050a 0x12c14d8ac70b7a 0x5aa01cc68b0a32 0x64c018803902c2) (w 0x146414d8ac70b7a 0x35ba018c68b0096 0x35b41a18bb103a6 0x74c54e40398d16))) (q (q (w 0x12c64085fa8097 0x1a2c01c8ac10942 0x1b0435681e68073 0x2b0433785531d6a) (w 0x34424d84a1101e 0x1a2c5cc830f0d0a 0xc401c818d004a 0xa8416140398052)) (q (w 0xd0c68580659b66 0x2914250872282c3 0xf40d881ab0376 0x9b4522416b831a) (w 0x19bc0ef80388363 0x128430f8ac10606 0xe60b580290936 0x5ac01c8161061d)))) (q (q (q (w 0x3a3433c40398a32 0x5643898fd9126a 0xc442088691332 0x220b0c3e1004a) (w 0x203c02782550046 0x188433184ab02c2 0xa434586151582 0xc3c18981b117be)) (q (w 0x21c02e81108047 0x954004815500da 0x1f4c28c868b009e 0x9a43f9405d804a) (w 0x2104012808310d2 0xeec066805d101e 0x199c50483450aa6 0xf84018803d0052))) (q (q (w 0x1254187802517be 0xc440d880231b1a 0x641f588c080bb 0x101c0048217044a) (w 0x13c12a82511b7a 0x1741ae857b0036 0x1a2c0118495093e 0xf401487d30a32)) (q (w 0xe45ef80250062 0x6a00cc30f0362 0x1a2c1ae85f91b7a 0x20c61080608047) (w 0x17601287d3030e 0x640c98ba70045 0x9401880290d16 0x6618781b10072))))) (q (q (q (q (w 0x62011c04d02a9 0x1a200cc039051a 0x17c033818702aa 0x9a4434405f80c6) (w 0x16c420806d1396 0x9444078035192e 0x17c01b82290446 0x146401e87d30d16)) (q (w 0x33406881b1004a 0x37b401c819317be 0x126c30f83030cde 0x3e401484a11582) (w 0x95a01ac01901fa 0x44403689af0402 0x3e40c980350212 0xc434581b10032))) (q (q (w 0x128430f40198072 0x341c1d54035860e 0x4ac12c8b071ce2 0x24100892304a6) (w 0xc4c0848025036e 0xc340c984370c42 0xf84345861f0c2e 0x6401a803917be)) (q (w 0x44403685190f12 0x19ac16140378062 0xa8428c84951b1a 0x39c44cd405b8602) (w 0x94c0958259160e 0x940db8dd31246 0x18540c986210212 0x1b401b82a100b6)))) (q (q (q (w 0xf84018868b0222 0x1e2400c803917be 0x184479940378a32 0x39b426588f907d2) (w 0xa432683450df6 0x6c0db8035007a 0x8040c9405b8032 0x4740c280971f6a)) (q (w 0x2418084950236 0x6dc02d86170c2a 0x1a2c06780370036 0xe45ef80250052) (w 0xb0a01bc019006a 0xa8402dc3011272 0x17e00c85190c2e 0x23e43088c8d0955))) (q (q (w 0x19341a28e6d0996 0xa400d81b700be 0x17e00c8035007a 0x8e610802313a5) (w 0x61c4e980850011 0x8e01281b70046 0x20c434826912a9 0x2104102805d202a)) (q (w 0x64c011880f0386 0xf43e985190d16 0xe401283e10062 0x33401b8019032a) (w 0x1945ef802900be 0x38bc0e140238a32 0x64c802814f1812 0xd401182c510ae)))))) (q (q (q (q (q (w 0x1a2c5ef80390032 0x70200cc03d0a32 0x640e280211002 0x942011c18d007a) (w 0x6c01bc27b0446 0x168408040398d16 0x30e432680390d16 0x17601180290032)) (q (w 0x17e00280070111 0x8e011868b1741 0x17400580190129 0x7da011c0230036) (w 0x6428c838106ee 0x2c943f3405d8046 0x95a031c82100c3 0x1b4041880f03fe))) (q (q (w 0x9f413f8d4080cb 0x6c0ff875d00cf 0x1a2c0c6802300ba 0xb82011c019007a) (w 0x77408e811f02be 0x1254250819303b6 0x8c0148db31582 0x23e45dc8b1c80bb)) (q (w 0x77c0c940698996 0x176011805d00d2 0x216443387730e59 0x9440f480698f62) (w 0x1464018868b00ba 0xdb46d9405d8036 0x64c14282511ada 0x6c011868b00ba)))) (q (q (q (w 0x944043894880bb 0x8cc0c9828304aa 0x1a2c00d805d012f 0x1cd202ec2090046) (w 0x282c6bf40cd85aa 0x406345800b0f62 0x33dc3e78097101d 0x1f9c06c810114e2)) (q (w 0x1a2c02e81931042 0x17610480230032 0x2b9c49e8c531275 0x2c2c3fe83791082) (w 0x4040ea8a7912ae 0x21640c9886f10ce 0x64018805d0a32 0xc24433405d8046))) (q (q (w 0x624420409790de 0x20cc0e38a0b0272 0x21640c988671042 0x188432680970d16) (w 0x64011805d1872 0x6601485190062 0x216a011c31f1361 0x1e0a003c007042e)) (q (w 0x1a041b485f703d2 0x10dc26f87510d62 0x1e14280071932 0x20c06c81770481) (w 0x203c3f38cdf03e6 0x4e41f980070036 0x216443388211066 0x30e428c868b0326))))) (q (q (q (q (w 0x1a2c619803d0032 0x1a2c61940078032 0x37e40c940318032 0xc47fb85c50782) (w 0xc600c80290d16 0xf8401287b51081 0x1e003803104b2 0x2104018c6f510d1)) (q (w 0x226441f405d804a 0x232c3da8937105a 0x1a1412c804b01a2 0xf84345805d101e) (w 0x399a02ec18d004a 0x72a04bc01b01f2 0x146402e4109919a 0x12547db405d800e))) (q (q (w 0x47e6dc8ab08223 0x6fc73889370e31 0x1b401a88331082 0x88c10a825304a2) (w 0x146434583930452 0x6fa01ac02507c2 0xd40c9412b919a 0x235201ac01900ba)) (q (w 0x2254622405d8942 0x5564b1886910da 0x220a02cc0591031 0x57e4138847063e) (w 0x1eec44e862102a9 0x30e431c8963007a 0x5860038019006a 0x22744328e0d10d9)))) (q (q (q (w 0x5ae4b188690f76 0xe3c7c78ad512c1 0x1f9c30f8c990956 0x22e419184370962) (w 0x219c41088330f52 0x21a402e885910ca 0x29e44ab816b0626 0x1464310863912c6)) (q (w 0x18e401e816110da 0x6400380351872 0x2cf46d687ce800f 0x1f9c00d8d230326) (w 0x227470681550646 0x21a443681390f76 0x216443288211066 0x1c00c851912c6))) (q (q (w 0xd661c8621007a 0x384a02ec29b12dd 0x2a0c407806d01a2 0x21644198f7d0d6a) (w 0x17040c9896302c3 0x1a2c28c805d158e 0x184415d8e1282d7 0x25c69980fd09a6)) (q (w 0x88c1ff81930012 0x16fc343859d00ae 0x2f7c0b583bb19e6 0x17401487d3006a) (w 0x1a2c28c8019000e 0x138c088811e806b 0x1f4c003803512ce 0x125451e40078032))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c31c8967023e 0x14640fb40358032 0x46c019818480bb 0x17400d8d19023a) (w 0xdec1c2836d019e 0xa4345861714d6 0x128400382090032 0x13474e8b32812f)) (q (w 0x612026c373029e 0xbc0158119010e 0x1341058009035a 0xa428c868b036a) (w 0x127c25080070412 0xe1400d80970c22 0x641bd80070032 0xdec0fb402b800e))) (q (q (w 0xe1400385190032 0xae00380190056 0x184401588b31449 0xae00384a1012e) (w 0xdb41ac8d190035 0x64017c68b06f6 0xac522861f006a 0x614057404d800e)) (q (w 0xe141bd828303ba 0x25e00d868b009e 0x33e30f88db000d 0x94c05780850309) (w 0x74c0eb838506f6 0x3dc067820b012e 0x64014868b0036 0x25e02680070056)))) (q (q (q (w 0x2be28c838503ed 0x2ba07bc15910d1 0x25c057c01906f6 0x25e003802b148a) (w 0xac0038a45015d 0x2b5400e83d2815f 0x2bc00d8385036a 0x185402680970956)) (q (w 0xf4014868b0056 0x319a00ec0070032 0x94412981d7010a 0x7741418c668057) (w 0xac0d680ce807b 0xdec24d803d04a2 0xdb40148385036a 0x291430a802f0d16))) (q (q (w 0xd400e84950c3e 0x17400d8019000e 0x291400c838506f6 0x33c400e8495000e) (w 0x22003c019000e 0x274c1288021045a 0xb24345805d0036 0x3f04649836d058a)) (q (w 0x17e40c983770702 0x3f041178c930d16 0x660c983770702 0x198c265830d03ed) (w 0x18641e9864d0956 0x37a422c83bb077e 0x302402a80090806 0x14941bb8381131a))))) (q (q (q (q (w 0x34441c185190d16 0x7600381930032 0x186425584790c99 0x37a412884590a8e) (w 0x38bc1c08229029e 0x1c28c868b03fe 0x182010cd110706 0xe0c6bf80210036)) (q (w 0x864108d110246 0x21a41c087891231 0x344409180211f62 0x146442c80070a4e) (w 0x64c433838310de 0x219a010c01d0032 0x203c3c48859021a 0x8432d891707ea))) (q (q (w 0xe0c28c8d110246 0x7429381930032 0x64c1158019800e 0xe41a8879c803b) (w 0x20040c940218996 0xae036812a8053 0x35fc28c80190052 0x1c0c985270042)) (q (w 0x760c9838b003a 0x74010c52502ad 0x94003819304f6 0x1af44eb8de4803b) (w 0x20cc433870303e6 0xe2c096402990b2 0x2062017c3a11066 0x232c35a893704ce)))) (q (q (q (w 0x1afa01cc025006b 0x20cc66f87031912 0xa3c2fb855310ca 0x216401c87b10b7a) (w 0x1464012868b0106 0x6c407802f0a4a 0x64c28e8519003a 0x64c1c68019000e)) (q (w 0xbe1178ab0803b 0x2c1c9802b13a5 0x146400d801d0d16 0x2962015c1930032) (w 0x20fc01cc861063e 0x2484433403d903e 0x275c4378869007a 0x2c454824d0e22))) (q (q (w 0x42c5998c20807b 0x183425580f3021e 0x1a2c26588f90cce 0x7400c80070fa6) (w 0x151c2fb803d0036 0x8bc1cc82510a7a 0x149c01580670446 0x64c28e85190d16)) (q (w 0x6c00e8019000e 0xac11480208057 0x8600381930036 0x2104015c89b0fcd) (w 0xd43f2403d9042 0xd64078083018a 0x6428c8021011d 0x422010c01d0016)))))) (q (q (q (q (q (w 0x34400585190726 0x27fc68e860f061a 0x1f3a026c7d3005e 0x1c0c56b880f04fa) (w 0x21bc6d787110d76 0x15642082590272 0x20c01d84eb0f99 0x7ea02ec17315ae)) (q (w 0x315c36d86ef056e 0x5d406b869b0d4a 0x86434582590076 0x316c09881350b06) (w 0x20c441f805d15be 0x22a4388868b10c6 0x1a2435888cb126e 0x15401d405d8016))) (q (q (w 0x20cc005868b0d6a 0x17fc3f3805d0077 0x149c28c804d05da 0x6e403380d4809b) (w 0xa409c880f02a6 0x149442c88331082 0x147428c868b009a 0x6e45d0404d8016)) (q (w 0x22f202ec01b0d16 0x183c02d406181f2 0x2c12880610542 0x17429382030d16) (w 0x74010804d0036 0x6428c80070326 0x16c02a885880b7 0x15628c8193003a)))) (q (q (q (w 0x20c202dc03b107d 0x149c02d80550076 0x74026851900ba 0x1c01081930032) (w 0x15613e85428077 0x2fc08a81130141 0x274c47480090112 0x5441868d330452)) (q (w 0xe4c2e0860f0c1a 0x174293803b1a3a 0x84026801b01f2 0x1a2c0c98019003a) (w 0x6600387d30a32 0x312c6fa8ddb0621 0x7600c868b0356 0x86141868b1a91))) (q (q (w 0x134a01dc9eb07a5 0xd6401d84ab13be 0x2fc0ad84c88077 0xcc0bc80c7182a) (w 0x3b9c14180210076 0x1a1c1ca860f0c7e 0x16542cd806d1562 0x1a2c1288255041a)) (q (w 0x1494005818d0fa6 0x840048459003a 0x641418543000e 0xee07981168067) (w 0xe52026c00b011d 0x63428c804d0076 0x7540eb80210012 0xa0c2a1801d0066))))) (q (q (q (q (w 0x22740aa403b8032 0x48c31081730d7e 0x236c0368c250c32 0x34ac01d89db041a) (w 0xcc0ea81d91cfa 0x2422c801d0a4a 0xa0c2a180070042 0x245c612401d8032)) (q (w 0x6341cf8397041a 0xa0c2a180210012 0x1e0a00ec01d0032 0x1a2c6f985fb0b2a) (w 0xee26187148067 0x2ac401d8a3b176d 0xee00c87d30c72 0x3dea00ec01d1a81))) (q (q (w 0x6ac54f8d4f0b2a 0xa1401982850d16 0x1c2928019003a 0x1f9c66f80c2803b) (w 0x3444e5404d9042 0x16e12c804b0106 0x17ec0ec81e31915 0x2104005868b00b6)) (q (w 0x16e00c801d101e 0x13202ec68b1565 0x14942ba804d8102 0x1c00e801b101e) (w 0x19ba030c01900b6 0x17ec0ed804d1752 0x1742dd805b00c2 0x1c29280190d16)))) (q (q (q (w 0x13600e801b101e 0x21a4134802b1041 0x20c015c00b1082 0x13400e801b101e) (w 0x22d400e89dc809b 0x58200ec04d0032 0x1464026801d058a 0x2ca00ec00b0032)) (q (w 0x2c1d387110106 0x2401f875b0a5a 0x78c420854f079e 0xb1c342880f0626) (w 0x12c1888a25061e 0x71c0c685190d16 0x7429381b305da 0x203a01fc019000e))) (q (q (w 0x78c0278b990052 0x12946fa854f03be 0x146434581b3007e 0x7429380190a3a) (w 0x92440c4029800e 0x21b201fc81f104a 0x2104025c93d1362 0x219c7408f70809b)) (q (w 0x14641418c7503d2 0x74293800b0a3a 0x16e6a080070032 0x16c00d802b101d) (w 0x16c40780830052 0xac42484c08057 0x6400e80070a4e 0x1d6c12c803c80b7))))))) (q (q (q (q (q (q (w 0x6c014805b0016 0x1c293802b1092 0x149a00ec019003a 0x1c00c82950eb6) (w 0x940474029803a 0x40400e851906f2 0x25f4031402b8032 0x7401285190056)) (q (w 0x6447d80190202 0xcc00d402b8052 0xa5401485250056 0x740128019000e) (w 0x6400e82630053 0x149c6d28efc8057 0x252019c18d0d16 0x9401489630056))) (q (q (w 0x741bd803b003a 0xf61bd801c8077 0xd2019c2810065 0x18e472c403592c6) (w 0x203c01f80350ae2 0xec293803d0066 0x9400c80070a32 0xce0158029003a)) (q (w 0x21a44378b011241 0x40428e885910ce 0x146400c80070052 0x2bcc3e740358066) (w 0xfbc4f384de8077 0x12f41e48139055a 0x2a6c2158833097e 0xacc44a83791532)))) (q (q (q (w 0x1ff401d8b7f10da 0x24dc3a787a70886 0x21bc06c88cb0f76 0x208443288690fce) (w 0x40401a852510b2 0x94014802b0066 0x1c28e8019003a 0x1e28c85ff090a)) (q (w 0x1c44420893d074d 0x766bf80199152 0x1e244be864509b5 0x232c3a7801d070e) (w 0x146442c8d7f000e 0xcbc012836e803b 0x9480c88410fce 0x21b40038d7f003a))) (q (q (w 0x2c1868018803b 0x18641c482e50942 0x1c00e864105be 0x261c09b861a8033) (w 0x3646e68a6d0e3a 0xc4c1a588210fce 0x3c243358bc90016 0xb4c2ff8619092a)) (q (w 0x216400c80070c7a 0x1e00382df0a32 0x662ce90210b49 0xcdc4cb88c70011) (w 0xa60758822803b 0x62015c4010289 0x40a019c525154a 0x1e2a01ac63d154e))))) (q (q (q (q (w 0xf1c014403d81d6 0x1b62014c48f091a 0xd9c1b280470436 0x16e1428242807f) (w 0x1762fc85a70f5d 0xb6043802d17d1 0x28f2030c3c71c15 0x24dc0b740678c72)) (q (w 0x1b4041841a812b 0x6bc26e40978d16 0x1af448789d48143 0x2ce03f8438815f) (w 0x203a05fcc3f103d 0x19c0c940c39b3a 0x3ad403680c2818b 0x232c49b868b130e))) (q (q (w 0x31e1348faa8187 0x2c1d3899902bd 0x16ac04a8b30819f 0x25604183f3049a) (w 0x34ba06ac3451da1 0x3f0a080c005000e 0x17fc5d941099cce 0x315c7a386a28217)) (q (w 0x24aa086c3150636 0x3a9a03dc1f100f6 0x72429940e581ca 0x19c5da410f83a2) (w 0x1c34640678da2 0x44e4c1836a8223 0x45641b851f1069 0x6a08bcd3b1049)))) (q (q (q (w 0x231208cc68b0eba 0x1dc42b3411b83e6 0x4b62ed8d148257 0x2d3a0a2c6db03f9) (w 0x2b0a0a7c51908aa 0xbc0334151800e 0x55e2aa8e9680cf 0x56663288a10781)) (q (w 0x21a4433897b191d 0x21a4795886e82b7 0x2964405889882bf 0x5ae0028db482c3) (w 0x117c05d80b710ad 0x13a05bc2c5148a 0x85c2fd800318e2 0xa246b6875d0446))) (q (q (w 0x9fc68640bb8bb2 0x2a2a0b7c1b703fe 0x3d40b541779e7a 0x23644628f4a830b) (w 0x24ac290418783e6 0x1a8c0c586cd00ee 0x3af40c3825f04ca 0x22c335418783e6)) (q (w 0x1c228863b0952 0x6262ba83a28117 0xef42618451151d 0x36444c41b1800e) (w 0x6ee47289da836b 0x6020dfc5690175 0x78c0c9418186f2 0x7061da8a1706ee)))))) (q (q (q (q (q (w 0x31e42ba8d7f00b9 0x19cc68783790f12 0x18ca02ec5d909aa 0x29620e1cc0d0f3e) (w 0x17745b141c5862a 0x36461741c9841a 0x29b405384de8397 0x4ce465874f0266)) (q (w 0x1720e8cc971899 0xd2c78e405d8512 0x77648884d683a7 0x7660c681d9083d) (w 0x204a0efc2dd1261 0x9442041e38742 0x2407889fe83cb 0x3d4a0f3c025042e))) (q (q (w 0xfb452e41f18bb6 0x142421b84ef03ef 0x240427741fb91c2 0x182a100ca5f07da) (w 0x1a6c36b82ab087e 0x16dc3c0877d0efe 0x4410f81cf0bce 0x90466183d9008a)) (q (w 0x22bc34486e71b6e 0x103c53c89a50f7a 0x1de2008c51f1ee2 0x176440740458c46) (w 0x8460ec85fa840b 0x2962109c2a11c75 0x147c49042159692 0x4b6096886a842f)))) (q (q (q (w 0x22e5d4808b0781 0xd92112c4e310d5 0x89e1578cc5046a 0xabc15182ad030d) (w 0x1ef479f86e7139e 0x328c43541878d12 0xddc5878c768457 0xdec6bf422d8016)) (q (w 0x2834005822d045f 0x2a118c00b1962 0x32c2121ccb1141a 0x8c4048800b0302) (w 0x2bf466f4091820e 0x606005802505fa 0x12c430f889110a1 0x15d423982a111f2))) (q (q (w 0x219466f819305fe 0x9457e83750a4e 0x8cc00d873d0d56 0x2c121835106ee) (w 0x1db416a86c68493 0x337c0878f2d05fe 0x14ac4f6886512f6 0x6c0c0824910d6)) (q (w 0x7b411980250fce 0x1e9c35585e310ce 0x8bc00582430c9e 0x1c40ba86bf0122) (w 0x2a038c00b1962 0x33f4771409186f6 0x35fc0cf88651306 0x606005824306ee))))) (q (q (q (q (w 0x64c295860d17d5 0x944c18ee313da 0x8be00583771afe 0x3ac2124c3750015) (w 0x71c36486e904f2 0xbfc16a82490326 0xe841bb818105fa 0x178c43381ed0016)) (q (w 0x90c65880710122 0x8c400583af0d56 0x1c435f8eb480e3 0x246012882080e3) (w 0x32e443541818016 0x64c21b83c318e6 0x12b4310852710ca 0x8bc2a985750952))) (q (q (w 0x23e4265893906ee 0x35fc3f383510036 0x3441bd822f8016 0x1c4075885101b2) (w 0x8cc43382430302 0x2a038ccb10016 0x224c74b423198f2 0x9265138243918a)) (q (w 0x39e44fa8c0f10a1 0x1c41b2870b126e 0x2d405c88330542 0xe3c60f82cd1042) (w 0xb7c005802506f6 0x3ec443240b98106 0xd7c382839d033e 0x2142131c1811afe)))) (q (q (q (w 0x34406c80eb045e 0x8c44c18865027a 0xa8403882330016 0x64a09ec18110ce) (w 0x67c1c588651306 0x4f4419870504c6 0x2c04180b90302 0x2e643382df0542)) (q (w 0x4f62938d9f0325 0xb3405e863912ce 0x1ec41bd838d183e 0xb7c005802512c6) (w 0x14aa05cc0b9017b 0x942b489ed0e02 0x98c08985fa84c7 0x44e00585d70ad2))) (q (q (w 0x21940cf80830dc5 0x8cc0388d7f0226 0x98e0c087e701b2 0x20cc1c381990ff9) (w 0xa6411681930f9e 0x9641d88229052a 0x20ca0cccd7f0016 0x3444288129045e)) (q (w 0x1b8c6078ec70ffa 0xed45b8817b0f9e 0x20c12086e5126e 0x98c08383510332) (w 0x6040898865033e 0x8cc00588671afe 0x187c435411380e2 0x8b673b800a8333)))))))) (q (q (q (q (q (w 0x48c4288e911ce1 0x243c3d3836915d6 0x9441086df0dc2 0x17f47a685530016) (w 0x308c432819f052a 0x20cc1c780251042 0x2c089807106f6 0x67c1578fde845f)) (q (w 0x98e00580251042 0x2194131822f10d5 0x219c1bd88331846 0x185a117c00b0226) (w 0x44c11780b90d02 0x2192131c52d0a4e 0x98e00582631306 0x1632133c75b10c9))) (q (q (w 0x67c28f82410eea 0x98c435808304ce 0x1c414a822f0b4e 0x2c012882110ce) (w 0x662089c113045a 0x8be21b851d0c06 0x258a131c1130f61 0xf5473e42678226)) (q (w 0xabc435826d92a2 0x20cc3fe81dd06ca 0x9413383511042 0xe3c1bd80b900e2) (w 0xd920eec00b04c6 0x9b443582af1e4e 0x1ff43f38193069e 0x1c401288211066)))) (q (q (q (w 0xe341c7837b0172 0x77400582630712 0x1ae4135842c83bb 0x9411ec241047a) (w 0x98e08980710016 0x20c08981dd12c5 0xc4c310824883bb 0x16342f286f707fa)) (q (w 0x147c12186df13ae 0x6d2121c64f118a 0x4f2057c139015e 0x268209ec9510c72) (w 0xc5c00680d300de 0x331417f824104ba 0x15c42a581950476 0x71c15781dd00e2))) (q (q (w 0x97418b899e80df 0x90c37b85910b1a 0x1f5403788650a3e 0x219c327811300e2) (w 0x1bc43240d3838e 0x34c44787cf0486 0x1be43380710466 0x2aaa069c44504c5)) (q (w 0x2a942b884cf0996 0x1aac03787e701a6 0x1c24383891f139e 0x20cc0c982af06ca) (w 0x1c409e886b0a56 0xe3433981dd0172 0x604005837b0712 0x3a6c6d687e680df))))) (q (q (q (w 0xabc1b2870b126e 0x64c3fe813d10d6 0xe3405c80711066 0x2c1c7837b0712) (w 0x1ec4133806f0302 0x259411f406f8226 0x1d0c39f86e7115e 0xf1c2488071833e)) (q (w 0x143c5d983c08173 0x64a069c9d91e12 0x34da089c0d316aa 0x20c05c41b587be) (w 0x13844fe8f508173 0x6040ca819f10ca 0x2ea4239811283bb 0x2b0a089c00b00de))) (q (q (w 0x16f41bb852900ae 0x34c1e081930c76 0x8cc2b985690aea 0x2d1a02bc00b00de) (w 0x34e2ea800b051e 0x64a11dcb290015 0x15c06982eb1c86 0x15e005806f0baa)) (q (w 0x64c31e81dd185d 0xa6414a80df0f9e 0x34c2fd87e704b2 0x198c23c865f175e) (w 0x1754089885100ae 0x15e005818100de 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(3,16309280983),(5,1572993),(8,21270163236108662985882585866734747686),(12,8781708649256550039720),(13,14966702233),(14,824258249356419210),(15,1080966727188471920),(16,1004398935513636999),(17,8120705079),(18,1581239),(19,1121499123901980838),(20,12618608874393092939858),(21,8966176086146227085451),(22,435807790716356108556700885127),(23,1139547611231649965),(24,16106659887),(25,616567590589369617628396077236),(26,1121529913650462901),(27,1071962825931727014),(28,96723216136084338197930039),(29,19194314774),(30,1288077326143643677),(31,777458383382388615679209488424),(33,38689574096640875436392466),(34,563016481593237611),(37,136352328237121),(38,16644571318),(39,1071953480082833547),(41,73451025178174335816687755),(42,1058442131310518411),(43,9187582063120904888367),(44,9150449853955188408377),(45,8892335047412259610793),(46,8892199941072168656987),(47,9866182799),(48,108203325485551235583762519),(49,100065759723546),(50,1071959527262568463),(51,1139547611231650008),(52,1135039063197958186),(53,131954348761217),(55,15704530991),(56,849299713511516747668388175886),(59,222654258888719),(61,4722830386070548766731),(64,1116998272919207993),(69,9187573041627999568058),(70,9335146994218279608473),(71,981886985563209856),(72,1581110),(73,131954348794031),(74,7084031659498214383642),(75,122607359049743),(76,133605495619799),(77,75264598429080764441837767),(78,1080990361923018823),(80,614090803558139192279955792041),(86,34457448275268036261675048),(87,517963988886544409),(89,27506272503542194532114442),(91,8966135553199758074039),(92,596759033822246006721096310806),(93,616566985978863318833261101231),(94,131957100273793),(95,981886985562406939),(97,1049461320066269206),(98,9335174031209408135340),(99,1360149214235320362),(100,65288783476248604570755222),(101,55616823422429918951276689),(102,34456525938062699905761286),(103,96723216235200369813626927),(106,1121523313090437255),(110,1080995317913796655),(114,11437373171306787553299),(119,25993897478173524536410118),(123,1080899648455303210),(128,1094501167717859475),(129,9187577560622870315190),(132,6899906538517992513686),(133,9298280541962477576307),(134,960732746783178471124440047654),(135,1612345298024603689),(136,16309403863),(138,8634112156672665083962),(139,8634112154473641828406),(140,69521462695449952620183705),(141,91277847448039477437923375),(143,9335174031209676570792),(146,1117012566838542363),(149,15053083657681976754216),(150,1058472919313989746),(151,10552618593928863784974),(153,70374851690515),(157,40686628233238),(158,626472924476844998015682232492),(159,1080983769819512859),(161,1135009920837574749),(162,14905446625006609326090),(163,8080516178031825715357),(166,67103500542408130997485714),(167,1094495120403849351),(168,133606837936343),(169,571983612963129092403693576218),(170,113648177709826069652488308),(171,886401642377635721902182293551),(172,1094503917571219660),(173,109417084915129658790273098),(174,33853944816850376856051752),(175,138554571759663),(176,4612095881731566403606),(177,9187320822455069933703),(179,14832279698),(180,9187573047676252905653),(181,8929061901823173116039),(183,8892172917275381571719),(187,623996742166783320956839018631),(192,1056822),(193,833266548458487961),(194,8929061901823173140615),(195,38690238422652146703327279),(196,1121528814340079785),(197,222104838832168),(204,124258908258418),(205,13208413748962376736809),(206,16980123676),(216,1121529913314828501),(218,8671014676765196492966),(221,1058452027854938254),(223,616566985978876829632143212719),(224,1049444828600205472),(225,2596457950549216114387789847887921),(226,1441220604597821493),(228,9298240006267967332527),(229,2029358046731238055953),(232,71031291772857638706036870),(233,1121523864255766681),(236,71939720392737911536476329),(239,8523229028602338467990),(241,532536),(242,1499200),(243,5030616993865876554747850454548614),(248,8966176092743229816966),(251,7505387883296789250697935456788507),(252,17531121683048928624328710),(253,4126130632636805403974371225820104741190328347),(256,7708211985079540732558256110395490),(258,16175194158),(260,1094498968694907027),(264,72846562335905072721289385),(265,1040432681274695731),(266,940931153109909575861313175617),(267,109412398879118454434881627),(272,98967926169768),(274,9335174026812032729202),(275,777520040665255826518918438959),(277,1017933926738837618),(278,16979918977),(279,97863179329587),(280,12550733953),(285,136901614207105),(286,747788327763868571996120236046),(291,1121528812057993369),(293,9187455941986816770182),(294,3408064),(313,67404514350054094482522262),(329,828762945340530714),(331,76171514118675878886400139),(334,8781474434036232544391),(345,1116992773347606578),(348,130845172359183),(350,981884784526180375),(359,1089987120515678387),(360,15772401710),(363,15503966254),(365,15385107005820423782420),(386,100616656707630),(404,1085468127255666827),(408,1094495670428688586),(409,36270136028414079079350296),(410,12953542780),(466,1121523315976298665),(470,8670811988390934077609),(473,1004398935782244491),(476,216059672625224),(488,8781690634858845749382),(493,4427691511730084937772),(503,3357685765020355543046),(514,8634076146023963771018),(518,1630361895557636173),(521,11437499272096353927190),(524,1085498365838975152),(526,136905573990581),(527,71939720181063231424790694),(531,75264635318068610969821394),(534,8855473083357954695207),(547,75264635367608206870896850),(558,599232500440088166436014022856),(561,599232500440088165882096926854),(569,1121528812863496361),(571,9187482952041386860713),(573,1040455773703315625),(575,995394484165582994),(577,114852565094406983399596124),(581,616563963369134864528970277043),(595,8597218688323234226386),(599,74961592138866218083991577),(605,842273747645841542),(608,1425423),(610,1441220608355999797),(612,119311441690777),(614,139101174333608),(619,157234122432526),(625,9335174031210683580598),(636,8781708621217057087630),(638,74962256293718159898509478),(639,15052962048396000591900),(640,75264524574524632911257745),(643,121510733349021),(645,999917328266371207),(646,157242377297934),(650,8966117539351138853014),(673,1058442681200550027),(674,73148646198845036336513074),(678,1121523315976364201),(687,869295894897623197),(703,5111781311226268831380319266767016),(706,1040432130579177622),(707,8929061902373466005673),(720,9187564047073665360045),(725,3506368),(728,9335151511563212128460),(729,8523413698179507732623),(730,7383589410300383460056998363914283),(737,576524531696025650),(742,69823804974938738677637293),(743,9335174027361318961352),(758,4722884429266077171738),(760,16309174453),(761,1058470172212715693),(791,1040428282691068039),(795,921139219441970303187357696050),(810,75264192524140601371189414),(822,1121523865061097589),(826,86447531024242070625108015),(831,869297544232173721),(834,589330187723301519778324537516),(836,3539072),(839,563016481593196636),(841,68726725247041),(842,544997684231733304),(843,1042418959786412277015595376678),(844,1441278886633414721),(845,213856219643910),(846,13651153631026661179442),(847,216055242899462),(848,218254266155014),(849,213308745809960),(850,222652312666118),(851,224851335921670),(852,224853617901608),(853,3449143),(854,3481969),(856,3547451),(857,4612194984015327617106),(858,70374851567630),(859,157236001693743),(861,3383583),(865,8590147598),(866,3547423),(867,216057524879400),(868,218256548134952),(869,220455571390504),(871,3186983),(873,3186987),(876,32038452888361113923944458),(878,4722659243236857823246),(883,3547439),(885,3186995),(889,3318099),(890,7583834159),(892,10552406893410900901947),(895,3547447),(896,1121529913448865973),(897,157244792987695),(903,1441220604597829680),(908,129361814882706616601763866),(909,3547457),(910,576491542320398358),(912,8486367065094702358570),(915,224306009833544),(918,576520133112717354),(919,3514703),(920,3187027),(922,34456525915544701768908806),(924,1062978719843737770),(925,2351296),(926,3449175),(928,3514711),(930,1058470169796796589),(931,8892402629997260972201),(933,4243142982560129671197),(935,3514715),(937,3431499767861029175324),(938,4722848400468722704410),(939,4722776358269995270214),(940,8191340772507713495179),(942,71939572589096243238879400),(944,1121523864994062489),(945,72544035498877165318299690),(953,138554573144173),(955,8228225255655572308142),(956,68727262290027),(957,508942495779250202),(960,37480832969660159670714408),(961,72846377850447738093035690),(963,8929174493463661822102),(964,138553096110173),(965,157234122432534),(968,42041886288400677170076260665316991146),(970,9335110967619747274927),(978,12482994203),(979,3449191),(980,1558304301049856059),(981,1053912687723634714),(984,16913399937),(987,108207753258106314390429734),(988,576509136654090295),(989,3440768),(990,3473536),(991,28723617905),(992,896373164769245056595105497114),(995,157233854144537),(997,175926222921769),(1003,1094475326912929942),(1005,138548129792113),(1007,891425033308082321392344514600),(1009,117657945169943),(1021,59822521210098784730594229708680224808),(1025,160950038792278780000107315206),(1029,2629919),(1030,9335146978823103701131),(1032,824257699600760999),(1035,532528),(1038,117659959230487),(1047,16175054894),(1060,132506654728361),(1063,981902378725490711),(1065,596759038545220528325115895981),(1066,1094477526070321287),(1067,1094477526070411414),(1070,576496490122526745),(1088,8634076146022420430995),(1091,1058470171944280203),(1093,21475369008),(1094,1094495120471548102),(1098,136354877808745),(1099,8781492448434473517195),(1100,157236270161942),(1102,3449209),(1103,3088705),(1106,13872496542763753201752),(1107,1035947773545725979),(1108,3383424),(1109,563016481593032760),(1110,3099395317540793450536),(1111,3481959),(1112,4722884455657577693222),(1116,544999334170386520),(1117,71031291808897980798419078),(1121,1058448728514674830),(1122,11142297321521979711530),(1123,828762948495417479),(1124,1441214007528063023),(1125,3506304),(1126,2351232),(1127,828762948696744074),(1128,55617339787114704177422384),(1129,108205613165563492789141574),(1131,157236270161934),(1133,1094477525801844870),(1134,282266651374322594358569009170),(1135,11437526296992653131814),(1136,9335052420824926757018),(1137,1094498968963309715),(1141,216198623455821838),(1143,6125552635188981368508883293814790),(1144,8929066404873044705419),(1146,27381342292),(1147,1044962122311065775),(1148,1121523864993988761),(1149,139104396075177),(1150,1058448728514699406),(1151,106115288629401),(1153,73148646198845033249505318),(1154,601709589444483044662576472214),(1155,4722929492202868973616),(1156,120407060603014),(1157,9187573055923462799541),(1158,1035948325248360595),(1159,3416379),(1161,10537107514),(1162,101716906614955),(1164,4612194984015327617050),(1166,8781690611216795689130),(1167,3481903),(1171,1292580925569687590),(1172,28110587807869520008265734),(1173,4722830383870988599310),(1174,4722830383871055749134),(1175,8781442908839042203787),(1176,1040432131183337622),(1177,139103053766856),(1178,3416445),(1179,3514655),(1180,1121530462063755417),(1182,136352328237113),(1183,869293696008708268),(1185,1139547609419407541),(1186,213310893555784),(1187,842269349062525062),(1188,842267148361449518),(1189,8781708627814328426662),(1191,4243016879570600378390),(1192,1139547611231699122),(1196,136905372786864),(1199,8523400165938068603033),(1201,16644964481),(1203,1139547611231699154),(1211,1040432130981970062),(1212,13208413754460270542886),(1213,128658296430691),(1214,14631010331),(1215,1441218405574451217),(1216,1121528812863299737),(1217,132506654875817),(1218,1058470170803527855),(1219,8590114830),(1220,842274297670213779),(1221,1085498366644265136),(1224,3449203),(1225,1072111387911986405949902807054),(1226,8486484158686758821927),(1228,175929444278319),(1233,32340684347767820887670790),(1234,3416435),(1235,11142315338119445266446),(1237,9150639008432972570679),(1238,824250001340702771),(1241,76473229078273864857125019),(1243,9150639005139001606187),(1244,13208332681418425950255),(1245,3121467),(1247,1071985919098314891),(1248,8120705049),(1249,1966097),(1251,1139543212648317098),(1254,8191345281055680061587),(1255,3481963),(1256,139104060407989),(1257,130853629173902),(1258,1414193508872806426),(1259,3416427),(1260,139104932995265),(1261,1058448728581857422),(1264,70372704010282),(1265,614091105973948924137363071015),(1266,136905372786737),(1268,12885286934),(1270,9187564043226314096814),(1271,1711436585461702748),(1272,1085496717980688557),(1273,1094495120404332698),(1274,1094495120403939478),(1276,9187573043827760636039),(1277,986391134678147211),(1280,1071952929722081295),(1281,9298280542513307254996),(1282,5050924178590775604089392517693582),(1283,8634112159971199967296),(1284,9187577558973267247304),(1287,1914056233065988110),(1290,106115221422129),(1291,106115020226720),(1292,16040878255),(1293,17833685210871661313736710),(1294,138555110105300),(1295,16645005533),(1297,131956026245210),(1300,1094477526070542490),(1301,9335137998015013798062),(1304,1121530462131003561),(1306,9335110969269954388122),(1307,133605831188693),(1308,8966135555399117086874),(1310,136905573990569),(1311,999917328870744214),(1312,999919527894032538),(1314,1094498968359362743),(1318,32438948700174),(1321,157783878352922),(1322,8634076146574324023500),(1324,175930249584696),(1327,13356005721448725102666),(1329,1004420377198420115),(1330,12765664862997775466522),(1331,8590319642),(1333,1099011914909311159),(1334,8590147606),(1335,139104932790453),(1336,8590114833),(1337,61057026490673648194666635),(1340,3408000),(1341,869297544769167520),(1343,9597616150),(1344,576517383058546710),(1345,70374851567638),(1347,100616656593031),(1350,1950088878576943126),(1351,8486502191785355919560),(1354,157236001693722),(1357,13208413754460270772294),(1360,116010826260627),(1361,15772475614),(1362,9187550532427432263849),(1363,1121529913046130869),(1364,1396163716999209010),(1368,1139547611231781084),(1370,132506923163821),(1373,9150638968851158327395),(1374,8670969634721743126733),(1375,307042983687456023622700843014),(1376,9298276039463033012434),(1377,16175161566),(1380,70372704010266),(1381,8892389088408227872910),(1382,9187577548526832779416),(1387,19193348113),(1391,8389140528),(1397,13208337187767973240879),(1399,172627285393437),(1400,1540287703315832914),(1401,19193315345),(1402,1288079527045947421),(1403,133605830647955),(1404,133605831123122),(1406,16175128798),(1409,1292583126337929242),(1410,1842129483595890698),(1417,70373106712624),(1418,186368428949510),(1421,13355960682153648021546),(1423,136901614207129),(1424,8966104026351018393747),(1428,136902151184556),(1434,1666466560019808338),(1436,198463056855046),(1438,8590147601),(1440,10552406893410900205585),(1445,8855274888140710928435),(1449,132507124990125),(1450,132506923311277),(1452,33853944816841031007174696),(1455,1085498367650832529),(1458,1139544311555875029),(1459,132506117865645),(1460,111829881506892948957519927),(1461,1378133375638200343),(1462,1085496717980950733),(1464,1085473625417654417),(1466,999917324843294791),(1468,15973703895),(1470,8670960626972128403595),(1471,1121502421430018193),(1473,1071983720075436198),(1474,1540279456910983183),(1476,8929066404872709161106),(1478,63475173277808086433841299),(1480,1080966175620202523),(1481,1666466566462398514),(1482,599233709365912283561411625098),(1485,8633913996085943459883),(1486,1139544862318362829),(1489,132506923630797),(1490,1540294300318351379),(1492,136903762043084),(1494,8781695141208057913558),(1495,136903761952921),(1500,1121523865061171353),(1501,616563963221529386191005606041),(1504,576524531696156754),(1506,842273746773524627),(1514,65288783422205408773849233),(1520,9335174031210750632136),(1522,1067475172176052429),(1523,9335174031209609765079),(1528,15906316456),(1531,819738705199775883),(1537,9335174029561080512725),(1539,15717769847113483013971978),(1542,1842034374364004401),(1543,157236001693710),(1544,34456489031063754745643026),(1548,1121529913046376658),(1555,13355924648406880313355),(1557,1121523315305160857),(1558,12618090910408166268950),(1559,216198623187353617),(1561,139104396099757),(1562,73148203427459771806474379),(1573,8781474434036165386382),(1574,1058448728716075162),(1575,8634076146574324023435),(1576,224854087524358),(1579,1747432393037717551),(1580,222657211752454),(1581,1441222253865246745),(1582,1819489987075645487),(1583,102816485294234),(1593,1121529913046163637),(1596,12953542824),(1599,136903762042904),(1602,9335052420824927109274),(1603,1071953480082612263),(1608,8191340776356541169818),(1611,98416425255046),(1612,8966135548799832473746),(1613,14020102025498824892461),(1614,8486502191235264069766),(1618,1094498968963571893),(1619,73450582456316567458594962),(1620,562985691509047338),(1621,1040432681274695830),(1625,73147133372170714242826386),(1626,1135039063399309484),(1627,1040449725651321031),(1629,31131758528153741401669642),(1631,111829918476942290041921591),(1633,576487143736950822),(1634,11437499272096421175334),(1637,16443654365),(1638,71032730830600308289519770),(1641,93696215596106098189680687),(1647,126456051392551),(1648,134154512908402),(1649,71939794188743396533059756),(1653,9335174031210079281335),(1656,139100771745960),(1657,1071985919098724522),(1659,8590319638),(1662,16443080872),(1668,824256600088977543),(1670,1085464278964977830),(1672,102816283992218),(1676,1071958427885191337),(1677,626472924366146531820909822121),(1678,139104597278893),(1680,139104395583661),(1681,1139539913509036205),(1683,1099011915781652655),(1684,833266548525547670),(1688,183631797108750),(1689,968374537145409671),(1690,8670987648018593210506),(1692,16175194339),(1696,1966224),(1697,8781708627814932406441),(1701,6494042137350181625991),(1702,1040432681274704047),(1703,8228076619823022727334),(1705,1085496717980590253),(1707,9187577558973266985127),(1709,1067475718978773158),(1711,8781704123665549222057),(1712,13577348635934797389872),(1715,1121528814205739184),(1718,1121528814339752105),(1720,1558304301117038618),(1722,13355929156955920621615),(1725,16175055023),(1727,16913465473),(1731,136349643120727),(1735,136353804386393),(1737,3948013091778749390862),(1739,15772401839),(1742,1071984816164249742),(1744,1044952773643403353),(1745,1040430481714544807),(1747,15503966383),(1749,70374851321870),(1750,106114214731921),(1751,175930249584688),(1752,68727597858924),(1753,9298276039463032750258),(1755,13208386729564038815782),(1761,1071953480081793039),(1763,8486502191231237406803),(1766,576510784042360857),(1777,9150639029324163661929),(1778,1630361895557619754),(1779,1139543212849234093),(1784,968375087236792473),(1785,132506990764208),(1789,132506990280809),(1791,842273747646120104),(1792,1135041812513841332),(1793,9298249016208954138736),(1795,9150404784419448447030),(1800,1099011914909573335),(1803,1932092074401251350),(1806,6899906535768945041562),(1807,8670811983992216232071),(1811,6899911046515666509959),(1823,68727597850716),(1830,8671010152272834715817),(1831,71939166783244619765596315),(1834,9298280542513239957673),(1835,62476251402708055010567876863376916520),(1837,11437499272096421175318),(1841,70373710807054),(1843,824254950418882710),(1847,828762948898177171),(1848,119857236893723),(1851,16980123816),(1854,1139547611231748280),(1855,8486484121854260568154),(1856,14630608971),(1861,9150620988537844391975),(1863,3431472739662302363654),(1866,183623408468015),(1867,108203104088588605979025455),(1868,1396163716999208998),(1869,1288061932712206361),(1878,1121523315305357481),(1882,19193520150),(1884,10200997911),(1885,122610243788823),(1890,8781442908838773768327),(1894,297140974715081595626671513649),(1896,1040432681274515591),(1897,6863017558368784269427),(1898,614090803816416128956676489358),(1901,1914089222441812010),(1902,157244793782286),(1903,70372703944730),(1904,213858971246598),(1905,1121530463808970936),(1906,1085498367852257456),(1908,563012083009732650),(1913,72846562317888475188551850),(1916,106114617417881),(1925,213858702778378),(1926,139100301885597),(1929,66524816007216),(1931,21543215118),(1936,576523978181894170),(1937,97315369525304),(1938,13872496542763753201720),(1940,157233853874183),(1942,891425031574052344718489354278),(1943,1085498366912831664),(1944,172629432950834),(1946,767614100285683728870908674075),(1949,69521425950599285541626006),(1951,576519580135342127),(1952,139104396075184),(1953,9335174031210683621558),(1956,950361788171845811),(1959,70370489188366),(1962,1071985917487882413),(1963,1414189110826254383),(1965,777460801234050365134383431720),(1966,4612203994514123972650),(1969,71939831077705953421156391),(1970,824242854582894726),(1974,139104396075057),(1975,1121523314298642585),(1976,576519582752784426),(1977,1010267275345448851108805279782),(1978,7261399777570449922909246547361830),(1983,157236270161967),(1984,2398310943704054120463),(1987,176477723648047),(1994,238052857880624),(1995,70373106638865),(2000,8781492448434943303822),(2003,13208332681419566800943),(2006,130853494702126),(2007,9187451442788792991913),(2008,136905372786861),(2009,869295894427836561),(2013,1139547609419391129),(2024,136905573605465),(2029,576519580135317530),(2030,8781713157805120503947),(2036,76473745663680668939780263),(2039,19647221518752543628550150),(2041,5111783787408652625982233968566452),(2051,12550733981),(2052,134702188298408),(2055,1121524413810245804),(2056,1121528812796190873),(2064,130304208887976),(2065,76473745672675222737191064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefc00585d50b41 0x33f42ba874681a7 0x175402b85bb01a6 0x1f3a02bc00b00de) (w 0x17ec5af82590396 0x19c45d18baf0fce 0x21940cf806f0baa 0x60402b823b1dc6)) (q (w 0x175405c40d38016 0x3b8c432818100de 0x2e625880570476 0x1754119823119c5) (w 0x3b8c2ff852900de 0x15c11d80d30aea 0x21aa089c06f0b76 0x21445d4811302a2))) (q (q (w 0x1dda05cc06f0172 0x1c2089cac3000e 0x2dc457887cf00ea 0x175442884d10882) (w 0x21ac25888650302 0x44c2948b6d10b2 0x8cc0698573077e 0x1bc02b823b1dc6)) (q (w 0x24e475c40718016 0x15c11d818100e2 0x2ebc3f140718172 0x60405c80711752) (w 0x2d5402b823b0cd6 0x1ac02bc06f0016 0x2bc419406b8016 0x20843d8885906f6)))) (q (q (q (w 0x1c6005802500ae 0x1172057c0991561 0x129c601838d201e 0xd4447c84cb1f76) (w 0x2bc43580710fce 0x15c3d88aa30016 0x1a0433540af80de 0x17042df823b1752)) (q (w 0x15c3d8806f015e 0x21ac03887e6815f 0x8cc057801b000e 0x2be4d98a3480e3) (w 0x14a205ccba91a35 0xeec2df80af17c2 0xe2411d81930172 0x15c3d8800b071a))) (q (q (w 0x1c428c806f1546 0x1ff4362803c80e3 0x67c299838f0ed2 0x39f4432851d0aa6) (w 0x20840378f4309c6 0xdec419802510a2 0x8ec00587b100e2 0x67201ec05700d6)) (q (w 0x1ec41bd88330f16 0x214402b882101d6 0x24dc005802500e2 0x214407582ff0dfa) (w 0x20cc01e886b055e 0x20843d8807106f6 0xf6005802500ae 0x944108865033e))))) (q (q (q (q (w 0x15bc0da40af8016 0x2e481186688173 0x65473b8ead0ae2 0x2bc551801b007a) (w 0x1ec4038806b0476 0x1bc119800b00ae 0x35fc47d8e76807b 0x2c01e896300de)) (q (w 0x15e7a08962807b 0x1b42658d9d1771 0x2a540b987e710a2 0x2c01e880f1d36) (w 0x4a40128821126e 0xdec419838f0ffa 0x3d0c3c8406b8016 0x27541b4886b03d2))) (q (q (w 0x1ff4094806b0e16 0x276459488211066 0xe34012819300ae 0x2c1bd8389071e) (w 0x24fc01e880f0bba 0xe241c6803d101e 0x24fc40740578016 0x2c1c4838d007a)) (q (w 0x1764108822c80d7 0xf4407806b12c6 0x1ae005837b00ae 0x3a6c42889390fcd) (w 0x26443038621152a 0x27543858707126e 0xabc1c787fd0476 0x14ac1d288650a3e)))) (q (q (q (w 0x21ac433803d101e 0x2f41c68193027a 0x15c1c4806b13b2 0xe3c3fe81290016) (w 0xdec41981810016 0x1ae6bf80578016 0x21aa037c1c10bf5 0x185c43540719b66)) (q (w 0x17640128ef2815f 0x2c01e880f0512 0x203c144806b12b2 0x15c3d8800b007a) (w 0x2f602b87b08173 0x1ac1da82231651 0x203c00582890172 0x88c05c40d3807a))) (q (q (w 0x19ac2398cfc8227 0x2c05e806b0476 0x303c6e1894e827b 0xabc1b2870b126e) (w 0x2c14480b903d2 0x3ac01e880f0bb2 0x35b411841518302 0x4f6089813c836b)) (q (w 0x176400582890369 0x6d6035803d101e 0x64a0e0d0210bf1 0x44c2fd85750be2) (w 0x4f44c584d108e2 0x294c3c5411380d6 0x1ff40da88330252 0x44c0c0817b01d6)))))) (q (q (q (q (q (w 0x2e40f480bd01a6 0x1ec205cc00b10a2 0xf440780bd8512 0x1ec2069c0570016) (w 0x203c06980b90bb2 0x1ec205cc057007a 0x203c05c80071af6 0x2ea05cc057007a)) (q (w 0x945d489591dca 0x203c2ec81b5027a 0x1ae035800b007a 0x20cc035815110a1) (w 0x1ec405c886b036a 0x203c02b80bd00ae 0x2334005c00b007a 0x29fa02bca95007b))) (q (q (w 0x10ac059406b8016 0x2c36140b3885e 0x2ee080886a8173 0x211a05ec00b130d) (w 0x34e4268845008a 0x4067d8890b0325 0x44e1a98d9d0cdd 0x225a09ec00b14cd)) (q (w 0x9f40c941518d16 0x1a2c48e417b8506 0x1be144806e8303 0xfa0dacde310f5) (w 0x72e0e682af062a 0x29ca02dc34100b5 0x149401a41dd810a 0x84622a886a806b)))) (q (q (q (w 0x21aa116c2bf10d5 0x18f443542318582 0x90e30a886a8477 0x21aa124c61d10d5) (w 0x236c435425d8a4a 0x99e2ff852a84c7 0xeaa136c61310d5 0x18e443542718016)) (q (w 0xa16005865684f3 0x21aa146c00b0cb1 0x116c435429588a6 0xa6e00585ee8533) (w 0x19ea155c00b0cf1 0xb1443542bb8016 0xb06163886a857f 0x21aa161c00b074d))) (q (q (w 0x17fc29442c593e6 0xb262ff8a02858f 0x21aa165ca4510d5 0x2b0443542cd9472) (w 0xb86005871c85ab 0x1ee2174cab110d5 0x2d9443542f78016 0xc06005875685f7)) (q (w 0x21aa181c00b1151 0x2c344408d811a 0xc4600587ba8613 0x232a18bc00b14f1) (w 0x2c3de43238016 0xcf651b886a8677 0x29b219fcaf910d5 0x223443543558016))))) (q (q (q (q (w 0xd665f3886a86af 0x1b721adc00b18b5 0x329c435435d8016 0xdbe652886a86d7) (w 0x21aa1c2cceb10d5 0x31cc43541038206 0xe5e2ff8cb2872b 0x332a1ccc5ff11e1)) (q (w 0x2c458439b8bfe 0xe8e0058bc0873b 0x21aa1d3c95110d5 0x384443543a99a4e) (w 0xebe2ff8e028757 0x39521ddca6b10d5 0x39f443543bd8bfe 0xf2e64c886a877f))) (q (q (w 0x21aa1e6c00b1591 0x2c73143cf93ea 0xf560058f3e87a7 0x21aa1efc00b11a1) (w 0x2c4f043e1954e 0xf9e0058b3c87cb 0x24b21f4c00b1985 0x2c67b43eb8016)) (q (w 0xff60058ede87eb 0x3c82201c00b14e1 0x17fc7f944078016 0x106e7f4886a8813) (w 0x240a210c5ff0b0d 0x238c435442f8bfe 0x10e60058718886b 0x1e1a21fc00b1505)))) (q (q (q (w 0x17fc23144438bfe 0x1146406886a888b 0x21aa029c05310d5 0x17fc61a44539642) (w 0x116657b886a88ab 0x54a22dc00b10b9 0x26443541538016 0x1176005892a8133)) (q (w 0x21aa198c33110d5 0x2c3b1445f8d2e 0x118e0058f9488c3 0x2e52232ca2910d5) (w 0x2c58944718bfe 0x11d6005899288e7 0x380223cc96710d5 0x2c2f6447d8bfe))) (q (q (w 0x10e00580428903 0x2a02246c00b1b99 0x2c6d5448f8016 0x1256380886a8923) (w 0x1cb224cc00b1ee1 0x2c7a7449b8016 0xa4e0058292893b 0x21aa24fc5ff0a89)) (q (w 0x17fc5c444a190ae 0x1296482886a8947 0x170a255c9f910d5 0x215443544bd8016) (w 0x133e0058c9a897f 0x21aa0b4c16910d5 0x3064435409b8136 0xbe017886a89a3))))))) (q (q (q (q (q (q (w 0x21aa062c0c510d5 0x47c43540338066 0x134e0058906823f 0x1d52061c00b0185) (w 0x2c15944db8016 0x137600586b48567 0x21aa003c00710d5 0x2c047402b8056)) (q (w 0x18e0058062811f 0x1ea104c20910d5 0x444435407b8016 0x13860058f228223) (w 0x3f6a271c00b1f2d 0x56443544eb8016 0x13ee00587aa82b3 0x6120b5c5ff02d5))) (q (q (w 0x19c43541858bfe 0x143e28a886a80cf 0x21aa167c5ff059d 0x2c0e1417782ee) (w 0x6c60d8886a8387 0x21aa05bc0b710d5 0x2c099414f829e 0x7c60f8886a8267)) (q (w 0x852008c00b0021 0x22c43542158016 0x2e00581868117 0x21aa080c10110d5) (w 0xd443541878fae 0xd8c10d888a806b 0xc6c18a82f10d46 0x21021b1c6b10e36)))) (q (q (q (w 0x1764037451182be 0x144e108840480df 0x78a28ac6230519 0x177c76a4521863a) (w 0xcec28f8eda8a4b 0x126c73f858c8a53 0xaaa295c33b139e 0xaa47ab453b9376)) (q (w 0x151618486b10a83 0xa6a2a3c5551b6d 0x3a5c40c43db87b6 0x206a2a4c837106a) (w 0x152e42188451d2e 0xc4226dc2af09b5 0x90a2b0cc2d0e7a 0xfec1984565886e))) (q (q (w 0x1c4c49a82aa8acf 0x15b63c2829a8ad7 0x15be2e38d3916a5 0x30ba2bacf131081) (w 0x15d43ec80eb13c6 0xa44147827f101e 0xa3e2e382ed04b2 0x2bac148c8af0675)) (q (w 0x205443b85fd0aa6 0x17e42eb85d910a2 0x37ec22f45758b8e 0x210466f88650622) (w 0x15d41c6880f05da 0xa3c2fc85d90bae 0xa3e49985c710a2 0x15bc1478a1f0755))))) (q (q (q (q (w 0xf2c22c84ec851f 0xa8c1308c068797 0x9c44d380e500f6 0x219c66f886507aa) (w 0x21444198841127a 0x1bfc373871b05da 0x348440782190612 0x175469c83cb0422)) (q (w 0xe0c1c68de70d16 0xa3e147822905da 0xa3c151c5d71865 0x8a46b385ce851f) (w 0x171c147802f0a0a 0x171c6b38932805f 0x4a4203428f8452 0x1d603a83ea8797))) (q (q (w 0x182409184371909 0x203c2a482af080e 0x15cc619868b0bb2 0x1e9c31082ed0aa6) (w 0xb1c4e383111322 0xe0c68e8fb10446 0x8a42fe802f051e 0x1640f1428f8b8e)) (q (w 0x334c438445f905a 0xd941ea89b7108a 0x1bfc358845f055e 0x3484515880f0612) (w 0xe0c1c682ed058e 0xbe151802f051e 0x18da147c4410979 0x1aa43cd87710ff6)))) (q (q (q (w 0xa8e18a831b0d96 0x7fc3ae445f83c6 0xb0a2a4c18d0bb2 0x15be18f828d113e) (w 0xbe1c9802f1ce1 0x176443384eb101d 0x8a40178c331e82 0x15d612c8816805f)) (q (w 0xbe01783831065 0x8ac22c80b5079d 0x11bc1d1436b86d6 0x32fc410443b8876) (w 0x80c133445990b2 0x1a2c12a82510b66 0x99a2bbc1b90326 0xf4600483d1041e))) (q (q (w 0xb0a23ac0d108e9 0x385c191457b863e 0x1606069884a8afb 0x161e4f78935062d) (w 0x78a149c3130525 0x3f40b545918626 0x1d613580748b27 0x9ae44c81391605)) (q (w 0x13322cacbf10bf1 0x13361c683b50502 0x18a2cbc3030f09 0xddc41985998252) (w 0xd3c0c9838b0ffa 0xd26012834906a2 0xdd424a83cb1065 0x1ff414d81930aa6)))))) (q (q (q (q (q (w 0x157c12c828104f6 0x1dcc2cb8349076a 0x9ee43480251042 0x9ec266838d1651) (w 0x3c9427e886484f7 0x95a1a4c2670c46 0x1494432406b80d6 0x21a412c82451ac2)) (q (w 0x163428e8a1710da 0xd241d4806b03d2 0x6541c4886f0ee6 0x1aac3c289d705fa) (w 0xc441818317113a 0xb9c16e87e701b2 0x219c4348821068e 0xc4c13d886d004a))) (q (q (w 0x9161c6807080d7 0x91428e8e8114bd 0xa840688007094a 0x3a6417c82fd10a2) (w 0x21bc1898037032a 0xc5c4eb83110d56 0x9ec0358193071a 0x219c43480251042)) (q (w 0xa845778832806f 0xe2c03883770ffa 0xc2435880371432 0x9ec0358193071a) (w 0x64c1c6886f008a 0x21b4433886900d6 0x27c01d403784f6 0xc2436280bd00da)))) (q (q (q (w 0x1f9c06c81e103b6 0x944108037069a 0x1ae2af87fc806f 0x27e05782eb00e1) (w 0x1a340038a9510a1 0x14742c683611432 0x275c1918937013e 0x20cc3b98821062e)) (q (w 0x9413d8037099a 0x2bbc035409f90ce 0xc24358809f00d7 0x1aa04fc0371066) (w 0x1ac4419809f0542 0xdc53d80370612 0xdc266886f008a 0x219c434827b10da))) (q (q (w 0x1bc6af8594806f 0xdc14485d9076a 0x17ec63c81be806f 0xa242ec80251ada) (w 0x21645bc885080d7 0x24dc036805d181e 0x15fc1918d9d03b2 0x1764410886f0bf6)) (q (w 0x17603580250512 0x2a54203811110a1 0x1ff41918129126e 0x20841bd838f1066) (w 0x88c3c1406f804a 0x176403785fb00ba 0x1c202ec0250512 0x293429e82a1055e))))) (q (q (q (q (w 0x20cc3fe8d0d00da 0xe2c11189d30bf6 0x20840c8838d06ee 0x1ac14485d9004a) (w 0xabc057406b80ba 0x94c29e806d149a 0xff2037c5d91a1a 0x1ff4094806f03d2)) (q (w 0x20cc16f838705d6 0x17ec4c18c790326 0x9414485d91042 0x1a3202ec06b00ba) (w 0x1ae41080bd1d76 0x251c7ae82990491 0x94c76281e906da 0x18843c4806b00da))) (q (q (w 0xde443787790b0e 0x174434837b18f2 0x94432852710ce 0x21b2035c0370762) (w 0x99c63c8045074a 0x21bc035886910ce 0x368c12a406f80ba 0x2144607806d06ea)) (q (w 0x1bc3468377000e 0x2084191893700d6 0xdec02e8093004a 0x1ff40be803a80d7) (w 0xc8c1aa89370252 0x94410885101d6 0x1be01b806b1066 0x20cc21f8b7910b1)))) (q (q (q (w 0x1f9c0bf86f880e3 0xc8c038893701b2 0x1bc41980251042 0x1ff2035c03700d6) (w 0x940be817f0b32 0x100c5a08eb880df 0xc8c49b806f0f9e 0x1c601288211066)) (q (w 0xcd2049c05d1a81 0x1c4345897b0402 0x275c18187ad006e 0x21a403585df062e) (w 0x144a04fc86700ba 0x27c10483cf17ee 0x1a2c031812312fa 0x9403580711432))) (q (q (w 0xdc049817f02fa 0x2bd404f844c80c7 0x43fe897d0e66 0x1e403f812302fa) (w 0x119c05589370f9e 0x1efc20180bd06aa 0xf1c437848f0afa 0x18c428837b01d6)) (q (w 0x1ac2ef886500e2 0x208401b805d10d2 0x2c542264037804a 0x123c2be84670156) (w 0xd54020807f078e 0x11bc766405d817a 0x1de42c381e3102e 0xce4713802680c7)))))))) (q (q (q (q (q (q (q (w 0xbcc239406b8322 0x29640e58dae80e3 0xc7c7b682708127 0x19c5ce8ba8813f) (w 0x28040ba40af84f2 0x64638d86c504e2 0x221c45d81490011 0x1ac0b141bf836e)) (q (w 0x58e28b8a5480d7 0x23fc0ecc06d13a5 0xd54362881d09ae 0x4a409e88090612) (w 0x2de401288190fea 0x1e409b817283b7 0x2be04c80ae83c3 0x9163f380d906a9))) (q (q (w 0x352a003c0070a35 0x202c138424984fa 0x191c1e0425382e6 0x274c62f819284e3) (w 0x9ee2ee820d11fa 0x350a16eca5302e1 0x1a2c4a542e78d16 0x1cf45c280bc866b)) (q (w 0x19542a743498622 0x15c434583430366 0xdb61fa880e8367 0x2a921c3c13905b9) (w 0x9843c0438984ba 0x44210fc21f04d2 0x1c4406741118bb6 0xe2e1d080cf8606)))) (q (q (q (w 0x156c29883d70509 0x137c0208e8e871b 0x12cc1f783d309b2 0x40221d0c441096e) (w 0x40c27281990be6 0xce345825d0066 0x1ff43e7812907cd 0xa4c0f141039066)) (q (w 0xe9601e803a8527 0x135a1d4c1290525 0x24dc12c81e9012e 0x4a4191881707fa) (w 0x34d44df83988763 0x48c13d43cb8d16 0xf5e6078a9500da 0x12ea1f7c3451775))) (q (q (w 0x52c0044297852e 0x7347ad44038292 0x1c6c358888b0586 0xc8c49b86b6889b) (w 0x269c7c083e888df 0x21ea1f4c33b123e 0x3cc25444958a3e 0x129628c850e81e7)) (q (w 0xe5a25bc5dd09f1 0x14642894397804a 0x136615882fe899b 0x3c411083d10459) (w 0x3546558d4d12be 0xd144bb81b90366 0x6ce00d85190d16 0x13b2110c0eb091d))))) (q (q (q (q (w 0x8241b5448f8422 0x1a545ba89788413 0x162c10e81f889f3 0x36da0fcc3f31bca) (w 0x48c09e421d8522 0x13f625883488523 0x143e0e6821b1821 0xd9a289c6bb02e1)) (q (w 0x234a292c2c3135a 0x14f621a82c10a3a 0x229457886210ac9 0x156e1fb8c268a9f) (w 0x18c406082a705b5 0x1a7c1dc86c7064e 0x1a8a060c1a50daa 0x11c1b341a59e16))) (q (q (w 0xbc41aa42a786ca 0x77414f42db879a 0x4820eec20f1eaa 0x203a090c353175e) (w 0x44294429f827a 0xee6041845c86a7 0x3f722b2c3c707a5 0x2d2c413420f841e)) (q (w 0x77e0ef8caa8aff 0xad22c3cd29061d 0x4e4416435b86b6 0x1c442bd458b907e) (w 0x205c15c82fe8b2b 0x165e18486ff055e 0x235c44c807f01dd 0x7a404b459983c2)))) (q (q (q (w 0xc8c49b81730902 0x1f3c14388408b37 0x96400d8073102e 0x4e42cd824509ba) (w 0x210409c82928b37 0x21642cd8821004a 0x166e4198519000e 0x316462e832503c5)) (q (w 0x6c3f380bd01ae 0x216401288410466 0x11dc80340d78a32 0x14644be80d7101e) (w 0x387206bc59b0172 0x219223bc19303fe 0x219c0f4847b1636 0xeb41398d4f04ce))) (q (q (w 0xdf423b818d0356 0xeb64e087e684e7 0x273c06882730036 0x35c436833b017a) (w 0x1c05c812312fa 0x21042cd851910b2 0x205c42040b9804a 0x2e4139c02501af)) (q (w 0xfcc4bd84988173 0x83412a88670372 0x20c04b880f03d2 0x1c34580b900da) (w 0x2e62cd851910b2 0x274449e895900d1 0x13ec3e084f505f2 0x7a4433849b0b4e)))))) (q (q (q (q (q (w 0x25f223bc82110b2 0x6bc0c9847706fa 0x219c1f9849912f6 0x7a40ff8195006e) (w 0x1b404b825513b6 0xc8c3a788590d16 0xcec4e783090dfe 0xdf60d79006812f)) (q (w 0x219c2a883f31a61 0x1a2c1be833504ce 0x219c4bd81f886fb 0x1ff41be82c70796) (w 0x2f424880e701c2 0x1cbc1af880f012e 0x24dc0f0833b139e 0x25e42c88210646))) (q (q (w 0x8cc3e3801b0fcd 0x20841918937012e 0x166c28c80070172 0x25e06c83f4800f) (w 0x1f9c04b82731041 0x1c12c880f0036 0x21042ba80068173 0xbac49c4273804a)) (q (w 0x3c4c239886d0626 0x1f3c143817b1082 0x2e4003825915ae 0x9cc4108323126e) (w 0x25f41bc80d686fb 0x1c12c859b06fa 0xc7423940d78a32 0x36401d82871082)))) (q (q (q (w 0xc8c49b80d70fce 0x96405c82731042 0x1dc0c54007800e 0x337c54683088173) (w 0x9ce1ff8f5481af 0xb521bec5070acd 0x245412b42d58a4e 0x28fc1e0425584aa)) (q (w 0x132c0334257800e 0xffe127880e8797 0xfba23bc0070d19 0x16fc17443ef800e) (w 0x1a8439483f885d3 0x11ee50a83ea87f3 0x1262248c07f18a1 0xb2224dc0470092))) (q (q (w 0x952164c6670c8e 0x203c0368da103aa 0x1a2c1fa80bd0186 0xb9c7d740c3800e) (w 0x1c28d41d58f2a 0x1466175866a85cf 0x7fc40745518672 0x107611d841c83ff)) (q (w 0xa5e14b84031a21 0x852201c9431e19 0x1c9c201886f0822 0x4d4098807f0d4e) (w 0x2f438887ad0ffa 0x20cc18183b106aa 0x12d425c8d8f0962 0x1f9c06d80251082))))) (q (q (q (q (w 0x33c2201c00710a2 0x1c6c784030aa2 0x6dc03244118962 0xfd414b880f017a) (w 0x100c2a881930822 0x12c434582e701b6 0x1c42887e71b1e 0xc4c0be855e80cb)) (q (w 0xb8401d87fd1082 0x24dc094880f0b2e 0x91404b80bd055e 0x37c34588330646) (w 0x210201dc00710a2 0x24dc1eb80370a42 0xec1fa8323101e 0x1f9c032882101be))) (q (q (w 0x30a01dc00710a2 0x214401d818f01b6 0x3eb201dc7e7000e 0x1a2c05e83f500da) (w 0x21443f380db0326 0x1c6c7803b083a 0x1a2c1c440658962 0x1074061806481bf)) (q (w 0x1f9c6c784b101b6 0xee00388510076 0x8ba032c2e50a31 0x67c7d382ff0542) (w 0x5f606d83488187 0x203a0c7c5090ff9 0xae474c422f84f6 0xb860038850852f)))) (q (q (q (w 0xb82172c56110b1 0xf0201dc03b02fa 0xa54268417d8916 0x9745d680de8713) (w 0x37e003868b0ae2 0x13440cc817d0065 0x641fd84e502b2 0xce34580df04ba)) (q (w 0x2201dc03b0fcd 0x1b418981511312 0xec34581750322 0x32ac07883d081bf) (w 0x1b418989771da2 0x1c34581750322 0x11ca0a8c1b90076 0x1a2c49e8841052e))) (q (q (w 0x24dc60783090dfe 0xb0a0bec8210646 0xf5c35d8711127a 0x15dc18984e08323) (w 0x3442c28cab03be 0x6c00381e502a2 0xc8c49b83090076 0xa5e170817d02a3)) (q (w 0x1b403289d30325 0x64a1e8c68b017a 0x1f3c4198fa100ca 0x303c579806d0b2e) (w 0x1a2c420882101d6 0x214419189370036 0x12c4615800702a2 0x2162032c03b052e))))))) (q (q (q (q (q (q (w 0xd2442842978f4a 0x2082032c065000e 0x214403283d781d6 0x396a032c00702a2) (w 0x4d424e41518396 0x69c36a869f00f2 0xabc72d82ff0642 0x3220d3c3090dfe)) (q (w 0x21246a040c98696 0xec0c18ed28397 0x230a0c1c1930356 0x6fc084829d0112) (w 0x1a2c00e8183041a 0x128a0c1c8870076 0x2614274827b00be 0x3c4733427b841a))) (q (q (w 0xec00e80091596 0x221c01d81850112 0x20cc0c1827a853b 0x1c28d803b0036) (w 0xd7c14e817c8307 0xec00d8ab50306 0x1c428851b058e 0x60e3e789c300ca)) (q (w 0xec00e805b0325 0x104a14ec88700b7 0xa740be440381d6 0x1c28d8ab505c2) (w 0xec00d8065058e 0x13a470f81d0853b 0x1d144c281bf0212 0x6c41988870076)))) (q (q (q (w 0x1c28d82c70076 0x20cc0c88820837f 0x1c0df88511082 0x60c032803b0036) (w 0x356c10187388307 0x25e473381950326 0x2400e83c701e2 0x614434886d10ca)) (q (w 0x6c163851b110e 0x1c18887a70076 0x60c1af885102fa 0x60e0038065053a) (w 0x74c335857304e1 0x91c5d78193163e 0x60c6a98b6d0076 0x1c28d803b0036))) (q (q (w 0x64a0c2c065058e 0x7421084091a46 0x646163803b068a 0x20840758151102d) (w 0xc5c48788411066 0x6440a8c3090dfe 0x60c2c1823310a2 0x146c01d801b110e)) (q (w 0x1940c282c7000e 0x300c0ea81928323 0x724679837f175e 0x6140c8820d0e8a) (w 0x1c345851b0306 0x194163803b0036 0xec1a084208307 0x9fc34587b6830b))))) (q (q (q (q (w 0xa2c06883a48323 0x1a2c0c9841f0b0e 0x17da0dfc03b0036 0x6540df827f1ab6) (w 0xf1c298839d0aa6 0x1e9c433886512f6 0x60c032868b0622 0x6c0c2800710a2)) (q (w 0x3d406f41858076 0x37e01d801b01a2 0x2f140b783b30011 0xec00d80df0212) (w 0x6541e3839c81bf 0xc8c184893701be 0x2144420886710ca 0x60c0038065030a))) (q (q (w 0x3aec2cb80bc81bf 0xc5c4d28b6910b2 0x2104419882112f6 0x21440c180650d16) (w 0xb2207ac00701be 0x64c2988a6f0aa6 0xf4424480eb022e 0x1c18887a710a2)) (q (w 0x9fc2a441098962 0x12c44c0810882df 0x5bc0c1817d0442 0x208407a803b0036) (w 0x219400380df10a2 0xb8c76940df80ca 0x154c1a2830b0cd2 0xe74298886d032a)))) (q (q (q (w 0x214401d83c700c2 0x3d618887a7000e 0x21b40ca8345004d 0x3d41e38061073a) (w 0x219c432886912f6 0xc443d3803b10a2 0x60c003806501be 0xf44036811281eb)) (q (w 0xec34580eb181e 0x12c4084c323126e 0x1841e3886d05ee 0xc443d3803b0036) (w 0x60c433800710a2 0x37c434806510ca 0x24a032c0f51042 0xc5c48783030e22))) (q (q (w 0xd1c5b381928127 0x2124144803b16e2 0x37c63c810281bf 0x19401d8ef91092) (w 0x20843a5883281bf 0x5fc1da83130ffa 0x214401d8103050e 0x3d60038065004a)) (q (w 0x31e2089cef90075 0x19408980f51c9a 0x60e1bb806482df 0x2820c2c37500c9) (w 0x60c0c28193077a 0x44c06f80f506f6 0x5bc0328267000e 0x462050c03b0036)))))) (q (q (q (q (q (w 0xa24012868b0382 0x5fc50b803b0036 0xec00d82891b5a 0x19477c80f481bf) (w 0xda07ac03b0036 0xb1c01280df04f6 0x3d4173803b0036 0xda06fc0650142)) (q (w 0xec00d82c70392 0x28407a837b01be 0x8b4185406580ca 0x19401d81b9066e) (w 0xd2c11d8ee28143 0x214a06fc0650076 0x34428940f584fe 0x21a434c81530e22))) (q (q (w 0x2a1c1948f648227 0x32aa08cc03b1cce 0x18c433416f84aa 0x21a40c2c86f0307) (w 0x79c1608930837f 0x353c0c0862f0012 0x6e40c9827d009e 0x2562027c0650d16)) (q (w 0x60601d801b04fa 0xa0c01081f1083d 0x1c345818d035e 0x8601d801b00ca) (w 0x1ff441983b11081 0x6c050804c831b 0x70c2b640a18076 0x1dcc181855310de)))) (q (q (q (w 0xd2c334839110d2 0x193c01a823b01be 0x19416988410142 0x17ca01ac18d0076) (w 0xec00d806504ba 0x1a2c07a40a18326 0x13c6a0803b0036 0x2840c9803b0036)) (q (w 0x1c428817d006a 0x242402884f0809f 0x141c160800904da 0x3dbc2e681b312be) (w 0x194003834501aa 0x146173803b0036 0xd40c98fb11a81 0x18c41340a1809e))) (q (q (w 0x303a06ac81b104a 0x24dc06a868b03b2 0x214405081810646 0x6c019864f000e) (w 0x1441c9886f0076 0xd40c9818d00ca 0x72a019c2e7009e 0xec00d80330042)) (q (w 0xa0c2a180088043 0x3c46a0803b0036 0xce7338a870232 0x2ad4145854300b5) (w 0x742ba8542806b 0x233a027c03b0036 0x21c00482c10b22 0x13c0c984b700aa))))) (q (q (q (q (w 0xec00d81031082 0x174432404f80ca 0xec0c380d100a3 0x84003885109aa) (w 0x350202dc2e700ca 0x6c02d8193156a 0x7742a1405b8076 0x7446389090802)) (q (w 0xec00d868b066e 0x5045c6401d85ce 0x2414c82c101e2 0x64c13e8055005a) (w 0x16c0bc8035003a 0xb9c01d801b009e 0xec00d803300ca 0x21941eb805c803b))) (q (q (w 0x1354032801d0067 0x84003885105ce 0x17e47b18190803b 0x2144345828b0d0a) (w 0x10c40604035800e 0x159409a81910816 0x1cc56b897f10d2 0xec00d82330866)) (q (w 0x174074831710da 0xb9c26a806510ca 0xc2438d8323126e 0x13e10c83110f4e) (w 0x21a40048c8712f1 0x5e401a827d005a 0x61c0c9804f0f9e 0x1ff406887a71cce)))) (q (q (q (w 0xea41e3805d0622 0x2104419886510da 0x135401d801b0d16 0x10d4176800710a2) (w 0x194010801d0a4e 0x5f4428402d85ce 0xb60168007006b 0x5ec625892f0325)) (q (w 0xaaa027c68b010a 0x644434405b85b2 0xc3c2198193032a 0x3443e787a71cce) (w 0x2402e804f0622 0xf8421a88c710ca 0xec00d8065068a 0x149c003885109aa))) (q (q (w 0xb401082e7003a 0x208475d805c803b 0x1354032801d10ca 0x84173800710a2) (w 0x3c453184a0803b 0xafc4fd8d090012 0xec00d8065000e 0x7401a802185ce)) (q (w 0x42400d402d800e 0x13f400388510076 0xb9c01688211d76 0x1c00e802110a2) (w 0x317c2738ce0803b 0xb9c032823105d6 0x8601d801b041a 0x76c0ca8927181d))))))))) (q (q (q (q (q (q (q (q (w 0x274c111806d04a2 0x285c1da81930626 0x40c1438dad02fe 0xb9c01d801b0d16) (w 0xb600e800710a2 0x6c143817f0cfd 0x6a01ac01d0076 0xb400e803b1df2)) (q (w 0x32d4797811c805b 0x83c1368b7d08fe 0x31340448105110e 0xcd472781ad03ae) (w 0x34641bc828100be 0x8410681930376 0x9417380650d16 0x741bb800706f6))) (q (q (w 0xb401a803b0036 0x7401d801b006e 0x148c353875e800f 0x7635388f48037) (w 0x860dc81df02dd 0x82016c00715f9 0xd540b980d100da 0x365a010c323126e)) (q (w 0x4444284035800e 0x13e0038d7a8077 0x203a02fc0d102a5 0xc4c1094065809e) (w 0x1af448781611e62 0x17e09c805f1132 0x2a8a01dc0eb0075 0x177c0104087800e)))) (q (q (q (w 0x369a010c13d101e 0x1c4434c4089800e 0x4f416840a18d76 0x356003868c8183) (w 0x9d403c807f1005 0x37e40b80bd04de 0x20aa078c035101d 0x15ec41040f58af6)) (q (w 0x4160f783648207 0xb0a084c3d5101d 0xc0c388812905b6 0x466044880e8223) (w 0x47601688690dea 0x20820a0c3cf10a1 0x7cc22640238046 0x47608e884082a7))) (q (q (w 0x5be05e849106a9 0x222a0bdc6f51071 0x21620bec1731fde 0x3a04532418189f6) (w 0x365c515418790b2 0x636003811d058e 0x15144d381a102f9 0x203c43388650106)) (q (w 0x24dc1818711009e 0x20cc18486e70646 0x21b20c6c11d031a 0x64618187110af6) (w 0x7da0d6c1e9049d 0x7ec3fe41af886e 0x6ce00381230252 0x2a840ca831309f1))))) (q (q (q (q (w 0x164c64e84450886 0xf1c1d041b9800e 0x6ee071844115e2 0x189c10d87cb0db1) (w 0x20840aa84811e26 0x3440dd88510372 0x10fc0f0880f00fe 0x2194381886909ba)) (q (w 0x63442c829710da 0x24dc18187a30e22 0x1e9c191874f0e82 0x1a8a0dcc11d0622) (w 0x160c0dc41bb9dc2 0x164c00441b99066 0x5b42b241c1921a 0x13bc21b83ed0afa))) (q (q (w 0x4a43fe850911c2 0x70e00383c70246 0x70c1aa80d10a49 0x21441e38979032a) (w 0x219416388870382 0x1e9c41983030e22 0x72618486b10622 0x189c3128c0d11e9)) (q (w 0x72441081551e26 0x6e443686f5101e 0xc0c3d1818d10d2 0x10f44a241b9823a) (w 0xf1420681330d36 0x604740855b0f52 0x219c42c83230e9e 0x21a454d8547002e)))) (q (q (q (w 0x219c419886d10ca 0xc443d3897b052e 0x6340dc824d13ae 0x10940b94181823a) (w 0x219443481b31536 0x25ec433883310da 0x1e9c4c889d70302 0xc8c188824d126e)) (q (w 0x60608e818d0372 0xaec155832d02b9 0x188c52c8adf098a 0x1c443d6886d10de) (w 0x178c2c181810606 0xa846f8885082bb 0xcbc01f8e570fce 0x9d42368313064e))) (q (q (w 0x78c41087a30d62 0xc0c1848adf1c7e 0x22e42aa8db10ade 0x21a4437815f0c46) (w 0x574419886d10ca 0x5760c0811d0b06 0x57e0f785ad0b19 0x73420684691159)) (q (w 0x38fc262838d099e 0x1eb43d389d703c6 0x2b7c1d187110f46 0x188c1818311049a) (w 0x219c436886510de 0x4740c0815d12f6 0x6062b582c282bb 0x162a0c6c0071585)))))) (q (q (q (q (q (w 0x6e6003812309de 0xf3405282a90085 0x574420404386aa 0x23840d781b882bb) (w 0x162c09487f90a12 0xc444c8882d0246 0x6be003824d13ae 0x20841b5809f0a4d)) (q (w 0x1c47087fc813f 0x4740e188648373 0x6e40ae821110a2 0xa5c41981230252) (w 0x3ac0a041b990de 0x4f4417414181a2 0x8b412a41c9800e 0x17740db8d33061e))) (q (q (w 0x9bc40141cb81fa 0x74640b807904ea 0x216421b842309bd 0x1c03681cb193a) (w 0xc8c3a78083101e 0xf40b8817301a2 0x10dc25780ee807b 0x21641f987a90266)) (q (w 0xc8c3a7848510ce 0x3403c800701a2 0x24dc0b9852705f6 0x57417683550646) (w 0x20cc08e803d023a 0x30201ec15d0372 0x121c2a740c1800e 0x21a443288590f52)))) (q (q (q (w 0x1d3c060852710ce 0xc8c1aa87a30e82 0x47401e88510606 0x20cc43681c902ba) (w 0x8e43680230372 0x21ba01ecb150895 0x72c26040238046 0xc8c49b817300da)) (q (w 0xd540688211193a 0xa841e641d3800e 0x74e0e985270456 0x153c35384b311e9) (w 0x1c627800883ab 0x219403c81d483af 0x304293886d10d2 0x343a083030f46))) (q (q (w 0x38c191893702e6 0xd540e481d310a2 0x6e40ae811d1066 0x12c434a41c98046) (w 0x27c252883903a7 0x206402c80eb10a2 0x57408e883b106a 0xfec293409f81a2)) (q (w 0x8441b5833104ae 0x21443f78509011a 0x44407580d9100a 0x2082046c0d11052) (w 0x40c04641d5952a 0x1c440ae8023013e 0x4740e483550606 0xdf4264408d8372))))) (q (q (q (q (w 0xdac2528a3f0a4e 0x201c42887f10422 0x20ac08880eb01b2 0xd54068808d107a) (w 0x6e40ae811d0392 0x72a011c0070046 0x294287408d829e 0x3cc41b48a591b5e)) (q (w 0x1af435d890f0e22 0xa5c060409f8272 0x4dc0d187348183 0x16454a8e991552) (w 0x47441a88311032 0x13dc01e405982ba 0xfcc6b8813309be 0x5cc006874f00f2))) (q (q (w 0xa5c1aa8323126e 0x3040118831106e 0xa4a081c48502ba 0xe20a7c833052e) (w 0x207a01cc0bf0272 0xf3416d80a50b32 0x204083803906aa 0x24dc242810314b2)) (q (w 0x8c18187110646 0x131402c4081829e 0xe40ea40599076 0x1aac040885100b2) (w 0xc8c1888711126e 0xe6011814f0606 0x131403b8c5d102d 0xfe202cc3030e22)))) (q (q (q (w 0x126214840b0092 0x24281840105a9 0x3e407e83ad100a 0x114c1e782c5091e) (w 0x20600381230422 0xadc654821b0315 0x3a400086a50dda 0xc9c56f81cd00a2)) (q (w 0x4d426a82ed03c6 0x20443688510262 0x57408e86730252 0xe601188330072) (w 0x73419380a511b9 0x78c1aa83cd07fa 0xe4176886d15be 0x8e011815d1066))) (q (q (w 0x12a01cc05710a1 0x8b440840238046 0x2102025c30d061e 0x62408040238046) (w 0x99c47b40518bae 0x206089883280af 0x3e6364877f0b69 0xcac19287110536)) (q (w 0x118c12986bb0f1a 0x20c381826911d6 0x1f9c10c8081101e 0x154c4a183ef0326) (w 0x21a414b88330ae2 0x137400681d08103 0x204006c82101be 0x20cc42c88690856))))))) (q (q (q (q (q (q (w 0x542040c02d0046 0xa5c0c38f7f0042 0x24dc3a7883310b2 0x8604088510646) (w 0xcac19280f907b5 0x94c356871103d6 0x9a436086bb11d6 0x21a43f388d70856)) (q (w 0x20c4198859052e 0x14b43278089101e 0x8c040c4cb005a 0xc440740f98042) (w 0x34407588211956 0x199407c885105ca 0xb401180210962 0x1c6cb80568043))) (q (q (w 0x15c3bd880e80af 0xc4c016829710d2 0x3e601180210cde 0x20cc42c800d10d1) (w 0x20401680f9001b 0x1c0c0bd40818046 0xc8c49b8057101e 0x188422c883280af)) (q (w 0x214418889910cce 0x3ac17240f980ae 0x15c07c84b11042 0x8c010808110a2) (w 0x3e1c4074021805a 0x21bc434805f0d32 0x3402bc83310b2 0x3dfa006c02d0042)))) (q (q (q (w 0x20cc42c88690142 0xf2a010c089101e 0x116c3f380390132 0x8601082971042) (w 0x8c016800d00ae 0x15e03f8f288073 0x208421f803b0305 0x20cc42c886f10d2)) (q (w 0xb400680210072 0x2142006c0230c9e 0x22a010c16b1b8e 0x37cc2fd85bb0ae6) (w 0x4c465d40398baa 0x3ec05d405f826a 0xba45d480668103 0x6ac24b830e8117))) (q (q (w 0x19c08f84790686 0x61c01087a880cf 0x4f43a780d1101e 0x2164419832306aa) (w 0x860038867052e 0x1c0c0f9809f070d 0x2bc437804f101e 0x219c42c883305da)) (q (w 0x214404a882e8143 0xa5c42c80230142 0x2b204ac00710ce 0x243c1ef8f3104ea) (w 0x9ac35e831303de 0xbb444c816105ba 0x1ea4053803c8143 0x235c0f0874f00fe))))) (q (q (q (q (w 0x284068809f0872 0x19c437891909ee 0x364a01ec48505da 0xf2033c08304d2) (w 0x5a474088590132 0xc0403c80b2807b 0xf442883c70aca 0x2544348067101e)) (q (w 0x149c4338e810042 0x219442c82970182 0x3600680231066 0x29640c9802f10dd) (w 0x5e41b185010192 0x1f3c78584cb10d2 0x1e43fe885103a2 0x34407580e700e6))) (q (q (w 0x10fc26e81110e22 0x208404783030612 0x344198859052e 0xa5404d400d8046) (w 0x6f40968b830782 0xfec20081590012 0x153421a83e10032 0x2a3a00cc5db04ba)) (q (w 0x86003844f0986 0x17a01ec4c70215 0xc3a02fc9a70552 0x2c1406887710fbe) (w 0x1e9c1918937017a 0x164418640678622 0x327421b860b0542 0xc444c880bd01a2)))) (q (q (q (w 0x14ec1b34073800e 0x13b415086210246 0x1e600381990486 0x84413c8359088d) (w 0xf0c1ab408f800e 0x34407e824b0276 0x13cc1e78a4107da 0x109a04ac0070422)) (q (w 0x1c108827906b2 0x7cc4f2835c8137 0x2860f9835c813f 0x20c134808710ce) (w 0x1c4348da7101e 0x6ca056c02d1066 0x28ac09e886712f6 0xb1c4198d7b101e))) (q (q (w 0x2be00383111322 0x203c041805f1ead 0x25ec021815f009e 0x7341e08b6d10ce) (w 0xf456f8a590042 0x1c4416380af10de 0x1ac437388330606 0xa4a010c8650612)) (q (w 0x219c18889910366 0xb1c0e0888712f6 0x8443486f5101e 0x20cc006824d13ae) (w 0x281201ec023015a 0x96418981e90c42 0x2b7c52c8f5d0556 0x1b401e886f0ee6)))))) (q (q (q (q (q (w 0x221c433897b00e6 0x1bd440781c10b26 0xb1c006802110d2 0x275c18187ad0e22) (w 0x8c0568865049a 0xe7415c80668043 0xa4c433897b026a 0x219432785d91586)) (q (w 0x12201ec0070bc6 0x4f4074817d0a82 0xf4407808307ea 0x2b7c52c8313039a) (w 0x1c4426a80af10de 0x1cbc49b88330606 0x1d045d283090d62 0x219442883c70646))) (q (q (w 0x21940e18292807b 0x10ec2ab87528087 0x56c4f7853107e2 0x4a401a886712f6) (w 0x203c021886f0526 0xf1c01e88690dea 0x1e9c4eb802110a2 0xc0c3d68311049a)) (q (w 0x3426a80ad10ca 0x27a010c8330046 0x219c027880f0106 0x18c437403d8032) (w 0x20c13480a08087 0x644338089101e 0x66419803d10d2 0x23c42881c30279)))) (q (q (q (w 0xe4433403d9066 0xda46d781f304b2 0x1af435d890f0e22 0x20404a812302e6) (w 0x203c01e886f0106 0x8400c8865009e 0xe64198023001a 0x3a412d81530091)) (q (w 0x2b7c09e872f01c6 0xf1c191830900ba 0xf4437803910a2 0x1354027880f0106) (w 0x64432883305da 0xe6011800d0042 0x53428b82731969 0x240158053041e))) (q (q (w 0x1c108808d0bba 0xc1c04281ac8057 0x1f3c22680fd192e 0x96413b826f1e76) (w 0x60426987b30626 0x1e431084f50556 0x149c3b983ab0456 0x84443482ed0056)) (q (w 0x26c43781b10102 0x2662015c0071066 0x203c04180951e2e 0x21a400c80810056) (w 0x2402a81848057 0xc3c02581b70836 0x1f9c3e783450a7a 0x34406d880f0866))))) (q (q (q (q (w 0xc4402e86f50f4e 0x21a40158851078e 0x8400c88650072 0x3426a80230c9e) (w 0x86049887e8033 0x15c0e88c5102e5 0x2cd2015c323126e 0x1c5478a09086e)) (q (w 0x16c45f286868073 0x181c3058621086e 0x24dc75a82d6807b 0x203a024c0070646) (w 0xec381804b806e 0x20cc0248323126e 0x2fc09e82d68077 0xee00380250076))) (q (q (w 0xec42c8139080d 0x2af201dc0911066 0x424433404f800e 0x141c264804f006e) (w 0x10dc3fe84a9147e 0x1c157869d15de 0x20c26b819c809f 0x13c4378da7101e)) (q (w 0x20cc06880eb10a2 0x4c40d3404f800e 0x15c02783551d6a 0xacc49b89910d62) (w 0xabc19183110612 0x14b4012886d1066 0x113c65b404f8076 0x14e00384a9095a)))) (q (q (q (w 0xf3c0918089053d 0x3ac428804f0076 0x12a2024c04901a2 0xd4426589391726) (w 0x1c41987e7055e 0x34407580d910a2 0x13e02483111322 0xfd44078d97006d)) (q (w 0x1292027c007009e 0x3ac06c885118fe 0x13c024803b01a2 0x369c4078083017a) (w 0xee0128821000e 0x20aa024c4c900a5 0x20944138b9b1dd2 0xabc1ea404f822e))) (q (q (w 0x19d2027c04f00a7 0x337c79a4055804a 0x7cc02a82af09b6 0xc443558323126e) (w 0x219c02783090dce 0x13aa027c0250076 0x21e202ac025017e 0x286c17f400b8016)) (q (w 0x46c0cf826504be 0x219c43481350016 0xc2437383110d56 0x303c03e8a9501d6) (w 0x2e4078323126e 0x176132825f1435 0x46c0cf82ff1722 0x1f4005838f0ffe)))))))) (q (q (q (q (q (q (w 0x2a54607878b026a 0x2144433809101d6 0x24dc407804f06d6 0x1b9c18886ab0646) (w 0xec01285270612 0x203c02a88668017 0x1f402e404f8016 0x46c0cf845d1e6a)) (q (w 0x7cc4538135027e 0xc2437383110d56 0x219c01d804f09d6 0x1122005c00b101e) (w 0x13e305860708d6 0xd4005c0370015 0xc4c0bf847a806b 0x33143e6816d057a))) (q (q (w 0x4fc4ca807505fe 0x203c0128139114e 0xabc01d83110d56 0xd8402e88c480ab) (w 0x48c0a083f480bb 0x1d82033c13d00bf 0xc6429981250aa6 0x1d7c17c81bb0a46)) (q (w 0x31441b081eb04ca 0x213c15e845d07d6 0x1e9c355816d01ce 0xec4ca88a70622) (w 0x172039c139004a 0x1cc05e82ff00fa 0x4d4453813f132a 0xc4435580250272)))) (q (q (q (w 0x17601d83090dce 0x33342648bd51f65 0x15479a87fd03d2 0x1b9c00581230252) (w 0x1d43e7806f0612 0xc4c163886510d2 0x3643f380d1198a 0x100c42882af01ae)) (q (w 0x1aac012880f19be 0x4f4003803b0622 0x17202ac035101e 0x15409e858300be) (w 0x208401a880f0016 0x1c6bd800b804a 0x2f46e182fe806b 0x203a02ac3110d56))) (q (q (w 0x2084433803700a6 0x36402a405d804a 0x20841448ef90fce 0x16a02ac5d5004a) (w 0x7342cf86a30b4e 0xfac0f481eb198a 0x3c2c1f287ad0d56 0x21bc18183110106)) (q (w 0x203c51580d719be 0x4a409a87fd00aa 0xabc01d82c710ca 0x1742ea80251042) (w 0x101c410403b8016 0xdb201dc03b004a 0xec14b8141006e 0x63401288210246))))) (q (q (q (q (w 0xd414f400b8016 0x268a005c8330016 0xbfc03e82b1054a 0xd618886ab017a) (w 0x1f417f80cd05f9 0x51201bc041033e 0xfac023821b0d4a 0x384073816d08ba)) (q (w 0x5c401b81748077 0x26e201bc6c50dfe 0x115c07940118022 0x446ba4041800e) (w 0x3b4061857c8023 0x3e9c03d80e50036 0x1bfc2c1819f078e 0x15618887a70612))) (q (q (w 0x11e201ec0070079 0x12b202dc3a71e92 0x1c277405d800e 0x1be00384a880bf) (w 0xb32039c0071481 0x1c4e64075800e 0x1f6003875880f3 0x3272042c0071921)) (q (w 0x1c2534089800e 0x23e0038404811b 0x1152048c007189d 0x1c2854095800e) (w 0x2860038470813f 0x5da056c0071101 0x1c10040af800e 0x2ee00381628167)))) (q (q (q (w 0x26e2003c007091d 0x1774407409d813a 0x3060db880e817f 0x203a061c20b101d) (w 0xe6440740cd9432 0x36e69a880e81af 0x203a071cd09101d 0x34cc40740e99186)) (q (w 0x3e611989ec81e7 0x203a00fc01f101d 0x8cc05640fb8eba 0x3f64fd880e815b) (w 0x203a080c451101d 0x6346a041038492 0x8e0058022820f 0x232084c00b1081))) (q (q (w 0x236337866b1726 0x22e045809b0131 0x23204cc6f50211 0x3b434d408d8996) (w 0x1fb4046885101ca 0x43403d8313063a 0x10b42bf8cc505fe 0x42404c88731072)) (q (w 0xc2437f86e705da 0x210a03dc3111322 0x156005882d00aa 0x15437a809d10e5) (w 0x89428e808b10a2 0xc443d382ed00f6 0x6ea02ac02301e2 0x303c2018a95001e)))))) (q (q (q (q (q (w 0x2c0bd882c801f 0x12f42a9866c80f7 0x1bc1e184370a6a 0x1bfc17f80d100ba) (w 0x22e18887a70612 0x160c084809310dd 0x1442046c83300aa 0x23604680550016)) (q (w 0x2144045c4cb0115 0x5bc00d8f728127 0x4d406f887300ae 0xc443d386c505b6) (w 0xfc15682f105de 0x73418486b1062a 0xc0c3888a5915be 0x154327858310de))) (q (q (w 0x20cc084808d0046 0x424033800c8037 0x634046800b0036 0x89c387401b810e) (w 0xfe38d86ff0d62 0x101a020c4cb0081 0x2c4228a07035e 0x25ec01e40558036)) (q (w 0x264402a8111031e 0x6c41982af0622 0xfc423484fe807b 0x56c349802b0c16) (w 0x1dcc437886912f6 0x135418b89d70222 0x6c1888991055e 0x2c419803d1082)))) (q (q (q (w 0x20cc01e88410042 0x422015c01b0016 0xae005802b001a 0xaa01ec49510e5) (w 0x179c6ba405580f6 0x2114503854b0236 0x19e1768843108e 0x15403386f510f5)) (q (w 0x1e9c18b89d70056 0x6c18486e70622 0x15415783d50016 0x2112015c1190056) (w 0x2c416805580a6 0x5ec033c01b0056 0xf5443d408d8056 0xac04682af0dea))) (q (q (w 0x16a015c0670036 0xbb402dc3a705be 0x33406a40678056 0x18a046c02300ce) (w 0x2c41680230c9e 0x20e400d88370056 0x18e03d808d107a 0x210443381f301ed)) (q (w 0x35429c83bf0626 0x149c031802b0016 0x23400d802300ce 0x18c01581be80c7) (w 0x424011864f0036 0xab417783e88057 0x19e032802a80c7 0x1ee0f6825b1189))))) (q (w 0xac2f1811508bd 0x26443d3864f0ce6 0xc24373807b0622 0x2c41688350046) (w 0x149c02d801b106e 0x236011801b05da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220453289410566),(3,990912328974418034),(5,1581242),(6,119859653853249),(7,6288255113594316382072922507149352),(8,4036922185888840249218562394648995687376961574),(12,105565600014401),(13,15772106807),(14,508952938589274118),(15,1080966727187955758),(16,623992506203507668607664840750),(17,2031802),(18,1581239),(19,1121499123901980838),(20,12618608874393092939858),(21,16107651127),(22,1974503),(23,139104395567159),(24,16106659887),(25,1035927977504489559),(26,284758549830665695489943715862),(27,130870426294835065087451158),(28,7505108120034717828284770050531426),(29,32040334510305875408936983),(30,8855491124144945102947),(31,1072093857196046178592678666287),(32,1121516718168154259),(33,9297699507784645435457),(34,563016481593237611),(36,8523382168583398432918),(37,15705055278),(38,16644571318),(39,916177787546131378791088799762),(40,1121528813870317682),(41,517972784979566639),(42,70729244515129256667701295),(43,19193585671),(44,4612230989719581900815),(45,9335174021861546049650),(46,118761685827734),(47,120960977551514),(48,108203325485551235583762519),(49,2170378777629594850664846220189738),(50,1974318),(51,12482699310),(52,1135039063197958186),(53,1121499123834781831),(55,118761685926038),(56,292764215570391063),(57,120410617782426),(58,1017933926604423282),(59,222654258888719),(60,990912328639144083),(61,91277847448042775972798509),(62,986403780672577675),(64,1035946124077326450),(66,986407629500252314),(67,1925351),(68,1035946125889290374),(69,5050852361142391573011155040747558),(70,9335088431469802479663),(71,1053962723422060682),(72,1053963273782313099),(73,5050775599489378770818591887867942),(74,8080637785668265795699),(75,3691372569),(77,9335174024062784168050),(79,118210990121095),(80,70730241085215083955568755),(86,1053962721878499375),(87,76171477238713925323776114),(89,940943845723931660218104897634),(91,8338910223695779127410),(92,1918673077040220094479),(93,76170960698353014797861020),(94,180238),(95,16040943662),(96,100616522227758),(97,102815813951534),(98,9335174016363585175666),(99,1360149214235320362),(100,75263602079690012673384598),(101,55616823422429918951276689),(103,9150666030035837132847),(105,76171182126824892633342016),(107,6899902023371278147630),(109,8670987648018592907310),(110,1080995317913796655),(113,824256598612434990),(114,11437373171306787553299),(116,1058448727910498350),(119,25993897478173524536410118),(120,1925166),(121,968374537145081902),(122,11807051214344091017281),(124,9187564043226314096687),(125,71939572589096242903318574),(126,986391134677852206),(128,9334894775041994407982),(129,6383339152709354840110),(130,1414189110826254381),(131,1925264),(132,1523776),(134,960732746783178471124440047654),(135,1612345298024603689),(138,8634112156672665083962),(139,8634112154473641828406),(140,1892398),(144,75263159303789047847223432),(149,15053083657681976754216),(151,10552618593928863784974),(153,6107512851),(158,385050),(160,986372988440338455),(161,1135009920837574749),(163,8080516178031825715357),(170,113648177709826069652488308),(171,886401642377635721902182293551),(175,13356005718149585920045),(179,14832279698),(197,222104838832168),(198,1974507),(200,16643530807),(205,13208413748962376736809),(210,2029376059480614297610),(218,9150666053128802877545),(226,1441220604597821493),(233,977347647177023544),(235,8634067138824708964486),(240,19193880587),(241,532536),(242,1499200),(252,7342497225312351914061631659786246),(255,102815948431406),(258,16175194158),(260,8338914727844826472562),(264,120410953375858),(266,114859759901112008570536001),(267,109412398879118454434881627),(270,517972787999858726),(271,37480722140570882396266543),(277,1017933926738837618),(279,1058448727105191982),(286,747788327763868571996120236046),(290,10200997914),(294,3408064),(305,842271545871089778),(307,15705333875),(322,1693419988130267224),(326,1693419988130267192),(327,522480784801194034),(328,1269807),(337,4126125166683064173642484422395012804478689324),(339,172627285393419),(341,208915598835820),(351,102816619585650),(353,21475369016),(355,15436898419),(357,1017928977057505394),(359,950359589014364275),(365,32439418675226),(385,413),(386,100616656707630),(388,432),(392,420),(395,416),(401,428),(409,36270136028414079079350296),(413,424),(414,124259646742642),(415,124259109585010),(420,5906292758),(425,307043890308155370335036063782),(426,213014),(427,986407080079966322),(429,792374110366181863118170431506),(437,8338914727845095194738),(439,1017933926738862194),(450,9335174021861613166706),(452,1121520566727778418),(453,1117024661197561903),(454,113652235457531251960594505),(458,1121520564580032626),(459,7121285479051029528691),(461,16443482227),(462,517972787932479526),(465,63779392733266),(467,1139547610090455154),(469,1099002568590942322),(471,9298239943588489093232),(476,56628540203050),(477,1099002566443196530),(478,9298280536463375671411),(479,1139547610493157490),(487,986406526230118514),(489,4966629390),(490,58827831918639),(496,1121520564311597170),(499,213009),(501,463901001410535438),(506,385046),(511,792727004046802990),(513,11437499287489785290790),(524,1085498365838975152),(534,8855473083357954695207),(535,70730646814484068185931814),(538,1017933924591100018),(558,463901001343385614),(559,503677388511116232134092336718141211467820),(560,8855473083357954695210),(561,29058670640),(562,842273747041992818),(567,5838921775),(569,4362534960),(570,130872971774374953070288910),(571,1949911),(572,1139547610090717298),(574,1135041810433212531),(577,114852565094406983399596124),(582,50031738937369),(588,58830449360938),(589,58830448975883),(591,70730646814484620961644594),(592,842273745968218226),(593,6899902032168378056819),(597,9187464955233519591538),(605,842273747645841542),(606,63779392602162),(607,842273745229897842),(610,1441220608355999797),(614,8634062633022300176498),(620,11437499269896189689875),(625,4362461201),(646,157242377297934),(650,13872514559911175979064),(660,517973337956999210),(661,8486484121854327742506),(675,108203325485551235583762470),(677,7261682063566002567025611843829807),(701,175929981149239),(704,76171477301774764259303488),(714,226507516026935),(725,3506368),(839,563016481593196636),(845,213856219643910),(846,13651153631026661179442),(850,222652312666118),(851,224851335921670),(853,3449143),(856,3547451),(857,4612194984015327617106),(866,3547423),(871,3186983),(873,3186987),(883,3547439),(885,3186995),(889,3318099),(890,7583834159),(895,3547447),(909,3547457),(912,8486367065094702358570),(919,3514703),(920,3187027),(925,2351296),(928,3514711),(935,3514715),(953,138554573144173),(979,3449191),(1005,138548129792113),(1035,532528),(1038,117659959230487),(1098,136354877808745),(1109,563016481593032760),(1111,3481959),(1124,1441214007528063023),(1135,11437526296992653131814),(1143,6125552635188981368508883293814790),(1149,139104396075177),(1161,10537107514),(1167,3481903),(1172,28110587807869520008265734),(1177,139103053766856),(1179,3514655),(1188,842267148361449518),(1213,128658296430691),(1214,14631010331),(1224,3449203),(1233,32340684347767820887670790),(1234,3416435),(1237,9150639008432972570679),(1244,13208332681418425950255),(1247,1071985919098314891),(1251,1139543212648317098),(1255,3481963),(1259,3416427),(1266,136905372786737),(1268,12885286934),(1272,1085496717980688557),(1283,8634112159971199967296),(1287,1914056233065988110),(1294,138555110105300),(1297,131956026245210),(1304,1121530462131003561),(1310,136905573990569),(1324,175930249584696),(1354,157236001693722),(1357,13208413754460270772294),(1364,1396163716999209010),(1373,9150638968851158327395),(1375,307042983687456023622700843014),(1382,9187577548526832779416),(1391,8389140528),(1400,1540287703315832914),(1436,198463056855046),(1452,33853944816841031007174696),(1461,1378133375638200343),(1468,15973703895),(1471,1121502421430018193),(1492,136903762043084),(1500,1121523865061171353),(1543,157236001693710),(1579,1747432393037717551),(1580,222657211752454),(1582,1819489987075645487),(1583,102816485294234),(1596,12953542824),(1620,562985691509047338),(1629,31131758528153741401669642),(1696,1966224),(1707,9187577558973266985127),(1718,1121528814339752105),(1731,136349643120727),(1735,136353804386393),(1750,106114214731921),(1791,842273747646120104),(1795,9150404784419448447030),(1823,68727597850716),(1837,11437499272096421175318),(1847,828762948898177171),(1856,14630608971),(1861,9150620988537844391975),(1866,183623408468015),(1882,19193520150),(1902,157244793782286),(1925,213858702778378),(1929,66524816007216),(1942,891425031574052344718489354278),(1966,4612203994514123972650),(1974,139104396075057),(1977,1010267275345448851108805279782),(1978,7261399777570449922909246547361830),(2024,136905573605465),(2056,1121528812796190873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570633 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc4c04cc9e508e5 0x15a407c8267077e 0x2c4168067011a 0x8c015801b05da) (w 0x147c08282a2811b 0xabc3d383090d62 0x4204ec3111322 0x210c50381f3033e)) (q (w 0xc5c4eb87a7108a 0x19c0f180118622 0x2c00d8673011a 0x100c04987ea819b) (w 0xc2437f819f00a6 0xf544384093855e 0x1a6a049c2af0126 0x214407680e5054e))) (q (q (w 0xbfc3f5810d0116 0x1bfc373819f00a6 0xc4c15783090d62 0xc74049408b863a) (w 0x2c00880cd0626 0x8c04686730036 0xbb4293805b00ce 0x2102008c0230036)) (q (w 0x99c1df83130132 0x19c008856901f2 0xac00d82ed0016 0x132c03740118046) (w 0x34406c88510fc2 0x16e1578e5b1552 0x1bcc1aa81310891 0x3c0c580d9091a)))) (q (q (q (w 0x10dc02d810f0666 0x18a4315815f0c16 0x127c4218a07109a 0xc2437f86c5108a) (w 0x193c18b89d70f4e 0x3e1888991055e 0x3ea02dc09d10f1 0x32a412c81e91ada)) (q (w 0x840f1805b15be 0x193c2f182ed001e 0x8c41982af040a 0x2c00d802b0022) (w 0x8618d8f74801f 0x67c03d81e3062a 0x20dc4168115106a 0x1b9c01585e30016))) (q (q (w 0x6c18887a70612 0x21c4045803e80b7 0x16c02a805310fe 0xc24011864f001e) (w 0x3e00d80110016 0xf02008c01110dd 0x13d42b9805f0832 0xd2425882150cde)) (q (w 0xdac03a814110a2 0x149c176800b001a 0x3c01582050f5a 0x48c1898adf04b2) (w 0xc0c3888a5905b6 0x8c00888330036 0x18c1ea400d8212 0xc54006886703e6))))) (q (q (q (q (w 0xc0c388801114b2 0x3608488330036 0x2084006802d0055 0x340058018801b) (w 0xc9c10f400b8212 0x3e1af800a801b 0x220a008c37b0015 0x4402640198af6)) (q (w 0x8e1bc800a8037 0x21fc0da89ab0a29 0xc0c3d1882510fa 0x21943b985288057) (w 0x14e078804a807f 0x1c4402280f501a5 0xae436802b0606 0xac4138019108d))) (q (q (w 0xc0c388801b00a6 0xb3c047401981e2 0x2c62f837301ae 0xae01f88668037) (w 0x2a01fc3750015 0x81c005404586fe 0x156131800a80a7 0x2a02dc14b0015)) (q (w 0xdcc00540638292 0x1d600781fc80cf 0x2a045c00f0569 0x7fc005408d857e) (w 0x266061800a8127 0x2a04ec3770015 0xe0400540c38706 0x34e1b8800a819b)))) (q (q (q (w 0x2a06ac00f1225 0x1e400540d78596 0x37e1c2800a80f3 0x2a03ec07d0015) (w 0xe5c00540e5872a 0x36e06d800a81db 0x2a07ac00f16d5 0x37fc00540e981d2)) (q (w 0x3e61dd800a81ef 0x2a07dcc790015 0x11940054095812a 0x4260a3800a820b) (w 0x2a00fc01f0015 0x3f400540ad815a 0x9e013800a81fb 0x2a085c4a10015))) (q (q (w 0x50c005410d8946 0x4464f8800a821f 0x2a089c4bf0015 0x317c00540b7816e) (w 0x406080800a822b 0x2a08dc9490015 0x1ac005411d8976 0x2e117800a80d7)) (q (w 0xd6a08fc00f03f1 0x3c01d4125801e 0x3e00780368077 0x28c201bc0f110cd) (w 0x141449986831752 0x23a02fc0d300be 0xf1c0918493086e 0x17c4288a9501d6)))))) (q (q (q (q (q (w 0x12641f680450326 0x1b14410886512f6 0x3c419187410612 0x26404981e90032) (w 0x7a4078802b006e 0x29c08b860a8057 0xe201bc0e1014a 0x2a5442884cb013e)) (q (w 0x20844bd8009048a 0xc444c883090d8a 0x6c031805b0246 0x6607880190056) (w 0x84410480af0011 0x1e8c02581548037 0xeac04d86210606 0x30c062402b8a4e))) (q (q (w 0x1d0421b80290962 0x13419180e508f2 0x149c01588510022 0x242015c01901e2) (w 0x84400d864d067a 0x48200dc36f0756 0x5941ab819307c6 0x2ec5d483c1019a)) (q (w 0x1cc00180ff02ce 0x84426683cf000e 0x15425582448007 0xe24001812300b6) (w 0x824115836f0036 0x6407885271042 0x12c42040038056 0xc0c388886d0af6)))) (q (q (q (w 0x135401940079042 0xe00c800310a2 0x3bc02e832f03a5 0x2f4051849b01a2) (w 0x21441e1842502e6 0x151c0308a9b002e 0x2194433884112f6 0xcec36288af10da)) (q (w 0x7c01282ed0612 0x2bc40718d86802f 0x1d04432800910a2 0x3f411584370646) (w 0x5c046843501ae 0x5e07880030a4e 0x661a18305004d 0xce473782eb1aad))) (q (q (w 0x24c035811b0326 0xae00180170032 0x1ac019c0c10205 0x18c1f380090f9e) (w 0xe603380fd0246 0x13606180b310dd 0xf9c08e80330f9d 0x3dc026812300b6)) (q (w 0xcec3d689cf0072 0x7c433897b0606 0x5c015801901e2 0x44c1ff40338006) (w 0xe7c00482290182 0x37c21a83e101fa 0xac0848033011a 0x3c429380170032))))) (q (q (q (q (w 0xe0328003004a 0x45c4158e070c09 0xae55d8876802f 0xce4118f5d1055) (w 0x210403680231db9 0x2084003857b0016 0xc2438d86c510da 0x26fc06d400b8006)) (q (w 0x6540744039817e 0x22bc0b9853300da 0x1474184833b0d8a 0x219409180070072) (w 0xc0058869112a 0x137c06a897c800f 0x21643398479086e 0x4cc08f897b0086))) (q (q (w 0x273c74081e100ae 0xcec42086c50e9e 0x219c02583090646 0x1c32780f10a4e) (w 0xc42c88691042 0xf241e9400780ca 0x4cc0f0811f00fe 0x2164433897b1d02)) (q (w 0xcec36289cf10ca 0x2e00180f10612 0x20400481011439 0x2dc07c833f01e6) (w 0x3c4293800b011a 0x1aca01cc0070006 0x24c0048105021e 0x21bc04080f3086e)))) (q (q (q (w 0xe9c05b80d70326 0x3c4293886701ca 0x23400c800310b2 0xe40058065003e) (w 0xcc4134003800e 0x4640014007904a 0x247c041823c8007 0x25f41aa40098676)) (q (w 0x2e5bf8dad103a 0x36b441080970fcd 0xc02981930012 0x254050400983d2) (w 0x14ac1f68b79015a 0x21c443c85a90b1e 0x374230808308ba 0x24003833b139e))) (q (q (w 0x1e00181e90022 0x36b440e8d8f0691 0x19c05a808910a2 0x1f6a004c10d000a) (w 0x1e443684f51c7e 0xc8c49b812f10d2 0xb3c00480830ffa 0x8c08680670326)) (q (w 0x1c0088003013a 0xd340bf80ca8013 0x1e41cd8acc8033 0x2e1a780190016) (w 0x19a451e85790109 0xa200cc0790736 0xa3c22086211fa2 0x6419187411446))))))) (q (q (q (q (q (q (w 0xd3c04488510016 0xa8416780b1016a 0x4340338193000a 0x160038009013a) (w 0x211a003c7210005 0xec0b940098716 0x20c421881b0017 0x2c05e401993d2)) (q (w 0x6200fc0830017 0x662d589370b06 0xa60028003019e 0x212c40d81571089) (w 0xcec45780cf1086 0x1400180290012 0xa62c1801e8013 0xce42185ab126e))) (q (q (w 0x6600180050031 0x1f8442884cb00b9 0xd406880d901d6 0x10bc2ac83c306a6) (w 0x67c00c88450a96 0x2400288431036 0xc19d88af0ce6 0x7a00cc0030dea)) (q (w 0x21cc41385ab126e 0x160c00280190006 0x22bc03d845e803f 0x93419d89a5123e) (w 0x211c00f803d10f6 0x19cc00c882710e6 0x2432780050006 0xcec48f80c68033)))) (q (q (q (w 0xe637a8032803f 0xe401dc6f51035 0xa9439b804e8073 0x3ac4d186a7042e) (w 0x7d401a803701ce 0x281c0cf8f5d0ab2 0x210c42688450a96 0x10e37a833b115e)) (q (w 0x9344d289d70076 0xc5417c40398072 0x840f1404b854a 0x8601e887b00f6) (w 0x22bc355804b0052 0xcec1888937123e 0x21cc21688470b56 0xc00c8039104e))) (q (q (w 0x16004864f000a 0xb1c08888fb0325 0x189c24f4009800a 0xdc07389a3054a) (w 0x15741ce8353006a 0x206c422854b033e 0xcec45788431096 0x3a2a00cc3111322)) (q (w 0xc18187110af6 0x39c13089a28053 0x2f41f5800b006e 0x12c4c88323126e) (w 0x205a01cc3110d56 0xe61dc8039046e 0x39c4d180770481 0x71c17e82b118ba))))) (q (q (q (q (w 0x64c18f88df1e26 0x12c01c887710e2 0xcec48f802f0052 0xa600183110d56) (w 0x103c40b800d0585 0x1c4433985290932 0x8d4231400d8606 0x1bb40928606807b)) (q (w 0x268c00080ef0c4e 0x2f401b8015078e 0x26441818711046e 0x14dc41281f50622) (w 0xc2401e85330aba 0x208c19d88af022e 0x20a4412800d102e 0xc0148823022e))) (q (q (w 0x4433980090032 0x205a000c003000a 0x271c0f480071eda 0x3cb4785876a800f) (w 0xd4c0e3803503ea 0x67c01789b90326 0x210c40d8845140e 0xcec45786730bc6)) (q (w 0x360cf80388013 0x3ac3f4901110a1 0xa60c983f5012e 0x2afa006c02f001a) (w 0x14a424c81a1081e 0xbe19d891f0482 0xe7479683c91671 0x98412d802f046a)))) (q (q (q (w 0x20c40b80a30936 0x45c412813d07ea 0x19cc2f1800d1046 0x2419d88af0c9e) (w 0x44000864f000e 0x600282c70006 0x2a003c18d0009 0xbe2004c323126e)) (q (w 0x62a005c2a50632 0x7b428f86a50336 0x2401b80e703ea 0xcec45780bd08ba) (w 0x1aac0cf800b1322 0xc006c0830622 0x7d43538f72806b 0x117401b80e7039e))) (q (q (w 0xc444c880bd07d6 0xcec457819f0a66 0xac43e8083007b 0xd600185e3006a) (w 0x1dbc3988c590891 0x119c1ee85630ed6 0xbd4455828d097a 0xc0c3d1819705e6)) (q (w 0xa32026c0e70c46 0x9044d18321039e 0x2e026800b047e 0x303c0b9803701ce) (w 0x1e8c1918937017a 0x1aac19d891f0606 0x188c43883111322 0xd443b88790106)))))) (q (q (q (q (q (w 0x24a201ac5e30006 0x13671f82ab082a 0x1340d080150739 0x24dc05e81730936) (w 0x22bc1c687ad0646 0x13618187a30676 0x20a470388250106 0x208c00b882b022e)) (q (w 0x1c1888991006a 0x1e00080050006 0x13e2c180830011 0x44400180290006) (w 0xa61638005000e 0x20c004851f0079 0xc004c64f0bc6 0xd440f1854a807b))) (q (q (w 0x199c33585530626 0x1fa4265806f08fa 0x303c06880d910a2 0x22bc1918937017a) (w 0x20c01e80030676 0x1c00080290006 0x1a9c0954001800a 0x8fc00a83d9039e)) (q (w 0x2082002c39d043a 0x1e01f80018002 0x21ca00fc01f0065 0x4540f4801f009e) (w 0x1e00380030002 0x7e413803f0075 0x1e0018001000e 0xc444c889cf0085)))) (q (q (q (w 0x3444140298676 0x84423400d8052 0x114006864f0052 0x22bc48f82d3033e) (w 0x1bd4421400d8676 0x7c01f800d10e6 0x1e0008003000e 0x1a006ca0f0675)) (q (w 0x38426c401f831a 0x7d40cb81a48043 0x3411f80bd03da 0xa6041833b123e) (w 0x132c3ff81790191 0x3c2c42887e9024e 0x303c0b980d101b2 0xce1918937017a))) (q (q (w 0x8611c802100ed 0x21da014c2d30051 0x1f4401080330af6 0x210c2718c5d18ae) (w 0xb4c4388029007e 0x1aac18187110002 0x86001801f0622 0x7c00380090069)) (q (w 0x62004c0030042 0x19cc01f803d0072 0x4010819f0012 0x26001801f000e) (w 0x7d40f680371975 0x247c006823f017a 0x3618889910676 0x1440d825b1975))))) (q (q (q (q (w 0x178c169864f007e 0x5c703804c8033 0xdc24d80191052 0x20c05e8173001a) (w 0xc8c49b82d31056 0xc444c8833b123e 0x5e41281171046 0x208c16980830019)) (q (w 0x5429b400d904a 0xdc24d86a51976 0xc8c49b80bd02e6 0xc444c8833b115e) (w 0x8dc1a985368033 0x96c62e80190472 0x19cc006803f1036 0x208c08b8825002e))) (q (q (w 0x7c19d88af0012 0x41698003000e 0xa000c0030522 0x12c62e40078106) (w 0x8fc0fa86a51082 0x39c07086ff0482 0xc18486e7017a 0x210446488688013)) (q (w 0xc0c388800905e6 0x2112004c003017a 0xc004887b0dea 0x8fa004c02d0022) (w 0x1c004400d80e2 0xb400040078002 0x1bd4008881a8013 0x1c00488270006)))) (q (q (q (w 0x2003c001010e 0x16544414009810e 0x5e181881704d2 0x2ee402e853f08ed) (w 0x1fc437a84cb109a 0x71462b4019910a 0xf0c74a83f71e16 0x21ec3f684cb00ba)) (q (w 0x364068800d04d2 0x21041de80fa801b 0x6438d872f001a 0xc8c49b8c0f10a2) (w 0x1b9c05e80d101b2 0x400380090612 0x3600180830006 0x90417a869d10d9))) (q (q (w 0x3b403981e9086e 0xc2437380ad0092 0x34400183111322 0x7200cc0d90fce) (w 0x216424181f509ee 0x64433886d00d2 0x39c07083030f5a 0x24dc0b98123017a)) (q (w 0x2a00cc0030646 0x6443d8883075e 0x1e8c37f886f0b02 0x1b9c29680170606) (w 0x2f407380e10612 0x24dc0b98c0f10a2 0x3404180030646 0x2400180070002)))))))) (q (q (q (q (q (w 0xc5417988ee800f 0x401680068013 0x11d41fa40019042 0x210413480830612) (w 0x21a40008003004a 0x2e19382c2800f 0x1a006c04d0745 0x8d40024017805a)) (q (w 0x28c28f849b005e 0x1200cc3090dce 0xc4c24d8027032a 0x193c43381e30a3e) (w 0x1b9c09e83f50146 0x178c43280830612 0x6a4477401d831a 0x7e1308c570d9e))) (q (q (w 0xc00b801d03c9 0x181a00ec0070002 0x22c74a82410b12 0x7c37580150026) (w 0x1d4120401398ae 0xc8c3978012802b 0xc2437383111322 0x2a434e40138106)) (q (w 0xd5405e80590156 0x12f200fc3111322 0x2010c0a5014e 0x634003402783ca) (w 0x118c12d80188053 0x4f41fa887d10ee 0xe7200cc3090106 0xbc65d89a30792)))) (q (q (q (w 0x126c005825b04c2 0x219c432897b08c6 0x28c18480830e36 0x178c00c83f5027a) (w 0x5c00380290006 0x1a3a005c027003a 0x11241db846916b2 0x1bcc375808b0d3a)) (q (w 0x96c1308c5d18ae 0x6638d84c508c6 0x315c65d86d30029 0x56373846304b6) (w 0x181c243852f0509 0x64120808b0d3a 0x315c09b80470dd6 0x24dc0b98463002a))) (q (q (w 0xc0c3d186e70646 0x1c6c26283111322 0x5600f80210612 0x1bbc30380f503c5) (w 0x68465d86a50c56 0x118c24d825b000a 0x264443e88770056 0xc2437380830622)) (q (w 0x161fa813d0146 0xc24438801308c5 0x4e1fa813d0146 0x188c00a851f0019) (w 0x1431184c50026 0x634184871b0106 0x7400b80270016 0x178c00082ed0006))))) (q (q (q (q (w 0x48c0854001800e 0xc75a817301a2 0x1600180830002 0xa003c3f50005) (w 0xc22005c8410062 0x634005400d801e 0x1639d8004801f 0x1b9c130800903c5)) (q (w 0x39c3f58309102e 0x20c1fa80e101b2 0x210400788210006 0xc6c0044013800a) (w 0x1f9c06c80068013 0x4e00980251042 0x36000800d0005 0x208442880eb000d))) (q (q (w 0x562378850800f 0x75c03e84170a2d 0x844020822b00aa 0x41c480130956) (w 0x4c2658050802f 0xc00580150002 0xc5405c80088017 0x78c07080e70636)) (q (w 0x219c432800d00f6 0xc420833b123e 0x26410800b001e 0x208400481911081) (w 0x260088005800a 0x4c0028dad01f5 0x360168d410017 0x1432005c00b020d)))) (q (q (w 0x5c4288323126e 0x20c00480250046 0x2c00685270006 0x6c003400f800a) (w 0x40068527001e 0x1401280090016 0x8c4be813c8003 0x280010006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h40 h48 h55 h59 h61 h79 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2570633 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3956,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1052,Z1898,Z2921⟩,⟨⟨(R u39 Z319 39),Z4162,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1213,(R u98 Z2163 98),(R u94 Z3221 94)⟩,⟨(R Z560 u79 79),Z1369,Z2361,Z3582⟩,⟨(R (R Z825 u79 79) u112 112),(R u94 Z1534 94),(R Z2699 u114 114),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4041 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),(R Z1955 u104 104),Z2965⟩,⟨(R Z405 u104 104),Z1235,Z2209,Z3321⟩,⟨Z617,Z1403,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3633⟩,⟨Z936,Z1606,(R Z2750 u125 125),Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4070 u48 48) u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1155 u31 31) u55 55),Z2076,Z2998⟩,⟨Z469,Z1268,(R Z2249 u48 48),Z3464⟩,⟨Z651,Z1428,Z2630,Z3722⟩,⟨(R Z965 u81 81),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2788,Z3886⟩⟩,⟨⟨⟨Z282,Z4131,Z282,Z282⟩,Z1187,(R Z2114 u97 97),Z3112⟩,⟨(R u15 Z524 15),(R u82 Z1322 82),Z2303,Z3539⟩,⟨Z710,Z1464,Z2665,Z3786⟩,⟨(R u82 Z1010 82),(R u98 Z1828 98),(R Z2855 u103 103),Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4017,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1059,Z1905,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4166,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1217,Z2179,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z575,(R Z1388 u95 95),Z2365,Z3594⟩,⟨(R u18 Z894 18),(R u94 Z1539 94),Z2719,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 (R u82 Z1113 82) 94),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2971⟩,⟨(R u1 Z423 1),Z1242,(R Z2219 u123 123),Z3328⟩,⟨(R u15 Z621 15),Z1410,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3665⟩,⟨(R Z941 u17 17),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2755,Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4076,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1162,(R Z2086 u33 33),(R Z3015 u114 114)⟩,⟨Z497,Z1280,Z2258,Z3489⟩,⟨Z663,Z1433,(R Z2641 u123 123),Z3735⟩,⟨(R u18 Z972 18),(R u39 Z1765 39),Z2795,Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4137 u48 48) u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1191,(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u15 Z530 15),(R u94 (R u82 Z1331 82) 94),Z2317,Z3547⟩,⟨(R u94 Z717 94),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2678,Z3792⟩,⟨Z1023,(R u98 Z1841 98),Z2874,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4028,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,(R u40 (R u34 Z1916 34) 40),Z2948⟩,⟨Z353,Z1224,(R (R Z2195 u47 47) u59 59),(R u63 Z3266 63)⟩,⟨Z598,(R (R Z1393 u95 95) u123 123),(R Z2377 u112 112),Z3614⟩,⟨(R u82 Z910 82),(R u94 Z1545 94),(R (R Z2726 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨Z177,Z4055,Z177,Z177⟩,(R u82 Z1121 82),(R u40 (R u39 Z2018 39) 40),Z2981⟩,⟨(R u65 Z440 65),Z1251,Z2223,Z3339⟩,⟨(R u15 Z630 15),Z1414,(R (R Z2615 u55 55) u59 59),Z3697⟩,⟨Z951,(R u94 Z1646 94),Z2768,Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4115 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1177 u95 95),Z2093,Z3082⟩,⟨Z512,(R Z1286 u81 81),(R Z2271 u112 112),Z3496⟩,⟨(R Z667 u79 79),Z1439,(R Z2646 u123 123),Z3741⟩,⟨(R u18 Z985 18),(R (R Z1794 u97 97) u103 103),(R Z2804 u114 114),Z3912⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4153,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1198,(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨Z541,Z1344,(R Z2327 u125 125),Z3561⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u94 Z1481 94),Z2682,Z3800⟩,⟨Z1037,(R u39 Z1855 39),Z2886,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z400,Z1228,Z2201,(R u63 Z3273 63)⟩,⟨Z613,Z1398,(R u127 Z2420 127),Z3618⟩,⟨Z924,(R u94 Z1549 94),Z2739,Z3841⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4061,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1135,Z2065,Z2992⟩,⟨(R u65 Z449 65),(R Z1260 u17 17),Z2232,Z3451⟩,⟨(R u15 Z634 15),Z1424,Z2621,Z3716⟩,⟨Z961,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2781,Z3882⟩⟩,⟨⟨⟨Z244,(R (R Z4124 u48 48) u112 112),Z244,Z244⟩,Z1182,Z2106,(R Z3093 u59 59)⟩,⟨(R u15 Z518 15),(R u18 Z1303 18),(R (R Z2297 u47 47) u61 61),Z3521⟩,⟨(R (R Z694 u16 16) u30 30),Z1443,Z2654,Z3763⟩,⟨(R u82 Z1000 82),(R u34 Z1802 34),(R u127 Z2841 127),Z3916⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4157,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1208,(R u98 Z2157 98),(R (R Z3199 u30 30) u61 61)⟩,⟨Z548,(R (R Z1363 u31 31) u59 59),Z2339,Z3575⟩,⟨Z814,(R u94 Z1529 94),Z2693,Z3806⟩,⟨(R Z1044 u17 17),(R Z1877 u33 33),(R (R Z2909 u104 104) u128 128),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1053,(R (R Z1900 u97 97) u103 103),Z2932⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4163,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1214,Z2166,(R u94 Z3222 94)⟩,⟨(R Z561 u79 79),Z1370,Z2362,Z3589⟩,⟨(R (R Z826 u79 79) u112 112),(R u94 Z1535 94),Z2700,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u40 (R u39 Z1962 39) 40),Z2966⟩,⟨(R u1 Z417 1),Z1236,Z2211,Z3323⟩,⟨Z618,Z1404,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3635⟩,⟨Z937,(R (R (R Z1627 u16 16) u30 30) u31 31),(R Z2751 u125 125),Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4073,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1156,Z2077,Z3003⟩,⟨Z471,Z1273,Z2252,Z3465⟩,⟨Z652,Z1429,Z2632,Z3724⟩,⟨(R Z966 u81 81),Z1746,Z2789,Z3895⟩⟩,⟨⟨⟨Z287,Z4132,Z287,Z287⟩,Z1188,(R Z2115 u97 97),Z3113⟩,⟨(R u15 Z525 15),(R u82 Z1323 82),Z2307,Z3540⟩,⟨(R u94 Z711 94),(R (R Z1468 u30 30) u31 31),(R Z2670 u50 50),Z3787⟩,⟨(R u82 Z1011 82),(R u98 Z1829 98),Z2859,Z3929⟩⟩⟩,⟨⟨⟨⟨Z88,Z4019,Z88,Z88⟩,Z1063,(R u40 (R u34 Z1906 34) 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4167,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1218,Z2185,(R u127 Z3260 127)⟩,⟨Z594,(R (R Z1389 u95 95) u123 123),Z2374,Z3595⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u94 Z1540 94),(R (R Z2721 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R u82 Z1115 82),(R u40 (R u39 Z2014 39) 40),Z2972⟩,⟨(R u1 Z424 1),Z1245,(R Z2220 u123 123),Z3333⟩,⟨(R u15 Z622 15),Z1411,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3683⟩,⟨Z948,(R (R Z1631 u16 16) u31 31),Z2761,Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4077,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1167,(R Z2088 u33 33),(R Z3016 u114 114)⟩,⟨Z498,(R Z1282 u81 81),Z2259,Z3491⟩,⟨Z664,Z1436,(R Z2642 u123 123),Z3737⟩,⟨(R u18 Z974 18),Z1780,Z2799,Z3903⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4138 u48 48) u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z531 15),(R u94 (R u82 Z1332 82) 94),(R Z2323 u125 125),Z3553⟩,⟨Z719,(R (R Z1473 u31 31) u61 61),Z2679,Z3793⟩,⟨Z1025,(R Z1850 u104 104),Z2877,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1070 u81 81),(R u40 (R u34 Z1917 34) 40),Z2958⟩,⟨(R u40 Z363 40),Z1225,(R (R Z2196 u47 47) u59 59),(R u63 Z3268 63)⟩,⟨Z603,Z1394,(R Z2378 u112 112),Z3615⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u94 Z1546 94),Z2729,Z3837⟩⟩,⟨⟨⟨Z184,(R (R Z4056 u48 48) u112 112),Z184,Z184⟩,Z1129,(R u40 (R u39 Z2021 39) 40),(R Z2989 u50 50)⟩,⟨(R u65 Z443 65),Z1254,Z2226,Z3341⟩,⟨(R u15 Z631 15),Z1420,(R (R Z2616 u55 55) u59 59),Z3703⟩,⟨Z952,Z1649,(R Z2776 u50 50),Z3879⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4119,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1179 u95 95),Z2096,Z3083⟩,⟨Z515,Z1288,(R Z2275 u112 112),Z3498⟩,⟨(R Z668 u79 79),Z1440,Z2647,Z3745⟩,⟨(R u82 Z997 82),(R (R Z1795 u97 97) u103 103),(R Z2805 u114 114),Z3913⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4154,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1199,(R u98 Z2148 98),Z3177⟩,⟨Z542,Z1349,(R Z2328 u125 125),Z3564⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1499 u95 95) u125 125),Z2690,Z3801⟩,⟨Z1038,(R u39 Z1866 39),Z2892,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1077 18),(R u98 Z1948 98),(R Z2962 u123 123)⟩,⟨(R Z402 u104 104),Z1229,Z2203,Z3317⟩,⟨Z614,Z1399,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3619⟩,⟨Z926,(R u94 Z1550 94),Z2745,Z3847⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4063,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2067,Z2994⟩,⟨(R u65 Z450 65),Z1262,Z2233,Z3460⟩,⟨Z637,Z1425,Z2623,Z3718⟩,⟨Z962,(R u98 Z1735 98),Z2782,Z3883⟩⟩,⟨⟨⟨Z275,Z4127,Z275,Z275⟩,Z1184,Z2109,(R Z3094 u59 59)⟩,⟨(R u15 Z519 15),(R Z1311 u30 30),(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨(R u94 Z705 94),Z1445,Z2655,Z3765⟩,⟨(R u82 Z1007 82),(R u40 (R u34 Z1811 34) 40),(R u127 Z2843 127),Z3917⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4158,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1210,(R u98 Z2158 98),(R (R Z3200 u30 30) u61 61)⟩,⟨Z554,(R (R Z1364 u31 31) u59 59),Z2348,Z3577⟩,⟨Z815,(R u94 Z1530 94),(R Z2695 u114 114),Z3809⟩,⟨(R Z1046 u17 17),Z1886,(R (R Z2910 u104 104) u128 128),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R (R Z1901 u97 97) u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z329,Z4164,Z329,Z329⟩,Z1215,Z2170,(R u94 Z3223 94)⟩,⟨(R Z564 u79 79),Z1375,Z2363,Z3591⟩,⟨(R (R Z827 u79 79) u112 112),(R u94 Z1536 94),Z2707,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1108 82),(R u40 (R u39 Z1965 39) 40),Z2968⟩,⟨(R u1 Z420 1),Z1239,Z2214,Z3325⟩,⟨(R u15 Z619 15),Z1406,Z2525,Z3639⟩,⟨(R Z938 u17 17),(R (R Z1628 u30 30) u31 31),(R Z2752 u125 125),Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4074,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1158,Z2080,Z3004⟩,⟨Z472,Z1274,Z2253,Z3467⟩,⟨Z653,Z1430,Z2633,Z3726⟩,⟨(R Z967 u81 81),(R u39 Z1752 39),Z2793,Z3900⟩⟩,⟨⟨⟨Z289,(R (R Z4135 u48 48) u112 112),Z289,Z289⟩,Z1189,Z2117,Z3117⟩,⟨Z528,(R u94 (R u82 Z1325 82) 94),Z2313,Z3542⟩,⟨(R u94 Z713 94),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2671 u50 50),Z3789⟩,⟨(R u82 Z1012 82),(R u98 Z1839 98),Z2870,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,(R u34 Z1910 34),Z2946⟩,⟨(R (R Z351 u79 79) u103 103),Z1222,(R (R Z2191 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z595,(R (R Z1390 u95 95) u123 123),Z2375,Z3596⟩,⟨(R u82 Z906 82),(R u94 Z1541 94),(R (R Z2722 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨Z172,Z4050,Z172,Z172⟩,(R u94 (R u82 Z1119 82) 94),(R u40 (R u39 Z2015 39) 40),Z2977⟩,⟨(R u1 Z426 1),Z1247,(R Z2221 u123 123),Z3335⟩,⟨Z624,Z1412,Z2594,Z3684⟩,⟨Z949,(R u94 Z1643 94),Z2762,Z3873⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4078,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1168,(R Z2089 u33 33),(R Z3017 u114 114)⟩,⟨(R Z509 u66 66),(R Z1283 u81 81),Z2265,Z3493⟩,⟨(R Z665 u79 79),Z1437,(R Z2644 u123 123),Z3738⟩,⟨(R u18 Z981 18),Z1781,(R Z2801 u114 114),Z3908⟩⟩,⟨⟨⟨Z300,(R (R Z4139 u48 48) u112 112),Z300,Z300⟩,Z1196,(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨Z532,Z1341,(R Z2325 u125 125),Z3559⟩,⟨(R u15 Z735 15),(R u94 Z1478 94),Z2680,Z3794⟩,⟨Z1027,Z1852,(R u40 Z2878 40),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1072 u81 81),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨Z384,Z1226,Z2197,(R u63 Z3269 63)⟩,⟨Z605,Z1395,(R Z2379 u112 112),Z3616⟩,⟨Z917,(R u94 Z1547 94),Z2733,Z3839⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,Z1130,(R u40 Z2030 40),(R Z2990 u50 50)⟩,⟨(R u65 Z446 65),(R Z1256 u17 17),Z2227,Z3424⟩,⟨(R u15 Z632 15),Z1421,(R (R Z2619 u55 55) u59 59),Z3704⟩,⟨Z953,(R (R Z1657 u95 95) u128 128),(R Z2778 u50 50),Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4120,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1180 u95 95),Z2102,Z3088⟩,⟨Z516,(R u18 Z1290 18),Z2276,Z3500⟩,⟨(R Z670 u79 79),Z1441,Z2652,Z3749⟩,⟨(R u82 Z998 82),Z1799,(R u127 Z2834 127),Z3914⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4155,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1200,(R u98 Z2151 98),Z3188⟩,⟨Z546,Z1355,Z2329,Z3572⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u94 Z1527 94),Z2691,Z3803⟩,⟨Z1039,(R u39 Z1867 39),(R (R Z2906 u104 104) u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),(R u98 Z1949 98),(R Z2963 u125 125)⟩,⟨(R Z403 u104 104),Z1230,Z2205,Z3318⟩,⟨Z615,Z1400,Z2488,Z3620⟩,⟨Z934,(R u94 Z1551 94),(R Z2747 u125 125),Z3848⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4064,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2070,Z2995⟩,⟨(R u65 Z452 65),Z1264,Z2239,Z3462⟩,⟨Z643,Z1426,Z2624,Z3719⟩,⟨Z963,(R u98 Z1736 98),Z2783,Z3884⟩⟩,⟨⟨⟨Z276,Z4128,Z276,Z276⟩,Z1185,(R Z2111 u97 97),(R Z3096 u59 59)⟩,⟨Z521,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3536⟩,⟨(R u94 Z707 94),Z1446,Z2656,Z3773⟩,⟨(R u82 Z1008 82),(R u34 Z1813 34),(R u127 Z2847 127),Z3923⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4160,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1211,(R u98 Z2160 98),(R (R Z3201 u30 30) u61 61)⟩,⟨Z558,(R (R Z1366 u31 31) u59 59),Z2349,Z3578⟩,⟨Z817,(R u94 Z1532 94),(R Z2696 u114 114),Z3810⟩,⟨(R Z1048 u17 17),Z1887,(R (R Z2911 u104 104) u128 128),(R (R Z3952 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3960,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1058,(R (R Z1904 u97 97) u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z332,Z4165,Z332,Z332⟩,Z1216,Z2174,(R (R Z3224 u125 125) u128 128)⟩,⟨Z565,Z1381,Z2364,Z3593⟩,⟨(R (R Z828 u79 79) u112 112),(R u94 Z1538 94),Z2710,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),(R u39 Z1971 39),Z2969⟩,⟨(R u1 Z421 1),Z1241,(R Z2217 u123 123),Z3327⟩,⟨(R u15 Z620 15),Z1407,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3641⟩,⟨(R Z940 u17 17),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2753,Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4075,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1161,Z2083,Z3007⟩,⟨Z486,Z1277,Z2257,Z3488⟩,⟨Z654,Z1432,Z2636,Z3733⟩,⟨Z970,(R u39 Z1763 39),Z2794,Z3901⟩⟩,⟨⟨⟨Z293,(R (R Z4136 u48 48) u112 112),Z293,Z293⟩,Z1190,(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z529 15),(R u82 Z1329 82),Z2315,Z3543⟩,⟨(R u94 Z716 94),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2673 u50 50),Z3791⟩,⟨Z1021,(R u98 Z1840 98),Z2872,(R (R Z3931 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4025 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,(R u34 Z1911 34),Z2947⟩,⟨(R (R Z352 u79 79) u103 103),Z1223,(R (R Z2193 u47 47) u59 59),(R u63 Z3265 63)⟩,⟨Z597,(R (R Z1392 u95 95) u123 123),(R Z2376 u112 112),Z3613⟩,⟨(R u82 Z907 82),(R u94 Z1542 94),(R (R Z2724 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨Z175,Z4054,Z175,Z175⟩,(R u94 (R u82 Z1120 82) 94),(R u40 (R u39 Z2017 39) 40),Z2978⟩,⟨(R u65 Z434 65),Z1248,(R Z2222 u123 123),Z3337⟩,⟨Z628,Z1413,Z2598,Z3686⟩,⟨Z950,(R u94 Z1644 94),Z2767,Z3874⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4114,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1176 u95 95),Z2091,Z3071⟩,⟨(R Z510 u66 66),(R Z1285 u81 81),Z2269,Z3495⟩,⟨(R Z666 u79 79),Z1438,(R Z2645 u123 123),Z3739⟩,⟨(R u18 Z983 18),Z1792,(R Z2802 u114 114),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨Z303,(R (R Z4140 u48 48) u112 112),Z303,Z303⟩,Z1197,(R u34 Z2134 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z536,Z1343,(R Z2326 u125 125),Z3560⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u94 Z1479 94),Z2681,Z3799⟩,⟨Z1032,(R u39 Z1854 39),(R Z2881 u55 55),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1074 u81 81),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z396,Z1227,Z2200,(R u63 Z3271 63)⟩,⟨Z612,Z1397,(R Z2381 u112 112),Z3617⟩,⟨Z922,(R u94 Z1548 94),Z2738,Z3840⟩⟩,⟨⟨⟨Z187,Z4060,Z187,Z187⟩,Z1132,Z2064,(R Z2991 u50 50)⟩,⟨(R u65 Z447 65),(R Z1259 u17 17),Z2231,Z3445⟩,⟨(R u15 Z633 15),Z1423,(R (R Z2620 u55 55) u59 59),Z3706⟩,⟨Z960,(R u34 Z1723 34),(R Z2779 u50 50),Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4123,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1181 u95 95),Z2103,(R Z3092 u59 59)⟩,⟨(R u15 Z517 15),(R u18 Z1297 18),Z2294,Z3517⟩,⟨Z671,Z1442,Z2653,Z3756⟩,⟨(R u82 Z999 82),(R u34 Z1801 34),(R u127 Z2837 127),Z3915⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4156,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1202,(R u98 Z2154 98),(R Z3198 u61 61)⟩,⟨Z547,(R Z1362 u31 31),Z2335,Z3574⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u94 Z1528 94),Z2692,Z3805⟩,⟨Z1043,(R u39 Z1868 39),(R Z2907 u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z404 u104 104),Z1234,Z2207,Z3319⟩,⟨Z616,Z1401,Z2499,Z3632⟩,⟨Z935,(R u94 Z1552 94),(R Z2748 u125 125),Z3849⟩⟩,⟨⟨⟨Z194,Z4069,Z194,Z194⟩,(R (R Z1154 u31 31) u55 55),Z2074,Z2997⟩,⟨Z455,Z1265,Z2243,Z3463⟩,⟨Z650,Z1427,Z2626,Z3721⟩,⟨(R Z964 u81 81),(R u98 Z1739 98),Z2787,Z3885⟩⟩,⟨⟨⟨Z281,Z4129,Z281,Z281⟩,Z1186,(R Z2112 u97 97),Z3111⟩,⟨Z522,(R u94 (R u82 Z1319 82) 94),(R (R Z2302 u47 47) u61 61),Z3538⟩,⟨(R u94 Z709 94),Z1447,Z2664,Z3774⟩,⟨(R u82 Z1009 82),(R u98 Z1827 98),(R u127 Z2850 127),Z3924⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z4161,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1212,(R u98 Z2161 98),Z3220⟩,⟨(R Z559 u79 79),(R (R Z1367 u31 31) u59 59),(R Z2351 u48 48),Z3579⟩,⟨Z820,(R u94 Z1533 94),(R Z2697 u114 114),Z3813⟩,⟨Z1051,Z1888,Z2912,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
