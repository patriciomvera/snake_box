import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15435874371) (lf 155655) (lf 155655)) (lf 7315365933) (lf 5436448785) (lf 3449251)) (node (lf 113809185431691) (lf 1396146674501828646) (lf 63229100089443) (lf 3547567)) (node (lf 1946378259) (lf 68723570860085) (lf 1941613) (lf 3416479)) (node (lf 1417379) (lf 126457260597382) (lf 1675403390463279156) (lf 12483584058))) (node (node (node (lf 11208302727) (lf 15705350250) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 14295916691) (lf 3440925)) (node (lf 936836693155233932) (lf 1515577) (lf 1892455) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 139104127639757) (lf 105562780467216)) (node (lf 100616656707719) (lf 15772278987) (lf 16712130803) (lf 16912449571))) (node (node (node (lf 1812062219) (lf 16644915306) (lf 1812062219) (lf 1812062219)) (lf 133602945179827) (lf 14967087259) (lf 3309863)) (node (lf 14161207443) (lf 136901614280857) (lf 1108012517094375590) (lf 3359079)) (node (lf 1812127759) (lf 11806492703664571351088) (lf 13577380161132188991568) (lf 12886147136)) (node (lf 12416524455) (lf 14832738507) (lf 68727329366109) (lf 105565330604086))) (node (node (lf 24740957921293) (lf 3825639445) (lf 6241755165) (lf 3211577)) (node (lf 188423) (lf 1414163272302936090) (lf 1925227) (lf 3375473)) (node (lf 106113677893777) (lf 1679561) (lf 135806129692899) (lf 105563585773596)) (node (lf 102816082649227) (lf 114912858300559) (lf 2023647) (lf 128655343566906)))) (node (node (node (node (lf 1335431) (lf 2031683) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 114912858316945) (lf 3383707)) (node (lf 113811198697611) (lf 101717107957927) (lf 133606435250403) (lf 3260741)) (node (lf 3959644171) (lf 35738221977629) (lf 68726792478797) (lf 3408255)) (node (lf 1876137) (lf 15638077641) (lf 136905641320629) (lf 13825064995))) (node (node (node (lf 11208417415) (lf 16242221170) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 16443416787) (lf 3408159)) (node (lf 1543675923) (lf 1405158271937314856) (lf 1612345848116297766) (lf 3539287)) (node (lf 121506840682637) (lf 139101174472885) (lf 139104396091565) (lf 126453501706256)) (node (lf 127005338427527) (lf 1053955576194228362) (lf 16577880247) (lf 12886327360))) (node (node (node (lf 5033385995) (lf 138554572243056) (lf 5033385995) (lf 5033385995)) (lf 133603213631667) (lf 14967005387) (lf 3178801)) (node (lf 7748434236364146507923) (lf 136901614182553) (lf 1621357445551783976) (lf 3178857)) (node (lf 157231907782670) (lf 106115557171361) (lf 132507057856721) (lf 1876120)) (node (lf 15637749897) (lf 15906513101) (lf 14020102025498824769596) (lf 15369420854))) (node (node (lf 112711552966797) (lf 12685058227) (lf 14832803997) (lf 3359035)) (node (lf 100615582834823) (lf 102816351084699) (lf 58830516477995) (lf 3424627)) (node (lf 105563922038928) (lf 1876173) (lf 134706483716275) (lf 15369207836)) (node (lf 6862972516324592599178) (lf 122609439694991) (lf 8658067521) (lf 138550948364346)))) (node (node (node (node (lf 89070240874630) (lf 128656685744206) (lf 89070240874630) (lf 89070240874630)) (lf 96218677297294) (lf 132505178579089) (lf 3457297)) (node (lf 82209907356971112272592904) (lf 100617327796375) (lf 827491) (lf 3244363)) (node (lf 102814874558603) (lf 68723839311901) (lf 62129722466349) (lf 3539327)) (node (lf 1026919682631073954) (lf 1663051) (lf 139104933028053) (lf 15704342563))) (node (node (node (lf 84122371432583) (lf 16913309820) (lf 84122371432583) (lf 84122371432583)) (lf 32439284424723) (lf 1098999269653364884) (lf 3522847)) (node (lf 3422773267) (lf 106115288719529) (lf 135805324288167) (lf 3375457)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 8855504637150434525356) (lf 16644177936)) (node (lf 1384489) (lf 7315497035) (lf 136905775456441) (lf 1876142))) (node (node (lf 10403045515) (lf 8929061901273753084066) (lf 122060556353738) (lf 3326259)) (node (lf 117108525703317) (lf 9150449853405299277976) (lf 136904835915977) (lf 3309929)) (node (lf 270365) (lf 12953551008) (lf 16175136976) (lf 16241590386)) (node (lf 58827831861259) (lf 1695823) (lf 139104664395965) (lf 133053121708086))) (node (node (lf 1171471) (lf 16443187381) (lf 139103053717661) (lf 3506491)) (node (lf 100065692762246) (lf 103366643761306) (lf 1630361895557480490) (lf 3309941)) (node (lf 417827) (lf 6912860231) (lf 133605898215603) (lf 133051376877596)) (node (lf 1417261) (lf 999912930287337614) (lf 3162371) (lf 15369502784)))) (node (node (node (node (lf 4764852231) (lf 138552290541646) (lf 4764852231) (lf 4764852231)) (lf 96218677297294) (lf 1728595) (lf 3326229)) (node (lf 114908697059465) (lf 1107986675685277862) (lf 1876195) (lf 3408207)) (node (lf 12550627467) (lf 106115557187741) (lf 110016824881924623227781164) (lf 10939924496)) (node (lf 10847144904496058220550) (lf 12175328511995280900106) (lf 9298276040563618513076) (lf 16241279011))) (node (node (node (lf 110512261243017) (lf 16644882534) (lf 110512261243017) (lf 110512261243017)) (lf 92487031301390908245950482) (lf 5570617367) (lf 3260709)) (node (lf 12013707411) (lf 136901614297257) (lf 1108013067185963206) (lf 3539297)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 62129722695761) (lf 1335448)) (node (lf 3825606697) (lf 7315628109) (lf 136905708437688) (lf 16241770610))) (node (node (lf 13624369291) (lf 3825639475) (lf 120960373571738) (lf 3473719)) (node (lf 3691175955) (lf 33539064422427) (lf 136904835670185) (lf 3195245)) (node (lf 35736342732817) (lf 614467) (lf 1666395641519816786) (lf 10940022812)) (node (lf 96218878664843) (lf 1504246261309063238) (lf 139104597278908) (lf 113262180548666))) (node (node (lf 5301723147) (lf 1499191) (lf 761889) (lf 3408193)) (node (lf 828746454143238280) (lf 35738222026797) (lf 129758144512202) (lf 3187075)) (node (lf 1466531) (lf 113812943986823) (lf 1099011914909499570) (lf 1425571)) (node (lf 7315234859) (lf 7583965263) (lf 3285391) (lf 133053792796736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342595) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 7583965201) (lf 3482023)) (node (lf 96216999387271) (lf 1396146674501828630) (lf 106993846205060452603936802) (lf 3178821)) (node (lf 1946378251) (lf 33539064438813) (lf 68727060930667) (lf 3506557)) (node (lf 1482915) (lf 14027399367) (lf 1675407238955302964) (lf 12885426211))) (node (node (node (lf 10134610055) (lf 16107044965) (lf 10134610055) (lf 10134610055)) (lf 62126769446929) (lf 16309182611) (lf 3490077)) (node (lf 936836693155233928) (lf 35737953558581) (lf 57731273482311) (lf 3342675)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 139104127639725) (lf 113259361976336)) (node (lf 127005875314855) (lf 13893197963) (lf 16712130791) (lf 16912769148))) (node (node (node (lf 2885804043) (lf 138554169589866) (lf 2885804043) (lf 2885804043)) (lf 102816485367955) (lf 14832787659) (lf 3244331)) (node (lf 12013756563) (lf 106115288604825) (lf 1908841) (lf 3424615)) (node (lf 157232310468630) (lf 11806492703664571351072) (lf 13577380161132188991536) (lf 1245251)) (node (lf 11342766217) (lf 15906480331) (lf 68726792364093) (lf 12214362166))) (node (node (lf 9887797121271134789642) (lf 7852204085) (lf 8389369885) (lf 3277113)) (node (lf 450583) (lf 1414162721943142426) (lf 59930565173323) (lf 3457393)) (node (lf 106113677861009) (lf 1745097) (lf 135806129692883) (lf 10469531676)) (node (lf 129205167055019) (lf 114912858267791) (lf 2015454) (lf 131953878499386)))) (node (node (node (node (lf 1204363) (lf 13825253454) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 132505178595529) (lf 3211529)) (node (lf 113811198697607) (lf 101717107957911) (lf 1053968771944571042) (lf 3293509)) (node (lf 10404224881745549475850) (lf 68723839311925) (lf 68726792478765) (lf 3441023)) (node (lf 1482925) (lf 14027399305) (lf 139104664576213) (lf 13825761358))) (node (node (node (lf 13355901063) (lf 2031717) (lf 13355901063) (lf 13355901063)) (lf 32439284441139) (lf 16443482325) (lf 3440927)) (node (lf 1812127763) (lf 106115288719541) (lf 1612345848116068390) (lf 3244381)) (node (lf 121508719763613) (lf 106115557073053) (lf 132507057627309) (lf 128652524994576)) (node (lf 127005875298439) (lf 1679437) (lf 16577781943) (lf 1425475))) (node (node (node (lf 5033517067) (lf 16644980850) (lf 5033517067) (lf 5033517067)) (lf 133602945163411) (lf 14967005339) (lf 3211569)) (node (lf 151736094466066) (lf 7084382990303170461848) (lf 136905372803303) (lf 3211625)) (node (lf 1318945) (lf 106115490054304) (lf 132506990739664) (lf 15436284006)) (node (lf 1044936279962468488) (lf 15906611405) (lf 14020102025498287898684) (lf 126456051843126))) (node (node (lf 918820095555379338) (lf 12148170901) (lf 16980353229) (lf 3391803)) (node (lf 83573018345606) (lf 846779546229620890) (lf 1630362445917470794) (lf 3506547)) (node (lf 1335331) (lf 1876181) (lf 134706483585203) (lf 126454307012636)) (node (lf 8633913991695816810658) (lf 999913480378728646) (lf 1056881) (lf 12885450816)))) (node (node (node (node (lf 1105927) (lf 131955220676686) (lf 1105927) (lf 1105927)) (lf 11745444006) (lf 132505178546321) (lf 3522833)) (node (lf 82209907429036952849072140) (lf 135801968418983) (lf 860261) (lf 3260747)) (node (lf 10537361547) (lf 68723570745373) (lf 68726792233005) (lf 10201726992)) (node (lf 1368103) (lf 58829174317131) (lf 139104933028021) (lf 15704809578))) (node (node (node (lf 110511187370119) (lf 128658296356966) (lf 110511187370119) (lf 110511187370119)) (lf 63225878470707) (lf 680007) (lf 3178789)) (node (lf 5570256915) (lf 106115288719513) (lf 128108608413863) (lf 3408225)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 9298226494919463764140) (lf 138548129792016)) (node (lf 3288670247) (lf 6241787981) (lf 136905641238713) (lf 15436464230))) (node (node (lf 11476787339) (lf 8929043885775664726162) (lf 999920077649821850) (lf 3359031)) (node (lf 810733705035423890) (lf 1531963) (lf 136904835915945) (lf 3342697)) (node (lf 4362346513) (lf 12953518240) (lf 1990771) (lf 2031768)) (node (lf 10994520700901422022666) (lf 44535523139655) (lf 139104127525053) (lf 16644489270))) (node (node (lf 1140973579) (lf 12685058197) (lf 139103053652125) (lf 3522875)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 130307900334251) (lf 3342709)) (node (lf 811043) (lf 5302181895) (lf 1108019665061036242) (lf 16644276252)) (node (lf 3288703019) (lf 1712209) (lf 3187075) (lf 126456722931776)))) (node (node (node (node (lf 2617434119) (lf 15435874405) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 7718199315) (lf 3244315)) (node (lf 114909770817679) (lf 1107986675685277846) (lf 1908965) (lf 3457359)) (node (lf 837755303000948874) (lf 139101174472891) (lf 139104396091627) (lf 11678122000)) (node (lf 100617059377319) (lf 13893214411) (lf 9150688575524852891828) (lf 16241680498))) (node (node (node (lf 900812294115631238) (lf 138553901154406) (lf 900812294115631238) (lf 900812294115631238)) (lf 92487031319405306755432466) (lf 188021991850006) (lf 3309861)) (node (lf 14161191059) (lf 136901614297241) (lf 1108013067185963174) (lf 3162467)) (node (lf 2214813719) (lf 1581121) (lf 62129722695729) (lf 1425560)) (node (lf 3288670217) (lf 6241755149) (lf 136905708339384) (lf 2031790))) (node (node (lf 13624500363) (lf 4094074931) (lf 122059885199514) (lf 3506487)) (node (lf 188435) (lf 32439015923739) (lf 8855486620552901755048) (lf 3244397)) (node (lf 4362346525) (lf 680003) (lf 1666395641519816754) (lf 11678220316)) (node (lf 129204361732267) (lf 1504246261309063182) (lf 139104060407996) (lf 12483076154))) (node (node (lf 5301723143) (lf 31339772796967) (lf 663585) (lf 3473729)) (node (lf 828750302635278472) (lf 35738222026781) (lf 129758144512170) (lf 3219847)) (node (lf 1859747) (lf 127007486173319) (lf 1108019114164240562) (lf 12214255651)) (node (lf 4094042157) (lf 5436465169) (lf 3293443) (lf 16644571200))))) (node (node (node (node (node (lf 1138823) (lf 16107044931) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 12396716465226540220432) (lf 3514795)) (node (lf 113809185431687) (lf 1396146674501730326) (lf 106994141352965631956762658) (lf 3195205)) (node (lf 3959660571) (lf 68723570860077) (lf 62129722712141) (lf 3359103)) (node (lf 1417385) (lf 15638012103) (lf 139104933028083) (lf 12886237248))) (node (node (node (lf 11208351879) (lf 16108003440) (lf 11208351879) (lf 11208351879)) (lf 11215908654132547092496) (lf 133055135768722) (lf 3522845)) (node (lf 936836693155217544) (lf 35737953558569) (lf 57731273482279) (lf 3424599)) (node (lf 85837127663781805736230924) (lf 139100906021021) (lf 130307900154029) (lf 9664503824)) (node (lf 100617059360903) (lf 129206509461643) (lf 16712130743) (lf 12215238710))) (node (node (node (lf 5033287691) (lf 133057014022256) (lf 5033287691) (lf 5033287691)) (lf 133603213615283) (lf 14832787611) (lf 3309867)) (node (lf 14161240211) (lf 136902151184553) (lf 62129454243881) (lf 3457383)) (node (lf 157232310468622) (lf 11806492703664571285536) (lf 13577380161132188794928) (lf 13825671246)) (node (lf 15637749927) (lf 13758980237) (lf 14020102025498824900700) (lf 113261912113206))) (node (node (lf 86321394720907) (lf 7852236853) (lf 1567320846287601692) (lf 3309881)) (node (lf 3691175943) (lf 103916399648939) (lf 59930565173291) (lf 3482023)) (node (lf 88521156264080) (lf 1876169) (lf 135806129692851) (lf 113260167282716)) (node (lf 129204361715851) (lf 122609573945487) (lf 8658067569) (lf 133053390143546)))) (node (node (node (node (lf 1335435) (lf 15369617486) (lf 1335435) (lf 1335435)) (lf 1062952877763674252) (lf 114912858284177) (lf 3178765)) (node (lf 927820697673220230) (lf 135802102669491) (lf 1089997568963535010) (lf 3342661)) (node (lf 102814874558611) (lf 35738221912093) (lf 68727060930637) (lf 3473791)) (node (lf 1876141) (lf 15638012041) (lf 139104664576181) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 2031845) (lf 13356032135) (lf 13356032135)) (lf 63225610018867) (lf 14832803989) (lf 3473695)) (node (lf 3422740499) (lf 101717107974297) (lf 1612345298024710182) (lf 3342685)) (node (lf 121508719730837) (lf 139101174472877) (lf 139104127393965) (lf 131951059927056)) (node (lf 6715398561535624495238) (lf 5436448843) (lf 1117028513516142774) (lf 13825851470))) (node (node (node (lf 11476770955) (lf 138554706460786) (lf 11476770955) (lf 11476770955)) (lf 133603213598867) (lf 14966939803) (lf 3277107)) (node (lf 86321931657363) (lf 9150449853405433594024) (lf 132506789404873) (lf 3228009)) (node (lf 2214830097) (lf 12953551032) (lf 16175169768) (lf 15704719466)) (node (lf 1400875) (lf 15906480269) (lf 139104664527069) (lf 128655075131446))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 14832738461) (lf 3440955)) (node (lf 100065759912082) (lf 103366643826858) (lf 1630362445917470762) (lf 3178869)) (node (lf 319523) (lf 125358554317000) (lf 135805995344051) (lf 128653330300956)) (node (lf 8633859947400709554314) (lf 999913480378728590) (lf 8657969217) (lf 113262583201856)))) (node (node (node (node (lf 1543626759) (lf 133054732320846) (lf 1543626759) (lf 1543626759)) (lf 11745443982) (lf 941365585509941392) (lf 3178773)) (node (lf 88520417992845) (lf 135801968320663) (lf 893029) (lf 3342667)) (node (lf 12550643867) (lf 106115557187765) (lf 110016382146554406048989228) (lf 85771570872336)) (node (lf 56628540153895) (lf 58829174300683) (lf 136905641074869) (lf 16107044899))) (node (node (node (lf 92919001391241) (lf 131956831289446) (lf 92919001391241) (lf 92919001391241)) (lf 63225610002451) (lf 679959) (lf 3195173)) (node (lf 5570453523) (lf 136902151184567) (lf 127008828350631) (lf 3490145)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 9298240007367613317292) (lf 10470227996)) (node (lf 3825541159) (lf 7315529805) (lf 136905708437736) (lf 15704899690))) (node (node (lf 13624270987) (lf 8929061900174174208146) (lf 122060556353690) (lf 3408183)) (node (lf 954862087519248530) (lf 33539064487979) (lf 136905372803273) (lf 3391851)) (node (lf 270353) (lf 106115490054304) (lf 64329148555315) (lf 16912679036)) (node (lf 10994736873683535806474) (lf 44535523139599) (lf 139104597410012) (lf 138550679928886))) (node (node (lf 1140973575) (lf 16443220149) (lf 1827023) (lf 3350935)) (node (lf 720660063086346376) (lf 1548349) (lf 130307900137643) (lf 3252619)) (node (lf 1368227) (lf 6912794631) (lf 1108019665061036210) (lf 138548935098396)) (node (lf 4094009387) (lf 5436465229) (lf 3195139) (lf 128655746220096)))) (node (node (node (node (lf 4764917767) (lf 15436914790) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 1522279351784587282) (lf 3277083)) (node (lf 720655664502898824) (lf 1107986675685179542) (lf 1941733) (lf 3490127)) (node (lf 1286173) (lf 103916399665309) (lf 132507057873101) (lf 100065222246416)) (node (lf 96218610196615) (lf 15772262603) (lf 9298262528114529304756) (lf 2031651))) (node (node (node (lf 1138699) (lf 131957099724906) (lf 1138699) (lf 1138699)) (lf 102816619602099) (lf 14967087315) (lf 3326245)) (node (lf 10403111059) (lf 106115288703129) (lf 1044962122311188646) (lf 3309923)) (node (lf 2214813711) (lf 35738222010417) (lf 62129722499121) (lf 12215058486)) (node (lf 7046832169) (lf 7315496973) (lf 136905574121656) (lf 16912859260))) (node (node (lf 7453250302387237781643) (lf 7852171315) (lf 1810525) (lf 3522871)) (node (lf 3691175955) (lf 1414163272303001642) (lf 9150634525732254580904) (lf 3342701)) (node (lf 88521223381137) (lf 811075) (lf 1666395641519685682) (lf 100066027552796)) (node (lf 102815948431499) (lf 1504246261309030414) (lf 1139544861982818492) (lf 15369453626))) (node (node (lf 9961593089371192508422) (lf 31339772796951) (lf 1585337443753263136) (lf 3506497)) (node (lf 828750302635262088) (lf 68723839311931) (lf 129758144315562) (lf 3375485)) (node (lf 10773348927599370633250) (lf 113263121064070) (lf 2007157) (lf 12215148598)) (node (lf 3288702989) (lf 62127843434513) (lf 3326211) (lf 138551351017536))))) (node (node (node (node (node (lf 1204359) (lf 16241279043) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 132505178595533) (lf 3547567)) (node (lf 113811198713999) (lf 1396146124410372118) (lf 106994141370980030466244642) (lf 3227973)) (node (lf 3959644179) (lf 68723570860061) (lf 62129722712109) (lf 3383707)) (node (lf 1482921) (lf 13490512009) (lf 136905641320661) (lf 1335363))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 11216124826914660876304) (lf 14832804051) (lf 3359007)) (node (lf 1204243) (lf 1405154423445291048) (lf 1612345848116297798) (lf 3490135)) (node (lf 121506840682651) (lf 106115557138589) (lf 139104396091597) (lf 15369109520)) (node (lf 127005875364007) (lf 15772246155) (lf 16577880295) (lf 12483674170))) (node (node (node (lf 2885902347) (lf 16644964464) (lf 2885902347) (lf 2885902347)) (lf 102816619585683) (lf 14832722075) (lf 3326251)) (node (lf 14161436819) (lf 136902151184537) (lf 1621353597059760168) (lf 3506535)) (node (lf 157232310435854) (lf 11806492703664302850080) (lf 13577380161131920359472) (lf 1245285)) (node (lf 15637881001) (lf 14832771277) (lf 14020102025498824900668) (lf 12214640694))) (node (node (lf 95118293082253) (lf 12416622771) (lf 16980353237) (lf 3326265)) (node (lf 100615582834835) (lf 103916399583387) (lf 59930564976683) (lf 3391859)) (node (lf 105563922071696) (lf 1745101) (lf 134706483716307) (lf 10469810204)) (node (lf 129205167022219) (lf 113813078204559) (lf 1056893) (lf 16644522042)))) (node (node (node (node (lf 1335443) (lf 126457662455886) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 132505178595473) (lf 3244303)) (node (lf 1187857) (lf 101717107859607) (lf 1089999767986790562) (lf 3162443)) (node (lf 10537361555) (lf 68723839311917) (lf 68727060930605) (lf 3506559)) (node (lf 1876149) (lf 1044949476249747592) (lf 134706483601589) (lf 15436374118))) (node (node (node (lf 145138219294726) (lf 16912449637) (lf 145138219294726) (lf 145138219294726)) (lf 63225878454323) (lf 16443416725) (lf 3490079)) (node (lf 5570224147) (lf 136901614297269) (lf 128108608643239) (lf 3318163)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 9298240007368016167116) (lf 133050571571216)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 136905775554793) (lf 1425509))) (node (node (node (lf 13624254603) (lf 16913465468) (lf 13624254603) (lf 13624254603)) (lf 6863008549520194945170) (lf 14161633435) (lf 3309875)) (node (lf 99516339658901) (lf 9150418326558640242840) (lf 132506789404841) (lf 3260777)) (node (lf 4362346525) (lf 106115490054304) (lf 16175169744) (lf 16107372656)) (node (lf 58827831877675) (lf 8707854109071898132620) (lf 139104664527037) (lf 131953610063926))) (node (node (lf 918828892453707914) (lf 12685090997) (lf 16980353181) (lf 3473723)) (node (lf 100065759912070) (lf 103366643826842) (lf 1630362445917274154) (lf 3277173)) (node (lf 352291) (lf 1630279) (lf 135805995212979) (lf 131951865233436)) (node (lf 8633913990596238000266) (lf 999913480378695822) (lf 1056833) (lf 12885729344)))) (node (node (node (node (lf 2617368583) (lf 16644685902) (lf 2617368583) (lf 2617368583)) (lf 11745411214) (lf 1080978823225868432) (lf 3277077)) (node (lf 88520417992841) (lf 828762948696850582) (lf 958565) (lf 3359055)) (node (lf 12550627475) (lf 106115557187757) (lf 110016824868412175078228012) (lf 9663963152)) (node (lf 56628540137479) (lf 12175202411205714526218) (lf 139104664330421) (lf 16107462768))) (node (node (node (lf 110511187435657) (lf 133056342933606) (lf 110511187435657) (lf 110511187435657)) (lf 63225878437907) (lf 581655) (lf 3227941)) (node (lf 10134659219) (lf 101717107875993) (lf 135805189808295) (lf 3514795)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 1974385) (lf 1245219)) (node (lf 7046766631) (lf 5436448781) (lf 1121531563521933496) (lf 16107552880))) (node (node (lf 11476885643) (lf 1482805) (lf 122060556288154) (lf 3424567)) (node (lf 1237015) (lf 33539064487963) (lf 136905372803241) (lf 3457387)) (node (lf 532513) (lf 581699) (lf 63228563054643) (lf 10469269532)) (node (lf 102816082665643) (lf 43435743043599) (lf 139104597409980) (lf 105565599039546))) (node (node (lf 5301739535) (lf 9002857885867424759956) (lf 761937) (lf 3375425)) (node (lf 828750302635278484) (lf 35738222026805) (lf 129207851638955) (lf 3449251)) (node (lf 1400995) (lf 127007486189767) (lf 1108019665060905138) (lf 1425443)) (node (lf 3020251149) (lf 62127843434573) (lf 3227907) (lf 131954281152576)))) (node (node (node (node (lf 9597689991) (lf 15704342629) (lf 9597689991) (lf 9597689991)) (lf 35737416572945) (lf 16309199059) (lf 3391773)) (node (lf 936828446616682632) (lf 1107986125593821334) (lf 2007269) (lf 3211601)) (node (lf 85837127537679366701088780) (lf 139100906021045) (lf 132507057873069) (lf 102264245534736)) (node (lf 127005338443943) (lf 13758980235) (lf 9298276040562678857908) (lf 2031779))) (node (node (node (lf 1006739467) (lf 133056611369066) (lf 1006739467) (lf 1006739467)) (lf 100617462112403) (lf 14967087307) (lf 3162407)) (node (lf 12013723795) (lf 136902151184565) (lf 1108013067185733798) (lf 3342691)) (node (lf 2214780943) (lf 35738222010401) (lf 62129454063665) (lf 12483493946)) (node (lf 7046897705) (lf 14027432139) (lf 2072701) (lf 102266795671606))) (node (node (lf 15944059559947) (lf 4094107701) (lf 8389369933) (lf 3178809)) (node (lf 3691175943) (lf 1414163272303001626) (lf 9150666052578913616040) (lf 3285391)) (node (lf 106113677893785) (lf 178127595208770) (lf 1666395090623021106) (lf 102265050841116)) (node (lf 129205167038635) (lf 1504245711217672206) (lf 3129472) (lf 126456320278586))) (node (node (lf 96216999387275) (lf 30239992635415) (lf 1859683) (lf 3522881)) (node (lf 1269787) (lf 33539064504349) (lf 129207784521898) (lf 3391869)) (node (lf 1384611) (lf 1035941177416278150) (lf 68727329415221) (lf 12482723875)) (node (lf 7315267629) (lf 7583965261) (lf 3350935) (lf 13825065027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214638d82230f51 0xfb2429c3f907b1 0x189a42ac3f10706 0x215e33b86278e0e) (w 0x19fa42cc7070ced 0x122425c467f8c0e 0x217631386b090b7 0x182630487050bbd)) (q (w 0x217e35887070e09 0x1c1c33448618bbe 0x1a2c357863a8cd3 0x21961af886382fa) (w 0x12b4362c6030d89 0x21a61d0845090cf 0x1c14435c7070dc1 0xdb2436c5df0a8e))) (q (q (w 0x18c2204c409081a 0x1bd436d486f8c0e 0x145e1af85170d0e 0xa72438c1e30431) (w 0x177a439c0e9034a 0x181c388470f8e1e 0x18c631888758bbe 0xa6a43bc2fb0edd)) (q (w 0x35c14d487981ce 0x12b40c9829e90f7 0x5e4126801090fb 0xd0617e834090ff) (w 0x1b062a0886b0d81 0xe0c1bf840706d9 0x85402a84fc86ff 0x2206133824e90d7)))) (q (q (q (w 0x220e10182050bad 0xd0c16e86690ced 0x22162f3815705fa 0x1532443c51b0a95) (w 0x69c25d48898996 0x223628d84f89117 0x1aca447c2bd0321 0x16d2448c6ff0e02)) (q (w 0x1adc35a489389aa 0x225e372869a912b 0x1a7244cc2db050d 0x180432b469d8d6e) (w 0x195e42e847c8c03 0x18a442ec7010cd5 0x22763d180109137 0x423c2c7850021))) (q (q (w 0x1c2c2ef47818f02 0x21d643a865c913f 0x223a450c32d06a1 0xe6c22b488f8586) (w 0x69c10948a388d6 0x194e3838652914b 0x181432d48a78cee 0x22ae31782851153)) (q (w 0x22b624e849f0ba9 0x18ac352c6f70d49 0x22c6300862a915f 0x22a631788a9050d) (w 0x8523bec77d0021 0x69c14f48b383b2 0x22de235836c916b 0x18ba45cc7010dfd))))) (q (q (q (q (w 0x7140c846058c0a 0x198437d86348c5f 0x1e8c447466182fa 0x22ee18b831b1062) (w 0x18e411d85f90c99 0x1936341835e8bf3 0x22f60bb817905d9 0x22fe24e849f0bad)) (q (w 0x64245ec8bd111e 0x22f43d1c8310f46 0x18f2418c2bd0586 0x218a2ffc17d0bfe) (w 0x178a31ec35f04c2 0x16142dc48638b52 0x230618b834c917b 0x16ec24f85890c5d))) (q (q (w 0x15d2317c1750b72 0xc6c17748c3893e 0x231e02b82ec918b 0x13f2464c1e30425) (w 0x217432a48cb83c6 0x233614382df0cab 0x1a5a467c5850ae9 0x16142da46978e0e)) (q (w 0x225c31647078b42 0x17bc3fd48d187ba 0x10b409680d491a7 0x1dd205bc0b704e6) (w 0x1c1246ac2fd05f6 0x1c162ef834510b2 0xbec3f248598622 0xc4442148d78ee2)))) (q (q (q (w 0x81410948d98eda 0x20ac33082a691b7 0x237e3bc801091bb 0x8523c5c78b0021) (w 0x238e04488e183c2 0x13721bfc37f0aa1 0x23962a7854d0712 0x1daa473c19b042d)) (q (w 0x51a474c7df020a 0x17ac42348eb8c62 0xc5411e82ec91db 0x126c24f85b691df) (w 0x39c123829a91e3 0x23d630186e291e7 0x23de101820909f9 0x23e61b18367082d))) (q (q (w 0xb3a47dc37b07dd 0x1ba247ec1850316 0x14c04e46e98dee 0x14042a6404d809a) (w 0x15341e4853291ff 0x24060c481c70aa2 0x115422d83c10751 0x14ce24e85329207)) (q (w 0x2416133826f05dd 0x18cc483c6f90be1 0x1b9a484c17d0006 0x17c400146e78e02) (w 0xe0c1c045f18be6 0xb7432a82868be7 0x17cc1f6490b8466 0x5dc10c45f387e2)))))) (q (q (q (q (q (w 0xcdc1a6490d82ea 0x24460c28187121f 0x19ca489c40b06d9 0x126424646078c0e) (w 0x16427f467382f6 0xe841f8491580ae 0x153c1c48414922f 0x15427f49198a9a)) (q (w 0x146c27d491b80a6 0x180e301867a923b 0x86248fc57d0ba9 0x78c10a4921839a) (w 0x180e30186e29247 0x175232ac6550501 0x168424649258a36 0x16ac24649278b46))) (q (q (w 0x119c45b448d8b52 0x1564280891e916f 0x24a608b8454923f 0x175236bc6e50dad) (w 0x852495c5db04ea 0x80c10a492d840a 0x24c649685db125f 0x1de2499c0570431)) (q (w 0xb7a486c011121a 0x1c0436a49358466 0x24de21484248dab 0xfba49cc2b10699) (w 0x14042ed493b8816 0x24fe30382dc927b 0x176a4a0c4cd0a95 0x1be435049438856)))) (q (q (q (w 0x251626184a68d43 0x1a0c4a3c6f90d1d 0x17624a4c35f072e 0x140c2e5494b8636) (w 0x253e2818544929b 0x1d82361c6f70d85 0x61416846f7860e 0x16ec138859c85a3)) (q (w 0x12043fa49518b6a 0x1c0434c49538fe6 0x247c275466b8cd6 0x247e2be85b48d33) (w 0xb2a4aac4c30b75 0x71c26d495784ce 0x424acc5b50b72 0x9bc1a847398e72))) (q (q (w 0x241c341495b86a6 0x2422483c35f0006 0x167a118c22b0462 0x424aec5d104ea) (w 0x127c4a8417f82fe 0x924179495f8b6a 0x258e17a85da92c3 0x25962e882750671)) (q (w 0x1ff2245c4990915 0xa7a4b3c5e70bde 0x15ca4b4c2490b52 0x25ae20f84550856) (w 0xfaa45ec5a11179 0x71c2dc496d8742 0x17e40be496f8b6a 0x116c1e084548bf3))))) (q (q (q (q (w 0x25ce124857a92e3 0xa6a25ac4b50ce5 0x226c0a2423f847e 0x25d617e815305be) (w 0x12fe1c48383097d 0x115422880590751 0xa0c458814692ef 0x17a4188834292f3)) (q (w 0x13c416d855e92f7 0x25fe28184ea92fb 0xd3a4c0c4cb0aa1 0x1c342ef498382be) (w 0x16da4c3c6e5130b 0x130c2a849898b46 0x9b413a82ec9317 0x263e0828142931b))) (q (q (w 0x16602c805107d9 0x13fa4c8c52109f1 0x21d41414993874e 0xf7c4c3869a90eb) (w 0x265e3188142932b 0x22c60a188b10505 0x6424ccc07711d5 0x25bc4ac82670a3e)) (q (w 0x1e9a4cdc5e10b72 0xfe42a0499d85e6 0x268638485de933f 0x171c4d1c6ff0e02) (w 0x269e03888ea934b 0x15cc2bb84891335 0x1de42f087b10b0e 0x161c3dd499b8f76)))) (q (q (q (w 0x268c2e249a98ae6 0x26ae15b829c9347 0x260a4d6c2b306a5 0x1c0438449af8632) (w 0x1a341af46ff8dfe 0x1c264cd85e28d1b 0x178a360c6c1094d 0x261c371499b8b42)) (q (w 0x1a9a4c3c5410dc7 0x1ec0a446a78d6e 0x177c37f85ca9363 0x26ce0f3887e8dff) (w 0x26d6127800b03d1 0xb8c4dbc6070e21 0x223c1a949b98bbe 0x26ee2d087ba911f))) (q (q (w 0x1c2232ec6810cb9 0x55c3d447099376 0xfb401383ea937b 0x270615d85b8937f) (w 0x172a4e1c2e903d1 0x1ad635a86b70e06 0xe02381c5e70f79 0x270a4e2c3eb137e)) (q (w 0x270e2bd84ff00ae 0x130c38586c3094d 0x15a44ac470b8bbe 0x130c36049c78f62) (w 0x1cec16485bb0d83 0x271c2bb85890322 0xfe44e1847f0f76 0x116423a87ad06e2))))))) (q (q (q (q (q (q (w 0xf0c280877908a2 0x1edc2f285250796 0x14743d985210f7a 0x270e3d8870906da) (w 0xf0c4e185e108a1 0x1ec4384836d0796 0x68c4d989b49387 0x134c25c84bb005a)) (q (w 0x13fc13681910b3e 0x12242d385730af6 0xf0c29085251386 0x1ec43bc870906da) (w 0x26ce15d873a8e13 0x1af42dd84870d81 0x1a2c0c886af0592 0x256439d835f0b12))) (q (q (w 0x26d607181428d83 0x1eea4e1c4750bc5 0x1eb41fc83710d82 0x1eac1d585251386) (w 0x1ec43d787790eee 0x1ecc28084e10aa6 0xdb2360c7b70bd6 0x1ec436089c7883e)) (q (w 0x223c39d46c18e12 0x1de40a581570f52 0x14744e3488f8f62 0x1b0638487b10d82) (w 0x134c25d81c10b75 0xdb429281909393 0x27242dc84290b12 0x68c25d49cb8912)))) (q (q (q (w 0x16241208574939b 0x27464d987a4939f 0xa0a343c68706bd 0xb040c849d381c6) (w 0x14944e489cb0e76 0x1ec43bc841f06da 0x149636084890e12 0xdf2360c14b01ed)) (q (w 0x1c2625c84bb005a 0x15024e5c37b0981 0x14943dd49d58986 0x275e13a82ee8a4b) (w 0x14924ecc4cb0b69 0x16142ea45259376 0x16ec0e284da93b7 0x277623f84a689b7))) (q (q (w 0xf7434780450731 0x1a0c34d86f910a6 0x177c386835f0dca 0x13843d787ab07f2) (w 0x1ecc1b887b70bd6 0xdb41d584750f5a 0x276a341c5e30f62 0x1a2c1af468f916e)) (q (w 0x15ec136859e8d17 0x7fc28b470d8ae6 0x12b40db84c893bf 0x135c0c841b7894e) (w 0xf1c13488f70a96 0x276c2bb85d70782 0x1c2c2a549e18b0a 0x1b94316814493c7))))) (q (q (q (q (w 0x55403b83dd0d36 0x104422c871b01fe 0x179c4f183f3078e 0x178c23a87ad06e2) (w 0x1ec43bc89e10f7a 0x1eec1ce84f908fe 0x14943d8836d0d06 0x46422d46838f66)) (q (w 0x26de4db85de8d37 0x6442f7832d0f51 0x1ef42eb826912de 0x15dc3d887790bce) (w 0x1c2c2da47798b0e 0x1de423a87ad06e2 0x161c2b9847f0bc6 0x1a0e34187b30a4a))) (q (q (w 0x1752385c0d10861 0x26dc16f477988ce 0x1a0e34187ba936f 0x11f24f0c18511c9) (w 0xbba42fc5df10be 0x71c1a649e38632 0x279e1b8885293cb 0xdb2341c9bb0d05)) (q (w 0x169c2f149e9873a 0x12242d389a893d7 0x13e43d889e90d06 0x1a0e34185250912) (w 0x5124d4c4cb0a95 0xa414c49e980ee 0x1dc38d49ed8536 0x27c615a85b893df)))) (q (q (q (w 0x952245c17b0915 0x5d40d6425582f2 0x166e24f859a835b 0x123a2cec49f0b39) (w 0x5e4129448f82f6 0x7a60bb81e884a7 0x7ba0f5c17703d5 0x5dc0f641ef82ee)) (q (w 0x6be0ba81ae83db 0x9422ccc49f0b31 0x5e4127425182f2 0x167e24f859e849f) (w 0x137a298c49d0a61 0x127429a44df8936 0x14be24e852e8a6b 0x228a26ec49b09b9))) (q (q (w 0x5e444048a388ea 0x249e0bd89269103 0x25ca246c17b0919 0x10ac4ae49738b52) (w 0x27662d189d892bb 0xe620eac16f03a9 0xd641cb439986b2 0x131e24984c6872f)) (q (w 0x160a264c4930991 0x125c2c04583892e 0x8ee0b8823a8b03 0x146211cc1710471) (w 0x125428a4519892a 0x10761ad841c8a2b 0x6620e9c16f03a5 0x5cc242419982da)))))) (q (q (q (q (q (w 0x120e0b98482890b 0x21a2243c173090d 0x22ec418486988ea 0x18be2d0862e9063) (w 0x237245dc5a31391 0x17a442c48dd8f3a 0x17ee2fd800290b3 0xa2fec5fd0005)) (q (w 0x17dc00145f58bea 0x17de319817c8007 0x5f2319c63502f9 0x18e40be46358c6e) (w 0x5f631d817c8c6f 0xd7a31cc68506bd 0x1c442ef435f8d12 0x187e380861e8bbf))) (q (q (w 0x188a308c6e50c21 0x1a0430946238d6e 0x189634086248c27 0x18fa31dc6f90d75) (w 0x1bec36c463f8df2 0x17d637d85f48d03 0x18e2319c6fb0c65 0x1bd436646398df6)) (q (w 0xe37a80028d0b 0x1a1a31ac6f50c69 0x1b7c34946878dea 0x1a4e36f86ce8d13) (w 0xd7a31bc6df0c6d 0x1abc2fd435f8dbe 0x1a2e357868a8bf7 0x191a30cc6750c31)))) (q (q (q (w 0x19d432846478cea 0x199e33a86668ca3 0x422fec6750bf9 0x60c008417582ea) (w 0x5ee0bd80108307 0x420b5c16b0021 0x5e4008417782ee 0x6060c0801082f3)) (q (w 0x4233ac7870021 0x1e6c00846af8f1e 0x1aee3cb80108d6f 0x42366c7590021) (w 0x1e4c00846cf8f3e 0x4638c80108db3 0x642004c0090321 0x3c0c8400d801a))) (q (q (w 0x6461ae8484801f 0x121a241c35d0905 0x12440c8448586ba 0x120e24884828323) (w 0x123a242c4910909 0x127c4ae44878932 0xd062f48340891f 0x1a0e34187b1138d)) (q (w 0x1b7e006800902f1 0x153a372c2fb0685 0x15c0f646f58796 0xbbc10181ec8df3) (w 0x182433b41ed85e6 0x1b8e37185448df7 0x2712327c5fb0c9d 0x10a42bd47018736))))) (q (q (q (q (w 0x1b5c4c247118aea 0x1c663da87b712fe 0x1d662ec82090a61 0x51c07080db0bf9) (w 0x1e3e18785fe8f0f 0x241a3c9c58713b1 0xcac1a8437386e6 0x1e6e37d83468f2f)) (q (w 0x1a8a3cfc6770689 0x2446f495d8bfa 0x5124e3c00d001e 0x73c43249c980e2) (w 0x1b8e28186e293e7 0x27d607f841908a9 0x271a4fbc5a30bc5 0x27e63d882bf058a))) (q (q (w 0xd4237dc6fb0685 0x10a42ec49fb8632 0x27fe102853493fb 0x5d2500c4f909fe) (w 0x8a443d4a03804a 0x28162be855890f7 0x178a503c68b0da1 0x1dc0a34a098b56)) (q (w 0x1644df88de9417 0x18c44f44059889e 0x143c2868864941b 0x284618b8350941f) (w 0x271a509c5030a81 0x17542ec852304de 0x1ec42c8896f0b72 0x1d663ac85d4942b)))) (q (q (q (w 0x3fc22b4a178b22 0x27464da89d09433 0x114250dc5910ba9 0xf6450ec4190722) (w 0x1a9434e8a1f8876 0x2802510c89f0e1e 0x3fc4da4a018742 0x28962be85b89447)) (q (w 0x1c12513c5c90542 0xdc42534a2985fa 0x28b613a85da9457 0x17542ed82750b35) (w 0x28c61f9854a945f 0x241a4e3c7b1138d 0x11cc1b64a3380f6 0x68c4d5447188e2))) (q (q (w 0x28d61f9854e9357 0x145251bc2010a29 0x9b417745158db6 0x153c1c4854c8db7) (w 0x169c244870c9473 0x28ee24484f88e1b 0xf6251ec58d0ae9 0x17f251fc3b3075e)) (q (w 0xf741ec8045002a 0x290e26685509483 0xd42522c3c30751 0x1aac2324a4782c2) (w 0xe7427c46ab8d0e 0xc9c0064a498a3a 0x29360b083529497 0xf741ec80450731)))))))) (q (q (q (q (q (q (q (w 0x151c1dc89de949f 0xebc27549df8a82 0x17fc3694a518772 0x29561ce868294a7) (w 0x116252bc0790bf9 0x14d252cc119074e 0x13fc292820506c2 0x12ea292c4891476)) (q (w 0xbc251dc4c1070a 0x15ac1774a5b8636 0x4541774a5d8bb2 0x2986134825294bf) (w 0x50a531c2f305e2 0x4441784a658cae 0x29a606680c894cf 0x29ae22b80c50849))) (q (q (w 0xdc426184b90f65 0x28fc2a0847f06de 0x216a536c3f714a2 0x3f242dc7b30b4e) (w 0x2de1a780fb016e 0x29be18b81df05e1 0xfde1fb850d0a81 0xf0c535ca6b08a1)) (q (w 0x29ce2938a2e94e3 0x31453ac3a908ad 0x29de4bb84250016 0x29e62d482490531) (w 0x131a53dc323138d 0xd0a53ec545037a 0x11a41b64a7f8542 0xf2c4ff4a8188da)))) (q (q (q (w 0x7524ffc4f909fe 0xdb2321c6350c86 0x13e42c8839d1472 0x2a0e3d8851b124a) (w 0x2a1652789470c99 0xfe44f38371075e 0x2a264fb87ba950f 0x131a05bc2c7016d)) (q (w 0x6f422f8a07940e 0x22542a0854508fa 0x2a2e4c2870f11ea 0x11f2546c2b50699) (w 0x1ad623183070d6a 0x1a620d6c02d0359 0x115422b84190722 0x12ec0d684b88d33))) (q (q (w 0xa741338254835b 0xb1c39d4a8f853e 0x1542549c7a91523 0xfe43db8a9589aa) (w 0x1eec22e847d07e6 0x1e9254bc70f112a 0x237c2af81ab046a 0x17c424180a70836)) (q (w 0x10ea0d5c64d0c76 0xdb254cc41b01b6 0x2a1c23e4a9b89aa 0xdc451083dd027e) (w 0x22544c2889709c2 0x156209fc3f90e1e 0x120c5278a9d8866 0x1704326863b128e))))) (q (q (q (q (w 0x225c44a850d08fa 0x26143878a8b0dd2 0x251e0ab83f9113e 0x1cea54fc4d10971) (w 0x153428f89c70592 0x27644a885bb0b2a 0x2a862d187b10996 0x130426183f70355)) (q (w 0x1ddc3d587af0972 0x26720d5c5a30942 0x106c2af8229046e 0x143453e83f6933b) (w 0x17ec2f886d10c9a 0x6ac23f84f7133a 0x214c03c807b06de 0xe4422683a707b6))) (q (q (w 0x13843bb87ab0f5e 0xd4a0d5c3f90942 0x2a2c4fc899d8296 0x13e427f8501040a) (w 0x156253ec7ab0f5e 0x11f44cb85c1086a 0x1c3c44a889f0dd2 0x52c54883528b83)) (q (w 0x23d42a085c11547 0x2a442dd45c1930a 0x1e9a2e0c5c10986 0x27e43d28a6f0466) (w 0x15642af8a25056a 0x170407f84590832 0x23d40d58a7d08fe 0x26143d486e9112e)))) (q (q (q (w 0x1edc1fc8947113e 0x13843d587af1542 0x1eec2d184a10f7a 0xd4a0d5c7b91512) (w 0x1cec3d485c1858e 0xf7c03c8a32928f 0x28961fa83711532 0x1243c386950731)) (q (w 0x13e428f888f028a 0xfd4512839107aa 0x13843bb87ab0f5e 0x293c22f847c8733) (w 0xc28f8691111e 0xe4403c807b09f2 0x1eac1cc83d907ba 0xdc454c84e10eee))) (q (q (w 0x14d41d58a4e8733 0x13fc00182050d22 0xe4403c807b09f2 0x1edc1fc89e707ba) (w 0x22541b88a990732 0x1c3c35288970c0a 0x1ecc339889f130a 0x1ee43bb87ab0356)) (q (w 0x15420d5c7bd09c2 0x10ac4a8488f87e6 0x1ec426585a313b2 0x13544a84a338f76) (w 0x11ec4754a6f86c6 0x38c53eca2507aa 0x1ebc2f185a50f4a 0x1ee43dd87770f56)))))) (q (q (q (q (q (w 0x261444b889f0d4a 0x3f2548ca330f66 0xdc1638355025a 0x1c6c39d87a91502) (w 0x5440aa81570eb6 0x2a44096c47d0296 0x22543dd845d0f62 0x13444a843558e1e)) (q (w 0x5443ad84691502 0x4b238dc5a30f62 0x1edc1fc870f112a 0x11743dd87b106aa) (w 0x225438d847c825b 0x28cc3db83f90e1e 0xe621aac45d0f76 0x1a9444b8605112a))) (q (q (w 0x27fc44f89850e1e 0x10fc1aa87b30ce6 0x1ee43de81ab025a 0x6ae28d8888825b) (w 0x2a721aac26f138d 0x16d425c857d08fe 0xf641b6836f09a2 0x168c3d88391073a)) (q (w 0x148c47b85da8733 0x164c16489c68e37 0x277c26185b50b76 0x1eac3d7847d0e76) (w 0xb1c1a749df8b7e 0x1d6c39d87a9065e 0x28ce0a5815102ae 0x22541cc871b13be)))) (q (q (q (w 0x1c3c374889711ea 0x13843dc889f130a 0x1edc1fc85a3142a 0x4fa0d5c7bb0356) (w 0x2a0c3db87ab0f5e 0xb1c2dd413f8f76 0x1cec3d484c30733 0x140450ac1570a82)) (q (w 0xe4438d84f913be 0x138409f85e113ce 0x22544c288f5112e 0x2a0c3db83f90e1e) (w 0x6ac3d986730f76 0x54454b413f825a 0x6ae45b846f0eb6 0x4b63d8812d027e))) (q (q (w 0x168c2658a6f0e11 0x2a2c3708a14827f 0x12843d587af0c12 0xbf41a149df8b46) (w 0x29be0de8a06942b 0x4fc3db83f913bd 0x1eec3de87b107a2 0x2a2e08784549507)) (q (w 0x4fc3db85031505 0x1eec3de83d10f62 0x2a0e17e8344827f 0x4fe3da8487027d) (w 0x251e0a58157128d 0x82417682d50f4d 0x14cc10284ed0b8e 0x156c2a682290a02))))) (q (q (q (q (w 0x25442da83670afa 0x1ec43de87b50f72 0x25442618a2a92a3 0x182437e84810f76) (w 0x1b5444f86e90d86 0x1ee409f87b31342 0x29f451049518f6a 0x16943d280e306e2)) (q (w 0x1eac3d789510bc2 0x1a9c34e87bb0eee 0x1ee409f87b30e1e 0x15fc117855a92a3) (w 0x1ebc32385ff03a6 0x7cc262868d0eee 0xe4c27685410a8a 0x1c641fc8503072a))) (q (q (w 0x12043d587af0f6e 0x227c37486090dc2 0x191e3da89a10daa 0x1ef409f87b312a2) (w 0x1c224a8c12d0f72 0x164c4e385291472 0x168c26589d91176 0x1a7451283d89443)) (q (w 0x2742512c3710d4e 0x28941c8845901fe 0x16d42be85590832 0xdc425384c30b76) (w 0x18143bb87ab0f5e 0x1ba4361870f0f76 0x1e924e8c481113e 0x17842d286991446)))) (q (q (q (w 0x1c3c30287bb13a2 0x268436a889f0dd2 0x27463d98a330902 0x28863dd83d11442) (w 0x263c21b80db1481 0x164c4e383230f4e 0x17542ed86ab0d1a 0x1eac3d785010a0a)) (q (w 0x29ba515c5bf0eee 0x28ac2a0854514da 0x1b843d587af1176 0x1b54387869d0c0a) (w 0x1eec2d184a11342 0x28843db83f908fa 0x1ac43dc848712a2 0x28ae09687b50c12))) (q (q (w 0x176c2dd850113a9 0x1cec3d4832f058e 0x28ac0a881570eb6 0x182437087bb0b46) (w 0x254451087b707f2 0x1ee409687b5090e 0x4b43da87b913a2 0x176a4a8c9510f76)) (q (w 0x1b440db49d1865e 0xdc451283930d16 0x12043bb87ab0f5e 0x1c3c44f85370d86) (w 0x1ee409f87b30c8e 0x25440d587bd0f6a 0x2642096c7b1025a 0xc7c2ec413f873a))))))) (q (q (q (q (q (q (w 0x30c12941ab8b26 0x1eda323c2ed05e2 0x254626184d50a82 0x1e403d85fd0d29) (w 0xdc454c83dd149e 0x275615785b89323 0x288618e823d05dd 0x176a512c2750b39)) (q (w 0x28ce2918a2b8666 0x146c536c4d70a99 0xcc419989c694df 0x16842c489d494fb) (w 0x134452a852493ab 0x2956211857a8a4b 0x175a548c2090bb1 0x56c3d44a978a02))) (q (q (w 0x29f44e3875b065a 0xf0c2284a9d84de 0xf1c1b64aa18796 0x286622e8a18954b) (w 0x284a553c24905dd 0x9142bb4a1387f2 0xb0439d4aa98b12 0x27745244aab938e)) (q (w 0x13543d9868306e2 0x1eca341c4c30996 0x1a4452783710a4a 0x1edc1fc83f70d0e) (w 0x1eac3d784e10d06 0x1b8409687bd0f76 0x1b0c387869d0c12 0xd0a4eec4c3113e)))) (q (q (q (w 0x17fc520830b08f6 0x1ea43d2819501ba 0x1a3439d82c70576 0xdb44e383ab03e2) (w 0x106420f82670876 0x16e42b985750542 0x1ddc3d587af0f62 0x4b43de87bb0b42)) (q (w 0x28d41ec4aad86e2 0x15f42e2850109c6 0xdc425384ab155a 0x135c26a87b30916) (w 0x1ed450987b70996 0x1ef43dd84c313ba 0x182437e86e10cee 0x1b0c38786a70d3a))) (q (q (w 0xdc442d44e3913e 0x1434542485b86de 0xfe42da857d0b8a 0x1eec2d087ab0f5e) (w 0x1a7430486fd0f7a 0x138c42d84e10e1e 0x23fc2e2450d825a 0x14343db85b50afa)) (q (w 0x4b43de87bb0b42 0x143627186090dfa 0x1684281891f0b89 0x1bf43de87bb025a) (w 0x14343da84e30c12 0x1cec16389bc8a1b 0x17142808a3108fa 0x1edc2da85bb0afa))))) (q (q (q (q (w 0x1ac437e84e30a1a 0x1eec09685a10c12 0x2a1c3d944e38f7a 0x14dc50987b50a4a) (w 0x1b843de87ab0f5e 0x138c387869d0c12 0x1436261812d0f76 0xe441e7841113dd)) (q (w 0x1d6c03483d907ba 0x271c29587bd08c6 0x2ab42c3836d0b12 0x122c26183710956) (w 0x1ecc44f86c30d06 0x138c22e84d70996 0x19dc387869d0d4e 0x1edc26a812d0c12))) (q (q (w 0x11dc3d887bb0a1a 0x37411d43cf89c6 0x17fc0d98281050a 0xd1c1a182fd0616) (w 0xb1c4e387a903e2 0x1a3439d86510592 0x1ebc4d987a508f2 0x19dc2a987770f56)) (q (w 0x162444f86010c12 0x16842dd82a10b6a 0x138c3de845f079e 0x27206ec12d0f76) (w 0x2a7454b409d80ce 0x1ac4370847d0a82 0x16e44b783f90c12 0x16842c285b50986)))) (q (q (q (w 0xf3e3dd80dd025a 0x2a74271c5290bad 0x9bc53d450d9556 0x1a0e28d8a348a4b) (w 0x216e1b6852713b5 0x122c2b9841f116e 0x1434430847d0d06 0xf3c3db84cb09aa)) (q (w 0x16e42da896f0f62 0x4b42d080dd0b0a 0x8241aa43cf8f76 0xf3c22e89db0bb2) (w 0x3742c2896f0b72 0x3763dd812d0b42 0x28044ff836714d5 0xd560258948825b))) (q (q (w 0x7a21e7c39b14d5 0x18cc325450d840a 0x2562325c2270c67 0x237a341c3630b22) (w 0x160a040c0850102 0x2162ac855f04ba 0x175a12ec59106d9 0x147c2a745598a46)) (q (w 0x10ac214886890c3 0x252650b836c923f 0xdb21e7c367079d 0x2a4a4acc8b71436) (w 0x19dc23e853f068e 0x26ce15086090d62 0x26f60a281030f0d 0x4b221ac435028d)))))) (q (q (q (q (q (w 0x9b44eb412d8742 0x27be2be85bc93bb 0x280250bc0ff1391 0x31c17785d30aa2) (w 0x29ac0f4811708b6 0xd8c1c2805311be 0xfac1f689bf06c2 0x13fc27c8205138a)) (q (w 0x251c23e4a1b8742 0x251e1f986090d62 0x286a518ca8108ad 0x168c06e87ad128e) (w 0x286e2f187b1124e 0x26cc21a8a050b79 0x177c437889f0dd2 0x3743d683ed00e2))) (q (q (w 0x52c05b873a886b 0xdbc53584a7086a 0xfac1b18385070e 0x1ee406e87ad138a) (w 0x2de44f86c30f66 0xd7c21986ef0109 0xe1e23e8539094e 0x1c6427585051546)) (q (w 0x1eac3d780b70722 0x227c37486c30902 0x182435889a10daa 0x1edc3dc87b50f66) (w 0x55c21a84a6816f 0x27141f5836f070a 0x1b0c3d980dd0f5a 0x55c1c34385913e)))) (q (q (q (w 0xe4438c84eb0a0a 0x1edc05b87a9070a 0x1b0c24087ab0f5e 0x268436a889f0dd2) (w 0x1ed43d986090d62 0x13541bf40b78f72 0x27141f589bf06c6 0x8b42ad437f8f62)) (q (w 0x1424345817d0afe 0x12a44ac81950f7a 0x7e42a584c309aa 0xe6c27584f10a02) (w 0x1ec405b837f0722 0x1eb43bb87ab0f5e 0x1ba4361848101ba 0x1ecc4d086d5113e))) (q (q (w 0x286c4a387b90f6a 0x178c2d185a50f4a 0x115c0628058816f 0x271a02cc3a110d2) (w 0xd4a1bfc32d0652 0x8842ff438582c6 0xc6c1764387843a 0x14e60718146886b)) (q (w 0x251e45b891f1249 0xfb205bc0b70f75 0x1bc42c049b38722 0x286e13286f18d16) (w 0x171253dc5870ae5 0x116a50dc5cb1436 0x662543c423022e 0x396141828101ca))))) (q (q (q (q (w 0x2a52489c4071225 0x2a5e1b68a938816 0x1e9254ec0b10be1 0x9a41274aa3936a) (w 0x2ab62be85769557 0x178a557c24d05e5 0x1eb423a80b71376 0xd5427640b781ba)) (q (w 0x12044d087190daa 0x140c06e87ab0f5e 0xfc21aac7b50f6e 0x237c040871986f6) (w 0x19cc062811311f2 0xe84096845714d6 0x20623a805910d2 0x1ecc23b89df0f75))) (q (q (w 0x2043da83550a06 0x117406e87ad0f6e 0x2dc231875b08be 0x7a2040c7bd0f72) (w 0x19cc27c84ff0a3e 0x44c48f87bb13b2 0x102c22b836d022a 0x1ec402c83a1080e)) (q (w 0x11d4231875b08ba 0x16606e87ad016e 0x6b21aac47513ed 0x22ec2d184cb1412) (w 0x265c0208a9c835b 0x10dc1ba855f11d6 0x1b9c36181b70866 0x1ecc24089a1113e)))) (q (q (q (w 0x193434586d1035a 0x1643da84870f76 0x1eac3d780810a6e 0x2dc23a845f0eee) (w 0x1ef43dc80dd0f5a 0x2062118a8a80b3 0xe641c7840d10a1 0x140c37089510a8a)) (q (w 0x1edc1bc80330c12 0x1ed446f8a9706da 0xe841d1839b083e 0x1ef43d8845708aa) (w 0x168406e87ad08ea 0xb8418082388067 0x5142fe804305c6 0x181442e80e301b6))) (q (q (w 0x194438789a1132e 0x44c3d388df0026 0x1cec01980ff022a 0x20423b87bb0d1a) (w 0x1d6c23a80590aa6 0x1ebc3de846308be 0x3743d687770f56 0x29ca019c0b708ba)) (q (w 0xb242dd405986ce 0x8e62d184d3035b 0x1eb21c7c377153d 0x2a22206c0dd1386) (w 0x194606e87ad08ea 0x7a417389370bb1 0x115c27f8915018a 0x117443483a10e36))))))))) (q (q (q (q (q (q (q (q (w 0xcc06e87ad08ea 0x1d6e05b86510ce6 0x10343dd85a51545 0x1b54373869901fe) (w 0x120438789a10c0a 0x11d422e875b0f6a 0x1ecc01980dd0f5a 0x37605b87b90ca2)) (q (w 0xcd2206c3670a61 0xb0416385250412 0x16e439d85d914fa 0x16842c289db12de) (w 0x117401980dd0f76 0x11e405b4033816e 0x21fc17740338066 0x3762c985b8816f))) (q (q (w 0x176c2ec852704b9 0x1ec426a84d706fe 0x14a44fc834c84bb 0x154426b837f0a9e) (w 0x175c215836c8a4b 0x135c12e837f078e 0x9763d883890a92 0x27e42db85cf0699)) (q (w 0x27e42de46518a52 0x16342ec473b8b9a 0x1dde2a485d48eb7 0xdfa3d3c60705c1) (w 0x9742ec85bd058a 0x1ebe063842486ff 0x1eec3db85250f79 0x17bc2f585e70f52)))) (q (q (q (w 0xca3dac0330f67 0xb142dd47038e06 0x149c28d8a7690a3 0xdfc2c285910a9a) (w 0x14a439d48df84ba 0x1edc12e88df0a9a 0xcc2f785eb0f52 0x1cee3dd87030f6a)) (q (w 0x22dc1b6859106fd 0x1edc3de84070816 0x17ac2f387b30f52 0x1cec3dd87b10bde) (w 0x19442a6437f8066 0x1cee2f580328ca3 0x976292825d0ca1 0x1c0c12e85ef0f51))) (q (q (w 0xcc2f0873b0f6e 0x178a019c7bb06fe 0xe444f3425d8b4a 0x14962d285ba86ff) (w 0x194601480c102e9 0x18f2381c1e105e1 0x4840dc81fd076e 0x78c17941fd8246)) (q (w 0x1cee24484fe8c7b 0x8523d8c3070b95 0x180c4a747b3839a 0x41c08485fc8c07) (w 0xd0c13185c88f6b 0x9a417947bd8616 0xbec3cf48df85e2 0x343be479f8c12))))) (q (q (q (q (w 0xbc247cc7c9001e 0x2447c4915822a 0x2546258821291f3 0x85a4b6c47512d9) (w 0x78c17849bb8106 0x29ce258821693bf 0xfc2496c92d0a99 0x3142284a7d8112)) (q (w 0x7bc1094a8988ae 0x2a7619885d89517 0x16b254fc19f0975 0xbb2551c48b0af2) (w 0x297422a4ab1848a 0x11bc2f08115064a 0x23e63e488f894bb 0xd3a559c2c306a5))) (q (q (w 0x2ade1938ab5857a 0xd3a55cc24d05dd 0x17bc3874abb864e 0xcac19388f8957b) (w 0x2b0625b81ae957f 0x15d2561c1c5035d 0x84a562c2450b12 0x30c1764ac7833e)) (q (w 0xb0c47c4ac985e2 0xddc1b64acb857a 0x2b360c9821886ef 0x13b2567c8b708a9) (w 0x18d43484ad18a02 0x2b561df841495a7 0x5e256bc2690671 0x109c5524ad9817e)))) (q (q (q (w 0x171a552c45b08ae 0x7845314adb8a16 0x88c3018a8295bb 0x2b7e0d3829c8c07) (w 0x2b860bb81750431 0x56617d81590689 0x13e232ac65505bd 0x2a92286c4ff0a1a)) (q (w 0x2b8e1f883ed0706 0x20b2572c3a109fd 0x1b9c2ae4ae791e2 0x2bae119828095d3) (w 0x2bb61ae84911211 0x1302512c5d11449 0x1302577c025004e 0x109c22b4af18056))) (q (q (w 0x1092579c69b084a 0xde449d4af5884e 0xdb420f8ace9277 0x119c4fe8ace95ef) (w 0x132c25d49fd86c6 0x262e1f9898a95f3 0x2bee115830105b9 0x16d2296c52d0bb5)) (q (w 0x9a412a4945928a 0x2bfe240855a95fb 0x178a580c4d50a95 0xc8c2eb4b038892) (w 0x99c24d86df0a46 0x16e44b785b51102 0x16142ba8573018e 0xf0c27f4b058b42)))))) (q (q (q (q (q (w 0xff42a34b0789f6 0x2c260f1803287fb 0x13e2585c1550e41 0x4143b24b0d893a) (w 0x4143b74b0f8fb2 0x147c27d4b118fc6 0x2c2e0ab8b0a9627 0x15ca4bcc0e312f1)) (q (w 0x22040ef84ff1606 0x25bc2dc82670dbe 0x15cc06385b50936 0x15020efc5a10aea) (w 0xfe41ed4b038bca 0x2c5e1b883de962b 0x177a4cfc5eb133d 0x191249fc2fd127e))) (q (q (w 0x1ada0e9c1d30bf6 0x2c66414800d0012 0x84a58dc20303dd 0x5d4006800902ee) (w 0x1e0258ec00d0012 0x2c7e3ee800d0012 0x85410980511405 0x75c56481d71407)) (q (w 0x2c7a590c1d705e2 0x7840bb4b1f801e 0x2c965648a029647 0xbc258ec00f1639) (w 0x10ac2cd4b25964a 0x1e12593c5db0bae 0x7840048b29801e 0x2ca2595c7f103ae)))) (q (q (q (w 0x2ca63f88009001a 0x2cb60d280e9053d 0x1544597c3c90a65 0x80c1774b318a9a) (w 0xa241664b3385e6 0x116a166c1c104ce 0x16ac2604b35818e 0x2ce651d837c966f)) (q (w 0xbb259dc3710fe5 0x7041094b3d84de 0x2d061918646967f 0x8144a1c9430b35) (w 0x2a442ea48839106 0x2d0e29489e09523 0x2d160ed852309f5 0x2d1e0eb892f05e1))) (q (q (w 0x166259ec2671679 0x100c40945999286 0x69410c494387f6 0x2d2e133829e9693) (w 0x85a5a6c51b0a99 0x94c1774b4f8382 0x16142eb4b51920a 0x2d5624087ca96a7)) (q (w 0x13fa5abc3cb0a61 0x169c5514b5983c6 0x169c24384bc9547 0xc5459f8b1c96b7) (w 0x126c3844b5d862e 0x2cfa5afc49906ca 0xb141a94b6183c6 0x175c5ab85d896c7))))) (q (q (q (q (w 0x15e25b2c27116af 0x6a410b4b67888a 0x6744dd4b6995de 0x2db6041821096d7) (w 0xa410b4b6f833a 0x2dce56c8b718046 0x2dd62f0829d0532 0x2c4a5bbc8b70bb5)) (q (w 0xd8c26d4b7983b6 0x105226dc5b90b3a 0x15c1774b7b86ce 0x2df61368275131a) (w 0x7ba5bfc3f908f9 0x61459f821700a6 0xc9448a4b818382 0x2e1618d834c9707))) (q (q (w 0x28b628d8a2d1249 0x80c58984af0425 0x1c410a4b138a9a 0x164c18f85d6970f) (w 0x2e2e26b85509713 0xdb25c6c2b90a49 0x45422a4b8f8826 0x2e4e1e484f89723)) (q (w 0x261e2f28503130d 0xfb25cac4d30975 0xad44604b978742 0x2e6e2f3884e9733) (w 0x2e7623883330bb9 0x26125cfc2b50531 0x137a433c48110ce 0xad42924ba18712)))) (q (q (q (w 0x2e9615883529747 0x9b42b580c704a9 0x2ea61368298974f 0x84a5d5c32d0699) (w 0x2fc12a4bad80a6 0x21aa5d7c29d0532 0x2eb410b486b83ca 0x2ec60e28216975b)) (q (w 0x2cc25d9c5a10af5 0x16ec3a94bb589ae 0x122c0cf8b1c976f 0x126c2da4bb98932) (w 0x78456c4bbb893e 0x281a5dec2ef05e2 0xd3a503c49306ae 0x26325dfc2c70632))) (q (q (w 0xfe43e24bc183c6 0x13c0374bc38f9e 0x1be2cb836c809f 0x12322cbc499124d) (w 0x10ac512448d8932 0xe3e2d1838e924f 0x2ada512c2b31595 0x58c5594ab782be)) (q (w 0x2b060168ac09597 0x2efa467c5a1119d 0x162c3bc4bbf82be 0x1de62f48a828b17) (w 0x1b7a4a7c5e5129d 0x102c58046df801e 0x25362f2894c9507 0x2d0a4f8c5a513e1))))))) (q (q (q (q (q (q (w 0x76c10a4b43831a 0x2bb60b98aec978b 0x1a0a5bfc5eb16fd 0x125c378468386d6) (w 0x284e2f58a128de3 0x74a301c5ed0c05 0xdac4fe41d382de 0x2e760c68b9c93fb)) (q (w 0x281a5dac1851769 0xd843804a0786e2 0x283e24a8a0e8e03 0x2b8a3dec5e90f79) (w 0x1c0774ae388ea 0x168456240ed81da 0xfde2f283f681df 0x2b724f0c18d13c1))) (q (q (w 0x11d43804ac58016 0x27ee0b089fa8e03 0x4b235ac5e70d69 0x17a4514412d88ea) (w 0x24fe2f4893e9453 0x1f256ec2050a61 0x2c7a5e3c0030c1e 0x167c2ba4b1f8fba)) (q (w 0x69454747118e22 0x14003811a951f 0xf261e484148237 0x2b8a5e4c4810951) (w 0x12cc5614bcb8742 0x2c744e3402d805a 0xaac194834c8967 0x1cca5e7cb1d179b)))) (q (q (q (w 0x1d925e8c81907f6 0x7ba5e9c71507f6 0x2f561098bad040a 0x2c745ebc2ab0699) (w 0xac41558b1c97b3 0xd861b0853297b7 0x1c45eec193042d 0x130c5ea854c97bf)) (q (w 0x12742a64be18326 0xdc441d4be38936 0x66c4724be59032 0x16a457e4be7834e) (w 0x1c011829d052e 0xd861b084dc95fb 0x60226ec5a50b71 0x9041258b2903b2))) (q (q (w 0x2fae02d85f297d3 0x137a5f6c0571405 0xfba26fc4bb1476 0x16c0f44bef88ea) (w 0x131a0f4c4fb09f2 0x16ac56f4a5394a6 0x2fc61d0885495bf 0x2c1e27d8b070a69)) (q (w 0x1b3a5f9c00f15c1 0x20b4004800d001e 0x130659c84c097eb 0x2ce600283a50be5) (w 0x84a5fbc1e31649 0x21c04f4bf983b6 0xc5c18a8b1c813f 0x153c1f084f897f7))))) (q (q (q (q (w 0x2ffe05e82ee97fb 0x23bc37cc6f905dd 0x1532600c3150316 0x14a42ed4c0389e6) (w 0x14a42cc84e2980b 0xc4e189817c980f 0x2f6e1a48b2117b5 0x2f6e5ed8bfb06a1)) (q (w 0x5ea604c1e309f5 0x1264004800d001e 0x13b40e682ec9817 0x303e11e86de981b) (w 0xd32608c00f02e9 0x130c2de4c13862a 0x305e162834c982b 0x2cd608b8b3505dd))) (q (q (w 0x89238cc08b0e31 0x11d422d42258c66 0x40c08085fc8c67 0x306e08a84569833) (w 0xbcc1788321181d 0x29e4014829a983b 0x303c14d4c1f8492 0x1a320d0c0290342)) (q (w 0x75c1094c21870e 0x2d960c58b649847 0x2d5c593840d0b35 0x30962c885b8881b) (w 0x1676124823d0b39 0xbb41798051125d 0x30a605e82f2984f 0x2cc2615c2470536)))) (q (q (q (w 0xe4422d436186c2 0x16ac0d38298985b 0xa740d18c0e985f 0x2e8a0d1c5ab0536) (w 0xf840464ba389ae 0x280a618c4ff1236 0xe844e24c33822e 0x78c5634c3588ea)) (q (w 0x30e61628988986f 0x23261dc2330505 0xafc6054c3d8136 0x302a61cc9891872) (w 0xbba61fc2af0572 0x3c39c4c41863e 0x1d240048749001a 0x310e2f08b688e73))) (q (q (w 0x3c00680090db1 0x66c14e4c459042 0x2b22623c5e1056e 0x240bb4c4983ae) (w 0x302c3884c4b801e 0x34004878a989b 0x84a627c80d001e 0x84c4e34c51833a)) (q (w 0xca4196817502ee 0xca45f1800898a7 0x3262ac34d065a 0xcb41948c5317c6) (w 0x3a629cc55069a 0xca41968c5317c6 0x173c2a64c53869a 0x314c26b834d0b7a)))))) (q (q (q (q (q (w 0x3156208836c98a7 0x5d40bb821313f1 0x14a4006800f0012 0x314c16282bf093a) (w 0x315e18d85d693f3 0x271c62ccbe31639 0x271e62982c5057e 0x314c2a685b309c5)) (q (w 0x271e4fc89c7065a 0x8524fcc5b30a99 0x314e002802503de 0x38c39e4c5b835e) (w 0x317e006801098bb 0x3400780090d5d 0xca41a7481d903a 0x2c660078b1898c3))) (q (q (w 0x318e280839109dd 0x2612632c0e30f7d 0x38c1424c678bca 0x31ae07188a898d3) (w 0x752636c14f1369 0x31be16e82df008e 0x5f229ac3cd0a69 0x31c624b81b504c6)) (q (w 0x234a639c4d310a1 0x5d263ac9670b26 0xa413a8b7d17fe 0x178413882990536) (w 0x26401d4b7d84da 0xa2410940998716 0xb246274c7785da 0xdc41ee4c798582)))) (q (q (q (w 0xb460c582d098f7 0x2e5a63ec51b0a9d 0x69c46d4b9788ea 0x32060ce821698ff) (w 0x2e0a3c7c30b0f1d 0x8245924c8383c6 0x321e1c386f2990b 0x1602644c45f0d19)) (q (w 0x1a2a643c263190e 0x154c5d74c8b88be 0x272e0d489ca991b 0x137a647c24305dd) (w 0x309a648c4bb1762 0x1940974c2783c2 0x26ce03889b29927 0x85228bc3b90a2d))) (q (q (w 0x1fc4704c9583ca 0x326636b84ec992f 0x2a2264dc0890429 0x2bbc2604c9d8742) (w 0x32862fe8c88993f 0x85a651c08b042d 0x26fa652c08b034a 0x4242f84ca78742)) (q (w 0x262626589889953 0x14525cac19f1729 0x81459845158c6a 0x326463346359112) (w 0x1e9c2ef4cab8a06 0x32b6489854e8f4f 0x23fa657c1570df5 0xefc2a748ff8986))))) (q (q (q (q (w 0xff611183fc9963 0x13fa659c193050d 0x1c410b4cb583ca 0x32e6645817c996f) (w 0x2b3614380711599 0x32ee170889b0291 0x32f62c482bf0b71 0x241a65fc0df0be1)) (q (w 0xedc01f80a9002a 0x4840a2814308fa 0x188c30288950246 0x41423182df0ce2) (w 0xd3201fc5e7060e 0x2d32054c26904ce 0x28e42384123899e 0x15421dbc5290bb6))) (q (q (w 0x3c21c5c38d0716 0x28e445b4cc1819a 0x33160128ac29987 0x9da31fc63f0bed) (w 0x64c1404277819e 0x332608282de998f 0x332e134826d0bb1 0x16d2666c5850bb1)) (q (w 0x2d345c04ccf8b9a 0x13242544cd1838e 0x32a60838ca88993 0x36465f4cd38bee) (w 0x335615f834e997f 0x156a66bc5911225 0x1bcc2418cd98b06 0x18ee2fb85ff0c76)))) (q (q (q (w 0x250266dc4891609 0x31c1274cdd897e 0x32be2f78cae99bf 0x2b8a670c4890981) (w 0x15e27f891b00ae 0x273a48dc1db09f9 0x14ac54d49cf8b4a 0x2e3a295c54f0aa2)) (q (w 0x2e3e2958a9b8822 0x2b7c14c8bad16e5 0x9b426d4b73834e 0x9bc2eb4ce38b72) (w 0x2eb45ba4ce584e2 0x2a2a673c19b16eb 0x33a60cd8a8b975a 0x2f52675ca3916ed))) (q (q (w 0x9a45ab4ced8326 0x2732677c18b0b26 0x3e24e6c5ab038e 0x90451e4cf1806e) (w 0x25062098940947b 0x28f2679c1930955 0xec428c4a3d8b52 0x133420985508a33)) (q (w 0x268436a84f0899b 0xa6267bc48119eb 0x2eba67cc26904de 0x26cc2774cfb8336) (w 0x8ee327823a9367 0x2cc2327c0770a71 0x6945ba4cfd83ae 0x299e0f08a6699ff)))))))) (q (q (q (q (q (q (q (w 0xa7a439c5e110e5 0x3c004800d02ea 0x205a680c5e1181e 0xce2681c47d07f6) (w 0x341617782f30406 0x341e001861b0215 0x824684c20505e1 0xd5c1ad843a9a17)) (q (w 0x343e10b80329a1b 0x8ea688c0710326 0x2ed211dc1710162 0x87c1a34d1383c6) (w 0x38c4584d15854a 0x345e26b85ba9163 0x341a68cc2a30bed 0xbca68dc07900f6))) (q (q (w 0x2b5e0f182f115ae 0x16ea5b6c1e316d9 0x8244444d1d89b2 0x348604582189a3f) (w 0x348e31586011965 0x213a681cd030e61 0x340c692c77308c6 0xe361c6803a9a07)) (q (w 0x250c39183f90e59 0x11f420188469287 0x34a60eb82149a4f 0x27b2695c07f0429) (w 0x3462549ed8bc2 0x164c16085b89897 0x3402697c5e11a5b 0x178414d82b7055a)))) (q (q (q (w 0x1be637c82ec9a63 0x3422699c8291631 0xc8c6024d098646 0x16c27a8a44980b) (w 0x13d60ba829880b7 0x2c9a522c009001a 0xbbc36f82491a12 0x34260c28323117e)) (q (w 0x34d63b783111091 0xbca36dc31d0db5 0x1a3269bc6df1896 0x303c6984d3988c2) (w 0xf261e488889a77 0x13f463e8a3915a9 0x132c2dd4d3d8a36 0x35061608c0a9a7f))) (q (q (w 0x4d236dc6db0b71 0x303c6204d4380ce 0xfcc0524d45801a 0x351e3c78c88814b) (w 0x317e004800f18bd 0x34de18f83231a6d 0x8326a4c26d0dbd 0xccc6a14d4b85ea)) (q (w 0x178406188789a87 0x11a4068813090f3 0xccc239852c9a9b 0x22f40e28bae88e7) (w 0x2912296c5e10a4a 0x4ca522c5e10dbe 0x13d26a7c0cf0662 0x117451644f582f2))))) (q (q (q (q (w 0x148c1998b529aa3 0x355612c88dc9aa7 0x26da6abc2630b8d 0x178464f4d598466) (w 0x17841648d16993f 0xb042c485b89ab7 0x357e1b884ac9abb 0x17ea6b0c24505dd)) (q (w 0xa8c2ff4d638086 0x2400786cc9acb 0x34407b4d67801a 0x345e2f08d169ad3) (w 0x34004800f0d75 0x35b60ad87649ad7 0x1e7e2f7815b0f3d 0x1e54411880510c9))) (q (q (w 0x15341048b3090cb 0x15d406388809adf 0x337c2ba48818ae6 0x13ea66fc5e10ae6) (w 0x13641b64d718412 0x198633082a89ae7 0x35d61c8845d08b1 0x1d826bbc41908b1)) (q (w 0x17844d54d7982a2 0x44608887849357 0x301a6bdc1510ebd 0x4140a24d7d865a) (w 0x20f44e388409aff 0xca46054d819086 0x55438a4d83865a 0xca45fa4d8582a2)))) (q (q (q (w 0xca45ab4d87865a 0x9d42ba4d898316 0x1f126c5c5e104d2 0x179c4244d8d81c6) (w 0x1b7c6264d8f8bd6 0xca455a4c4d8bc2 0x29160078a44956b 0x5d26c8c151131d)) (q (w 0xa6c14c89ed01ce 0x16345ab49ed8bc2 0x55c3a04d938316 0x365e0a887349b2b) (w 0x20d26b5c8251ad5 0xabc06e4d9986e2 0x367662584349b37 0x1dba6cfc72718bd))) (q (q (w 0x2d8a6d0c84908c6 0x5543894da382c2 0x2c666268b189b4b 0x233a626cae70dbd) (w 0xca46c18da78dbe 0x360e2c28ccd1522 0x7a26bec18b1af9 0x8c4b441e98a36)) (q (w 0x116c2b889fe92d3 0x27f43d74da988ae 0x4542378b9105de 0x27f6195834c8f5f) (w 0x292a6d5c1610f2d 0xfec3974a4b8656 0x8f46004dad902a 0x340048c109803)))))) (q (q (q (q (q (w 0x166419685589823 0x2cc22acc32d0a46 0x317a2ccc185099e 0x5546c28727156e) (w 0x8fe073823e8e4f 0x169447884db175d 0x14361d0850c98bf 0x13fa6d7c5031345)) (q (w 0x1da46b34db182ee 0x243e0c2890e9acf 0x14d200fc01f0131 0x16945cf40998416) (w 0x2e7e2d18c728a6b 0x245a638c16d18e1 0x9bc5b2491788ea 0xff62f683fc96cb))) (q (q (w 0x15622f6c9c71af9 0x9457e45598316 0x2ffe05f8bfe95fb 0x2392639c18b1a11) (w 0x124c52948e597c6 0x301e0c58c0694a7 0x145a28ac4950a29 0xae42964517892a)) (q (w 0xfe0a8803e8a5b 0x14aa118c1710461 0x6345c7452b831a 0x1ebe19287ae971f) (w 0x338a26dc8f109b5 0x6341db4ce391e2 0x12242d38572876f 0x307e2d48c1e9a13)))) (q (q (q (w 0x2aa2445c5ab1115 0x16ac5b94aa98b42 0x14b60c3852c96e7 0x1b8a609c2ab1825) (w 0xccc1db46e38bca 0x35f61fd8c7a876f 0x2dea6d9c05515e5 0xd9c53a4b7b86c6)) (q (w 0x109e4818425084e 0x312a53ac17905e5 0x1b7c6ce4db5840a 0x36de294854e9b3b) (w 0x22dc2ec805900dd 0xaac6304db9831e 0x36ce0058db298c3 0xbb26ddc89718f5))) (q (q (w 0xcac5fa4dbd851a 0xc545fa4dbf864e 0xc546994dc1862e 0xc6448a4dc3862e) (w 0x37161048b06922b 0xb9414b80d711d5 0x84c03881ef1b8f 0xcc0cd88e7175a)) (q (w 0xac41a681850296 0x84c0388dc69b93 0x2326e3c19b11ce 0xcdc57e8161025a) (w 0x85c1098bad03c6 0x6140c380330336 0x372433982b1069a 0x91c0bc41619412))))) (q (q (q (q (w 0xace15987529b93 0x349437f4dcb869a 0x21042818dbf109e 0x373617a884f108e) (w 0x34945bf812d102d 0x36fc30486b1108e 0x28240a586731b9a 0x178a0b0cdcb02c2)) (q (w 0x371c5fd4dbd9b7a 0x5840a5803317c6 0x23926dfcdcb0692 0x41465d436186c2) (w 0x35c07387810d9a 0xa5c0e6807115fa 0xbd41098217175a 0xee1c5803a8d9b))) (q (q (w 0xec07c82950bc5 0x2a413986cd034a 0x24444728209066e 0x28243a9816302be) (w 0x372c1a48dbf0066 0x2a2435b40a982c2 0x2a44d6875282c3 0xa560448b388153)) (q (w 0x2e94019895b18b1 0x2a643180a88717 0x33ea366c1c51515 0xc1c6644781830e) (w 0x2aee1558aba9673 0x31663f48d7f0ee9 0x243e0c382b1121d 0xac45938db51b79)))) (q (q (q (w 0xc6c45f8b8517ae 0x2d0c5ec4b278152 0x218c5934bd99272 0xbd40e682dc964f) (w 0x34e403985fc9977 0x349c0a280e101b6 0x1dcc39881051b22 0x1e74404882b0fce)) (q (w 0x52c3a9816302be 0x2c9c38788950c0a 0x36f61fc8c7a99f7 0x31844508ba517e9) (w 0x33ee0548cfb18c3 0x146c63e8bfd1879 0x239c6748bad15fa 0x2f6433982b10336))) (q (q (w 0x2f344318b1d0716 0x33ec0198b4317c6 0x2a650480a9164e 0x2eb21c5c0bd1779) (w 0x1fc64a4afd8336 0x1e444018a0e964f 0xbc41918d44941f 0x2f640ee8d4497b3)) (q (w 0x1d84086811083bb 0x91c0bb411182a2 0x3ca5ecc2f105de 0x350a61ec0cd02ba) (w 0x7944c94c9582ba 0x78c12382f29327 0x350e0ab8d7899f7 0x11526a2c1570fd9))))))) (q (q (q (q (q (q (w 0x55c3f94d7988de 0x371e0ab87849b7f 0x772088c1570221 0xd461e4dcb95fa) (w 0x5f400a8d629b9b 0x77460e8d249ac7 0x1fc5bf82110336 0x88c4718731102e)) (q (w 0xbd430487050d62 0x2a43fd882d05e2 0x7763dd81e1108e 0x95c14b819b001d) (w 0xa843a988dd01ce 0x1c141a1821d0442 0x2f6417982f503ae 0x20b413c86090cee))) (q (q (w 0x91c05487fb108e 0x7763dd81dd0d9e 0x20b404483a315c5 0xdfc22b4d258f76) (w 0x355c1a1437f88ba 0x28a417e8503070e 0x28fc355868d150a 0x1a7437e867706e2)) (q (w 0x1ac45bf83f90e1e 0xee43554d578c12 0x2dfa6e7ca290a8a 0x1a74692881706fe) (w 0x20e4304870f0d62 0x11bc3b9437f908e 0x16a41258a549a4b 0x64c433884b14ab)))) (q (q (q (w 0x122c420821706de 0x1cc40438b9707de 0x1ac442f8d2707e6 0xe1a693c8390c12) (w 0x34e465789b704b2 0x374617d879f020a 0x85409983a11635 0x1cc4043815d0be6)) (q (w 0x1dcc6e780cd0446 0x117423b87531ba2 0x20ac404879d1a4e 0x1b3c3dd80a90ff6) (w 0x1f9c30486e106fe 0x2dfa1bfc84703ba 0xdfc40b8d571ba2 0x20243ce86090d62))) (q (q (w 0x20e405487fb1056 0x7760ee87e7108e 0x8846aa437f8232 0x1e7c4db8caf043a) (w 0x44c3cfc77305f6 0x9e41bf87e701fe 0x77405487fb108e 0x2c6e08b86ce86ff)) (q (w 0x1f9a693c1dd06fe 0x1b3c693810f0f3e 0x1fec423827906fe 0x55c0ee80ff0152) (w 0x2b420eec0a90ff6 0x78c53a437f839a 0x219c3fa479f99f6 0x301a53ac7f30ff2))))) (q (q (q (q (w 0x7a60f4891d0406 0x2782568c19b0425 0x1c0c5ec4cfb8a3e 0x2f662e98cc28e07) (w 0x2cec3f64cc397c6 0x349e48983ea9677 0x15ea4e4c9c90429 0x1fc26aac0c3018a)) (q (w 0xdc62a4d5782ae 0x1fc0268d4d0142 0x241a050cd2b00ca 0x4645794c558836) (w 0xd9c5384af38016 0x353624d855094e3 0x2bca6e7cb0909f5 0x140c5074af38746))) (q (q (w 0x3746188894c941f 0x16e44b789570ae9 0xff43e749578b42 0x13ba1fec7c50e3a) (w 0x37443e74dd38a06 0x2a8e55185769ba3 0x127c24d82cb0b79 0x16f26eac18f0312)) (q (w 0x12645864dd78542 0x37665ea854e961b 0x211a6edc0770e29 0x53c38a4ddd8bca) (w 0x1dc3994ddf82a6 0x378e0ab87f49bc3 0x27a266ac32719a9 0x1bd26f2c3fb0cae)))) (q (q (q (w 0x135c5c643c7878e 0x1e5c5598c0a8deb 0x28e26f3c15f156e 0x17bc3fb4de98a36) (w 0x2b2c6b34deb8bd6 0xd4255acab51142 0x35b43f64ded8296 0x21de43b87f69adb)) (q (w 0x122c61cc4d31871 0x9140eb86de9bdf 0x2de53380b69be3 0x37c61788df105dd) (w 0x20626f9c1a91375 0x5dc1764df58bce 0x299c05b887f021a 0x43616189ae816f))) (q (q (w 0x26be1a182f51649 0x369a533c51b16ed 0x2cf414d4da79816 0xa72680cd01181e) (w 0x3406680819b167e 0x21325a4c0231691 0x17ac2f38845138e 0x37e60388d0e9bef)) (q (w 0x1c46fdc2150065 0x214626b88509bfb 0x20da6ffc2130065 0x22b442d4e0186e2) (w 0x216e2d085851126 0x10ea457c8af0875 0x25e439e4e0386e2 0x32f62d08cbc92f3)))))) (q (q (q (q (q (w 0x84c10a8025035d 0x85a703c0331c0b 0x6bc5d68e09811a 0xfcc0388c7a9c17) (w 0xb1415f8b1c9c1b 0x84c66282149c1f 0xc6c15f8646998b 0x22fc7074e11970a)) (q (w 0x38440eb8b850636 0x15141008a529c27 0x75c1064e158a8e 0x386613882ca9c2f) (w 0x386e1578ba90b71 0x84c26081db090d 0x215c0a24e1d9be6 0x15120acc10502b2))) (q (q (w 0x1ac4370847d0772 0x19c70b43b987fe 0x11744a648578642 0x387e10581369c2f) (w 0xf6c64480490bf9 0x45460e4e2188fa 0xabc5d489889c47 0x38962c889d89753)) (q (w 0x34ca713c51f1111 0xd4c714c2c3057a 0xfae1f588149c57 0x5443b887971c55) (w 0x1d440ab87f90296 0x38be31881489c5b 0x34ca5f6c00b17d9 0x37dc4254e31855a)))) (q (q (q (w 0x38ce0fd85fe9bef 0x30a271ac07f1a51 0x17846154c29848e 0x2eb41448c269857) (w 0x45c06089029c6f 0x385e17a8e169c73 0xa6c0d2824702e9 0x69c59b4e3b853a)) (q (w 0x1784156829a9c7b 0x37ac3f88cea9c7f 0x9bc2dc4ceb92ce 0x234a720c5e104ea) (w 0xca721cdeb14da 0x80c13c8e45998a 0x234c6f58d1f0a9a 0x22dc2ea4e4799d6))) (q (q (w 0x259c6f58a390fe2 0x1b1c34e8c7a9c93 0x37f43fa84810952 0x2ebc3f68d3d0326) (w 0x16cc54d89130ff2 0x1f0472485910b0a 0x15343f984c31c8e 0x178410183231a3e)) (q (w 0x33ac72083f31bd6 0x16ce46989670fe2 0x39042d98e431651 0x24aa2d9cceb11a6) (w 0x36dc26b8b29116e 0x37ac2d9854b1602 0x16ce4b388d30fe2 0x1b1e209841112b1))))) (q (q (q (q (w 0x17622d9c5ef0b65 0x414458492b916e 0x1f5c3fc8ceb8466 0x10f43b082ef0aee) (w 0x17bc2f0846f0882 0xa846ca89670bb2 0xabc3e082c104ce 0x31d413785ef11a6)) (q (w 0x234c2f08c750b72 0x2ca46ad87409a7b 0x37ac2f785291a7a 0x16ce46989670b66) (w 0x16e469ec26f0bb1 0x2702720c5e10b26 0x18144da49c18b4a 0x287a723c6711c87))) (q (q (w 0x196432d88970d4e 0x287e49180328cb3 0x2fce006800917e5 0x23445054e49978a) (w 0x17bc59448d180ee 0x14a42da8c751c97 0x39364b38a8309aa 0x63c0c4818d1c95)) (q (w 0x25bc1018c4a9c9f 0x2faa728c5b904de 0x7ac0f780050112 0x2fae2f787f283d7) (w 0x394e16482c11895 0x191a72acb3f0065 0x9bc7254e57967a 0x396e4b38db71cb3)))) (q (q (q (w 0x15da72ec5ef0f81 0xbc272fc5850b42 0x8cc3f14e618646 0x391e72389349cc7) (w 0x3962732c1a70065 0x17644b785b91522 0x39664b3859108ce 0x22dc54184d5199d)) (q (w 0x2e2c7264ccf9776 0x216c535839b06da 0x259c2d98913199e 0x216e6f58e591776) (w 0xb9c667cc330065 0x39665c080329c9b 0x399e2d98e4d1549 0x45c22780d30861))) (q (q (w 0x7b42108a6081a7 0xf8410b80d3159e 0x39643d78af31cce 0x9bc72582c90382) (w 0x16942d985490b7a 0x2a442ec885b0b42 0x393c1b3836312b2 0x37ac4698591124a)) (q (w 0x7ac72240d392ce 0x396c72585bd0356 0x2a4449280d31716 0x16942d985910bb2) (w 0x37ac469885b0b46 0x2a541b640d392ce 0x34c53589130736 0x234c42d85a10b66)))))))))) (q (q (q (q (q (w 0x22da069cdeb1c9e 0x37ac72780d31526 0x972069c96711a6 0x280c019444f8b66) (w 0x2a4e10c803290b7 0x22da579c5a10ae5 0x17bc3f64e59952a 0x173453b4e5b81a6)) (q (w 0x12345514e678b0a 0x2342551c5790aee 0x146c4bb48d181c6 0x17bc3904e698a4e) (w 0x16446eb8c688bdf 0x1b1c54d86590a92 0x314a32cc0e307e6 0x135c5618b1d0356))) (q (q (w 0xdc432c855118fa 0x85c72e8beb0326 0x1c42d285a31262 0xcc03b85ef1c9e) (w 0x37ac2d9896711a6 0x2a5232cc5b30bc6 0x196423388b71536 0x259c72780770bde)) (q (w 0x396232cc8d31bd6 0x259c4698deb1c9e 0x23461b888d09587 0x16942d18e5d17d6) (w 0x13542a64e5991a6 0x16d42e688d31bd6 0xfcc20985ef1cb2 0x350c1b684d51586)))) (q (q (q (w 0x11ac23784671c9e 0x104e4b388d31bd6 0x24da227c44f11a5 0x2a2422889d90b0a) (w 0xf6c63d839117d6 0x397429c862d112e 0x37ac2d983f3089e 0x104c4b3865911a6)) (q (w 0x221c2938e668bdf 0x276471284cb1352 0x10ec50e83de910f 0x18ac31686a5112e) (w 0x397249bc53901c6 0x2fac1b88937089e 0x37ac06985ef110e 0x104c2d9865911a6))) (q (q (w 0x14a451540d392ce 0x3ec0148cc0889f 0xb2401a81cb01fa 0x2a722d9c4d70dea) (w 0x36542d98e4b18ea 0x52c5858d43089e 0x259c4698deb01a6 0x29bc24340d38826)) (q (w 0x104e26b87071176 0x396a2d9c7770b79 0x14a444440d381a6 0x27642c98413189e) (w 0x104c48989808827 0x104e4ec8e25093e 0x135c6a685290965 0x24aa259c54f0aa2))))) (q (q (q (q (w 0x12cc2c985b904de 0x12ce6a6855109aa 0x25622f7c0d311d5 0x39142de46599506) (w 0x240d5826f03de 0x2e2c2ec851b1a9a 0x10c23bbc5290b22 0x10c613981830842)) (q (w 0x3c0718dc711d5 0xfbc038843111f2 0x17645c587770702 0xdb445b83a30b22) (w 0x16942f080d3138a 0x12cc38086590a52 0xe062098a951a9a 0x2c2c259c3f310bd))) (q (q (w 0x19661c080d3081e 0x335a3bbc9a7042d 0xb243a04887893e 0x2a441508caf1652) (w 0x17642d9826f05ea 0xe0432c845d110e 0x16ce2d28d9a8703 0x16942dc82bb0e89)) (q (w 0xc8c59087ac8cb3 0xf1c10185da910f 0x2eba469c529123a 0x227c36184a90326) (w 0x227a49bc8150902 0x24da4b3c55b0dd2 0xdb44698811110e 0xaec29284c309aa)))) (q (q (q (w 0x1694407880d0e8a 0x164437a85b3189e 0x104c32c85850ce6 0x21d232cc38101a6) (w 0x130c15084a70872 0x227c36185b50b72 0x221e73485d48873 0x35b42de82fb14fd)) (q (w 0x22dc23784d50eca 0x106421c85e1110e 0x8cc2ad855f0afa 0x227c374880f101a) (w 0x1fb43e286090cee 0x34c1c084130cb2 0x35b4447885e8873 0x34c22e88b709aa))) (q (q (w 0x31b2443c381101a 0x1d94443869901fe 0x1b5444f86e90f5e 0x34c38786051342) (w 0x1f643f686590f8a 0xe042f088150872 0x16f463c87448d33 0x6ac1918c4f09ae)) (q (w 0x29b4627488f8bb2 0x3032469c5db0646 0x1b5446985010b9e 0x164c21c87d91342) (w 0x1ba42be855b0452 0xe0440a80d3113e 0x11a7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(15,114910240563337),(22,128106460790951),(25,174),(29,1085459878837821574),(31,37782621509041917975085085),(38,770203506942501000),(39,918845935957803149),(43,8670996659617236861067),(44,9335169527061703000269),(45,130305953980587),(55,9335156008563756302517),(64,1094496770006950035),(66,13726043990879472730194),(76,138554573168781),(78,6383294111765278867592),(79,7674777876003038527624),(80,4888625268034374978970069171839115),(82,720655664368648273),(84,1117014766332076160),(91,8965964399368870273158),(105,1572993),(110,1139547611432681653),(114,93702598165047054264844328),(118,12215058583),(119,1121529913046163637),(134,869297543762387097),(136,864793943195303969),(141,102265051635847),(145,1139543212648358057),(150,9298249016216605442255),(159,139103993348301),(172,316932297278558079172237991950),(176,73148203431956770068676722),(181,80273610948643),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,194621209362531),(204,1324114368224616454),(208,609135415000036175628993880199),(209,69823878640316744065187990),(213,1139547609687875765),(214,1121531562716111001),(215,1035927981128999046),(219,108816532138533191588528198),(233,19949416044135956002979846),(234,1342130966025822218),(238,74962256289212361784475776),(239,9187577560622870315190),(244,626472622208528154501192302766),(245,70730646949642642327437483),(246,8633918497494601515146),(247,1053944578930204810),(254,3166841946425881851614106844371096164492353562),(274,247607352588871973286095110160),(280,2028404386284037923462673126735878),(284,136904701190297),(285,282270278373146871828672757766),(287,9076626847213997465747),(295,837769598330101906),(296,1089973376620331187),(297,1089971177462849682),(298,1089973376486105234),(302,16711925943),(315,73751411801025943633633433),(330,8671005664617468125323),(345,136352395370679),(358,1116998273120755879),(360,1116998273120706712),(393,1000293334364073782189368819741),(416,11806479192865622130736),(426,16711999695),(431,220458792878146),(432,76171477306278366437277864),(441,247611886946238334969586008074),(443,8523422699330979070151),(447,1630433368712503394),(448,9335174030109292625998),(450,106115221364881),(451,123616834470152191827386402),(453,6936818041062511763590),(454,1049431081818857606),(455,1121523315976560841),(459,1486230763086635018),(460,1121531562716307609),(475,139104395567261),(476,15200693639616548700192),(483,16175046861),(484,75264524642100620843090064),(487,1089993170379989197),(501,73148203377913578566598734),(507,13577366650333038239821),(510,911196412064095052748571549750),(516,1026937277300465809),(518,626472622208523650349258932396),(521,1139547611097522254),(526,185825116184594),(531,73148646162823938449752202),(536,73752592523255448486363270),(538,1139516821147631786),(540,626472924402868827650037235771),(551,1139543211641249949),(568,1139536064882999453),(569,139101979648157),(577,194620672491619),(578,194621209395299),(579,16242262243),(581,15705358563),(582,16577749175),(583,136355885326525),(601,114907555790880),(602,133056142303399),(607,1108012515953549478),(608,9076838540037661704326),(611,197919140266024),(612,108816532138533191453835302),(614,132506654941329),(621,5111783788617652277633343510970535),(622,136905573728439),(623,74962477695182193261084838),(625,1139544862318100653),(634,9076626847211648532614),(646,8670987641971212140682),(650,277331515939561726010775109666),(651,4575283480919710122028),(652,13429788193594314154028),(658,136904768422071),(661,1121528812595183789),(662,9335174020212278616233),(663,1135039063399416012),(664,1080994218401956012),(665,1135037413930401964),(666,1121502422369714342),(668,157233854021646),(684,9335169527061300125869),(704,204517015437364),(705,204517485223988),(709,139104530301141),(715,16712130787),(716,1135039612953878697),(717,1117027414004367540),(718,9298262511619103187123),(719,1135043461982617780),(729,139104932520117),(736,136902150979737),(751,3539072),(758,1139543762806513837),(759,105555263930382),(760,14351864145614343323654),(761,8486502186836680622214),(762,14499438098204019736582),(763,14315123789751604543522),(764,2312442300355490579888528234397714),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,3449143),(769,309519165923712737481087778833),(770,3514655),(771,3547451),(772,3383424),(776,3481873),(777,3547409),(780,3350805),(783,3416349),(785,3514653),(786,3547421),(787,3383583),(791,1121529910227468455),(792,2351232),(793,115462614106266),(794,76171514199766513991082155),(795,14794739135668052885538),(796,216060746367042),(797,503638508409663170661393010583121042931746),(798,1058448728716075162),(799,10884029392041627942946),(801,262473513392650549699564290058),(803,8929070911221921120426),(805,277328793864097631546246447120),(806,213311967297602),(807,1288072927828508689),(808,116009685147786),(809,3383607),(810,18136064262251954405949466),(811,1292603467974180896),(812,9335174030108285919310),(814,3547447),(816,30225506930340933205819426),(819,3350841),(820,3383611),(821,2744635),(825,16242229475),(826,80273610948675),(831,3547457),(832,3219821),(833,9335174032860286599381),(834,3252585),(835,218259769622594),(836,3285323),(837,222657816133698),(838,224307083575362),(839,9335174031210750705864),(841,3285353),(843,3383631),(844,5132066198523535407443651794321486),(845,999914579554689163),(846,3514703),(848,3187027),(850,3449175),(851,3514711),(853,4575242941375097356316),(855,1035908187906162790),(858,4612172451171568713757),(859,1089951383434608754),(861,1080944184179867760),(864,828746454143238177),(865,3449191),(866,3481959),(867,76473745654671270527770769),(870,8634125667475574325417),(871,136349240868998),(874,3416427),(875,3481963),(876,1053922586415644778),(877,75264708911369228760883354),(879,1026919683100868776),(881,563012083009585200),(882,96718788228419618752167965),(883,3416435),(884,3449203),(888,526983833665945652),(890,136905372393641),(891,7084252354570109820987),(892,8633923006042299809964),(893,576496490458316832),(895,576529479028670524),(896,126457797533901),(897,6936818045462168944774),(898,576496490458251296),(899,139104933011688),(900,9076843046387410649288),(901,9003002017000365203609),(902,623996742166823858302160109778),(903,3506304),(904,76171477328801312108085426),(908,8523395674984099995783),(909,1139539913106604205),(915,7121217923957040218145),(924,98967590600856),(925,1094503917571096746),(940,9335151511563212128460),(941,1139544311153000629),(955,788221202845138966),(956,11806479192865622065184),(958,819735405792378934),(960,74357866968202067710435497),(962,864771402066083904),(963,123623216890462264228954122),(965,927821796849270862),(967,123617277192009961460531234),(969,1121529914053157077),(971,106114483224733),(973,576496490189815840),(975,71031291808897980798419078),(977,1135006073687965820),(979,576493741612023834),(983,1139543761531396253),(984,114852675792881974466011165),(985,11745214507),(986,15089733922307694616582),(990,114859759342597481028821024),(1038,1035926881885814886),(1048,7121285487298574753916),(1064,1121531563320287401),(1065,1504264403250921542),(1066,999912930287362190),(1067,8707705472140105195665),(1068,562985690770702365),(1069,11409776786),(1070,3416379),(1071,70374918848544),(1072,132506923434157),(1073,16309272759),(1074,8854941600323782148136),(1075,4722884455657577693222),(1076,129207381934287),(1077,129758144094347),(1078,576522881690370096),(1079,3547423),(1080,1058448728514674830),(1081,8228076619822955438215),(1082,576491542320398358),(1083,8855301932278463569979),(1084,8228076619821613260947),(1085,1107986675684237335),(1086,886439423818548630703670313030),(1087,1094477525801844870),(1088,74357941011906631254352054),(1089,76473708765660331235451051),(1090,4611978784842518511658),(1091,76473745654663021774209102),(1092,136905372827879),(1093,1044962122311065775),(1094,1139543212648317130),(1095,626472924513770026205644808270),(1096,3121505),(1097,1121531563522007241),(1098,3514721),(1099,3481935),(1100,93693927983656080322551830),(1101,2580767),(1102,1134987379708313724),(1103,3440768),(1104,139101174341792),(1105,139102114128026),(1106,127005875364010),(1107,2629943),(1108,1292563332980850710),(1109,1292563883072208918),(1110,16980418780),(1111,157785422086166),(1112,252231819058216986),(1113,96218878427275),(1114,9076838516396282732694),(1115,139103523545288),(1116,3416445),(1117,136904701657257),(1118,139104933011640),(1119,16980418748),(1120,106115422945453),(1121,1108019114365698226),(1122,1139516821147631770),(1123,846779546229497995),(1124,129205167055014),(1125,1062978718233223343),(1126,18136064257745605194104854),(1127,1139547611231699122),(1128,3800389610588757819409),(1129,42041886293353041900763021918899814478),(1130,1134992872366907451),(1131,8929061886975671803965),(1132,9298212941231439749181),(1133,130303873360038),(1134,9149841795429001691176),(1135,102816485294234),(1136,102816082411659),(1137,113812004266123),(1138,1117025214578606248),(1139,100617059377294),(1140,1035930179346415643),(1141,70370891841550),(1142,16644964481),(1143,869297544702107818),(1144,136905708314808),(1145,9076640358562769608851),(1146,3481969),(1147,129206173802669),(1148,819754099772031030),(1149,8523395675534191083655),(1150,1116994424628682904),(1151,16174129257),(1152,9298244509315087302825),(1153,8634076141075893010570),(1154,102816753819802),(1155,30225949692721201531666438),(1156,2028404384168011861222355525255174),(1157,34758831188952051322503190),(1158,80273879416966),(1159,9298028310144560210076),(1160,9298028310144627318940),(1161,1085492868750647503),(1162,106115422830749),(1163,129206509420686),(1164,1085497266394464400),(1165,1062978718233125037),(1166,1139543212648317098),(1167,134705946730703),(1168,96218408665131),(1169,129205167054990),(1170,1139544862318485724),(1171,134706416558269),(1172,999920077649698963),(1173,1139544861445783740),(1174,1085495065290580110),(1175,103915594293390),(1176,1139531663749259406),(1177,788221204657979531),(1178,11585073225236054728730),(1180,106115490046121),(1181,8892330556458223648903),(1182,139102986403949),(1183,562985691509047338),(1184,1085497268072161425),(1185,131955220938833),(1186,108208048442077674157654086),(1187,76473450479740094357561544),(1188,626472924366164552817562976456),(1189,1139544860908855483),(1190,14020088508102268911676),(1191,13577366650333239574576),(1192,1112517216568729770),(1193,8634112159971199967296),(1194,136905707946089),(1195,75264635376617603538010264),(1196,9335174027361922941128),(1197,12953493664),(1198,12507189738243388162054),(1199,9298280544713001730260),(1200,1094477526070542490),(1201,139104060407869),(1202,9039899997201130422428),(1203,576524531696156722),(1204,8965959893569615552647),(1205,9076892583234264277146),(1206,129206576603334),(1207,136905708437673),(1208,122059885224090),(1209,1094498968359362743),(1210,37781330205426611501801486),(1211,8634076146573720010956),(1212,6715299420763318386702),(1213,11806479192865420607517),(1214,7505387856700126030729720984199195),(1215,13356005721448725102666),(1216,136905372786896),(1217,869298094524833945),(1218,3473536),(1219,563012083009781840),(1220,1121530463808970936),(1221,16174096465),(1222,134702725243050),(1223,1288061931168702486),(1224,56831271429371022594806211699009929250),(1225,129207784300683),(1226,576504187979350030),(1227,70370891874326),(1228,576504185160384529),(1229,16712098014),(1230,12953518113),(1231,1657386792527921231),(1232,3408000),(1233,576529479565672540),(1234,576529479565672508),(1235,78623671582742),(1237,8523400165387373060246),(1238,106115154313369),(1239,792338148881836467957459779616),(1240,1288072925882269703),(1241,896335691500381770113010188303),(1242,157233854021658),(1243,576493741612089370),(1244,576493191252230170),(1245,96218408689799),(1246,123623216890462264229077006),(1247,999913480378728583),(1248,136905573720217),(1249,2015439),(1251,139104932995265),(1252,1288125712104161306),(1253,9076838540037728886919),(1254,1040455771153162409),(1255,1121529913046130869),(1256,1139540462862344349),(1257,170428060852274),(1258,136905506611381),(1259,1103484725191131290),(1260,136905574195431),(1261,1139547611231781084),(1262,134702725243034),(1263,1058449279075868826),(1264,1117025214578606253),(1265,869297544366366874),(1266,128106058186921),(1267,1504264404861575242),(1268,1288072926284955665),(1269,16309346526),(1270,8228076619823156764810),(1271,136904768422005),(1272,136905573802167),(1273,2170465438570611620053987895869474),(1274,122060555313179),(1275,16711999710),(1276,1121531013564825785),(1277,106115422724241),(1278,106115221528733),(1279,9298240006267967611082),(1280,9298240006267967496396),(1281,96218677207186),(1282,1666466560019808338),(1283,472921396684054568),(1284,15503966391),(1285,1288072926284922897),(1286,576504185160417297),(1287,8633639238579213729832),(1288,106115422855328),(1289,13577366650333239771215),(1290,96718788498638895130804256),(1291,157240565817376),(1292,122059347435547),(1293,7707632599820830025500038663864386),(1295,15772115086),(1296,842273747780214938),(1297,157240565096480),(1298,869296444452053046),(1299,940909694565534633332513931321),(1300,562985691509030944),(1301,1139540462862180509),(1302,1139543212648267957),(1303,9335169527061367455956),(1304,8412715207792929251482),(1305,1139539913106366621),(1306,16175169617),(1307,13429734148749316948029),(1308,16175169737),(1309,1108012517094400166),(1310,1139544311555612853),(1311,1504253408134668358),(1312,8296332496021207130562548075782162),(1313,132506654998729),(1314,68916999794653686249390248),(1315,106115489833105),(1316,132506923581645),(1317,8412584596254762442891),(1318,106115221397649),(1319,100957481266335730660638790),(1320,1630361895557636173),(1321,3874275651231253069858),(1322,133605830877331),(1323,123615579938415747535069190),(1324,1058466872805515403),(1325,1139516821147566234),(1326,1139546511719751837),(1327,103366643826845),(1328,1089975025887764626),(1329,8929066404872709161106),(1330,4722780858017976107030),(1331,9335137998015148130492),(1332,63475173277808086433841299),(1333,1089993170380030154),(1335,1139547611097555113),(1336,1090001416851521741),(1337,1112517216568729742),(1338,599233709660938544266187636774),(1339,73148646162831638923952332),(1340,1094477526137757862),(1341,9187586567821520969938),(1342,8191286724913870004363),(1344,125359158263965),(1346,826975986466562957453654802498),(1347,1094496768799236243),(1348,122060556288147),(1349,1053944579131539622),(1350,136902151209143),(1351,609139646203506830684535799943),(1352,139104597278893),(1353,11409866894),(1354,136905372598473),(1355,9187564041576107335884),(1356,188024206442515),(1357,1085492868750647441),(1358,1139544860908757149),(1359,9076843046387410395305),(1360,130307027779789),(1361,9150684072475383972018),(1362,8412715211641354518682),(1363,1094478076094898330),(1364,1121529911972421813),(1365,851282596369686674),(1366,1108019113090236533),(1367,1094477525197996179),(1368,1094478076094881962),(1369,106114214789273),(1370,76471679254499459742179356),(1371,106115020071065),(1372,1094478076094660755),(1373,869295345544462493),(1374,3506241),(1375,7121294492848293650486),(1376,1112498521582665895),(1378,8929066404873044705419),(1379,127005338452137),(1380,103366643761299),(1381,106114214731921),(1382,93698208146201735961165839),(1383,9335079444071958773914),(1384,100617059385513),(1385,12212194965348715659298),(1386,941365585442832528),(1387,623992811276126011666770133146),(1388,98416425255046),(1389,114852675792886373519163437),(1390,1080994218401956011),(1391,1040432681274695830),(1392,788210208669253766),(1393,1026934528051200142),(1394,129207784562858),(1395,16510656696),(1396,1878064824006098994),(1397,11437499272096421175334),(1398,29922832695026112912244742),(1399,1108012517093924999),(1400,9076838540034977226887),(1401,1121530463943147730),(1402,133055739748498),(1403,76473524235187892665254042),(1404,9187586566722344992934),(1405,11585118260682304167978),(1406,100617059377291),(1407,13651113095330943262770),(1408,1121528814205796553),(1409,13577366650333306880080),(1410,9335174031210683580598),(1411,9298240006267967209642),(1412,15772115115),(1413,12886081569),(1414,15772459210),(1415,927843788289327131),(1416,1080966175620202523),(1417,72846488553457117394493613),(1418,1504264403250921486),(1419,1504258905692782606),(1420,623996741613367464854040150130),(1421,1116995522328084614),(1422,1026919682832433320),(1423,837768498281513018),(1424,103366643802285),(1425,842269349062525062),(1426,103366643802282),(1427,129204361502859),(1428,864790096045736000),(1429,58035339234529919429312576),(1430,9076622340865188372615),(1431,1135037413930442924),(1432,1135039612953886892),(1433,102816283992218),(1434,999910180568653971),(1435,1040455772025577638),(1436,1414199006430904349),(1437,1035941176878358592),(1438,102816753819818),(1439,101716571013289),(1440,76473487157030168680571050),(1441,1139547061341700269),(1442,1139539913509036205),(1443,842269349196808334),(1444,824254950485975175),(1445,9076631350813624942742),(1446,139104396075240),(1447,101716571005070),(1448,73146948904731627220058258),(1449,1139547611231781052),(1450,8486321992267675230262),(1451,9335151511563211866284),(1452,1058470170803527855),(1453,9113745542284175786150),(1454,68915893012529461171970218),(1455,135255434240206),(1456,1058448729185837225),(1457,136902151053472),(1458,1139542662825058485),(1459,9003105606939358675099),(1460,1108012517094187143),(1461,96218610016391),(1462,8670811983992216232071),(1463,788223404620783751),(1464,11745288327),(1465,127005942538415),(1466,1004403884255731878),(1467,1139540463399272636),(1468,1085496717980590253),(1469,117112015798416),(1470,1103504516803125429),(1471,1585329197416046624),(1472,1053944579802652841),(1473,139100771664029),(1474,139101174456504),(1475,11745443855),(1476,1139547610761617589),(1477,136905372598441),(1478,136904768413865),(1479,1121528812594897041),(1480,999920077649698973),(1481,1058470171273437386),(1482,9187586561224450891945),(1483,129206576603278),(1484,1121502422638190765),(1485,16913465473),(1486,9335151509361906786461),(1487,136904701386921),(1488,1117024664621293736),(1489,1121528811319910569),(1490,106115154387104),(1491,134704335896755),(1492,75264709154589447296557222),(1493,139101174431917),(1494,11745411211),(1496,128104850071694),(1497,1121529913046352050),(1498,1135044011470176425),(1499,135255500980376),(1500,8634098642579275219111),(1501,16712122597),(1502,6936818041062713122950),(1503,1121502422637977753),(1504,1103511113872875695),(1505,1080977172481056822),(1506,129204361732238),(1507,193138594659002634868287946758),(1508,13208386729564038815782),(1509,1058471270650429582),(1510,139101174423733),(1511,76472970675218251997610152),(1512,1135020365459718225),(1513,927827294809628700),(1514,1067481767030939814),(1515,106115490046133),(1516,1139543212178514109),(1517,68915893003521162271383720),(1518,11745214503),(1519,11744370703),(1520,8892384588107134869543),(1521,1974501),(1522,1135033563760001095),(1523,74962293209725405503021223),(1524,4929100957977402469016370397888576),(1526,11745321099),(1527,114363102445710),(1528,1058467972115931278),(1529,8412526041763293757582),(1530,136351522848936),(1531,129205234262191),(1532,129204361732262),(1533,8412584596256037658792),(1534,8892393622247847878799),(1535,103366643605651),(1536,8633945524040772264110),(1537,1085496718383669419),(1538,1139543211641364653),(1539,9335169527061702738093),(1540,1062978719843836079),(1541,124806650757288),(1543,8412557571359201657000),(1544,1026919682631073959),(1545,106115422937269),(1546,136905573728361),(1547,136902151209129),(1548,15089733908563463725062),(1549,999920077112828061),(1550,68915671624569631903293594),(1551,1094477526137757831),(1552,279804674828188680373445992482),(1553,102816082665638),(1554,1139547611432919224),(1555,842270998598623371),(1556,842273747041968275),(1557,8228090131172130373779),(1558,122059884806219),(1559,1040432681274720431),(1560,71032730772026571004960902),(1561,102816082641051),(1562,1058472370229600456),(1563,1058472918575866025),(1564,75264635322574957832405161),(1565,11437499272096421175318),(1566,55616380669045303061651592),(1567,1121521114201645228),(1568,1139513522210095258),(1569,1040455773703233671),(1570,1053941280395296874),(1571,8228072111824878903446),(1572,846779546028318867),(1573,1026919682631098536),(1574,9076626845564595962024),(1575,927840490828922958),(1576,96218677321863),(1577,8633913992245572591751),(1578,284756435243629655049797451782),(1579,1139544861982597307),(1580,86447494099214436525146126),(1581,579425458483194356601281904807),(1582,12215058455),(1583,5111783787408652625982233968566452),(1584,1139547058120089760),(1585,1630433370859986986),(1586,102266795671575),(1587,28455182449),(1588,170428060852262),(1589,157783609983014),(1591,94911671576630870917136428),(1592,1819518574713471015),(1593,9335169496821240537242),(1595,6936818046562217615530),(1596,9187406391946964574286),(1597,1504258905759932430),(1598,139104396075216),(1599,1067480117562171565),(1600,96218609991815),(1601,1139539910891790493),(1602,1067455927769473194),(1603,289712427748052557616923418658),(1604,1837537374155546690),(1605,1824026575273435202),(1606,74355800923858063028699251),(1607,846779546430816403),(1608,614092617278932527195276755086),(1609,56825417187140972093513867),(1610,76472675437226785036771473),(1611,102816082436235),(1612,1914089222441812010),(1613,113811198918795),(1614,1058467972988395667),(1615,8523413698178970861711),(1616,309515236398227088432437477382),(1617,113811198886023),(1618,113811735830663),(1619,1058467972183089287),(1620,14351864159359312551942),(1621,563012083009732650),(1622,1085497267870925007),(1623,4362567736),(1624,132506990518475),(1625,1396207697397170198),(1626,1058470170803429515),(1627,11745411087),(1628,309515236398227098329787203618),(1629,1414234198319259698),(1630,136905506693301),(1631,14351864157160289263626),(1632,6715321992094548140166),(1633,139104395960509),(1634,1049465169229766826),(1635,1396207697464320050),(1636,1414163272303001629),(1637,139102986346675),(1638,1139547611231649980),(1639,12550750363),(1640,9335137971074227364009),(1641,2028404386283927211470834052063238),(1642,1121502422235349149),(1644,112443752373284640605503538),(1645,9335174031210683621558),(1646,9076883581533171556518),(1647,73753441132048326315131060),(1648,74357904082392436937375878),(1649,5111783788617652277633343510962343),(1650,139104060121269),(1651,1004403884255731881),(1652,8633913996643820470441),(1653,4243016880121228558365),(1654,1067481767030939687),(1655,9335174029561348661427),(1656,7416419864085382987921),(1657,1612380482799722566),(1658,576519582752784426),(1659,4722884455657577725994),(1660,1107989424464371878),(1661,1117025214511497389),(1662,76171219020335034714677419),(1663,1004403884255731847),(1664,4990037330560739407750472299528342),(1665,871585959134056323021737558048),(1666,76169411027718040785748122),(1667,163425615864559321056148537350),(1668,1099011915513651410),(1669,130304678666394),(1670,22951780374),(1671,1360014),(1672,319503),(1673,76171514199740671642132649),(1674,96718788228417418722279441),(1675,1121528813333184681),(1676,960671696029278924051612762146),(1677,195614475623089175148057739279),(1678,1121531560635859113),(1679,1121528813870096557),(1680,932341341542989959),(1681,1292624905967648790),(1682,139104865722396),(1683,72846193346994698733568198),(1684,102816082665614),(1685,96218677125259),(1686,1139547611432657049),(1687,1139547609889153177),(1688,564568062428483461097750470806),(1689,1089970077414260850),(1690,9298239962829606625341),(1691,9335079425928473149594),(1692,1837523629790216221),(1693,564568062428483457798947152022),(1694,1139544860908789941),(1695,1121531563320598712),(1696,9187500967539139477657),(1697,12886179873),(1698,113262583201825),(1699,309515236398227105477753634850),(1700,1103507265045233832),(1701,1062944631224893501),(1702,16175112400),(1703,76472675473257231524511897),(1704,1139543212647948381),(1705,9335174031210683146397),(1706,1108019114163789971),(1707,15369502753),(1708,4722884429816101527578),(1709,1121528813333061785),(1710,1121531563454406809),(1711,1612345298024783910),(1712,1094478076094881946),(1713,16616688715104353277841031299877453839),(1714,1012665177679264895597375979554),(1715,810742502202245148),(1716,7859141725703172726934),(1717,1080962878159519856),(1718,927847086824210465),(1719,1135039612953886909),(1720,1058470169930997930),(1721,9187528012779088347305),(1722,115459056443467),(1723,120959836307539),(1724,1139532765609566362),(1725,102265050841121),(1726,1504258905692315662),(1727,1288061931168702478),(1728,1053948423999193194),(1729,76473745663674071198998696),(1730,10470162465),(1731,1139547058120138920),(1732,9335151511563211907253),(1733,1094498969231794357),(1734,113261912113175),(1735,16913399937),(1736,157234122432534),(1737,9335147007963584495797),(1738,12886147105),(1739,10470228001),(1740,1080990361922953287),(1742,76472970675220451356410024),(1743,810742502202146832),(1744,1135039057962598493),(1745,1121502421430018193),(1746,10201727009),(1747,76473745663674068514472104),(1748,623995230898868870623886991514),(1749,106114483200145),(1750,1089984369185931345),(1751,4722929496602325114972),(1752,8670987639219748421766),(1753,8929224033607372365963),(1754,1067478468093370536),(1755,139104395853997),(1756,76473708765689469635887285),(1757,1914086471850647566),(1758,1504264404861575182),(1759,126456722931745),(1760,1116998823145070760),(1761,8929093430319905046642),(1762,76171182140359338062487722),(1763,864771402066083873),(1764,842273747645841542),(1765,76472970648196654233239691),(1766,55616823408919120069157009),(1767,129758144512187),(1768,7707909915617228704051703931387933),(1769,13356005721448724906026),(1770,1121522214183026840),(1771,136905574121529),(1772,8892384600202501546150),(1773,702640712008826895),(1774,136355549028477),(1775,85771571175457),(1776,1134986279256711183),(1777,128655746220065),(1778,4722780857468220293137),(1779,124807523049625),(1780,139104396075209),(1782,12953550881),(1783,75264635336085756714516649),(1784,73450656103665879947215002),(1785,127005338247303),(1786,138552290582606),(1787,133053860028530),(1788,1359887),(1789,1392782),(1790,1392655),(1791,1392806),(1792,1089997561311912007),(1793,1540287702913114134),(1794,1035927981598785704),(1795,126456052400296),(1796,7600846779572255015046),(1797,69520835506150896605200518),(1798,1504317184104259663),(1799,9187505475537685831852),(1800,76473745659151227903459498),(1801,76473745659151227903459503),(1802,61147084234340677006039305153539276834),(1803,14020520895449146466411),(1804,9039769388963176186008),(1805,1121531559427874982),(1806,609139647863817380111368634513),(1807,71636972226331059042861204),(1808,263428181360421780635151483196575282663673018697498630),(1809,8412557571358597644445),(1811,1121528814138876077),(1812,8929093428119875035250),(1813,8929093420972244148338),(1814,16241279009),(1815,70370489188366),(1816,73146838206245638688153714),(1817,123616354679158742884614178),(1818,842269349196734603),(1819,6899915550115495256203),(1820,70730351729668871471390858),(1821,74355837817346210112127114),(1822,1040455772025577647),(1823,8228072115124017766550),(1824,1139547609889472693),(1825,235848935407642),(1826,128108541165738),(1827,4243021385370123370522),(1828,8670996634326321660046),(1830,12685107355),(1832,9187586568371410804907),(1833,9187505471138766872729),(1834,12416532649),(1835,8929070911222122463402),(1839,1139547611231568050),(1840,1139513521673158810),(1841,8855274888140710928435),(1842,15503646887),(1844,76473450488743995547205838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11bc5808d6d0965 0x34c40688b70967 0x234c2e6845d0702 0x26bc1bf85d691a7) (w 0x35b43d6834305ea 0x16e426a82a108e2 0x1a64469888f0b6a 0x203440a84390fb2)) (q (w 0x182433b89a10daa 0xdfe06983810fda 0x31c2718323049d 0x15cc2ba8d2d18f2) (w 0x22f42c285a112ae 0xdfa21cc3810cb2 0x122c21c88150902 0x104c1c0880f09c2))) (q (q (w 0x2494237888686ff 0x10e61c0837f1022 0x11741e084b306d9 0x313a259c80d01a6) (w 0x12cc2ed820314de 0x13e421c85930b22 0xdfc408851b123a 0x2e746b644398702)) (q (w 0x135417a83431816 0x16145a982a119ca 0x19cc53788bd0e0e 0xdfc408851b0872) (w 0xe043f686090cee 0x339a1bfc0d30826 0x67c01944138572 0x12ce0cd80328873)))) (q (q (q (w 0x12e2271c1e3135d 0x312a25cc7090706 0x327c10b457583b6 0x1a66353843a8cb3) (w 0x16ea3d6c1d70065 0x17842688a3b0512 0x221e57489a0901b 0x178413a82690aed)) (q (w 0x234e0ed8d70911f 0x24de0b7817309e1 0x78c5928b5d06a5 0x26a61d0863292af) (w 0x28e04180310145 0x172a4e2cab317f5 0x28c0194a1d83fe 0x29b626785508147))) (q (q (w 0x352537c0cd0261 0xc5c59240d5885a 0x9c1be442d83ae 0x16d470c85ba804f) (w 0x140c2f289a486fb 0xbbc225857a934b 0x2fda53fc2451b16 0xe6c1bb4a838412)) (q (w 0xdde20483ed07de 0x11f2561c0c704a5 0x220c72b4ae98806 0x96c05685f89107) (w 0x19741a18281050a 0x177c110821d0cfe 0xe7446542818f36 0x11d41e745218a42))))) (q (q (q (q (w 0x232e0d48d20879f 0x2c060c5859316ad 0x85c2a883e30979 0x2e760f1891c96bb) (w 0x2c925d7c4b707e1 0xe0c0134beb841e 0x67c5368217097a 0x32145984027899e)) (q (w 0x9ec26443838a9a 0x51c06f8c1894db 0x18c40a24b31828a 0xe0e67e8382981b) (w 0x2c72636c2bd0699 0x242263ac321063a 0xb840218015039e 0x1c3c3028997028a))) (q (q (w 0x217a642c9a110ba 0x1c1266bc5e708c6 0xbf437f4ce58446 0x33f6200864c8dff) (w 0x1fda690c481036d 0x55c396876f13f6 0x22d2696c15502a2 0x53c37248b58b56)) (q (w 0x35c608b86ba8dcb 0x6943818b2503c2 0xc7c1918d6a9b37 0x366e0cd8d9b063f) (w 0xa6c6f5c5a5108d 0x20946078d6b04de 0x80c6194e198336 0x338c4234e259c32)))) (q (q (q (w 0x19fc1a182a10536 0x1dba725c2f50bbe 0xa4c1794e4f829e 0x25847278e4b0527) (w 0xc8406987f71c4a 0x69c70c83170406 0x6943814d9b9b36 0x46435d47039b36)) (q (w 0xbb40d287030186 0x35c270ccd9b03ae 0x209470c8c0f118e 0x6943818d9b0336) (w 0x784463c2130e07 0x35c46f58e3a9ae3 0x35ac0eb88c69ae3 0x8f46b888470572))) (q (q (w 0xab415b8d6a918f 0x2d965b2840c9ae3 0x1c0c4638deb053d 0x308c6b8874e8e07) (w 0x25ca147c703051e 0x29e40d386510916 0x129a463c1e103c6 0x120444f86c312aa)) (q (w 0x30a435d495586e2 0xa3c3818c1f118e 0x69c57884c0918f 0x1c0c4098955106a) (w 0x270c42385a5051e 0x211424388470b4a 0x1aea463c83d118e 0x1c0c0f18c291692)))))) (q (q (q (q (q (w 0x255406988c692ab 0xd3413a8d6a918f 0x2b6414c819b09ba 0x211c46085a50e06) (w 0xb941084955851e 0x8c14c8c0f182e 0x209446089550052 0x211c2d2828f0e06)) (q (w 0x34c4d04211918e 0x25565d68210918f 0x204c3968ddf1331 0x22403f82eb18ea) (w 0x78406b882500a2 0x66c38182910422 0xbae3fb80d312aa 0xbae17588e10421))) (q (q (w 0x230426e898d1ad5 0x7844aa819b05d6 0x84614788470422 0xa3e3fd814f0ee5) (w 0xbae3e88e2d0a71 0x34fa381c63d0065 0x29743d748e18b46 0x123c22a49558bc2)) (q (w 0x17842b2856305de 0x38c61d45638b42 0x297611989b88acb 0x31da53cc89b1671) (w 0x2bc646081d7062e 0x108c2b1863d1545 0x13cc21a4aa3822e 0x15842b6848b18ae)))) (q (q (q (w 0x229c50a44f38b4e 0x13ac40145619876 0x10ea453c35906ba 0x16042e34b39883a) (w 0x307e30486fd05fa 0xa9417c8cd30289 0x1c1443780df0546 0x34c2ef88eb0f36)) (q (w 0xbdc2fb4c238676 0x30a60a08cbf05be 0x265c43a8ca91a31 0x177c30382311852) (w 0x32d2614c33b01a6 0x1ec61443a5874a 0x308c17c82a500f2 0x182433b8345068e))) (q (q (w 0x244a611c33b01a6 0x15a205c40b128e 0x19140ea40578742 0x30405d80f883ab) (w 0xd8c01c82c9084a 0x3e404b80f68073 0x38c4578538812f 0x109624089668177)) (q (w 0x3722457c3f90dc5 0x974019828b19fe 0x13e1e2804e8517 0x84a1e2c2110f6d) (w 0xa2c01987b783c2 0xd9c4a4428b8522 0x1fdc69a83448523 0x259e4718032928f))))) (q (q (q (q (w 0xd941b484151a99 0x2dec2ce85b886cb 0x280c685854f0b4a 0xd943db8d010512) (w 0x169401981e11a56 0xd964b3828b048e 0x2eb471b81a709b5 0xa245d643698b4a)) (q (w 0x7841b48d0111e2 0xa2c11e82490b4a 0x68e0d18ce286d3 0xd961b283690065) (w 0xae437a81a30539 0x8f412485a50dbe 0x16945dd41a38516 0x1676578803286d3))) (q (q (w 0xc6c45f89390dbd 0x3132578c59d047a 0xcc11e8ad10bc2 0x2dee2ce834d05ca) (w 0x8f45bd82b117e9 0x2b9c0d1423d8b3a 0x1674578823d056a 0x66c522423d8bc2)) (q (w 0x2ffc0c1459d9826 0x23bc18a8c0103ce 0x1784573859d148a 0x167401941e7856a) (w 0x1784573859d9182 0x23be15a823d0a6a 0x8f42f0859d0531 0x78408c82f2847b)))) (q (q (q (w 0x23bc416823c8b3b 0x23be477882c847b 0x23bc01982b117b5 0x10f42b9423d847a) (w 0xac45ba45738bc2 0xacc5d548ef8336 0x2b9e4778d868567 0x2b9c49c8bcd17e9)) (q (w 0x58c4d642b38566 0x5446f287310ea6 0x11d440b8463020a 0x2e943cb8bf495cf) (w 0x57c3a94abb9576 0x213c57387731576 0xacc5cd823d0fce 0x365c0a589ac9577))) (q (q (w 0x2b9e1348e3e935b 0x26b2578c2411c7d 0x1c3a4d6c14b0f2e 0x1d12159c2b31736) (w 0x210a5bdc74f07f2 0xf6c47b82e109d2 0x26c56a81050952 0x1dd441d84c307e6)) (q (w 0x28e42a6854f0fd2 0x18c46c78df50bce 0x1c40c981a708ea 0x80c104892f0426) (w 0x2eac4fe835305ea 0x225c15982b5151a 0x18b4302885d0d86 0xace11e86290c56))))))) (q (q (q (q (q (q (w 0x13a649780711afd 0x58c38f83fb19ad 0xd4c27487d90e7e 0x27f4497807118b2) (w 0x58c5e944e99756 0x225c3588e210e6a 0x41c4c2860901c2 0x1d9c3b28145028e)) (q (w 0x13a43af87630eae 0x1c462c85e706a6 0x11d45d589fd125e 0x8f415a8a8d135a) (w 0x35fa159cabb0566 0x2aea274c0710c62 0xaac1a6827513e2 0xad41b48a448ec7))) (q (q (w 0x2aec47787630566 0x271c6fa42b38066 0x1e4c5c74763902e 0x7044828c4a8f27) (w 0x1304577821691df 0x383c1a648f7834e 0x26b610a8bfb03ae 0x27c62f085a50151)) (q (w 0x33a458e49fd8bc6 0x29e653c898e951b 0x2e964fe825d11d9 0x2f6e2d28b9b13e1) (w 0x31825ffcb9b0151 0x1d8c4fe4c01938e 0x265c43d89b693fb 0x27f64fe8ba490f7)))) (q (q (q (w 0x121c10b83e3166d 0x2d0c2ac8db7034e 0x2a458e8b9b10c6 0x2f8c15582b50562) (w 0x15665d58bce8557 0x178a59bc08707dd 0xaac5f1855917b6 0x2e6c28d8bfc8ab3)) (q (w 0x218c5d186730152 0x61c0c288e7151a 0xaac5b98be30ab2 0x243c28d8a8c8557) (w 0x27f22accbe3030e 0xacc5d280330556 0x169447689f08557 0x243c11e85e2921f))) (q (q (w 0xa2c14e490f8556 0xad42d2853513e3 0xaac11e88628a6b 0x2e8c0f385e293fb) (w 0x2e640d181a10536 0xad447889c70a6a 0x68648782ab0b4a 0x303c21a8bd71895)) (q (w 0xc6c2f68939117e 0x68448782ab17fe 0x68411e82aa8343 0x2dc401941a193fa) (w 0x79e0d280328347 0x230a11ec02512d1 0x258410188ef1816 0x9bc0e082490b52))))) (q (q (q (q (w 0x16a414d829f154e 0x10943fc42ab8492 0xad606987f50fe6 0x30ca212c46b079d) (w 0x62c5a0443585ce 0x230e08c86b68a6b 0x23c656e85350a61 0x230a487c1a91475)) (q (w 0x164449548c3822e 0x27c414c492b86c6 0x168c5ca49698b4a 0x27f6041803293e3) (w 0x36d251dc08b0065 0xb0c1a54aa7893a 0x297e1928a5e9683 0x377c3b0814d0e41))) (q (q (w 0x2e666fb80d2972b 0xdfa579c58515e5 0x1d8c069437f938e 0x2e8e0b18b408ec7) (w 0x16211fc2ad047d 0x17a450a405988d6 0x2ba62f58ae8942b 0x24aa5d2cc0101a5)) (q (w 0xf2c538436b86d6 0x24ae2d28e1a8797 0x38e21dcc5eb0771 0x16945d44a718016) (w 0x29fe2f08a7e9753 0x2dda541ca831811 0x5546f24b77917e 0x190e0b78642979f)))) (q (q (q (w 0x15820a7c14f02b1 0x16ac47b41598bd2 0x15660c285588ac3 0x36ba297c8f10a5d) (w 0x9d421848f18bca 0x23de1ad8c548863 0x2824a3c0d3128d 0xc8c44140a182ba)) (q (w 0xcec06983449107 0x2f5e0a386270cee 0x394253ac0d314e9 0x17a437f4bdb9776) (w 0x1bfe1268aa28bd3 0x282551c1191b65 0x62c44140a18226 0x2ff61c888529107))) (q (q (w 0x300668380410a71 0x22244c08793165d 0x15ec2b185788f27 0x2cbe0458c808ac7) (w 0x2d9c22284f30aed 0x13ce18d82ef1296 0x380a5b3cb6f17e9 0x5c11d4c0981c6)) (q (w 0x31a44e983090082 0x19741a18539136a 0x2b6a184c67f10de 0x26c56a4adb860a) (w 0x156463e8de909f2 0x2b445c2832f03de 0xac449c88e715fa 0x2d0c2468bcd163a)))))) (q (q (q (q (q (w 0x28240d083d10bc6 0xacc5ff80a9174a 0x1eea0d0c82d0f76 0x68447680a91576) (w 0x1c45e280328153 0xac6194875a8343 0x3672246c92f06a1 0x2a22acc31b117e)) (q (w 0x1ad2054c2b304ba 0x1cd2159c3f90a06 0x23235ac75519ae 0x16942dc85871536) (w 0x2a42f7475b834a 0x2e9c14d80d70bdf 0xdb458583c708b2 0x1d6c6958bed00aa))) (q (q (w 0x2a42dc8587195a 0x1c41098a39031a 0xcc2a78203042a 0x25ca1e3c5a50412) (w 0xa6c613817b0ca2 0xf1c43182491856 0x80c10981a50b4a 0x30ac50143c78066)) (q (w 0x16942f180a91a0a 0xc8c101818b0516 0xcc0c6818518ea 0x178c1b28e3a8ca3) (w 0x169419186510536 0x164435a46518066 0x217c22e85b90262 0x2e3c04d80f31b2a)))) (q (q (q (w 0x7c10380d3011a 0x8242a783f3030a 0xf961f285e2803f 0x84c0d28215003e) (w 0x824019854f0406 0x95405c80c30016 0x169414d86510316 0xf9200fc0a9078e)) (q (w 0x29d21f2c54f0b4a 0xf942f781571676 0x35c03882130326 0xf1c33984fb003e) (w 0x80c1048033042a 0x1e5a00fc0a91a3e 0xc9405b43c782be 0x17be0ed8e0487cb))) (q (q (w 0x1946003800b0119 0x1d6e0aa83fb10bd 0x350a49cc2590475 0x1fea53ac14b026a) (w 0x20c6944abb82ae 0x28440888b0b0066 0x1e5a088cb330296 0x8244ed4b858296)) (q (w 0xc443f449db999a 0x2a7246ac8d50ebe 0x2bd422d4a9d8b1a 0x97c1894af588ae) (w 0x2e965ac80328627 0x2f3627c8aa709fd 0xab411f887309e9 0x36644094bff8bc2))))) (q (q (q (q (w 0x309e07187ca9827 0x1fb2615c1931525 0x2f32626c7f707f2 0x2c2a62ac4891176) (w 0x33ca62bc14b1566 0xd645424c618986 0x32061ec8c77875e 0x263a656c5a11ab9)) (q (w 0x28741134cb581c6 0x17da113c3f91912 0x6e42e587bd03fe 0x190a1a2c3450686) (w 0xb7c16e804703e6 0x287662b8da48c87 0xc604180310139 0x25ba581c5031605))) (q (q (w 0xa8443d4c578b0a 0x1f144f4871c99c7 0x265c38780e30c0a 0x33ce0cf865899d3) (w 0x4c267fcac70065 0x95612a80c30172 0x1c4680cbb10065 0x353662b8da69a7f)) (q (w 0x23aa69fcd3f11d5 0x38c3e94d5d9bf2 0x34f61388d3c9b33 0x2b9e4978ae717e5) (w 0x34c2f08ce3195d 0x1fec17d80a90ff6 0x1dcc3f381050152 0x366e4da87d299c7)))) (q (q (q (w 0x1dcc3f3810519c6 0x367669c847c99c7 0x13aa69dcc471a75 0x12a21d6c3ad076a) (w 0x369a6d7c1bf036a 0x22f462b8bbb04de 0x12246aa426f999a 0x168444085b898af)) (q (w 0x33362f389a29103 0x35563f084810fbd 0x18b25aacb550f99 0x282c1fd80771b76) (w 0x36ce43f863c8c5b 0x30326dac7870d19 0x35c1554c0d81fe 0x36ee29c81470f82))) (q (q (w 0x3582137c9db04dd 0xc545584d61862a 0x7260e4838c9563 0xe363fb81530e59) (w 0x50c03880ff1795 0x377e07187f10a72 0x21fa5f3cbe7042d 0x328c0194de596d6)) (q (w 0x37d665280329bd7 0x303a6fbc0a90f0a 0x126c14e829f038e 0x2a3e0038a8e981f) (w 0x329a6a5cd4b0685 0x29f40194ca788ea 0x34c2f38d809c07 0x386604380329b03)))))))) (q (q (q (q (q (q (q (w 0x28a442f853d0bd1 0xdbc03880ba9c37 0x2bbc0d48c909c43 0x12ec0e384de95df) (w 0x2a3e0748a8e89bf 0x171c2a2825f1c65 0x37166e284fa9c4b 0x2c1e0f18a83160d)) (q (w 0x38ce39582230fe9 0x38de6088c0b15f1 0x38e6193832b001d 0x2f8c5fd8c6d1639) (w 0x27164e283509c77 0x256c50881c71639 0x307a71fcbe306a6 0xa0a725c3870de6))) (q (q (w 0x8ac50a89b70276 0x177c32e867f0546 0xecc610428385fa 0x1bc2610c2830bd2) (w 0x2bec276893f0aaa 0x177c3038c670dae 0x17a41d982fd134a 0xa941d989f30a06)) (q (w 0x177c33f83410dc6 0x1a321a0c5030bd2 0x294a4f9c82b1012 0x1b5c4f98a510902) (w 0x392c1c385e918ce 0x1f9c29b8ddd0a06 0x20ac110879d043a 0x27cc610898693e7)))) (q (q (q (w 0x20ac404879d0682 0x210428185371bba 0x14dc6ee82830fce 0x1d465442838fce) (w 0x13b21a0c1470286 0x28324f9c16f02e6 0x2db440a872f02a6 0x21342f288cb0352)) (q (w 0x3fc33988c303c6 0x2fda2f2c1e305e2 0x2c1c3398c371b86 0x232e4fb88369187) (w 0x58c5088e290709 0x278e08a89e2941b 0x26ca02bc0570a19 0x14364c288eb0dae))) (q (q (w 0x11d41d08ca702c1 0x26ce2378c1a82c3 0x335c37d862303f9 0x212a0fec4630e1e) (w 0xdac535462393ee 0x2d6446b884b08de 0x188c33982f50f72 0x16c2ed46238ff2)) (q (w 0x11bc1d08c2b00b7 0x1f9446b82d7050e 0xbac07f807113be 0x16943e880e3136a) (w 0x197442585e30c46 0x34c3fc85df10de 0x188e17a8e2d0f72 0x1ee246bcad90c79))))) (q (q (q (q (w 0x325c39748e391c6 0x38b447188151332 0x238e3dc8b9901ae 0x35c3dc8b8711d5) (w 0x67c5ae4a119732 0x1d42024afb899e 0x1a3431c85fd0d3e 0x217c277894d0a12)) (q (w 0x2ef422e839105ea 0x29c449483d115c6 0x20a441388070f32 0x28440e6883f0f72) (w 0x1adc06080bd014e 0x1b5c30486fd11c6 0x23ac0208071130a 0x38b45cc80d7132e))) (q (q (w 0x217c29e84ee880b 0x2f6422e8391108a 0xbd4382892908b6 0x213446287f9177a) (w 0x3044c286d7080a 0x20a435b8ad9017a 0x73441f8b990f72 0x2dc471688e31422)) (q (w 0x8c43844058f72 0x2f431e46398052 0x101431c86b715b2 0x2112202c7b911c6) (w 0xb042dd46398aa2 0x7343d3469f8bc2 0x41418387b9042a 0x1f944268b990ee2)))) (q (q (q (w 0x1dc45cc814b09d2 0xfe466b43078fca 0x78c70888c289d3 0x2492471c0a90f72) (w 0x354423e4a1197b2 0x31f40e283f31a66 0x37a45334b5d969a 0x2dde51c8b7694cf)) (q (w 0xa6a366c1850d99 0x1f42610c2bb0b4a 0x50c06b8c21136a 0x8a430287511096) (w 0x1f945cc89b90e1e 0x1d4469d87d098cf 0x75c4cb80d701c6 0x1ee441481cd18ce))) (q (q (w 0x2cfc6994c679732 0x1ee259ec7b9167a 0x319c5cc86311392 0x33406b80969393) (w 0x1ee4041807f0d6e 0x85403888eb18cf 0x35467168b990f72 0x370e7168b99134d)) (q (w 0x2844268b5d03dd 0x8740ff8845183e 0x1ec6548c290dda 0xb5c3828475102a) (w 0x209c40387990fca 0x38ac3fc87b91052 0x2e6430486b102ba 0x2d7671689c90082)))))) (q (q (q (q (q (w 0x31d40cf8bb509b5 0x78c1778325063a 0xa94114884b16ba 0x20a414282870546) (w 0x85c0c980ff0bc2 0x227c30088eb0f72 0x38ac3fc8d511b86 0x2e6471689c902ba)) (q (w 0x4c401b8a8096bb 0x33c5ff8065009a 0x2d743e888e71a66 0x3fc3dc88291b86) (w 0x35440ae8e2d1392 0x9ac6498bfe809b 0x239c573829b1a66 0x5742f087b91052))) (q (q (w 0x19407187d080cb 0x3fc02680d718ce 0x38c2026ce2d1392 0x35c07187d1188e) (w 0x196397804d0f72 0x212a098c2b71c61 0x7043bb4ae78582 0x1340328ae71a66)) (q (w 0x1cbc7168b990f72 0x23bc0718d5c809b 0x20a40988b3d0fa2 0x4143f280ff1732) (w 0xa1a032ce2d1392 0xa8c098c1930476 0x1804184807b0396 0x227c2ef88eb1a7e)))) (q (q (q (w 0x1adc47987d101c6 0x17844038b6b006a 0x1ee464b81031732 0x28343fc8475102a) (w 0x38b44e481050fca 0x1ec09882168eef 0x227c475860100e2 0x95c5ff87d101c6)) (q (w 0x205403287771a66 0x40c3f28475192e 0x1cbc0268771020a 0x27245cc87b9100e) (w 0x10dc1ee404d9c5a 0x36b403b8a0b00cb 0x225c3028475102a 0x38b45cc89850e1e))) (q (q (w 0x1363a8804d011e 0xfcc1fc84c30c71 0x20dc1b88c7b0956 0x205407187d1034e) (w 0x23ac361889708ea 0x84c0c9889f130a 0x1ee4497820300e2 0x4c60268e2d1732)) (q (w 0xd123bbc3f900c9 0xedc42682fd1912 0xf1c3fc8777108a 0x3843c387511952) (w 0x209c40387990282 0x205408287710212 0x13459087e508ea 0x38b44e481310f72))))) (q (q (q (q (w 0x225c30486fd0cee 0x2e643878605130a 0xf5c0c88cf4941b 0x1afc3518b3906e2) (w 0x1ec41f81cd0f6a 0x283447581a11bfa 0x201c3cc889f0d4a 0x11d440a81071732)) (q (w 0x1ee40268b210fca 0x13671689c90262 0x9c56384cf1805 0x8541f484fe8263) (w 0x260426584b88323 0x133e13388b48973 0x381235fc04d0bc5 0x27262988add030a))) (q (q (w 0x1ee410a807105d5 0x10d401c8454941b 0x283410181eb1a66 0x25242c989c90bb6) (w 0x16943a883cf0eb2 0x18143dc88291096 0x38b442f845d0e1e 0x1afc29b8b99009a)) (q (w 0x10d62d1884a879f 0xe4453583630521 0x212c1e7881513ce 0x20a435f8435106e) (w 0x217c22e8985112e 0x14dc5cc804d1c5a 0xa844f78e248523 0xbac0718d11050a)))) (q (q (q (w 0x209c3cc85a50fa2 0x1bf4370889f0c02 0x2e6438786050c12 0x269413186fa879f) (w 0x1d424e4c3870f1e 0x130c28183cf0732 0x217c64489c90ff2 0x253c4c381bd100e)) (q (w 0xa4442686090dc2 0x209c7168b99107e 0x212a148c84b0f32 0x8ac2ff84c51196) (w 0x230c3e887e518de 0x143c38287f90152 0x209c3cc85450b86 0x1b840268e2d0f72))) (q (q (w 0x14dc4d0885d0c12 0x178a287c84d09c2 0x6f429d884b079e 0x322414884c30a1e) (w 0x217c4038c8b0c8a 0x209c5cc804d1c5a 0x8ac63743cf909a 0x2a446187d10fca)) (q (w 0x2c1a115c4e10f72 0x31bc5b987e50ce6 0xa8415182590fa2 0x38b411587f90df6) (w 0x1ee427089a110ba 0x212c25488ca8457 0x7fc11585ff0366 0xf3c2a085470b86))))))) (q (q (q (q (q (q (w 0x322435e8645090a 0x209c40387991916 0x1824370889f0d86 0x2e640268e2d10be) (w 0x213414884e10a6e 0x205420481608457 0xebc2de89e70b22 0x17fc2a0868d0986)) (q (w 0xa8415185170e5e 0x1bec10e82210446 0x209c40387990e0a 0x225c30486e11052) (w 0x16fc270845d130a 0x27dc3398993106e 0x1ee42f185a50fa2 0x38b45cc885f1096))) (q (q (w 0x32d43b84161809a 0x238c2e087e502be 0x188c0b043cf9c5a 0x16943e883cf0ff2) (w 0x8ac3a8884b0bc6 0x1c3c30285370522 0x178a0b0c04d1732 0x8ae5a689250b5e)) (q (w 0xdbc1b889171029 0x20dc17581b700e2 0x1b444fb848504ba 0x8ac4268c8b0d7a) (w 0x1b0c41388071096 0x11743878605113e 0x2e640268e2d10be 0x8ae2708161108a)))) (q (q (q (w 0x1ee42718a150fc9 0x164460a42919c5a 0x394c0c98a6b0956 0x85410b89310722) (w 0x31ec1b8807107b2 0x1afc21a88370ea2 0x1b0c414884b06fe 0x11744c28897113e)) (q (w 0x2e640268e2d10be 0xf3e3dc8161108a 0x4c12c8ca90475 0x64c0d78c69050e) (w 0x26d40388041042e 0x1f4432682eb01c6 0x201c3cc84350b4a 0x96671687b9104e))) (q (q (w 0x178a21ac4cb0c69 0x117c1158bb504b2 0x227c300870f0c0a 0xf3c4268161108a) (w 0x2e640268e2d10be 0x8ae2178e1e82c3 0x212a12cc15f1565 0x1794583416182c2)) (q (w 0xee450d8503107e 0x1ee44138807108a 0x1f9438282f50dfa 0x182433b884d0ef2) (w 0x58423b8e2d1732 0x574200872e879f 0x33c3c780f70d1a 0x2c843e88d33054a))))) (q (q (q (q (w 0x1afc5c587510b4a 0x209c4038799079e 0xa8417a83f30f72 0x1c1418887710f36) (w 0x21343bc87e5080a 0x38b45cc86090cee 0xf3e4258161009a 0x212a202c04d0f5e)) (q (w 0x972217c04d04ba 0xee43464485809a 0x17fc611837f108a 0x10bc3e882a51096) (w 0x201c3cc87e505f2 0x1c1412f8609104e 0xf3c7168b990f36 0xdfc4224405880a))) (q (q (w 0x17fc34683f507fe 0x212c2028771061a 0x201c3cc87d1054a 0x1c1412f8161104e) (w 0xf3c7168b990f36 0xf4c1f5430d885e 0xe441f9804d06de 0x205459b872e879f)) (q (w 0x1343dc83f90806 0x344417543d387e6 0x73427783cf0956 0x140441f88371c0a) (w 0x2e2c2a78c7d1302 0x1b5c44f86c30f72 0x2e643878605130a 0xf3e242816107e6)))) (q (q (q (w 0x85c0c984ab1195 0x2054397836f010e 0x21141fc840307a6 0x1b0c02687b9079e) (w 0xf3e0b08b99113e 0xf3c261853f0c71 0xc340b083f31096 0x5f46458a1a879f)) (q (w 0x95c397821b0802 0x84c10b8aa7010e 0x201c3cc81930366 0x2e6430486fd104e) (w 0x14045c583cf109a 0xfcc18687b90a9e 0x97417543eb82c2 0x12ac1b783ef00e2))) (q (q (w 0x227c361804d07d6 0x20dc5cc870f0c0a 0xfcc2a884c31302 0x260470042eb82c2) (w 0x584175881507e6 0x7ec324822687d7 0x6c57685f10bfa 0x29c0a288eb0092)) (q (w 0x2a9c04182570d6e 0x84c5d6821707be 0x129c0c981b31a22 0x36b41fd83eb0956) (w 0x20dc26182eb102a 0x2e2c4c0854f0aa2 0x38b441388070f32 0x182437e889f0d86)))))) (q (q (q (q (q (w 0x1c3c3028985112e 0xc340b083f31732 0x212c3dc83cf109a 0xa8c72587e48037) (w 0x69c1488b070fa2 0x12ac2778837107e 0xe440c984b5039a 0x21c1f68217042a)) (q (w 0xf4c40a872f06de 0xfe4201853d0a7e 0xf3c426801b108a 0x1ee44138799061a) (w 0x19dc44f86c3009a 0x2e644c286d70c12 0xc1a00dc16107e6 0x256c1a68a4d17f6))) (q (q (w 0x33141028aa71c1e 0x15445c589810a9e 0x89e05487b91052 0x70c6d1804f013d) (w 0x2b042f1404f830a 0x21c1f68217009e 0xfe41e98815009f 0x1ee43978227108a)) (q (w 0x2a40b083f3009a 0x27e2df801b0ff2 0xd345fd8327060d 0x8145538e0f12b6) (w 0x2e2c4c0854f198a 0x27c20188450aa2 0xfcc3dc88290b7e 0x6c3fc80a902c2)))) (q (q (q (w 0x2054027872e813f 0x21141fc840307a6 0x1ee404f884d138e 0x2a40b083f3009a) (w 0x6e425801b0ff2 0xb610b802d07dd 0x1542026cbaf042d 0x12bc27d402d805a)) (q (w 0xb5c43a404f8a9a 0xcec06989970df6 0x5863518b38813f 0x26a42608c3f0ff5) (w 0x69c0ed8c2f0b56 0x7943c280bd0182 0x79605488b5114a 0x22d40f28023042d))) (q (q (w 0xadc2ba4023834e 0x1d045b9821304ce 0x1ea401181a70fe2 0xf8c2a740238152) (w 0x2dcc0d384df1c7a 0x28d41ee41e58b56 0x7943f68985112e 0xdbc0d380d309be)) (q (w 0x121c2d580711c7a 0x2a43d48b730046 0x89e15d874083cb 0x2a43d48b7303ca) (w 0x1ea401181a717aa 0x1ea40d382170152 0x2dc45de41e58152 0x75c17282e9181e))))) (q (q (q (q (w 0x222c0d385ab03ca 0x2a43d48023090e 0x60c67c838a83cb 0xa4605481e11656) (w 0x7bc0c080e705a1 0xa445d682d18152 0x22d4617802b139a 0x8c2438e3d03ca)) (q (w 0x2a42d587a9034e 0x7941138c2e8057 0x84c01580a90f52 0xae05487a9034e) (w 0x92c45a80e70e81 0x22c04481e58f0a 0x89e05487a90056 0xf22148c0a90ff5))) (q (q (w 0x16ac1488981097e 0x2a411387a9034e 0x32ac2eb87fc85d7 0x2f5454685690406) (w 0x2da411e88b508fe 0x2eb40e6878516e2 0x69c2d587f10426 0xac01187f50f52)) (q (w 0x7ba183c0a90fee 0xc1c3c2818b047a 0x19440118213175a 0xbac3d481a70056) (w 0x69c10b80a9044e 0x792011c0a90f52 0xac0118bad1be6 0x8e05487a9034e)))) (q (q (q (w 0x106422b839112f9 0xbc2015cd7908de 0xe440e684571c2e 0x796281897f09da) (w 0x28a2113cc010285 0x285211ec22302a6 0x1d4a175c2fd144e 0x271c3a7430786fa)) (q (w 0x221a186c5eb0ea6 0xdf61198a5d13ea 0x1d521c5cda30e71 0x1ce2186c5e7061a) (w 0xf266d18dab19aa 0xb3c2068afb004d 0x5921e7c4871106 0x71c2a8809b022a))) (q (q (w 0x2a42798271059e 0x22fc2168e0f06a2 0xc6c59282e9069a 0x1c44768e2e859f) (w 0x10b470782cf01fe 0x317418d834d117e 0x8a44bc42cf8152 0xd3415083510296)) (q (w 0xb3c46280a90636 0x163427942cf80e2 0x23bc0e082e90ab2 0x85a1e9c31b117e) (w 0x10b459283d3059e 0x1f12167c31b069a 0x205a1e9c71d00ee 0xb3a1f1c73100ee))))))))) (q (q (q (q (q (q (q (q (w 0xd342df842d1062 0x21c0b242cf8636 0x252c2238127009a 0x16b41e7890504e2) (w 0x20c41a884750bc6 0x384c72b81e30b7e 0xc6c167834d0152 0x5942668db8809b)) (q (w 0x2414138894b024e 0x16fc4188351079e 0x384c72b81e316ca 0xc6c167834d0152) (w 0x24142208d3c824f 0x194408a8b50879f 0x154410b809b02ca 0xf3c58e81c70382))) (q (q (w 0x13409385ad0bc6 0x395c41881e316ca 0x2a41a683511c26 0xb3c18d88bf0b7e) (w 0x1340eb8534809b 0xcc026c0a9059e 0x71e2f587ce824f 0x12ea167c1550e61)) (q (w 0x17ac6c043cf8b46 0x10162f387a287d7 0x1012217c9eb0035 0x12160698317062a) (w 0x1f52186c30d01a5 0x12a606980a90bce 0x1fa2257c49f1a91 0x30e460544b58bce)))) (q (q (q (w 0x31c2c28af30916 0xc6c1968aab04a2 0x34c05488ed1b1e 0x15ec00d44bb84d2) (w 0x137e6c380d2897f 0x1f8a271c12701a5 0x17ac3b744f38bd6 0x145e5d9801a8a1f)) (q (w 0x14fe20c847f0aae 0x2c022abc5eb1ad5 0xcb42ab45758652 0x363c0698b6306a2) (w 0x16be2f588348b57 0x369a2f2c5eb1025 0x179e46785851bde 0xb7a2f5c58d1b11))) (q (q (w 0x155a17fc2ff045e 0x397c00d4623857e 0xb1415f84048c6b 0xb14311463981a6) (w 0x2ddc476462381a6 0x23b45f188b68c8b 0x133423781648c93 0x2fd463683510c92)) (q (w 0x23b406986450a52 0x2fd41a682710bb2 0x23b406986450a52 0x2a462d8bd482cb) (w 0x59402680d30066 0xcc0698be314ce 0x13647686450a52 0xd3402684e319a1))))) (q (q (q (q (w 0x136069803311da 0x2eac0b2c2c70619 0x271c60b85750aae 0x132271c0d3009a) (w 0x22fc01980d31c1e 0x1aa026c0d3069a 0x176c09480950782 0x854106886b09fa)) (q (w 0x13445081db0a46 0x136069803309c6 0x165c2db8c251ae5 0x1345ec88ec80d7) (w 0x13e40358b1c812b 0x1744194832d161a 0x34c1a480330ba6 0xf62094c46b009a))) (q (q (w 0x8cc1b882dd0cd6 0x13cc4a185e50b5e 0xe8400d89f7038e 0xe4427b8b05087e) (w 0xbd405489c70252 0x734069804d0636 0x2540c48bf48253 0x34c0268329065a)) (q (w 0x23b45d88b4c812b 0x134194832d17ea 0x252106c03301a6 0x1ac04a41298252) (w 0xcb427d84991816 0xd242e985d10652 0x1ae235804d01a6 0x1ac09481630619)))) (q (q (q (w 0x271c311406b81a6 0x1ac1a9804d065a 0x1d8a035c09501a6 0x1f4c456840b11a2) (w 0xfcc47680d30152 0x20e404d87310296 0x31f4668812306a6 0x2c7418d820d11da)) (q (w 0xcc196806b115a 0x256069804d0652 0x71c5b1814b1c85 0xcbc28781050152) (w 0x271c026831b09e6 0x22f400d412981a6 0x4a43388935041b 0x71c279850f020a))) (q (q (w 0x2c7404a89c71c1e 0xbd4054806b115a 0xc6c194832f065a 0x1ae01980d3009a) (w 0x73c05782631211 0x156c249801d03a2 0x13b44f988a70abe 0x1b5c3748bc9095a)) (q (w 0x2334337866d0d8a 0x6c417a89350caa 0x120411981930a02 0x2f540cf883907d6) (w 0xc6c47686cd0a9a 0x137c019806b01a6 0x4143b94095809a 0x34c026832f0253)))))) (q (q (q (q (q (w 0x8c204ac0950693 0x73c21d83751056 0xb84453841903a2 0x217436a86a50af2) (w 0x2334314862b0452 0x6c1a480e3136a 0x2ee40cf8839012a 0x14042e78bd50326)) (q (w 0x1b341a9854d0296 0x23b426f8cd10362 0xca419682f50066 0xfac069804d0636) (w 0xbd4723409580d6 0x179c00d85ab0296 0x12ec19685570312 0x1341948095138e))) (q (q (w 0x143c08280d300d6 0x1341978095138e 0x271c0e3406b81a6 0x1ac06980a90fa6) (w 0x1ac4e384f280d7 0x256069804d0636 0x64c07188ab028d 0x1ac04a87e6838f)) (q (w 0x136069804d0636 0x1ae1a88e3f1add 0x6a04ac04d1735 0x347c70242319336) (w 0x16ec2cb8c308653 0x15445da82c50136 0x1340548cc51c0a 0x8541098025012a)))) (q (q (q (w 0xc32012c0d30066 0x942d184cb0732 0x18e2012c0d3012a 0xd4c1a88b630652) (w 0x25402680a9004a 0x1346c7803301a6 0xc360268d8e804b 0xd4c1a882031c1d)) (q (w 0x34c5f18025012a 0x5941a643298066 0x25406980250406 0x32f4428840482cb) (w 0xc3402680d30b42 0x2f7c4854349812a 0xb7433886050a72 0xcc01281cd0466))) (q (q (w 0xca425480e30296 0x344c2424329809a 0xd2400d8329096a 0x59431c834d05ea) (w 0xcc0698025009a 0x18c4012c095061a 0x2560a88772809b 0x51a069c04d1369)) (q (w 0x944d3416580e2 0x1d4a194c215061b 0x18140b2814b01e6 0x2e407182870cb6) (w 0x2cfc179822915b2 0x1b3c08b81c30326 0x1f4c64d82150116 0xca20b2c2130336))))) (q (q (q (q (w 0x1f4c190809501c6 0xbcc46f824717ea 0xca60b281171592 0x24bc64d808b0301) (w 0x59446f82f117ea 0x5961948a030652 0x1c1437d821b1a31 0x1e744158809197e)) (q (w 0x940a981b1007a 0xd264548a0a8653 0x8a440b81530652 0x1f4c17882f505e6) (w 0x6bc64b87310326 0x5941098961000a 0x53407183488653 0xca43fd83190ee6))) (q (q (w 0x84c0c98c970e62 0x1f4c1788165102e 0x536179822912c2 0x23aa194cc511b81) (w 0x942ef865d159a 0xbcc11487d301c6 0x2d9c398434992c2 0xd2414781530642)) (q (w 0xca417888df0ff6 0xbcc0a6887f05e2 0x29840d28212829b 0xca61788007029a) (w 0x1d4c10c80970119 0x274c43382a10326 0x20e440b884106e2 0x2b64114814d0036)))) (q (q (q (w 0x1b3c12387d30172 0x5942ef865d0652 0x1c458b4097804a 0x25c5ac83911246) (w 0x20e440b870f0d3a 0x940a6867302ca 0x8664168dca812f 0xca64a68d7512fd)) (q (w 0x7405781bd1211 0x219c5e481f10e0a 0x64c58e81531332 0x34ac3db8afd0e62) (w 0x156c10c884f0afe 0x227c36186e90abe 0x1fec4c988410902 0xbc456282f50152))) (q (q (w 0x8a404b803d11be 0x20b43ce882b1012 0x6c0b28839102e 0xbcc012814d0ce6) (w 0xa3c6358538803b 0x84c0c981a70fa6 0x745fa8dc10642 0xbcc11488df05e2)) (q (w 0x2b1c491807103c6 0x280a04bc1e3003a 0x78c04b81650ca2 0x2bc0418b1a815f) (w 0x23aa028c09700a2 0x27ec071877302a2 0x25e01280a90fa6 0x1d4c1238b331a61))))))) (q (q (q (q (q (q (w 0x20b406b80e30fa6 0x25c08b8abb11d6 0x2be01280710ca2 0x14e415082970fa5) (w 0x181455d80250686 0x1c3c17a820f0cee 0x31c17782f30c12 0x1fec057890314e2)) (q (w 0x2c08b8651012e 0x25e012805100e2 0x2be041807f0d9d 0x340a0a6caa3084d) (w 0x311c0eb8c73183a 0x1d4c07f814d1a76 0x35c07189e90fa6 0x1c3c4cc86b10c0a))) (q (q (w 0x14440b882d0c12 0x25c05782cf0e62 0x946064051804a 0x38c15587d2829b) (w 0x1440a6899901ae 0x25c0578731059e 0x146012881700e2 0x312a04bcaaf0035)) (q (w 0x91c14b82b7055a 0x20b407187d30ea6 0x59410781d701ae 0x144044808b0d9e) (w 0x9416788ea815f 0x1c40288087015e 0x21dc7278704815f 0x53601287e30fee)))) (q (q (q (w 0x38406d8a570289 0x265c1fa86050d1a 0x1e0c012885f0e1e 0x83e3f687ef0fd6) (w 0x1a346dd807b1831 0x217c38783f50c0a 0x83c07f81050fae 0x1fb43f787eb0f06)) (q (w 0x306469c420f804a 0x36c483421980f6 0x1e403d8219132e 0x1fb43f787eb0f06) (w 0x1f02147c02508c2 0x35c07f87d70556 0x23ac0a28d7f0a72 0x943878605051e))) (q (q (w 0x1d846a18475041e 0xa3e5d885ba841f 0x2b5c01942cf8592 0x327c69185388693) (w 0x37921e0c0e300e2 0x17045858b29192e 0x1c4a1f5c2450296 0xfac6ca8d970716)) (q (w 0x1e5c6cb438b848a 0x21fa1f5c14b1b2a 0x2c2c6a18e350062 0x52c1c583eb085a) (w 0xe2e019815502ae 0x30f44d280c11559 0x2dc3fb878505ea 0xd45b58d17192e))))) (q (q (q (q (w 0x378c3fe8b290592 0x2c2c6a1811102ae 0x9da088c5e10716 0xb042c48d43063a) (w 0x52c2e0838b0222 0x365c4fd8da48223 0x44601981111b2a 0x52c6cb83c91b49)) (q (w 0x112402e42779b2a 0x27b40ec807f17da 0x34ac6e3405d8af6 0x174054824b17d2) (w 0x1784546841300ce 0x350c15d887306d2 0x8c24589cf0152 0x9dc019811102ae))) (q (q (w 0x1c9a02ec0a91616 0x7666c28a1d170a 0x2ca21b4c2771616 0x22042c48587171e) (w 0xe2e3c98bb50916 0x1c40c988990291 0xf260e682150426 0x22042be847911e1)) (q (w 0x18041e48cab08fe 0x1fdc387889f0c0a 0x1ff43eb80e30716 0x4440ab8de30f82) (w 0x9dc1b485c100ba 0x176012814b0066 0x9444f860118d1 0xe2e0d480328223)))) (q (q (q (w 0x21b21e4c0250e1d 0x944754405804a 0x11ae70580328817 0x26620ffc1ff0a29) (w 0xec44d14485804a 0x17f434a8a4f147e 0xf641ee804500f6 0xf66012870f0d3a)) (q (w 0x3422254c31d1815 0x190a25ac70d0b1e 0x12ee0dc82330546 0x282a26fc2b719cd) (w 0x138e01283fb0cae 0x6a279c5a90035 0x90400d450f8b42 0x916122801a8483))) (q (q (w 0x6a28ac5890035 0x163400d45578b1e 0x15de2bb801a8aeb 0x6a2bcc5790035) (w 0x154c2cd44898912 0x162643f801a8af7 0x6a243c553090d 0x15c400d45698ad2)) (q (w 0x15b62b6801a8ae3 0xd1a2b3c5670035 0x154c1294347804a 0x16162c2801a84a7) (w 0x6a20fc41f0035 0x15bc00d44238846 0x15ae2b5801a8adf 0x15022a2c0250a89)))))) (q (q (q (q (q (w 0x942e24541804a 0x163e01285ca8b1b 0x171a2a1c0250a85 0x9423e459b804a) (w 0x168601285c888fb 0x16b22d3c5a70035 0x92400d45a98aa6 0x9462a982508493)) (q (w 0x6a2c3c5870035 0x92c00d424d849a 0xd0e01283428497 0x6a2a3c0250a8d) (w 0x154c33945ab8c5e 0x16be2a9895e8b5b 0x6a2e2c9730035 0x218c00d45c792d6))) (q (q (w 0x172e01288748b93 0x18222e7c553145d 0x942ef45d1804a 0x1796012889e8bbf) (w 0x26122f3c0251341 0x944dc4609804a 0x162e2c5801a8c47 0x286a317c025132d)) (q (w 0x154c53b4631804a 0x19162a98a6a8c73 0x6a324c9d50035 0x154c0964655950e) (w 0x206040801a825b 0x6a0efc1df0035 0x2bdc00d40ef81de 0x19ae2a98ac48caf)))) (q (q (q (w 0x219a336c553124d 0x154c26d466f804a 0x19ce55c801a89b7 0x6a35bc8cf0035) (w 0x9442f46bf8e22 0x1c360128a648d9b 0x6a387c553180d 0x154c206471196a6)) (q (w 0x1c9e554801a881b 0x26da347c68f0035 0x944ca472f804a 0x1c1601287048ea3) (w 0x6a3b1ca3d0035 0x336c00d4771939e 0x1cee39d801a8f33 0x1e9a3d4c02519ed))) (q (q (w 0x9468a47a7804a 0x1ede0128d028f5f 0x6a323c5530c8d 0x362c00d47b999be) (w 0x1f960128d588fa3 0x317a3fccd930035 0x342400d48078aa6 0x209e6d4801a902b)) (q (w 0x6a2f6c5530bd9 0x943d848299b06 0x1e062a987808f63 0x6a0eec02503b9) (w 0x154c0f4483194aa 0xf2e2a983ca83d3 0x2f3a02cc55300b1 0x2dc00d4837804a))))) (q (q (q (q (w 0x20fe01289ae816f 0x6a422cdf10035 0x9470a484b9aa6 0x217e4b0801a909b) (w 0x395a213c553084d 0x943cd48638aa6 0x219e579801a8f37 0x3872383c7070035)) (q (w 0x94372486d8aa6 0x21d653f801a8dcb 0x29720a7c025029d 0x94642487f804a) (w 0xa0601282809103 0x6a441c02519e9 0x223c00d46ff8dfe 0xe62a980389117))) (q (q (w 0x38ba297c5530a5d 0x1e4c00d488f804a 0x15ce2b9801a8f27 0x21ea184c0250611) (w 0x154c15a487b804a 0xaae155801a856b 0x298a212c5530849 0x9444348998aa6)) (q (w 0x158e2b1801a910f 0x14d244fc02515b5 0x29ec00d45358aa6 0x22a62a98af4914f) (w 0x33a2455c9db0035 0xf9400d48bd804a 0x22fe6a6801a87cb 0x6a461cc550035)))) (q (q (q (w 0x2a7400d42b18562 0x232e0128ce4918b 0x34fa37dc0250df5 0x946ce48cd804a) (w 0x9562a98254919f 0x6a1a2c0250689 0x2ac400d48d19ac2 0x23ae62b801a91c7)) (q (w 0x1d6a476c0251c35 0x154c547475b804a 0x9be137801a91df 0x352a484cdb30035) (w 0x154c561490b804a 0x24c60128e4a924f 0x14320fec02503f9 0x944e4450d804a))) (q (q (w 0x253e670801a9297 0xdf2175c02505d5 0x154c5b24025804a 0x154e2f5801a86fb) (w 0x6a2f5ccad0035 0x83c00d495f95e2 0x17602e801a841f 0x1f8a00dc4b50035)) (q (w 0x61448044b590ee 0x24062e886fc90ef 0x24260f188991211 0x176c2ec852700dd) (w 0x120464c406f831e 0x203c40885278c12 0x25ae11985ca92c3 0x220a4b9c1510ed9)))))))) (q (q (q (q (q (q (q (w 0x17443584979839a 0x261607f862e92fb 0x1d72352c6a50bc9 0x55c3e0499582a2) (w 0x1e5c55988f8932f 0x26564ca814b156e 0x12242b94997932e 0x265e4cb873c9333)) (q (w 0x1bea4cdcc5d0815 0x1efc4cb87d505fa 0x268e44b86089343 0x269e33c88b90b35) (w 0x2c1a4d7c3d30815 0x2f6438849b78912 0x14a451c47119156 0x2d0a4dcc18d116e))) (q (q (w 0x177c4378ce3085e 0x30146db8a9b172a 0xcb4227818d0b16 0x1c4429489b90bb6) (w 0x156a196c529031a 0x35545e486fb04f6 0x1b0c3ef87d70fc2 0x35da388c5e50dd2)) (q (w 0x8cc3f2855d01fe 0x15745ca87108abb 0x113c6db8b8f077e 0x17b42f286e90afa) (w 0x247426a89590986 0xbd468f82030b5a 0xcb460285290bb6 0x26e4548818d0b22)))) (q (q (q (w 0x2d0c1dfc5290a9a 0x2b3c07f8e468abb 0x11d41e0892e8e23 0x173c2148d430e22) (w 0x17b40c688b71522 0x14a451c833305ea 0x121c1df870f0aba 0x1f9c019832d0466)) (q (w 0xcb41df870f0646 0x15742948b128783 0xcb41df870f0782 0x72407c432d8066) (w 0x1b4c5368cd88393 0xa9431b85ff0dde 0x75c70243bf8546 0x157601983c1830a))) (q (q (w 0x163a387c6b108f9 0x55400845138a26 0x1c461978dec8023 0x36524dcc4d10e0d) (w 0x2ad2388cd970e22 0x1c446a1814b02a2 0x28fc54249c99b0a 0x1f1c1e486cd0d3a)) (q (w 0x13841fc89970f86 0x1f4c2d384b8939b 0x25124e7c3d10912 0x143c453858708fe) (w 0x1794361841f0fa6 0x10441e983dc928b 0x152c208c3d107e6 0x147423f84a70986))))) (q (q (q (q (w 0xa8450a454b9492 0x265c1cc85bb0f82 0xdb43e9850f09aa 0x19fc36189450a96) (w 0xf242ef85e50d3a 0x1f2c62e87c90faa 0x1efc4e687cf139e 0x1a3c2c288928733)) (q (w 0xe643e9851b0a1e 0x10dc3e489cd0f9e 0x152e2618b028733 0x94a347cbb117e5) (w 0xbbc099826b0172 0x9a613482509127 0x121a4a2c6e90bc9 0x85c1098c9f03b6))) (q (q (w 0x9a4e6c1a7163a 0x2732013c131090e 0x327a098c5e116be 0x84c10b81e3090e) (w 0xfcc4c08b7a939b 0x1a6634c83c89303 0x273e1b184d10b5d 0x1bde46a86f70ff9)) (q (w 0x1d224eac9011299 0x127c24d85bd058e 0x20866e788208e93 0x6240c7850f17e9) (w 0x4143f249db831a 0x175c197876905ea 0x2a43e4849d093e 0xcd23e4c7dd13b6)))) (q (q (q (w 0x6340c787c908de 0x22b424e849f0bae 0x22b66eb86fa8f93 0x1da40ad82f50936) (w 0x127424f85d7064a 0x6243e485591652 0x6245fa818d031e 0x22b20adc18d031e)) (q (w 0x149a24dc49b093e 0x2094410849f8a06 0x1f7432381cd17c6 0x126424d82f505fa) (w 0x56c28787a3093a 0x6240c685a3103a 0x1fc20adc5a5031e 0x56e416815b0e92))) (q (q (w 0x20b40ad814b0b81 0x37520adc15b1aae 0x20b42d2815b0e92 0x1266150887a82b7) (w 0x126e20182230a89 0x6240c78bbb17e9 0x3aa0adc15b031a 0x2b82075c0c11bea)) (q (w 0x3ac0748033061a 0x37dc0ab80c101ae 0xe8c70140eb8182 0x1fda075c0eb08ea) (w 0x106434c418982ae 0x3ac1b780d7031b 0x63e2d485e281d7 0x3ac06081a301e1)))))) (q (q (q (q (q (w 0x1bdc46a87d681d7 0x12766808ba0861b 0x9ba2acca730065 0x2484278426f8a1e) (w 0x1bde665824e8baf 0x2c723a4c15b1495 0x24623b4c15b078e 0xdb2034c0690416)) (q (w 0x56c45b436d82b6 0x3e0ad800e8f93 0x22006c15b0019 0x56c54b400982b6) (w 0x1fc60ad89588fbb 0x2a02410c15b1291 0x56c238482582b6 0x20b60ad8aa488e3))) (q (q (w 0x1b7a43dc15b15c5 0x56c32b46df82b6 0x22b60ad8ace8caf 0x2c7245bc15b1225) (w 0x56c5fd48d582b6 0x24860ad8d369227 0x2c624a4c15b1895 0x56c522495982b6)) (q (w 0x27ae0ad8a3093b7 0x349a414c15b1051 0x56c05049ef82b6 0x21160ad88448143) (w 0x3922363c15b0d8d 0x56c72949f382b6 0x27ee0ad8a9a93eb 0x388a506c15b17e5)))) (q (q (q (w 0x56c63a4a1b82b6 0x255e0ad8956943b 0x26b2204c15b0811 0x56c54649ad82b6) (w 0x28be0ad8c10944f 0x22fa518c15b1a75 0x56c1bb48bf82b6 0x28d60ad8bca86ef)) (q (w 0x271251cc15b14cd 0x56c71b49c582b6 0x29160ad8e38947b 0x15a525c15b17cd) (w 0x56c508405782b6 0x6e0ad801a9423 0x6ba0adc15b0d1d 0x2a44e38bb5086a))) (q (q (w 0xd4418d806a8d1f 0x21de43b836080d7 0x1a64059895d0839 0x18bc020807b06e2) (w 0x321c382441d8816 0x4ca4aec9a50df6 0x43c21180811116 0x293e22e826e9117)) (q (w 0x1a740e68b8707bd 0xd641ab83c91106 0x38c34c4a5586ba 0x96455b876894af) (w 0x209408781328ed3 0x244e4898bf694bb 0x17920a9c1530f35 0xd5c52b4a618d86))))) (q (q (q (q (w 0x25142af4a5786b6 0xd5c4d18852928b 0x270c3ff435986b2 0x295c3e184f306b2) (w 0x119e233882086b3 0x1f0a1acc3591009 0x246a402ca570b92 0x2b44605491b8a3e)) (q (w 0x25224d1c91b09fe 0x1f0c48d89a30826 0x19243e1491b94ae 0x92c33a49a394ae) (w 0x1d0c15d8c2110e6 0xe9c3528d0d01ae 0x20143d589a31236 0xd661ac8a570f86))) (q (q (w 0x1eac23a8a550ffd 0x202440283591006 0xd6c1ae894486b3 0x2b7c3d5467586b2) (w 0x35c40487430576 0x1a9652b87c31a1a 0x20223a1c2fb1991 0x1ffe52b87c30b4a)) (q (w 0x35c1ad83570d31 0x1b0c3ff887c9007 0x200c33a85e50452 0x1f0c1ae83571002) (w 0x1a9c352435794ae 0xd74114855f0dd6 0xd661ab835906b6 0xd6e4378cb7028d)))) (q (q (q (w 0x35c1ad86a90d49 0x1fac0ab8359116a 0x295c3e181a70152 0x5d21abc3570f56) (w 0x6944c9879f022e 0x83c6a186fa834b 0x1c42464359861a 0x31746bf8a2502c6)) (q (w 0x177c31788bd10de 0x1efc3ae81050f4a 0x323a1aec4750152 0x1a2430e4675863a) (w 0xec4024810b072e 0x312230ec5271106 0x1a2633a8b290642 0x220a254c4a91089))) (q (q (w 0x153a352c4e112a6 0x88c0a946a993f6 0x1bae10887e282a7 0x329a3cfc59506d9) (w 0x1e9650083a11726 0x17ba3d5cccb04a5 0x10449c45ef830a 0x26d429c828718d2)) (q (w 0x1f0e1ab886f0cba 0x2e32147c071051d 0x22442c644d389a6 0x1fae24488ba8b1b) (w 0x2d840f185ab0425 0xe442f947ff830a 0x11d425084811106 0x19d436f4801800e))))))) (q (q (q (q (w 0xbbc1788b471646 0x6c2ba88149007 0x208c6a388488037 0xff42a382a50f2a) (w 0x1c1415085bb0986 0x250c36685e10f36 0xff61ab860911ea 0x1f043f980e30839)) (q (w 0x20161ab87ed0f06 0x6bc0ae80210139 0x1ca45a3821711d2 0x1074505807101fe) (w 0xcc071840b0c5e 0x1742ef886f030a 0x357c3c6409d86ae 0x20fa404c16d02e6))) (q (q (w 0x246240ac9a103ae 0x2e3c29588db0822 0x284c25587cf0326 0x16e42dd85870986) (w 0x1f541b888150542 0x202404e87cb0f9a 0x179436180330bc2 0x19fc304889711ea)) (q (w 0x328204ec05d0bbe 0x6bc17581070026 0x1045a382170fb2 0x14e44da807101fe) (w 0x1f1440587891032 0x178402e8805013a 0x179c45c818508ea 0x17bc2ef886f0cfe)))) (q (q (w 0x219a04ec3570066 0x122c04e826f087a 0x14e204ec0330bde 0x1f1463c8c4f051e) (w 0x56c0d6428f8bc2 0x14e420e8071103a 0x21bc2f585e101c6 0x179436188090bbe)) (w 0x15b86ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413281),(13,9150643533480057020530),(14,9150620991290315456666),(15,9187564020133751349421),(17,15503646784),(18,67103500078485134052352042),(19,8892371088303369560179),(21,503678055741797515926379177390889671024667),(22,72845971923012668978749582),(24,52896887902251792209158279),(25,174),(28,9187428918740993122419),(29,1085459878837821574),(31,37782621509041917975085085),(38,287),(39,8892393622248183120039),(40,1117005969836335247),(43,1058470171139063982),(44,1139547061341495411),(45,9335043406478376927403),(46,9298280538114655928353),(50,1504246261308645390),(52,8892258480169535275149),(53,8892384591956231446688),(55,9335137989766931775669),(64,999920074092601458),(66,13726043990879472730194),(74,16644276257),(75,842266599142613106),(76,138554573168781),(78,616563661026859866147393839218),(79,2398342472750273396758),(80,8892118859784725340299),(81,936836693692129415),(82,720655664368648273),(84,1581239),(87,136351992635535),(91,6936818041062914310258),(93,369333656042602510),(105,3691249690),(106,995394484165582994),(110,1139547611432681653),(114,93702598165047054264844328),(117,14161666199),(118,12215058583),(119,1121520564580032626),(134,869297543762387097),(136,3758546982),(141,102265051635847),(145,1139543212648358057),(147,16980123835),(148,136349911310363),(150,9298240006267967496307),(152,571995703365172018647821254771),(159,139103993348301),(166,8855301948774091194416),(167,2398342468350481932302),(169,62126769504273),(172,309519768837001462063827255318),(173,41376886875188500800585320026962583584),(176,15054083457896415412242),(178,1117006519592149162),(181,80273610948643),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(196,131954281152545),(198,14160543766),(199,1117019166324736115),(200,8670987650768714457258),(204,1324114368224616454),(208,15772000271),(209,1237127),(210,8670987630975894544551),(213,1139547609687875765),(214,1121531562716111001),(215,1035927981128999046),(219,108816532138533191588528198),(227,752131927787700238),(228,70426718083504490834690182),(233,19949416044135956002979846),(234,1819512526527094794),(236,106113140916257),(238,9150666050929243381894),(239,9187577556224219463794),(242,7708211985078360140937538699092066),(243,12282290311),(244,626472622171607639805522198643),(245,70730646949642642327437483),(246,8633918497494601515146),(247,1053944578930204810),(254,20771215838527408125233297973515100186),(255,277331515939561726011110653986),(262,139104932528242),(263,1004408280489803840),(264,1080966727188471920),(268,247616118297264915023296421903),(274,247607352588871973286095110160),(275,47521239631962252008205623558022512646),(277,606662256222175263997708968090),(280,16711925874),(284,136904701190297),(285,282270278373146871828672757766),(286,563012080190840849),(287,1107986125795041427),(288,100617462112370),(290,102816485367922),(292,102816619585650),(293,100617327632498),(294,102816350888050),(295,837769598330101906),(296,837769598330101875),(297,819754100241612915),(298,544749838977813500052443857011),(300,106114214764697),(302,16711925943),(308,851282596369686643),(311,139104932823154),(315,16711352353),(320,18943791099827918869356493720864964640),(321,74962034730071762653421623),(325,1121499123834839191),(327,389324404502409835631919171666855481425952),(328,16644497472),(329,9113533846159560597658),(330,8671005664617468125323),(341,842273745968218226),(344,1139531664957284466),(345,37783101309046414865858589),(346,70730646814484620961644594),(358,1116998273120755879),(359,9187586530434299928718),(360,5030616993865876554747850454548614),(373,7708108006277486036571357471793184),(383,11585073224685896048666),(387,9076843024943980806296),(388,8782565628659804721882368835846173),(390,1135012671697158205),(393,1000293334364073784938147889181),(399,9335133469124001595504),(404,7708211981450365066373799678328892),(406,139104395567159),(416,963203791195364248659031146513),(417,1441187618913452064),(418,64475265903537215234865257122017591328),(419,1441187618644951072),(420,76170997470230225832083610),(426,16711999695),(427,67),(428,76170554748371905972944952),(429,1950154857059188758),(430,67404735724499274362699808),(431,220458792878146),(432,76171477306278366437277864),(434,76171514118675878886400139),(436,16711286817),(437,139104932765884),(438,14228750536),(441,247611886946238334969586008074),(443,8523395677733214363790),(446,626472622134709627167687671923),(447,139104932995150),(448,9335174030109292625998),(449,9298244509318241542319),(450,106115221364881),(451,123616834470152191827386402),(453,15503515783),(454,1080969473349779489),(455,1121523315976560841),(459,1486230763086635018),(460,71031254910872693613445143),(466,1058470171138973835),(470,1630361895557537869),(475,139104395567261),(476,1855545174051389472),(479,33801217365466830882112354177482867187114928603170),(480,1035930730847658157),(482,131953946189936),(483,106114483200153),(484,428),(485,130307027738739),(487,1121523866068074662),(489,927841588460568591),(492,2535588434585059065879507564249106),(497,136353267449871),(498,9334894770645156020338),(501,11611078689),(507,13577366650333038239821),(510,41875732781494783334709825462186934304),(514,62129386946608),(516,116562259992721),(517,2147663886),(518,626472622134709627167352127603),(521,1121518915044106409),(526,34458186244116772374708246),(527,14295916658),(529,14161174642),(530,139102114127987),(531,70730351729650729193914483),(534,106115422871725),(535,15503966322),(536,8117526763068829286534),(538,9298280541963685781675),(540,15503532199),(551,1139543211641249949),(563,76473745650166570382098632),(565,8486430115496465662086),(568,139103053611165),(569,139101979648157),(574,193520221159456),(577,194620672491619),(578,43432856961041),(579,15705333875),(580,129208120270962),(581,15705358563),(582,869290946961080462),(583,136355885326525),(588,74355689684879089001037850),(589,1657386792527601681),(590,1117024664621293710),(591,4612203994514123972650),(596,562081301574764766021884788850),(599,134702188298408),(601,12282306727),(602,8855301948774091194429),(604,9187586566722344992974),(605,52174531574135881825911143057186021425),(607,1108009767241400434),(608,9076838540037661704326),(611,197919140266024),(612,108816532138533191453835302),(614,132506654941329),(615,8523229028602338467990),(617,136904701305001),(621,5111783788617578445595763363078259),(622,136905573728439),(623,1004403333962997913),(625,414374598575046673),(628,563012081130143773),(633,16577388658),(634,9076626847211648532614),(646,549708249222767296874497179670),(647,16712130674),(649,14020088496555383291949),(650,136905640812658),(651,1121520566123511922),(652,13429788193594314154028),(656,1139539912099848367),(658,136904768422071),(659,517973337956999210),(662,9335174020212278616233),(663,72544293987523164351414387),(664,1080994218401956012),(665,1135037413930401964),(666,9334894774494520754291),(668,157233854021646),(671,1121494170394583091),(672,1657386792527921232),(673,1657386792527921200),(674,1657386792527724592),(675,1657386792259289136),(677,13577853045690468229200),(681,9335133493863415980146),(683,134704470073458),(684,135805324288142),(686,126456388042925),(688,1040455772562448559),(689,8338874180054748971122),(690,1396179110363332663),(691,134705409843314),(692,134705409581170),(693,134704335839346),(694,135804921208946),(695,135803847467122),(696,124808731189362),(697,1099002568859426930),(698,139104664068210),(699,1108019662846050418),(700,1099002567986659442),(701,1117027411990839411),(704,204517015437364),(705,204517485223988),(706,139104933027954),(707,136905641074802),(708,842271545871089778),(709,139104060350578),(710,1589839395724034140),(711,1711436585126035516),(715,16712130787),(716,1135039612953878697),(717,1711436585663037500),(718,102816284008587),(719,1135043461982617780),(720,1711436585662906428),(723,16577781874),(724,1117028512710443123),(725,1121497473829101682),(726,15436898419),(727,9298280544712330477683),(729,139104932520117),(736,136902150979737),(738,1017928977057505394),(739,9076816019840971260018),(740,14899667058),(741,30790016974870),(743,9335169523761758765171),(744,413),(747,109414243783225349304500298),(751,432),(754,420),(755,416),(756,563009333223759931),(757,136901345615986),(758,1139543209829310579),(759,1058472368484507821),(760,14351864145614343323654),(761,8486502186836680622214),(762,14499438098204019736582),(763,14315123789751604543522),(764,2312442300355490579888528234397714),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,3449143),(769,309519165923712737481087778833),(770,3514655),(771,3547451),(772,424),(776,3481873),(777,3547409),(780,3350805),(782,19109822912281026055049791260118442002),(783,3416349),(785,32438948806682),(786,3547421),(787,3383583),(790,463914194476122129),(791,2147696662),(792,940872212995096058632333787202),(793,115462614106266),(794,1139547609016713330),(795,14794739135668052885538),(796,70730351792733013841379443),(797,503638508409663170661393010583121042931746),(798,1058448728716075162),(799,10884029392041627942946),(801,6368939089060312379133258705018920),(802,999920077784039539),(803,6936818044912748806259),(804,136901480063090),(805,277328793864097631546246447120),(806,213311967297602),(807,1288072927828508689),(808,113259563843727),(809,3383607),(810,999910180501217394),(811,9335052412577918435442),(812,8523413698178970935462),(814,3547447),(816,30225506930340933205819426),(819,3350841),(820,3383611),(821,6899902034917157068915),(822,134705007009907),(823,517972787932479526),(825,846779544618819698),(826,842272646657949843),(831,3547457),(832,3219821),(833,9335174032860286599381),(834,3252585),(835,218259769622594),(836,475425498824770126332921274432),(837,222657816133698),(838,224307083575362),(839,75264524655602621283098758),(841,3285353),(843,3383631),(844,5503500310),(845,999914579554689163),(846,3514703),(847,1121523865530835097),(848,3187027),(850,69520318695538267999698986),(851,3514711),(852,132506990575761),(853,4575242941375097356316),(855,1035908187906162790),(858,1134992878205534240),(859,1139547610090455154),(861,1080944184179867760),(863,76171477328791963172225138),(864,828746454143238177),(865,3449191),(866,3481959),(867,9335174030111238922385),(870,6174670880),(871,136349240868998),(874,3416427),(875,3481963),(876,1053922586415644778),(877,75264708911369228760883354),(879,98968060395688),(881,563012083009585200),(882,1441187618846343197),(883,3416435),(884,3449203),(885,1080964527627829306),(888,526983833665945652),(890,136905372393641),(891,9335043395481851289746),(892,8633923006042299809964),(893,35738154893344),(895,9150697552483980566642),(896,126457797533901),(897,129205167079578),(898,35738154827808),(899,139104932921458),(900,9076843046387410649288),(901,9003002017000365203609),(902,414375148330893334),(903,226505569992736),(904,16979787809),(908,8523395674984099995783),(909,1139539913106604205),(915,1121511768487010418),(919,32989308665882),(924,98967590600856),(925,1058472919582457970),(929,1414166021082071069),(932,869298643206905995),(936,43435675926542),(940,9335151511563212128460),(941,6174662673),(945,1139534962821079154),(948,106114617417881),(952,1121520564311597170),(955,1504264403250503694),(956,11806479192865622065184),(958,819735405792378934),(960,74355800923858062693179507),(962,864771402066083904),(963,123623216890462264228954122),(965,927821796849270862),(967,123617277192009961460531234),(969,76171514199766513923268722),(971,106114483224733),(972,9335174026812368273522),(973,35737886392352),(975,1121531011081502901),(977,1135006073687965820),(978,9298240006267967496327),(979,32989308600346),(980,517972787932512298),(981,9335043393282626437235),(982,12550774955),(983,11806208971389213605905),(984,14020088505352482938909),(985,11745214507),(986,15089733922307694616582),(987,106394770402106484743864352),(988,73752813929218680074698866),(990,114859759342597481028821024),(993,1072090530547068366416802660358),(996,16980353224),(1000,1017936124017287282),(1006,1121528812595175628),(1010,517946946456313882),(1013,1121525515335049330),(1016,1139547610761756872),(1020,9335133493863080435826),(1023,9187536997435871404146),(1024,62567335147389106585919530),(1025,465521978510487084133728239750),(1027,5111783786803820583133962007117939),(1028,196828017057827),(1030,75264155684708844760916147),(1038,1035926881885814886),(1040,76473745650166570851860680),(1042,14832697501),(1043,623994324019978161123094642802),(1044,9335174018563480813682),(1046,999914029798981786),(1048,124257096065138),(1051,50582836690961),(1058,6936818041063652671602),(1061,9335174026808475754610),(1062,7464206539423253365927720952070178),(1064,1121531563320287401),(1065,1504264403250921542),(1066,999912930287362190),(1067,8707705472140105195665),(1068,562985690770702365),(1069,11409776786),(1070,3416379),(1071,842273747041992818),(1072,132506923434157),(1073,6936818046562150465651),(1074,8854941600323782148136),(1075,1139547610090717298),(1076,129207381934287),(1077,129758144094347),(1078,609136322395336623507230564467),(1079,3547423),(1080,1058448728514674830),(1081,8228076619822955438215),(1082,1017936123883069554),(1083,76171477306278366437384364),(1084,8228076619821613260947),(1085,113813010727054),(1087,517946396431958042),(1088,145657469730896578290034604044681839067154),(1089,58830449360938),(1090,4611978784842518511658),(1091,63779392602162),(1092,136905372827879),(1093,66497598520821549441900658),(1094,1139543212648317130),(1095,1745010702),(1097,544750443698991235197847158899),(1098,3514721),(1099,3481935),(1100,6899902032168378056819),(1101,2580767),(1102,1134987379708313724),(1103,14020088509751536082989),(1104,139101174341792),(1105,139102114128026),(1106,127005875364010),(1107,9187586558474799693938),(1108,999910178286616691),(1109,1139547609687761010),(1110,1139532765609918618),(1111,563012083009577008),(1112,252231819058216986),(1113,96218878427275),(1114,1040432131183337622),(1115,132505379938511),(1116,3416445),(1117,136904701657257),(1118,927841588460388378),(1119,9335174032856259592306),(1120,106115422945453),(1121,9187537021626939244658),(1122,1139531664151781490),(1123,3408064),(1124,129205167055014),(1125,508942496047562769),(1126,128104446296086),(1127,123323420558924014975975453),(1128,869297544567668850),(1129,1058470169931014317),(1130,98967791960232),(1131,71031291772857638706036870),(1132,9298212941231439749181),(1133,130303873360038),(1134,9149841795429001691176),(1135,102816485294234),(1136,136905372786872),(1137,869297544567799922),(1138,1117025214578606248),(1139,100617059377294),(1140,1035930179346415643),(1141,9076856557181527548018),(1142,4612194975767178207264),(1143,74355800919350063542624371),(1144,563013732679901276),(1145,9076640358562769608851),(1146,3481969),(1147,34760307036575883478515718),(1148,819754099772031030),(1149,8523395675534191083655),(1150,1116994424628682904),(1151,16174129257),(1152,381),(1153,8634076141075893010570),(1154,102816753819802),(1155,30225949692721201531666438),(1156,581888342461598770553766887558),(1157,792352958149339777467081490464),(1158,80273879416966),(1159,9076838540037326233735),(1160,9298028310144627318940),(1161,1058452027854938280),(1162,106115422830749),(1163,129206509420686),(1164,1085497266394464400),(1166,1139543212648317098),(1167,134705946730703),(1168,1139514622124294298),(1169,129205167054990),(1170,1139544862318485724),(1171,950359589014364275),(1172,999920077649698963),(1173,136901480063142),(1174,1085495065290580110),(1175,103915594293390),(1176,20771499908641220369817433575218618402),(1177,788221204657979531),(1178,11585073225236054728730),(1179,199018785882147),(1181,8892330556458223648903),(1182,139102986403949),(1183,562985691509047338),(1184,1085497268072161425),(1185,131955220938833),(1186,63228495937586),(1187,792357796324581029851909455904),(1188,98967590625448),(1189,67959316865511071794822338479277752352),(1190,14020088508102268911676),(1191,74357608916459112495104114),(1192,1112517216568729770),(1193,8634112159971199967296),(1194,139104798335133),(1195,1058452027854938272),(1196,76171477225183882438312050),(1197,12953493664),(1198,2535583484941518327436832332333088),(1199,8228072115122340020338),(1200,70730646877534465519370282),(1201,139104060407869),(1202,9039899997201130422428),(1203,13893066891),(1204,1121499123901980838),(1205,517946396499173398),(1206,129206576603334),(1207,136905708437673),(1208,122059885224090),(1209,128653330300961),(1210,37781330205426611501801486),(1211,8634076146573720010956),(1212,94015425626186),(1213,11806479192865420607517),(1214,353),(1215,13356005721448725102666),(1216,1121523314633932881),(1217,869298094524833945),(1218,10402136086),(1219,563012083009781840),(1220,1121530463808970936),(1221,16174096465),(1222,134702725243050),(1223,1288061931168702486),(1224,56831271429371022594806211699009929250),(1225,129207784300683),(1226,869294793908731937),(1227,12214255649),(1228,9003069580891253350514),(1229,100065758937102),(1230,12953518113),(1231,1657386792527921231),(1232,9297996782740225589302),(1234,563013732679901244),(1235,1445724207648178236),(1236,129206710821018),(1237,8523400165387373060246),(1238,9187347846251521835150),(1239,7600878292668978036758),(1240,1288072925882269703),(1241,1139532765072941213),(1242,157233854021658),(1243,76171182131349937167130738),(1244,1139547610426187890),(1245,96218408689799),(1246,123623216890462264229077006),(1247,999913480378728583),(1248,136905573720217),(1249,2015439),(1250,869297544165064857),(1251,139104932995265),(1252,16979820577),(1253,9076838540037728886919),(1254,69823694258446048620232819),(1255,9298280544712263278707),(1256,1139540462862344349),(1257,170428060852274),(1258,563012083009683516),(1259,1103484725191131290),(1260,136905574195431),(1261,8228076619823291138216),(1262,134702725243034),(1263,1058449279075868826),(1264,1117025214578606253),(1265,106115422896285),(1266,128106058186921),(1267,1504264404861575242),(1268,1288072926284955665),(1269,999910181373714586),(1270,8228076619823156764810),(1271,8892330559207405863110),(1272,1121523315976298665),(1273,1058444880223993998),(1274,1121498023584948377),(1275,16711999710),(1276,1121531013564825785),(1277,132505379938449),(1278,9731956871),(1279,9298240006267967611082),(1281,96218677207186),(1282,1666466560019808338),(1283,472921396684054568),(1284,15503966391),(1285,1288072926284922897),(1286,810744151738220686),(1287,8633639238579213729832),(1288,1139544862318485693),(1289,13577366650333239771215),(1290,11806479192865622130720),(1291,157240565817376),(1292,122059347435547),(1293,842273747042107549),(1294,851283145655648413),(1295,15772115086),(1296,842273747780214938),(1297,157240565096480),(1298,869296444452053046),(1299,8633913996644156039340),(1300,562985691509030944),(1301,1139540462862180509),(1302,1139543212648267957),(1303,98967590600871),(1304,67404514350054094482382998),(1305,1139539913106366621),(1306,129206509060238),(1307,13429734148749316948029),(1308,139104396075196),(1309,13892706439),(1310,75264709154589447095156904),(1311,1504253408134668358),(1312,8296332496021207130562548075782162),(1313,132506654998729),(1314,869298643206906003),(1315,106115489833105),(1316,132506923581645),(1317,9150670557824788324494),(1318,106115221397649),(1319,139104931954781),(1320,1630361895557636173),(1321,3874275651231253069858),(1324,1058466872805515403),(1325,1139516821147566234),(1326,7379544394185233825939),(1327,139100771729565),(1328,359),(1332,63475173277808086433841299),(1335,66496823744058005826723980),(1336,8634076138875594662035),(1338,8117432186925086769185),(1340,4611951758295341178902),(1342,8191286724913870004363),(1345,1058470169796796589),(1348,122060556288147),(1349,1053944579131539622),(1352,139104597278893),(1353,11409866894),(1354,136905372598473),(1356,188024206442515),(1359,9076843046387410395305),(1360,130307027779789),(1363,130304208887976),(1369,106114214789273),(1371,106115020071065),(1373,16644571169),(1374,3506241),(1375,7121294492848293650486),(1379,127005338452137),(1380,103366643761299),(1381,106114214731921),(1384,100617059385513),(1385,12212194965348715659298),(1386,941365585442832528),(1387,623992811276126011666770133146),(1388,98416425255046),(1390,1080994218401956011),(1391,1040432681274695830),(1392,788210208669253766),(1394,129207784562858),(1396,1585329197415661585),(1397,11437499272096421175334),(1398,29922832695026112912244742),(1399,74962477695182193261142151),(1404,9187586566722344992934),(1405,8892371099300633370793),(1407,13651113095330943262770),(1408,9335174029561348718773),(1411,9298240006267967332527),(1412,15772115115),(1413,12886081569),(1415,927843788289327131),(1416,1080966175620202523),(1418,1504264403250921486),(1423,837768498281513018),(1424,103366643802285),(1425,842269349062525062),(1427,129204361502859),(1428,864790096045736000),(1430,9076622340865188372615),(1431,113811198910599),(1432,1012721392766761445256486690830),(1433,102816283992218),(1434,999910180568653971),(1436,12619095225768245116946),(1437,1035941176878358592),(1439,101716571013289),(1440,869298093518225561),(1442,1139539913509036205),(1443,842269349196808334),(1444,824254950485975175),(1445,9076631350813624942742),(1447,101716571005070),(1450,8634112154473641828406),(1451,9335151511563211866284),(1452,1058470170803527855),(1453,9113745542284175786150),(1456,1058448729185837225),(1457,136902151053472),(1461,96218610016391),(1462,8670811983992216232071),(1463,788223404620783751),(1465,127005942538415),(1466,1004403884255731878),(1467,139104396083388),(1468,1085496717980590253),(1469,131955221004369),(1470,1103504516803125429),(1471,1585329197416046624),(1472,1053944579802652841),(1473,139100771664029),(1475,11745443855),(1476,1139547610761617589),(1477,136905372598441),(1478,136904768413865),(1479,1121528812594897041),(1480,999920077649698973),(1483,129206576603278),(1486,9335137998015013806255),(1487,136904701386921),(1488,1117024664621293736),(1489,869298093518168209),(1490,129207784521915),(1491,134704335896755),(1492,9187564043223428407462),(1494,11745411211),(1498,1135044011470176425),(1499,135255500980376),(1503,1121502422637977753),(1504,1103511113872875695),(1505,1080977172481056822),(1506,129204361732238),(1507,193138594659002634868287946758),(1508,13208386729564038815782),(1510,1058470170803470504),(1512,1135020365459718225),(1513,927827294809628700),(1515,2398346971950310670350),(1517,1121531563521581227),(1518,11745214503),(1519,11744370703),(1520,8892384588107134869543),(1522,1135033563760001095),(1525,846779546028269711),(1527,114363102445710),(1528,1058467972115931278),(1530,136351522848936),(1532,129204361732262),(1534,1504313883555913798),(1535,8228072115123816439946),(1540,1540287702913114167),(1541,124806650757288),(1545,1080990368231456839),(1548,15089733908563463725062),(1549,999920077112828061),(1552,1121496924475826326),(1553,2028436574841048498591740620718112),(1555,126456051843095),(1556,1115127105272572548936901141727482351823437830),(1557,11409670183),(1558,122059884806219),(1561,102816082641051),(1562,1058472370229600456),(1563,1058472918575866025),(1565,11437499272096421175318),(1566,55616380669045303061651592),(1568,1139513522210095258),(1569,1040455773703233671),(1570,1053941280395296874),(1571,8228072111824878903446),(1572,846779546028318867),(1574,1080977173152145472),(1577,8633913992245572591751),(1580,86447494099214436525146126),(1582,12215058455),(1584,1612416770911297606),(1585,1630433370859986986),(1586,102266795671575),(1588,170428060852262),(1590,106115490029721),(1592,1819518574713471015),(1595,826975986466621504798767800390),(1597,1504258905759932430),(1598,139104396075216),(1599,1067480117562171565),(1600,100949217097976257910005830),(1601,1139539910891790493),(1604,1837537374155546690),(1605,1824026575273435202),(1606,74355800923858063028699251),(1608,614092617278932527195276755086),(1610,76472675437226785036771473),(1611,102816082436235),(1614,1058467972988395667),(1617,113811198886023),(1618,113811735830663),(1620,14351864159359312551942),(1621,563012083009732650),(1623,4362567736),(1624,132506990518475),(1625,1396207697397170198),(1628,309515236398227098329787203618),(1629,1414234198319259698),(1631,14351864157160289263626),(1632,6715321992094548140166),(1633,139104395960509),(1635,1396207697464320050),(1638,68727262249052),(1639,12550750363),(1641,2028404386283927211470834052063238),(1643,68724845707293),(1644,112443752373284640605503538),(1646,9076883581533171556518),(1649,10552654625477481431072),(1653,4243016880121228558365),(1654,1067481767030939687),(1655,9335174029561348661427),(1656,7416419864085382987921),(1657,8523413698178970935465),(1661,1117025214511497389),(1662,1747451636437499921),(1663,15503540393),(1666,76169411027718040785748122),(1667,163425615864559321056148537350),(1669,130304678666394),(1671,1360014),(1672,319503),(1675,1121528813333184681),(1677,195614475623089175148057739279),(1678,1121531560635859113),(1680,891425031389584906180753129542),(1682,139104865722396),(1684,102816082665614),(1685,96218677125259),(1686,131953945608225),(1687,1139547609889153177),(1690,9298239962829606625341),(1692,1837523629790216221),(1696,9187500967539139477657),(1697,12886179873),(1698,113262583201825),(1699,309515236398227105477753634850),(1703,76472675473257231524511897),(1706,8634112156672665083962),(1709,1121528813333061785),(1711,1612345298024783910),(1713,16616688715104353277841031299877453839),(1714,1012665177679264895597375979554),(1715,810742502202245148),(1716,7859141725703172726934),(1717,1080962878159519856),(1718,927847086824210465),(1719,1135039612953886909),(1720,8855270421928506237040),(1724,1139532765609566362),(1725,102265050841121),(1726,1504258905692315662),(1727,1288061931168702478),(1730,10470162465),(1734,113261912113175),(1736,157234122432534),(1738,12886147105),(1740,16644489239),(1741,1288165845083881498),(1743,810742502202146832),(1744,1135039057962598493),(1745,1121502421430018193),(1749,106114483200145),(1751,1612345298024603689),(1752,8670987639219748421766),(1754,708131928420930238444770279434),(1755,139104395853997),(1758,1504264404861575182),(1759,126456722931745),(1762,9298240006267967348906),(1763,864771402066083873),(1764,842273747645841542),(1766,55616823408919120069157009),(1767,129758144512187),(1768,7707909915617228704051703931387933),(1769,13356005721448724906026),(1772,8892384600202501546150),(1773,702640712008826895),(1775,86446867004511309758128160),(1776,1134986279256711183),(1777,128655746220065),(1779,124807523049625),(1780,139104396075209),(1781,13892894855),(1782,12953550881),(1785,127005338247303),(1786,13893034119),(1788,1359887),(1789,1392782),(1790,1392655),(1791,1392806),(1794,1035927981598785704),(1795,126456052400296),(1796,7600846779572255015046),(1798,1504317184104259663),(1804,13892722831),(1807,71636972226331059042861204),(1808,896294946431492128),(1811,1121528814138876077),(1817,8633940996796946661425),(1818,842269349196734603),(1821,72844901917263208792785049),(1822,1040455772025577647),(1824,1139547609889472693),(1826,128108541165738),(1830,12685107355),(1831,1080949679992610849),(1834,12416532649),(1840,1139513521673158810),(1841,8855274888140710928435),(1842,15503646887),(1844,76473450488743995547205838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c2dd83f90a95 0x1f5447c8d5b0592 0x21bc147815b0f9a 0x17430485df11ea) (w 0x17ac2f088bf0066 0x1ffc1cc841c8823 0x1dec4cb87cb11f2 0xb242d5443d86ae)) (q (w 0x31ec03888d5042e 0x10f40ad847b1b7e 0x2742088609112e 0x56e01985eb08ea) (w 0x21bc0ad8d45051d 0x17ac23a809d0bbe 0x387c1ac409d8066 0x234c15080b909f6))) (q (q (w 0x16ec2c4818103b6 0x145c268890f095e 0x1124226858706da 0x77c4c9839d087e) (w 0x17843cc84891186 0xf8c63d883882b7 0x10463bb840a83bf 0x10f66c2804d19c5)) (q (w 0x12662f084990df5 0x2a411487430fd9 0x26d406b87c51842 0x177c43786071b22) (w 0x11d43ec8765161e 0x376a28bc43d1b0a 0x367a295cde108c6 0x152e6ad8d2f1b6e)))) (q (q (q (w 0x26d406b8c2107a5 0x4146c88d7f0452 0x1c7c38b8725007e 0xd5c5e983fb17a2) (w 0x5140848db48eef 0x117c3b3875f0eae 0x11f42958c5908c6 0x10f46c284750eee)) (q (w 0xd5c2ef886f0a2e 0x6ec305802e8a57 0x38404980910bea 0x282c1dd80ab0212) (w 0x1c54355807713d2 0x145c3b3875f0eae 0x16fc2ef861310de 0xd5c6c2847d0a56))) (q (q (w 0x1c5c3928906805f 0x27a407080db00f2 0xd5c0828d911afe 0x1a3403b89bc8123) (w 0x2443ed871f0efe 0x11f4017846106ae 0x177c43785171b0a 0x250c1fd854a805f)) (q (w 0x11d4295802f07e6 0xbe4be8517087a 0x1cd403b8d7f0e7d 0xbc6c284750e8a) (w 0x1360178713009a 0x1262048c1630b81 0x35fa0ddc2fb020a 0x1e9c30281cd1bfa))))) (q (q (q (q (w 0xeee17d81050792 0xae45c681c512d1 0xdce1ab8372838b 0x19cc564848112f1) (w 0x14e40388922887b 0x14ae2d388ea8a2f 0x1bea2a5c1510edd 0x178a2fac7f7096a)) (q (w 0x182e2d18091005e 0x189c309cb871afd 0x28bc37281db0cee 0xa7c15082710382) (w 0xcc05487f70536 0x20c4279848b0aee 0x1f8c06280c3017a 0x1fdc727876f022e))) (q (q (w 0x35fa05ec10f0152 0x8bc0f981b91ac6 0x1e9c2fa814d0c0a 0x1e541e4862f0e5e) (w 0x12d43b787e31046 0x30e1ab87f71c9e 0x3fc05380a9017a 0x34a05ec10f022e)) (q (w 0x152c05e87cf01fe 0x8c3e740bd821e 0x152c31783bb01c6 0x43c3f1876f017a) (w 0x7b205ec0ff022e 0xd0467e40c58422 0x24042d0414d86ae 0x1fdc2bb82fd0afa)))) (q (q (q (w 0x108c054824b09e6 0x8c442341c19092 0x7060e087e283db 0x20f214dc5890e05) (w 0x11641c884f709e2 0x1bf436b85a108ba 0x73423f85d10c12 0x25c31a8849053f)) (q (w 0x2f433982f50ac6 0x2c2c485770afa 0x108c0f685e1000e 0x13dc441883c89e7) (w 0x13cc24784590722 0x19cc2bb847f039a 0x1c2c48563012e 0x178421180bd0016))) (q (q (w 0xf5429c448f83da 0x1740e086cd0f9e 0x116422e88470c6a 0x2f40e688830722) (w 0x181423f848f1026 0x108c2f084bf0792 0x70641e81ed08ea 0x1d3c17e80910fed)) (q (w 0x204c3ad85a10e5a 0x13ce2e886fd08ea 0x7441b98dfd07bd 0x117c22c839109e2) (w 0x18d442484f308ba 0x2f44118795014e 0x11fc24787e31026 0xf2434e85770afa)))))) (q (q (q (q (q (w 0x20f423a86090dae 0x108c0f685e1097e 0x16820e0c8470382 0x1a046458ccd146e) (w 0xfd40db86cb0da2 0x211c31a884907b2 0x138424488351826 0x182437e86c50382)) (q (w 0x15dc23f857d0ba2 0x208c3ca80a7097e 0x11d440985e10846 0x1d3a0e0c35703da) (w 0x130441a841d0d82 0x180415082870326 0x204c3ca85e50b96 0x13ea1ecc35701c6))) (q (q (w 0x76c21f81370416 0x15a41ec447f91a6 0x8a40f684750bc2 0x1c0058ad90172) (w 0xf660e0824b0f9e 0x172c247c2a10b71 0x38c11485e107b2 0x7b40e0824b0f9e)) (q (w 0x38c2e541c1908e 0x8a4423848f07b3 0x2704423448f8bc2 0x123e24787cf0e9e) (w 0x95407a80371049 0x1cba07ac06702ba 0x2a43f184b51622 0x35c443681dc84ab)))) (q (q (q (w 0x3dc14682890576 0x2b6405c81c102ba 0x31ea144c0070016 0x20d41e4869d1286) (w 0x69c10b428d9026 0x194403b828d096b 0x8a412a82890e5a 0x20da144c0331026)) (q (w 0x204c588845508ba 0x87c65c428d8e5a 0xbf45eb84e30436 0x21243fb80e300ee) (w 0x52c1468d7902be 0x208c3ca872d01ee 0x1f3c40987e3017a 0x29e43b7428d86ae))) (q (q (w 0x29e2279c14b02ba 0x297427bc76f0a96 0x8a427980f3006e 0x1c0058ad90172) (w 0x212467888ac81e7 0x2f414680e301e6 0x1c0058ad90172 0x9a43e787e3018e)) (q (w 0x704128826704ae 0x123c079c74f0512 0x36bc0cb8cd28513 0x95c03882870292) (w 0x94410a80e313a6 0x1e5442385a50f9e 0x73424082291046 0xf2430287e3039e))))) (q (q (q (q (w 0x179430086090d8a 0xe4441a87a90066 0xd5c4d4883d08b6 0x31c40cb85fa851b) (w 0xd5c07189d3050e 0x70414685e289e7 0x211a146c0bd018e 0x13dc4128635871e)) (q (w 0x1f3c07184550fc6 0x2c0442344f79412 0x9a412884f71092 0x123c114828d1412) (w 0x2f414489a9090e 0x12f2134c1c1018e 0x67c10b83e713ca 0xa3621e88348513))) (q (q (w 0xa2641e83910512 0x1b142648b310da5 0x12041e486090c0a 0x152c0388193106a) (w 0x8541098ac70ede 0x6c414482e50632 0x1e54019842d1ad6 0x123c22d82470f9e)) (q (w 0x121c41e82690486 0x70406380bd1352 0x4ac0b3428986ae 0x2cfc043874f01ee) (w 0x10f66b58647042a 0xb9442389f10519 0x24a405c8d6b087a 0x20f4121845b0722)))) (q (q (q (w 0x123c12389a9090e 0x2c56c80bd0382 0x31c1348289000e 0x38141aa88468513) (w 0x91c144818503ae 0x211a144c03304d2 0xcc58385ad13ee 0x9a414489030382)) (q (w 0x2f400580c7091e 0x178c2cb8846851b 0x277c0f185d309f6 0x240c494828d0066) (w 0x2f4063800b0512 0x211a146c269091e 0x178417982ef17b6 0x1fda1aac28d017a))) (q (q (w 0x10f62a5815713c6 0x123e05e828d0e05 0x9fe337827f0875 0x21ec038843d0a71) (w 0x10642af827f1826 0x1a9c373839108b6 0xf242f388830c0a 0x1f3c4fb88350902)) (q (w 0x2c247883d018a 0xbcc0e683550382 0xdb221ec0bd051a 0x123e1cd84210c6a) (w 0x31600582470189 0x1372061cb110185 0x7742d082a10afa 0x35e442482fd195e))))))) (q (q (q (q (q (q (w 0x1c2e886fd0186 0x2f422e8475014e 0x1f8c05487f70382 0x69c1f3821689bb) (w 0x31426e80331c7a 0x121c23a845b08aa 0xf9e0e080bd1352 0x21ea26ec4bd1069)) (q (w 0x11d422b44438886 0x64c1c484dc89ef 0x157c14383ef0902 0x1a64373860106de) (w 0x11d407185e70bca 0x28d4243883d0832 0x25121c4c1c1017a 0x1f3c50488350902))) (q (q (w 0x20f420c84750712 0xdb40e080bd146a 0x1ea21c4c4210736 0x11d450488350f66) (w 0x70405e8a35107a 0x20d226ec0710722 0x123e0e687a9091e 0x1f3c11987e305e6)) (q (w 0x31c1c8838909ba 0x1c451a8487107a 0x110c22b81c1017a 0x137605e847500e2) (w 0x2f4221838909ed 0xbcc1c8848e8713 0x11d411987e308ae 0x121c41e8443018e)))) (q (q (q (w 0xe240e080bd146a 0xe3420483ee8887 0x1814337814506de 0x20041e4819305b6) (w 0x22d43758835042e 0xe2422187cf0152 0x11d40e08a35107a 0x30405e80c70842)) (q (w 0x3084423438989ba 0x110e06080c70e9e 0x1cb426e81550815 0x1f3c0718389010e) (w 0x278c2a543898886 0xe24019438d871a 0x28d4710896c8713 0x123e42e85e68887))) (q (q (w 0xa1c00b81570815 0x17dc65485e50c02 0x208c3ca82a50546 0x25ac1ab87e30fee) (w 0x26a441e81cf0466 0x123c16f82dd0fc6 0xbf40e0823301ae 0xe246bc88490fee)) (q (w 0x123e3f18475017a 0x704134826d04a1 0x324066874e84a3 0x9e4128848f0193) (w 0x322247c0bd0712 0x9e41288389017a 0x32413c80ec8193 0x260c5598a4481db))))) (q (q (q (q (w 0xa8407684dd82be 0x32406b896b091e 0x184a064c7e30382 0xf243118605039a) (w 0x2c443b787e30466 0xcc0e080c90a96 0x3241f387ce8193 0x10f442340c98712)) (q (w 0x11d41c489290cda 0x32405e82ef0382 0xe3c3d4883481db 0x15ec178836d039a) (w 0xa24121866d0856 0x26a4243883d01da 0xe444b889290382 0xe2423a80c908b6))) (q (q (w 0x2bfc41a40c9817a 0x179c42389f10dce 0x312441e8487095e 0xa342be803313be) (w 0xbbc05e81c10452 0xeac34640ed817a 0x1ec68d83a91832 0x19b429c89b508b2)) (q (w 0x1f3c48183551a5a 0x181401982110c7a 0x1e54053800b0792 0x3b416981c11046) (w 0xd5c05e80c91026 0x30f416488468513 0xd40c281870672 0xce605e8702851b)))) (q (q (q (w 0x62c18b83211a09 0x142c0f984ee86ab 0x282c0dc864b07ae 0x152c4a3897b0816) (w 0xc5418e87f70ede 0x21241aa8d6b04ae 0x3b44118795063e 0x1b5c30285d10cee)) (q (w 0x38c21d883d0c12 0x106419c80c50f9e 0x204c1e486a70512 0x85a0f9c0bd0192) (w 0xc7e0198071033e 0x1d3a1aac0e30816 0xe344f18325051a 0x304c0f983550a96))) (q (q (w 0x3143e780e30876 0x30420c80ed0672 0x3241e486a70512 0x37f420540c1817a) (w 0xb943e78d2d01c6 0x1c07680c11b92 0x11fc5e640c18016 0x1b9c2ad8481107a)) (q (w 0x4c441a85ad0bce 0xcc6238255095e 0x8a40e080bd0e9e 0x1c0058ad90172) (w 0x324134857d04da 0x32407980c104a2 0x120441e40bd8182 0xdc451f86cc818b)))))) (q (q (q (q (q (w 0x1904346819907ea 0x42403d85fb0bfa 0xf2434e862f0816 0x32ec1a540ed86ae) (w 0x13743fb40f38426 0x1dbc0da80ed02ae 0x7ce1508d91050e 0x17942e586050c02)) (q (w 0x208c3ca80a70792 0x8cc064874f1026 0x38c0e080c10fc6 0x364444d874284a3) (w 0x22d461081dc84ab 0x9443e780e70066 0x94605e80070e9e 0x211a134c5e1139d))) (q (q (w 0x2f400589ed0576 0x30ea05ec2510e9e 0x1f3c11980e303e6 0x17943028601017a) (w 0x1e54053874f0792 0x1f8c06488131046 0x18ba05ec1c10182 0xd5c00140c981ae)) (q (w 0x7061ab85fa8007 0x1e1a0f9c3570bf9 0xd5c355425186ae 0xa361ab86868513) (w 0x1a2a19cc35706bd 0xd5c326435586ae 0xe261ab868c86bf 0x29021c6c3570be1)))) (q (q (q (w 0xd5c318438f86ae 0xf5e1ab86f08757 0x1ed21f3c3571321 0xd5c0e9442b86ae) (w 0x10f61ab8c1883a7 0x322223fc3571915 0xd5c01f448f86ae 0x13761ab8cbe807f)) (q (w 0x34e227bc3571951 0xd5c683454b86ae 0x8ee1ab823a8be3 0x346a2fdc3571379) (w 0xd5c44045fd86ae 0x188e1ab8c288c27 0x33f2318c3571845 0xd5c5e3463586ae))) (q (q (w 0xc261ab83088c9b 0x7f2336c357119d 0xd5c1a041fd86ae 0x89e1ab82268683) (w 0x862339c3571a8d 0xd5c20e421986ae 0x1076591803286af 0x1aea1eac3d50289)) (q (w 0xbd41a246818112 0x1a2e0548abe8d0f 0x2fc2346c5a315f1 0x143c37f46ab88ea) (w 0x1b2e28788a68d83 0x138a375c5a31479 0x143c45f44e382aa 0x1bfe2d3894e8de3))))) (q (q (q (q (w 0x1e9a38acc531515 0x1f943e04777820a 0x24cc43d47878fae 0x2242f98a7d096e) (w 0x270c23a83a3000a 0x1f54301871c8113 0x1f3c3e687c10f7e 0x1f3c574871c8747)) (q (w 0x2ee20c80ba896f 0x14e41f986270e1d 0x22401944438886 0x11d464e8db08113) (w 0x2a24044817b0112 0x3d436f470f88ea 0x2ffc07380b90496 0x345c050889d13da))) (q (q (w 0x20641fc8bd11092 0x1e6615d803310e6 0x225c3668a3f0511 0x1e643aa47b58c12) (w 0x20bc1dd87750f6a 0xb4c40c80a90ffa 0x1ffe15d8b728f33 0x2f943cc48018066)) (q (w 0x5d41b2859c8f33 0x21cc2f0896911e6 0x1e621b2c0330576 0x2dcc05487fd02ae) (w 0xcc15d83650fd2 0x7c411985aa8f33 0x34443118217050e 0x1ff404f82a1054a)))) (q (q (q (w 0x1fa43d0882f0122 0x102c03d807900e2 0x177c32e87d501c6 0x38c2058de10eaa) (w 0x16ae23a88190faa 0x1ccc3aa80910ff9 0x16ac402c15502ae 0x356c70245ab8066)) (q (w 0x20fe58381e3102b 0x23dc0c983930bad 0x1b54038807900f6 0x102c34c84810cde) (w 0x16b441f88430bce 0x18b43998091013a 0x1e84417883b17ca 0x1f540718819100a))) (q (q (w 0x16e425789d68baf 0x34a46fe87a313ea 0x18bc20580ff00e2 0x201407182390bc2) (w 0x175c3ea80330eaa 0x11d42d580330eaa 0x12bc3cc8754895f 0x74a257c84f08ea)) (q (w 0x69c5d445ab83f2 0x1e665308bc88baf 0x18b23d1c1e10065 0x28fc1c4480581c6) (w 0x213243ec38f107f 0x1c1437081bf05ee 0x10162e884050f36 0x141426383550da1)))))))) (q (q (q (q (q (q (q (w 0x6fe2a38545037e 0x2a4a263cb6b0065 0x23a40a24547839a 0x1d921efc3df06e2) (w 0xf7e1ef87d91afe 0x17f61b88a990bf9 0x2206397827d0c5d 0x21a2448c38d0bed)) (q (w 0x1f5a434c419104a 0x55c3fe489b82ae 0x19c1998138914f 0x22fe6058bcc8273) (w 0x7f618881fd0e09 0x19ba461c3f50d99 0xdc43a848cf8326 0x23ae73187ce8ea3))) (q (q (w 0x331a267c4cf15bd 0x7341a682130542 0x19c449a82e305ea 0x1ba171c2330cb6) (w 0xa72037c33108e2 0x1b3247ac5e11696 0x1a741fa83db075e 0x71429643af8792)) (q (w 0x241e68882868a5b 0x243e2ef865d0466 0x6a450e8beb1005 0x4e40074803833e) (w 0x5446b34139819a 0x197465982129237 0x1cbc2ef80330276 0x2a44cb8d7b0466)))) (q (q (q (w 0xe7e1cf89ea8277 0x5e60bd81790d7d 0x25aa35fc40907d9 0x1982499c7e5067e) (w 0x65c3264939836a 0x253e3358032928b 0xcac1938acb1889 0x52c1a5496d9bc6)) (q (w 0x31121a5cde312da 0x2e8c1a582bd1b56 0xaf63a68de312da 0x25cc15e81550e55) (w 0x2d8c13a8c44857b 0x210213ac34f0b72 0x7040ea434b8b46 0x1814171803283ab))) (q (q (w 0x1f343f082bd136a 0x271c298496d8152 0x34410583cd0af6 0x4cc09a85db0bb2) (w 0x1db40af832f1a9e 0x1f844b680ff020a 0xa1c181893881a3 0x2174300893505fe)) (q (w 0x364467586290c56 0x344237876d020a 0xcec15e881f0f22 0x1f343f0823301c6) (w 0x144c19c40d18152 0xaa43308663060a 0xc0e13185a085ff 0x6d417fc2ff04be))))) (q (q (q (q (w 0x180461d8287079b 0x8cc314862b1172 0x15ee048872a8a27 0x225423e814d829a) (w 0xbfc0da82870cb6 0xcec28989011082 0x1f8411980d11086 0xaf405487cd01c6)) (q (w 0x2102331c791103e 0x196c44a847d029a 0x1e44289866313a6 0x210c19d82bd103e) (w 0x38c3f0823301a2 0x15ea0a6c0a90f9a 0x207c3c8835f0682 0x2a43e680e3057a))) (q (q (w 0x196c30285139082 0x1f343f0823313a6 0x210c0a6845f0152 0x10ac171465b81a2) (w 0x180414380170066 0xe24289862b0c0a 0x1f84119881f0f22 0x117c05487cd01c6)) (q (w 0xb8e0688843029a 0xd2c42083c704e9 0x2a43e681971066 0xc042ff427582be) (w 0x9d42158935060a 0x180414381b5091e 0x14e4314862b10ba 0x53432d82a105c6)))) (q (q (q (w 0x344421803f0eda 0x207c3c887e10466 0x2a43e680e3057a 0xfc5df8840807f) (w 0x98412f812081a3 0x22c414381b50552 0x1804314861f01c6 0x1caa0a6c9b50c56)) (q (w 0xbd402f834f02c6 0x7cc0658121023e 0x199c0a68235045a 0x187c19d87910c32) (w 0x2a43e689b50c52 0x1caa02fc841058e 0x2c8a08fc401070a 0xbbc17686f9022e))) (q (q (w 0x2304065812105ea 0x4c0008229045a 0x199430b805f029a 0x47c1aa83390712) (w 0x118c420870d058e 0x18a430f80d10eda 0xcec15e881f136a 0x210c05487cd01c6)) (q (w 0x1882000c03f024e 0x65c0928c690c02 0x17fc419872b00c2 0x6c411c83850552) (w 0x32c17a8315188a 0x8a411688c105de 0x1f3419d881f0f22 0x1db433386190152)))))) (q (q (q (q (q (w 0xa1a02fc841177e 0x194c29c8061802e 0xc0a068c0e30c4e 0xa1c0da82a90626) (w 0x15ea090c0e313a6 0xd54090414d80ea 0x11f4315811f0c02 0x1bf40a686b10a72)) (q (w 0x40421e805f01a2 0x1e444208bbf0eda 0x1f3419d82bd103e 0xfc09388430152) (w 0x17e333800101fe 0x17c068c2c71081 0x4941de858e80bf 0x8b417780cb05ea))) (q (q (w 0x185432f81210452 0x14e40a6838d0382 0x21bc312865d1172 0x47c23e86b90d66) (w 0x1db408181010712 0x17c0688841177e 0xcec15e881f0f22 0x49c42180a90f9a)) (q (w 0x17e00080ff007e 0x1db40af83191125 0x3fc02f845d08c6 0xfc09388430002) (w 0xf1c62240018152 0x4cc067815f1682 0x1174231876d02be 0x17e5598c44807f)))) (q (q (q (w 0x57c01f832b064e 0xaf44c284630eda 0xfe05487cd01c6 0xac40af88a100bd) (w 0x117401f88430002 0x4414884080bf 0x32e01f884308ba 0xe1401782311081)) (q (w 0x17c00080cb0586 0xfe01f8843024e 0x1cac27189c31021 0xfc420850f0122) (w 0x2a43e680e30002 0xfe03d842a8003 0x19740388bdd050d 0x1d3202fc5df0816))) (q (q (w 0x6433740018002 0xdd40db4019802e 0x1a1440c82f50652 0x73430d8b8305e2) (w 0x47430e85f10216 0x1f6407f87891016 0x1b0c36a85d10dfa 0x157c05984190bca)) (q (w 0x32e2f386e70902 0x248459f85b9102d 0x11742f0858f1032 0xe44273845908b6) (w 0xbc417a85d10dfa 0x2a46b640d1839a 0x13cc07087c50816 0x13ac0fc81d30032))))) (q (q (q (q (w 0x3fc3ec878901a2 0x177c32e86d50066 0x15f42af80b30832 0x12042f386e70ab6) (w 0xa3434840b38196 0x149c44183b1072e 0x2ce240880b0166 0x11e02380491105)) (q (w 0x35b40cb80a91329 0xdd42fd84ad0e8a 0x1a4434a80030032 0x18741d8811d072e) (w 0xbcc0e685271106 0x11c05982290162 0xf242f286050d86 0x1f6407f87890902))) (q (q (w 0x16d42ca85ae8167 0x8cc14340cb8bc2 0x14dc23a8b7a81a3 0x117438886cc8207) (w 0x22846ca410b8206 0x6841ed411f8296 0x37f2090c71b0722 0x11cc1d785db15ba)) (q (w 0x1d1c39a82890666 0x10dc1c741258a6e 0x8640a1413381b6 0x4942a581330bf6) (w 0x1b34302869d0242 0x47c23a87450792 0x1cdc3a381030216 0x117436641038eaa)))) (q (q (q (w 0xfec2c285ed1b2a 0xdfc2c88b8f0e26 0x27e400f410b8ea6 0x14a439e810b0bb6) (w 0x1d4c081874f065a 0x368c6ca41038eaa 0x3644143873501da 0x221c302865d0836)) (q (w 0x1cdc3a383c90bbe 0x42e39f82330362 0x1b341f98b8b16f5 0x42c0938d950ea6) (w 0x14b439e84e30e26 0x2eda085c7450ea6 0x23340198071169e 0xdb208fc5e10816))) (q (q (w 0x17842908b611a3a 0x42c23c811e8243 0x1ce4296847518ba 0x15f42c285930206) (w 0x1ce2081c7550ea6 0x17844b78e411522 0x13545bd86cc8217 0x16d438884750f92)) (q (w 0x40c085845d0bc2 0x1b6a081c7530eaa 0xca085c5e1120a 0x10b40194125968e) (w 0x42401f8250829b 0xbf41758499091e 0x1d1c2f080a90e82 0x19dc1e486050e6e))))))) (q (q (q (q (q (q (w 0x3b20e9c5d10dfa 0x30ec1438107036a 0x1cf462e8233136a 0x181439b874703a6) (w 0x74e2ef865d0792 0x17841578b7d0b71 0xae426d896883f3 0x8b62f084d30dea)) (q (w 0x1d3436883711a41 0x260443083550e96 0x2dfc1f98b7b07ea 0xf2444a87470d9a) (w 0x8b439c85e50d86 0x74c39f81f90b7e 0x1d4c08184750e8a 0x1cd43d68a1a84a3))) (q (q (w 0x8b439c825108c6 0x74c39f85bf03f2 0x1d4c08184750e8a 0x10f41fa838883f3) (w 0x1ce2116c7350d6a 0x2d1c116810b023e 0x3fc038807b0066 0x1cf462e89b50a72)) (q (w 0x18140e9873f03f2 0x1cdc3a387530792 0x40c2df84750e8a 0x2ce2085c75304ee) (w 0xd7c1b981330d42 0xbac22f848f08ee 0x19dc37e8109020e 0x174424c869d0d4e)))) (q (q (q (w 0x2a43a082fd0792 0x40c39b87470bc2 0x42c13b84750e8a 0xe220e9c73f0ea6) (w 0x1ec215848f1186 0x31740fcc62f0816 0x1cdc3a3873f03a6 0x9dc23a87450206)) (q (w 0x7f439a41d38ea6 0x92459980ff022a 0x8b40e28738845b 0x1d1c05486490e82) (w 0x1d4c13b81030e6e 0x16e20e2c1d30216 0x1c9c28a844b120a 0x26dc2f7422d8bc2))) (q (q (w 0x2dec4c380330e9a 0x138c3898b8f0e9e 0x11d43a281030b7e 0x31740e9810b0ea6) (w 0x21140194251838a 0x9d608a832104c3 0x16e4261858704a1 0x118c2f082cb060e)) (q (w 0x8b439c82750e6a 0x1d4c08581d3038a 0x8b439c814d0206 0x47c3a9810b03a6) (w 0x1d4c13b81c518ba 0x42e487840a8207 0x390406e84411209 0xa8437d40dd8bc2))))) (q (q (q (q (w 0x3fc0388124823f 0x1c1c26887c8824b 0x49420541c584de 0x27742dc41258c5e) (w 0x3fc0e9c5e1120a 0x946114853e845b 0x196213acb9d0065 0x41c4a242778912)) (q (w 0xc8442242898212 0x11c0a2428d8952 0xabe406836c8553 0xa12158c41f0d95) (w 0x276a165c35b0326 0x248a171c9690336 0x56a181cb5907d2 0x112436584bf055e))) (q (q (w 0x1fac2448bcd073a 0x2a42f7415b8bc2 0xc1e0d3835a855f 0x35c4d584cf0261) (w 0x4c60818033060e 0xbbc10c8687109d 0x90c3b9838d1882 0x6a40ba8803014e)) (q (w 0x1040138217141a 0x2d1c3ce882b00f6 0x1dca013c0ff00e2 0x28bc0ba82190cea) (w 0x32445778b7f033e 0x19ac2438027108e 0x243c3f38517168e 0x1784415879d0ff6)))) (q (q (q (w 0x174437e86b10cee 0x3fc29c807101c6 0x177c09887d3136a 0xcc23a83c90c0a) (w 0x177a013c475102e 0x27ca098c4750262 0x8664ec88e104e2 0x40c69781a11419)) (q (w 0xfdc1af427180e2 0x1dec3df87cf09ee 0x13a411343078f8e 0x5c4119823511d6) (w 0xc1c10b8193050e 0x1b8450680cb0986 0x19741e486050ba2 0x1ec038862f0bbe))) (q (q (w 0x9c40d084af0816 0x8e420580710432 0x70432041a18206 0xc4e00b81998332) (w 0x41c61d8287054a 0x1e243e287d90466 0x177c32e84a10342 0x686317840b0082)) (q (w 0x10ac193c48f095d 0x1f5c5bf807b04e2 0x1fdc3c187ef0fda 0x174435882190342) (w 0x1c431781030472 0x178425c41a18816 0x1d7422e8c948433 0xf4c3e783bb16fe)))))) (q (q (q (q (q (w 0x174435881030f7e 0x9c631780ff0816 0x8cc11a87db1121 0xa1c15182a502e2) (w 0x85c0c9827118d2 0x40c6978a0d03e2 0x10403885df0cba 0x9c6205807b0c5e)) (q (w 0x8cc4758a130fc1 0x130c0c98307050e 0x12bc1348709042e 0x174437085e104e2) (w 0x40c11c85df0cba 0x121c10c80710c5e 0x9a6205807b0342 0xa1c0df81b301d9))) (q (q (w 0x1fdc11981071876 0x31343fa87c10fae 0x128413487830fde 0x177c32e85d10dc2) (w 0x68424382190c5e 0x1f64119805e8343 0x28320d0c1a10f8a 0x6840dfc1d3168e)) (q (w 0x18bc20580ff00e2 0x35020d0c1030472 0x8e447082191c4e 0x32045bf41d38206) (w 0x13840e987cf07f2 0x2dfa0e9c7c50f8e 0x8643e783f910fa 0x1dec3e281d3090e)))) (q (q (q (w 0x10dc07180db0f8e 0x1a742e886b10342 0x9c09880330792 0xcf425d402788ea) (w 0x5d20d0cc3b0263 0x27340cf81a90d12 0x74e44d81150cd6 0x8a10ccabb004d)) (q (w 0x164c257426982ae 0x8e42dc82ff1652 0x1e0c08185e108f2 0x6d443682a10fde) (w 0x8cc61d82870326 0x19742e886fd0bc2 0x74c0ab80e30bbe 0x265c10c803302ae))) (q (q (w 0x9c6a18b0b04d2 0x74e6858856804f 0x2c7a013c475004d 0x40c2f08c8d056e) (w 0x21c20cdcb1f0336 0x6945188b49011a 0x40c5ff819b03c6 0x201438f419b9326)) (q (w 0x226210cc7df0f7e 0x2d6422689230ca2 0x8643ec426983c6 0x16b40cd85ad04d2) (w 0x27cc0738c468337 0x2340818bff15c2 0x264c08185e111de 0x181429c87d28433))))) (q (q (q (q (w 0x9c61f182698792 0x33ec0cd82d30432 0x86601980270b5a 0x205c1e4869d03bd) (w 0x77e01382191286 0x381405f82cd1b99 0x69431e8ad71212 0x248c4648c330106)) (q (w 0x264c08181e3173a 0x137c46a421999f6 0x264c166c10317fe 0x34607180d085ff) (w 0x197410b81930fa6 0xcc13485df00e2 0x86417f83078fce 0x9c2d681df19f6))) (q (q (w 0x2db446b41df8066 0x2d640d28a31089a 0x8664c981031506 0xfe41b88a3f07cd) (w 0x211c41c832996fe 0xf24353869d1012 0x1ac440b85e50d86 0x9c0ef832b8ba2)) (q (w 0x2de417f41df89c2 0x16e426a879e85ff 0x193c39443398d3e 0xf4c6be434b8f96) (w 0x1c94076434f8e3a 0x38c068862d032a 0x1b0c404834b069e 0x41c302869d0cba)))) (q (q (q (w 0x22f41e485df0bca 0x309c487853886b7 0xdce1e486050f96 0x381c46a89f50671) (w 0x40c01985e11ab6 0x2de452482ff0673 0x9c2d6803303be 0x201c5a286de871f)) (q (w 0xaec5ff89ed0f02 0xe762d681030bc2 0x88c1478e4107f9 0x1fb4391881308ba) (w 0x66c4a1835b0d9a 0xe3c1ce83c90c0a 0x9c2d6899303be 0x31da0cdc1030066))) (q (q (w 0x279c1b88b7f07f2 0x1f8c3ef87d90fb6 0x274c0988630877b 0x1fdc41188eb0f9e) (w 0x1ac41b988090652 0xf24353869d0ba2 0x177c32e85e710ba 0xf9e01385e50d86)) (q (w 0x26d429c828901a1 0xf9c40787890f8a 0x13840cd808f077a 0x1a7430285d10d62) (w 0xe742ef865d0792 0x16b44c981df071e 0xe742f78033004e 0x16b4019899303be))))))))) (q (q (q (q (q (q (q (q (w 0x1b7a047c027071e 0x6ac31e86830242 0x2d64583844d087e 0x77c1c7808f1506) (w 0x9c2d680330bc2 0x178415b8780811f 0x76c0c841218206 0x2f341f48a0c8323)) (q (w 0x40c5ff83030242 0x11d4047419b874a 0xf8c6be8730811f 0x40c1668ce30142) (w 0x77e46788f48357 0xf2434e86050355 0x9c0198839102e 0x1dc03284848357))) (q (q (w 0x1dac050872907f6 0x203c3ef86af0376 0xf2434e81030fe6 0x16ec630892a80cb) (w 0x1b0c08182bb0bc2 0x28144e040778bca 0x1204144c1030866 0x19403b83711022)) (q (w 0x6ac15d89db047e 0xcc09085e111de 0x23c2f386e70206 0x9c41c41ab804e) (w 0x31ec4c584aa859b 0xb3440b830386e2 0x8140c9821500e2 0xf2434e89e111b6)))) (q (q (q (w 0x6ac01385e50d86 0x11743ad42cd8066 0x3d40348729026e 0x21e43b589ed019a) (w 0x1940dd800b01ce 0x23bc3f9880f0fbe 0xcc0c580270bc2 0xb3408182bb003e)) (q (w 0x130c496401f8356 0xdc418184ab00e2 0x1204144866e80d3 0x64c00f80691022) (w 0x62c16682bb191a 0x40c01985e10356 0x179c37383c90d3a 0x7e04785e50d86))) (q (q (w 0xdc42538be10cdd 0x7e23a801e81eb 0x1b3c0f081190039 0x16740bb898c826f) (w 0xaec14589c105c6 0x28c407380e9026e 0x278209bc1030066 0x2c84191820906ca)) (q (w 0x7c01981370206 0xdcc3ef401f804e 0x78600f83068357 0x7846ad81af042d) (w 0x7c01381030066 0x16ea029c053000a 0x3416080cf0392 0x3c42f081e11ab6))))) (q (q (q (q (w 0x134002801f0016 0x40c01980531a56 0x2e0d78e08800b 0x40c019881503c1) (w 0x140f7801f004e 0x1e644084005811e 0xf2434e8069001b 0x102a029c5e50d86)) (q (w 0x85c0388c7b1b1a 0x1a740d580530326 0xfcc2a684c30792 0x61470382050a9e) (w 0x9c0478033000a 0x42a002c475003e 0x2f74337405381c6 0x14440b884106e2))) (q (q (w 0x26d2028c0331072 0x7263e5881d045a 0x102c07f8071037d 0x6fe1e486050286) (w 0x129c06e84c30195 0x10dc0718b5511f2 0x7242f286c3037e 0x40c01980511ab6)) (q (w 0x23c01383c90c0a 0xcc1e08005003e 0x11d40138005003e 0x16cc1c38326800b) (w 0x2dfc1fc840504ae 0x20d43ef881d1072 0x1fcc40d878d101e 0x23da00fc5d10d62)))) (q (q (q (w 0xdc403d8699147e 0x205c3ce882b16fe 0x1a742e886b1108e 0x102c31780410792) (w 0x361b8800c80a3 0x149403b81930986 0x283415680511256 0x40c019840b00e2)) (q (w 0x21040ef8bf48197 0xaec03b89da81bb 0x32c06b843701ba 0x9c0478005003e) (w 0x7e08180330242 0x130c199893d133d 0x149422e876b100e 0x20e45bf83bb0576))) (q (q (w 0x1fcc40788350fbe 0x174437086b10206 0x20fc5bf40778316 0x20ac1fc84370266) (w 0x211c02888170f3a 0xf2434e85d10d62 0x64c00684aa80a3 0xaec2928c8d0986)) (q (w 0x40c2f0807700a2 0x9c00285e50d86 0x3600f818b011e 0xfe409281330cd9) (w 0x206c3c6880f0ed6 0xf2434e85d10d62 0x149421b8c60803f 0x14415d81bf12d2)))))) (q (q (q (q (q (w 0x179436181030066 0x6140eb8a1b003e 0xcc0068211026e 0x3623a8027000a) (w 0xa642db826d1919 0x14c3e7401f8576 0x124c1af40778fc6 0x120403d84a7071a)) (q (w 0x28fc54c839518f6 0xdc44f383f90652 0x342065c80916fe 0x1f143ec85391a22) (w 0x1ac40d580770196 0x1a9c34e86050ba2 0x1b0c2ef865d0792 0x3401380050bca))) (q (q (w 0x23340d6407788ea 0x17846138839037e 0xe3436440dd8206 0x6dc0cb8079024b) (w 0x1f3c240866f0a72 0x32c54c883d1046 0x1ac401980dd06e2 0x1a9c34e86050ba2)) (q (w 0x1b0c40480770792 0x3404780050bca 0x2cc4da4005804e 0x1440788110f8a) (w 0x23c01383c90c0a 0x1603b82d3001a 0x14e40df8071059d 0x181408185e101c6)))) (q (q (q (w 0x11d4002400d8792 0x4845fe8bcc800b 0x8645ff83710312 0x2c2c6a2899305fe) (w 0x16b408180331b7e 0x66a03bc005004e 0x16b401980770322 0x7c55d4077804e)) (q (w 0x19bc0c981030bc2 0x378c0138dbf06e2 0xadc5ba401f800a 0x55c51081d31652) (w 0x130c0c9801f022a 0x12041b884a70cde 0x36fc6a18b0b1a8a 0x378c01381030066))) (q (q (w 0x1b0c23a8077000a 0x7e1e485e50d3a 0x2de452483391575 0x9c00f85ad0066) (w 0x4f443f4077800a 0x23c5ac889a811f 0xe4463d84ff039a 0x1dc0c489e707f2)) (q (w 0x265c2d680331a8a 0x36fc1e4869d003e 0x1de23a8005004e 0x23e10b8e0d0aa1) (w 0xe5447b827f0abd 0x23c0c489e70726 0x64c0cb84930986 0x20241b8866f094e))))) (q (q (q (q (w 0x1a7400f89970066 0x179c37383c90d4e 0x36fc24085e50d86 0x1403b8de3004e) (w 0x7c23a8d44803f 0x23fc3cc4005800a 0x7e0e681930a4e 0x19dc51481311429)) (q (w 0x9e2f3885d0ba2 0x1dcc3e98ceb0fcd 0x58c04883530542 0x140548103005e) (w 0x2451784c080ef 0x57c6f38ab3011f 0x40c2f08ab7078e 0x1dc61b89128167))) (q (q (w 0x37600284750166 0x252090c1d90205 0x2444ad88d5078e 0x3740a58ab30242) (w 0x218a06ec0050206 0x2a4460831703ae 0xc546364121800a 0x23a09bc0050206)) (q (w 0x4dc679808f8bc2 0x11d405980770242 0x37606e8005090e 0x235405982030275) (w 0xbd44e2895b08ea 0x3740a58ded1566 0x37601980050206 0x80c47282c70699)))) (q (q (q (w 0x2a470388d5154e 0x58c4ad81030066 0x235209dc1031596 0x1da403b41919566) (w 0x1de0818033000a 0x66e703820311a9 0x52c559835112b6 0x6ae08180330152)) (q (w 0x4ec71d885104e1 0xcc09080a90bc2 0x6ac03b84750206 0x2fd209dc00501ba) (w 0x2a409088f9001a 0x6ac03b8033026e 0x1d72090c00501ba 0x9c466b800d021a))) (q (q (w 0x48416183851286 0x49c23a84af0276 0x40c01981ab00ee 0x1606e80050152) (w 0x69c15682410531 0x1de00281030bc2 0x28aa06ec4df0205 0x1974165412198fe)) (q (w 0x15d44cc87f8826f 0x4ee00288c50662 0x1445589b908e1 0x6fe17e895c835b) (w 0x1f442ba85730bb1 0xa3443a41c9800a 0x5da0e9c005030e 0x1124211873b1886))))))) (q (q (q (q (q (q (w 0x14244801b1326 0xeec3b9401b8066 0x141078d430fce 0x1408185eb03b3) (w 0xb4412588b483bf 0x289c5d688a50302 0x69c0028b731376 0x14a42c586a883c3)) (q (w 0x302c04741ef800a 0x140f78792811f 0x71600281c483df 0x1d743e682b30f9d) (w 0x188a102c7c50f7e 0x1ec0b8823b0ece 0x2c3c588828709d2 0x14e44da80411a22))) (q (q (w 0x181423a800501c6 0xa942ef865d0792 0x12bc1ac82050546 0x56c3ff81ef038a) (w 0x77c04781f103b2 0x40c01784750066 0x5c6002820f1a86 0x67c5b586ff1515)) (q (w 0x11d40198005030a 0x5c6081802f02e2 0xcc03b847504e1 0x222c0c141c59616) (w 0x28426688250e2a 0x33c0c581c502ba 0x14081803302e2 0x269422f83d6819f)))) (q (q (q (w 0x205c3f382d716fe 0x64c07189b5050e 0x1442388411516 0x18143e984af0066) (w 0x177c32e83c9112a 0x33c09d8abb08ea 0x1dc12b818b0036 0x40c2f581710066)) (q (w 0x8ac2cf401b800a 0x2d1427d844d087e 0x76c2b087b911a6 0xcc0028489179a) (w 0x1cc203bc475011e 0x3fc067c7e712ea 0x2cb4114857108b2 0x11b456a84af011a))) (q (q (w 0x153c66e83b7175a 0x158401180051232 0x1c42f08c7f08ea 0x40c01981a7042e) (w 0xcc23781208277 0x210430187308243 0x48425787e7108e 0x784585813b1286)) (q (w 0x11d404780330046 0x8e0b8801b00ee 0x4d2090c07104d1 0x40c0ae81391406) (w 0x48209cc5db154e 0x82c10a81391616 0x11bc19985db154e 0xfcc52141218066))))) (q (q (q (q (w 0x4e622e882508fa 0x60409dc10f14dd 0x19c0508df30272 0xf24138889502ba) (w 0x40c019817108ea 0x371c412813a8307 0xc403380a1099a 0xcc0c1814b1616)) (q (w 0x1fea09dc1710206 0x4ec3e988470506 0x23c0118121095e 0x5c400d807708ea) (w 0x1de40081028047 0x116422e858d0271 0x15f42b3808d00aa 0x236c4ec8a030352))) (q (q (w 0x153421a86510a02 0x178425c84cb125a 0x17425784750066 0x38ca090c1ad000a) (w 0xa8c43283d7134a 0x38c09b81b9067a 0x117c2ef803307fa 0x17423a89430d9a)) (q (w 0x1c8209bc4af000a 0x181409b87ed0c9e 0x4844a183c90746 0xcc0ad805d03e2) (w 0x5c40028077035a 0x8c23a801b011e 0x1f340df87ce8243 0x1f043e3877b0f7e)))) (q (q (q (w 0x11f401b80a4826f 0x2960ae845d104a 0x3fc038892f0269 0x4dc05289b50a72) (w 0x7bc1e48605112a 0x174090815d00ce 0x12bc081803302b6 0x5c40028077035a)) (q (w 0x8c23a801b011e 0x11d400282768037 0x6145458033033e 0x6e00d8033033e) (w 0x1d8c4398b2702f5 0x142f082ad047e 0x12fa011c1030066 0x302c36f88bf0892))) (q (q (w 0xf7a033c0050bc2 0x242c33b86270d2e 0x176c4f682070542 0x5ec1c8843f0496) (w 0x2c9c27e80710106 0x76c5a28523178a 0x350c107802300ce 0x40c0198005005e)) (q (w 0x19a011c01b08ea 0x8c23788c51466 0x282c3984023800a 0x1de1e48605102e) (w 0x8e01980dd0045 0x40c0198b2717fd 0x92c08f89ec814b 0x2f14593808302f2)))))) (q (q (q (q (q (w 0x83c18680a500ce 0x40c019802f1a86 0x47e2f080050046 0x35c585847500ed) (w 0x486002810312be 0x10dc40b83e307b9 0x250c1e480770d3a 0x4840338cfb026b)) (q (w 0x48600d84751616 0x92c073810f14d1 0x2c9c01881790846 0x4840ae80a500ce) (w 0x8c0818033023e 0xcc06e85e1000a 0x38c1cc87c48047 0x1e741ab88388063))) (q (q (w 0x29623a8817000a 0x6c23a80050062 0x832011cabb0046 0x1c5c1ab40dd800a) (w 0x47e00284850e52 0x1c42f58d5b13e5 0x1411e840b1026 0x1c8c23a81030066)) (q (w 0x12bc23a811f0fb2 0x37608182bb01ba 0x3743f684850e41 0x376011801b08ea) (w 0x27b208fc0050c91 0x1459381810496 0x19a090c10310e6 0xcc08f81210826)))) (q (q (q (w 0x264a08fc1030576 0x92c0ba89c10ad2 0x142f08c21053a 0x40c01982bb10e6) (w 0x48406b80dc8243 0x376011811f1616 0x8c08fc09d0205 0x8e00280dd0036)) (q (w 0x1e7441c8357102d 0x48600d883881bb 0x289c4728ced00d1 0x6fc0dd87b480d3) (w 0x20ac3fd884107f2 0xdc440487e7108e 0x1794361812100d2 0x144af83c90d3a))) (q (q (w 0x8c05280d7188e 0x205c08180330036 0x372034cabb08ea 0x11d400280a59b32) (w 0x1a655d80690036 0x1fc47388b31419 0x6fc10684ae80ff 0x1f7c4198065106a)) (q (w 0x20c423a881b0fe6 0x1400d80230916 0xcc03482bb10e6 0x130c29240658206) (w 0x35c14e81930956 0x2024032837106ae 0x1408182bb0bc2 0x1a400d85e50d86))))) (q (q (q (q (w 0x83419386cc80cb 0xd0403a842b0c6a 0x1814002840b0c5e 0x98c2cd41218792) (w 0x87c15384c909ca 0x285417e81bf127e 0x1b4410684af1452 0x70411481930cca)) (q (w 0x36c0708c21053a 0x1fc391812101ae 0x1f64408878b007a 0x1fb44058789101e) (w 0x19fc37e86c300ca 0x17842ef85d10bca 0x20c43b8827908ea 0x1400d80230916))) (q (q (w 0xcc03482bb10e6 0x1408f403d8206 0x1a400d803d00cb 0x47e0718356807b) (w 0x20c4439807f09e9 0x142f082bb0ee2 0x1ee203fc1030066 0x17400285850392)) (q (w 0x1a401e8b0b00fe 0x1400d80230916 0x1714225885e8037 0x8e002817b02ee) (w 0x8c07381170555 0x1784124859d165a 0x8e0818033000a 0x1ec3e98bdd0f85)))) (q (q (q (w 0xcc002840b00e2 0x6c01185df05a6 0x205c00d80231b32 0x18fc072403d88ea) (w 0x1a6006803280bb 0x6c0118475135e 0x1624599407f807a 0x38d469480831866)) (q (w 0x20e019800503ae 0x40c2f5823911f1 0x8c072c083000a 0xf400d807f00d2) (w 0x39e099838880ff 0xfec55e83af0d3a 0x1dec3e3871d07a6 0x38c3e080e501c6))) (q (q (w 0x6c011847500fe 0x1a43e2407f807a 0xf4011847500fe 0x112c2bb407f8036) (w 0x17841228bc111be 0x39601981e3000a 0x6c011807f00c9 0x269414f403d807a)) (q (w 0x12bc2cc82f50afa 0x2dc6f184230aee 0x371c260858907ca 0x2dac64b88c9158e) (w 0x11d42f0808f033e 0x4540e98b0b0106 0x6c002803d1a86 0x2aec01e40658066)))))))) (q (q (q (q (w 0x14011809c807b 0xf403281030036 0x84c0e3835c8037 0xa84246820300e2) (w 0xd444ad835311aa 0xcc0178acb02c6 0x2712011c01b0206 0x6c081803302c6)) (q (w 0xbc4be87b6805f 0x11d40598023024e 0x1a43ae403d8036 0x250c09384af19ae) (w 0xb1c04888e1009a 0x11d408180b3007a 0x2fd201ec01b0152 0x2adc1e3815f1566))) (q (q (w 0x8e011801b0206 0x2acc3a480090015 0x2adc1e3815f1306 0x8c1638091009a) (w 0x2a423a81030066 0x3e2005c03d0036 0x264c2b88a5901aa 0x70c31e808d01e2)) (q (w 0x19444648c33033a 0x19c4918b3f021a 0x11d400280e503c6 0xcc00d842d0152) (w 0x8e005802f0206 0x256444a810d0f6d 0x8c24588750792 0x10b401e8475000a)))) (q (q (q (w 0x49c01781030066 0xd2a026c01b0016 0x1a74147800d069e 0x122c07783c90c0a) (w 0x10b4017804d0046 0xcc002803d0016 0x6c05484750206 0x84c0c98110800b)) (q (w 0x256c48d82a10406 0x2acc1a880b306a6 0x140a581ab132e 0xcc23a801b0152) (w 0x2e2e480058206 0x24d2006c0051411 0x1fec3e9884f05fa 0x8e002842e8037))) (q (q (w 0x8ea017c0050bc5 0x172c039807504b6 0xf637d840b0c5e 0x12d2026c08b0d01) (w 0x11f2032c033010e 0x2372033c3f508be 0x10a44564069845e 0x28e46f4836d1422)) (w 0x3fc00500b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15705055338),(1,1787947744971800582),(2,223),(4,98967590600839),(5,1499250),(6,1892535),(7,98967590600851),(8,657604719695413281),(12,517972787932028935),(13,777502516148304386026325368858),(14,9150620991290315456666),(15,8892100850881223549031),(17,1892466),(18,67103500078485134052352042),(19,309519770349819128640803627040),(21,503678055741797515926379177390889671024667),(22,72845971923012668978749582),(23,246),(24,8670897558433523712023),(25,174),(28,9187428918740993122419),(29,1085459878837821574),(30,282269976141709984769247461393),(31,15089792469102850433039),(35,58830448975883),(38,8855369496720516964464),(39,8892393622248183120039),(40,9150666037727922544672),(41,63225878470688),(43,1058470171139063982),(44,1139547061341495411),(45,9335043406478376927403),(46,51509653890049997393332488773183012898),(47,788160174715306006),(48,11437229051168694591495),(50,127007486042257),(51,1585335793613381664),(52,614053018279835072505462489128),(53,8892384591956231446688),(55,1139543210299138205),(59,1117005966949482518),(63,9335169526511543992435),(64,999920074092601458),(66,13726043990879472730194),(68,1695883),(72,136902150922385),(74,16644276257),(75,842266599142613106),(76,138554573168781),(79,2398342472750273396758),(80,8892118859784725340299),(81,936836693692129415),(82,9150621001736145223712),(84,1581239),(87,136351992635535),(93,950298007973396494),(94,16107331696),(96,131953945895024),(97,72542633564357355266506770),(98,8855491060922825105507),(100,10133700634),(101,59490093066407411363592774939948212256),(103,614074479849385975525845188622),(104,1396179110363324454),(105,3691249690),(110,9150621001731581149206),(115,100948995646967683997777943),(117,14161666199),(118,2028436572724505886978915594059794),(119,1121520564580032626),(121,777484682131205258824437424178),(122,59487841451501625258065984730795098191),(133,517946396431876118),(141,102265051635847),(143,4206321563001797492768),(145,1139543212648358057),(146,1625818158386462726),(147,16980123835),(148,136349911310363),(150,9298240006267967496307),(152,6368961373795884011951493940174897),(153,15090940898555721957399),(154,1117024662808821792),(159,139103993348301),(166,12953542829),(167,2398342468350481932302),(169,62126769504273),(172,309519768837001462063827255318),(176,15054083457896415412242),(178,1117006519592149162),(181,80273610948643),(187,94018043199622),(189,124804368777350),(190,14905419600110310195234),(191,92918531571846),(196,131954281152545),(198,14160543766),(199,1117019166324736115),(200,7121253956603625078937),(204,30829084315358019092299782),(205,8486353554303605924008),(208,52178486666293329288804682820804288534),(209,1237127),(210,8670987630975894544551),(215,1035927981128999046),(219,108816532138533191588528198),(224,1823976541990764550),(234,32038157726939636452900870),(238,9150666050929243381894),(242,7708211985078360140937538699092066),(243,12282290311),(244,626472622171607639805522198643),(245,70730646949642642327437483),(246,131956294434928),(249,1841990940500246534),(252,37782621567588712057143318),(254,37782621504524573244366874),(255,277331515939561726011110653986),(262,139104932528242),(274,247607352588871973286095110160),(275,5800912764312919387789548283117574),(280,16711925874),(287,1107986125795041427),(290,102816485367922),(294,102816350888050),(295,837769598330101906),(296,136895842115635),(297,819754100241612915),(298,292766414727782422),(300,106114214764697),(302,16711925943),(304,846779545558401138),(311,139104932823154),(314,1139543212648317115),(320,18943791099827918869356493720864964640),(328,16644497472),(329,9113533846159560597658),(330,8671005664617468125323),(333,8670811972445465002098),(340,10552019549200209526795),(343,1058472369222705325),(344,136904366006386),(346,70730646814484620961644594),(350,15704342561),(373,7708108006277486036571357471793184),(388,1072090530805336304144766730269),(393,30829084315358019092340746),(399,15503532047),(404,58492969225599454308442043682673410080),(405,74962256289203561127821344),(406,139104395567159),(416,117578587760863920963895313),(417,1441187618913452064),(418,64475265903537215234865257122017591328),(419,1441187618644951072),(420,76170997470230225832083610),(426,27179909196),(427,4206321563000388190230),(429,569514684466248504259933331488),(431,26039058508),(432,76171477306278366437277864),(436,16711286817),(437,139104932765884),(438,14228750536),(443,8523395677733214363790),(446,626472622134709627167687671923),(447,139104932995150),(448,9335174030109292625998),(449,9298244509318241542319),(450,106115221364881),(451,123616834470152191827386402),(452,27381235788),(453,15503515783),(454,1751918947952836614),(459,1486230763086635018),(463,8191277716612352000139),(469,114852565062877936844767308),(470,1630361895557537869),(471,43435876941838),(476,1855545174051389472),(479,33801217365466830882112354177482867187114928603170),(482,131953946189936),(483,106114483200153),(484,428),(485,130307027738739),(486,7707625164623996085706787765149730),(487,1121523866068074662),(489,927841588460568591),(490,10551902445167423258650),(491,64329081258036),(492,3758546994),(495,6775032978842964683270467673653262),(497,136353267449871),(501,11611078689),(516,116562259992721),(517,2147663886),(518,626472622134709627167352127603),(520,1504264403250577422),(526,102815814008966),(527,14295916658),(529,14161174642),(530,139102114127987),(531,70730351729650729193914483),(533,1842004685469474822),(535,15503966322),(536,8117526763068829286534),(540,15503532199),(542,1841990941238583302),(545,581894386057305337214307401742),(551,1139543211641249949),(563,76473745650166570382098632),(565,8486430115496465662086),(575,222659494051933),(577,194620672491619),(579,15705333875),(580,129208120270962),(581,15705358563),(583,224308761493597),(589,1657386792527601681),(590,1117024664621293710),(591,4612203994514123972650),(601,12282306727),(603,106394327382977051152007200),(607,1108009767241400434),(611,11342585991),(612,108816532138533191453835302),(622,1751930493898776586),(628,563012081130143773),(633,6287836686233079832536956499279882),(635,1751932692922064902),(646,549708249222767296874497179670),(647,16712130674),(652,13429788193594314154028),(659,517973337956999210),(661,1058472916428152946),(663,72544293987523164351414387),(664,1080994218401956012),(665,1135037413930401964),(666,9334894774494520754291),(668,157233854021646),(672,1657386792527921232),(673,1657386792527921200),(674,1657386792527724592),(675,11141234731),(677,224307083714589),(681,9335133493863415980146),(683,134704470073458),(684,135805324288142),(686,126456388042925),(689,8338874180054748971122),(690,1396179110363332663),(693,134704335839346),(694,135804921208946),(695,135803847467122),(700,1099002567986659442),(704,204517015437364),(705,204517485223988),(706,139104933027954),(707,136905641074802),(708,842271545871089778),(711,1711436585126035516),(715,16712130787),(716,1135039612953878697),(717,1711436585663037500),(720,1711436585662906428),(723,16577781874),(724,1117028512710443123),(725,4021651440487777779718),(726,15436898419),(736,136902150979737),(739,9076816019840971260018),(741,30790016974870),(743,9335169523761758765171),(744,413),(747,9187564043223428407471),(751,432),(754,420),(755,416),(756,563009333223759931),(757,136901345615986),(760,17530678889124769464139782),(761,8486502186836680622214),(762,72542633564357355064721440),(763,14315123789751604543522),(764,2312442300355490579888528234397714),(766,6936868841790661624321006060658703),(767,15089887040847405711394),(768,3449143),(770,3514655),(771,3547451),(772,424),(773,9187518986336634896537),(776,3481873),(777,17780452833154253255857309269333590034),(785,136123747942639491146247041674997001175046),(791,2147696662),(792,247611886540355916106073128992),(793,115462614106266),(795,14794739135668052885538),(796,70730351792733013841379443),(797,503638508409663170661393010583121042931746),(801,6368939089060312379133258705018920),(802,999920077784039539),(803,6936818044912748806259),(805,277328793864097631546246447120),(806,23575307942155871548686342),(808,113259563843727),(810,999910180501217394),(811,9335052412577918435442),(814,3547447),(816,30225506930340933205819426),(820,3383611),(822,15054128486196778893341),(823,517972787932479526),(825,37782621630642407187218466),(837,869298643206905910),(838,1121528813870399654),(839,75264524655602621283098758),(841,3285353),(844,5503500310),(845,999914579554689163),(846,3514703),(850,69520318695538267999698986),(851,3514711),(852,132506990575761),(853,129206509445262),(858,1134992878205534240),(859,1139547610090455154),(861,1080944184179867760),(863,8191309245661054115982),(864,1112491924042965106),(865,3449191),(866,3481959),(867,9335174030111238922385),(870,6174670880),(871,136349240868998),(874,3416427),(875,3481963),(876,1053922586415644778),(879,98968060395688),(881,563012083009585200),(882,1441187618846343197),(883,3416435),(884,3449203),(885,9187564043223227007144),(888,1139547607003398258),(891,9335043395481851289746),(893,35738154893344),(896,126457797533901),(897,129205167079578),(898,35738154827808),(901,9003002017000365203609),(903,1058466872604311686),(906,1053944579131539591),(908,8523395674984099995783),(919,32989308665882),(924,98967590600856),(925,1058472919582457970),(929,1414166021082071069),(936,56630151036942),(940,9335151511563212128460),(941,6174662673),(948,106114617417881),(955,32989308600349),(956,11806479192865622065184),(958,819735405792378934),(960,74355800923858062693179507),(962,864771402066083904),(963,58035302350015978734583834),(967,123617277192009961460531234),(971,106114483224733),(972,517972787999858726),(973,35737886392352),(977,12550758539),(978,9298240006267967496327),(979,32989308600346),(980,517972787932512298),(981,9335043393282626437235),(982,12550774955),(983,11806208971389213605905),(984,14020088505352482938909),(985,11745214507),(986,37480390117199651923034140),(987,106394770402106484743864352),(990,114859759342597481028821024),(996,16980353224),(1006,1121528812595175628),(1010,517946946456313882),(1016,1139547610761756872),(1028,196828017057827),(1040,76473745650166570851860680),(1042,14832697501),(1043,623994324019978161123094642802),(1046,999914029798981786),(1048,124257096065138),(1051,50582836690961),(1061,9335174026808475754610),(1062,7464206539423253365927720952070178),(1065,1504264403250921542),(1066,999912930287362190),(1068,562985690770702365),(1069,11409776786),(1071,842273747041992818),(1073,6936818046562150465651),(1075,1139547610090717298),(1076,1058459725308600403),(1077,129758144094347),(1079,3547423),(1083,76171477306278366437384364),(1085,113813010727054),(1087,517946396431958042),(1088,2213875032562933694490),(1089,58830449360938),(1090,4611978784842518511658),(1091,63779392602162),(1092,136905372827879),(1094,1139543212648317130),(1095,1745010702),(1096,247603725516224686323537100806),(1098,3514721),(1099,3481935),(1100,6899902032168378056819),(1101,105565598990369),(1102,1134987379708313724),(1103,14020088509751536082989),(1105,139102114128026),(1107,138551351017505),(1108,999910178286616691),(1111,563012083009577008),(1115,132505379938511),(1116,3416445),(1117,136904701657257),(1118,927841588460388378),(1123,3408064),(1125,508942496047562769),(1127,752164366870962246),(1128,869297544567668850),(1130,98967791960232),(1132,9298212941231439749181),(1134,9149841795429001691176),(1135,102816485294234),(1136,136905372786872),(1137,869297544567799922),(1138,1117025214578606248),(1139,100617059377294),(1140,1035930179346415643),(1142,4612194975767178207264),(1144,563013732679901276),(1145,9076640358562769608851),(1147,34760307036575883478515718),(1149,8523395675534191083655),(1150,1116994424628682904),(1151,16174129257),(1153,8634076141075893010570),(1155,1396146124410241039),(1158,80273879416966),(1160,9298028310144627318940),(1162,106115422830749),(1163,129206509420686),(1164,1085497266394464400),(1166,1139543212648317098),(1167,134705946730703),(1170,1139544862318485724),(1171,950359589014364275),(1172,999920077649698963),(1175,103915594293390),(1176,20771499908641220369817433575218618402),(1177,34759015656392787813941270),(1179,199018785882147),(1181,8892330556458223648903),(1183,562985691509047338),(1184,1085497268072161425),(1185,131955220938833),(1187,792357796324581029851909455904),(1188,98967590625448),(1189,67959316865511071794822338479277752352),(1190,14020088508102268911676),(1191,842273196212314227),(1192,1112517216568729770),(1193,8634112159971199967296),(1194,139104798335133),(1195,1058452027854938272),(1197,12953493664),(1198,2535583484941518327436832332333088),(1200,70730646877534465519370282),(1201,139104060407869),(1202,9039899997201130422428),(1203,13893066891),(1204,1121499123901980838),(1205,517946396499173398),(1211,8634076146573720010956),(1213,11806479192865420607517),(1215,13356005721448725102666),(1217,869298094524833945),(1219,563012083009781840),(1220,1121530463808970936),(1223,1288061931168702486),(1227,12214255649),(1229,100065758937102),(1230,12953518113),(1231,1657386792527921231),(1232,9297996782740225589302),(1234,563013732679901244),(1235,1445724207648178236),(1236,129206710821018),(1238,9187347846251521835150),(1240,1288072925882269703),(1241,1139532765072941213),(1242,157233854021658),(1245,96218408689799),(1247,999913480378728583),(1251,139104932995265),(1252,16979820577),(1253,9076838540037728886919),(1256,1139540462862344349),(1257,170428060852274),(1258,563012083009683516),(1260,136905574195431),(1265,106115422896285),(1267,1504264404861575242),(1268,1288072926284955665),(1269,999910181373714586),(1271,8892330559207405863110),(1274,1121498023584948377),(1275,16711999710),(1277,132505379938449),(1278,9731956871),(1279,9298240006267967611082),(1283,472921396684054568),(1285,1288072926284922897),(1286,810744151738220686),(1287,8633639238579213729832),(1289,13577366650333239771215),(1290,11806479192865622130720),(1291,157240565817376),(1292,122059347435547),(1293,842273747042107549),(1295,15772115086),(1297,157240565096480),(1298,869296444452053046),(1299,8633913996644156039340),(1300,562985691509030944),(1302,1139543212648267957),(1306,129206509060238),(1308,139104396075196),(1309,13892706439),(1315,106115489833105),(1316,132506923581645),(1317,9150670557824788324494),(1318,106115221397649),(1319,139104931954781),(1320,1630361895557636173),(1321,3874275651231253069858),(1325,1139516821147566234),(1327,139100771729565),(1336,8634076138875594662035),(1338,8117432186925086769185),(1348,122060556288147),(1349,1053944579131539622),(1353,11409866894),(1354,136905372598473),(1356,188024206442515),(1359,9076843046387410395305),(1360,130307027779789),(1371,106115020071065),(1373,16644571169),(1380,103366643761299),(1384,100617059385513),(1385,12212194965348715659298),(1388,98416425255046),(1390,1080994218401956011),(1394,129207784562858),(1396,1585329197415661585),(1397,11437499272096421175334),(1398,29922832695026112912244742),(1405,8892371099300633370793),(1411,9298240006267967332527),(1412,15772115115),(1413,12886081569),(1415,927843788289327131),(1416,1080966175620202523),(1418,1504264403250921486),(1431,113811198910599),(1434,999910180568653971),(1436,12619095225768245116946),(1437,1035941176878358592),(1450,8634112154473641828406),(1451,9335151511563211866284),(1453,9113745542284175786150),(1457,136902151053472),(1461,96218610016391),(1463,788223404620783751),(1467,139104396083388),(1468,1085496717980590253),(1471,1585329197416046624),(1472,1053944579802652841),(1473,139100771664029),(1476,1139547610761617589),(1479,1121528812594897041),(1480,999920077649698973),(1483,129206576603278),(1487,136904701386921),(1488,1117024664621293736),(1490,129207784521915),(1491,134704335896755),(1498,1135044011470176425),(1503,1121502422637977753),(1505,1080977172481056822),(1506,129204361732238),(1508,13208386729564038815782),(1515,2398346971950310670350),(1519,11744370703),(1527,114363102445710),(1530,136351522848936),(1532,129204361732262),(1540,1540287702913114167),(1541,124806650757288),(1549,999920077112828061),(1555,126456051843095),(1557,11409670183),(1558,122059884806219),(1562,1058472370229600456),(1565,11437499272096421175318),(1568,1139513522210095258),(1574,1080977173152145472),(1582,12215058455),(1585,1630433370859986986),(1586,102266795671575),(1588,170428060852262),(1592,1819518574713471015),(1598,139104396075216),(1600,100949217097976257910005830),(1601,1139539910891790493),(1617,113811198886023),(1618,113811735830663),(1621,563012083009732650),(1623,4362567736),(1624,132506990518475),(1632,6715321992094548140166),(1633,139104395960509),(1639,12550750363),(1643,68724845707293),(1644,112443752373284640605503538),(1655,9335174029561348661427),(1656,7416419864085382987921),(1663,15503540393),(1671,1360014),(1682,139104865722396),(1690,9298239962829606625341),(1697,12886179873),(1698,113262583201825),(1706,8634112156672665083962),(1711,1612345298024783910),(1714,1012665177679264895597375979554),(1716,7859141725703172726934),(1719,1135039612953886909),(1724,1139532765609566362),(1725,102265050841121),(1727,1288061931168702478),(1736,157234122432534),(1738,12886147105),(1740,16644489239),(1741,1288165845083881498),(1744,1135039057962598493),(1751,1612345298024603689),(1758,1504264404861575182),(1759,126456722931745),(1762,9298240006267967348906),(1763,864771402066083873),(1764,842273747645841542),(1767,129758144512187),(1768,7707909915617228704051703931387933),(1769,13356005721448724906026),(1772,8892384600202501546150),(1775,86446867004511309758128160),(1776,1134986279256711183),(1777,128655746220065),(1780,139104396075209),(1781,13892894855),(1782,12953550881),(1786,13893034119),(1788,1359887),(1789,1392782),(1790,1392655),(1791,1392806),(1795,126456052400296),(1804,13892722831),(1811,1121528814138876077),(1817,8633940996796946661425),(1826,128108541165738),(1830,12685107355),(1834,12416532649),(1840,1139513521673158810),(1842,15503646887),(1844,76473450488743995547205838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e02c851b1231 0x19c30681f700c5 0x225426e82dd0126 0x19f408486690c22) (w 0x33c5eb86770cf6 0xfec0a782fd0ef2 0x1cc41f1884f0466 0x18e40b879d0fa6)) (q (w 0x1814046c4dd0681 0x4c415186710bee 0x752047c21f0436 0x23c0ac888501be) (w 0x86c0678109020e 0x1cc41f1884f0466 0x18c415879d0fa6 0x138400687e70106))) (q (q (w 0xcb40918bf480c7 0x25043e48a2d0fa6 0x11fc35e40838a36 0x115420c855f0906) (w 0x23e00284e108ba 0x213c41584e1004d 0x18c3f380830fa6 0xbdc37d4063801a)) (q (w 0x181c37381310c76 0x177c463821d0442 0x1f4c42382330c62 0x1284006882b0f3a) (w 0x16fc3f3806309c2 0x9c4274063902e 0x34041c82b0fa6 0x8c03187e709c2)))) (q (q (q (w 0x24e002871880c7 0x116c03884190885 0x1dcc412810f0d56 0x1c3c22e80e304aa) (w 0x8cc01980930d9e 0x2241d087e70fa6 0x24e031800d000a 0x5dc211852b1351)) (q (w 0x122439d80571396 0xe8404480930b4e 0x146c2e7406380c6 0x18e03187fa8127) (w 0x25aa04ec0e3013d 0x55c03140b381c6 0x38c0fc40638ff6 0x1dcc1198742816f))) (q (q (w 0x267a067c7e70fa6 0xb7206ac493092a 0x188c17c80e5839e 0x274c0848017054a) (w 0x181c06889b50a72 0x177c11986050c02 0x343e983c90bca 0x20ac3ce87e71082)) (q (w 0x194585410380c6 0x40e0ab810280cb 0x114c1b780710175 0x101c23689ef07da) (w 0x2ee00283670736 0x1421781030ff5 0xbec44086e48207 0x4362e88677020a))))) (q (q (q (q (w 0x17a42d083b507ad 0x174437e82fd0d9a 0xf5c44f85fe8223 0xa8c088845f091e) (w 0x174404f86fd054a 0x37c0a3411181c6 0x102c01f862e8243 0x37c06c81f2807f)) (q (w 0x21c1bb4123807e 0x2c43264137800a 0x1c452540b18082 0xf24302869d07be) (w 0x146c27c83910206 0x4e608185ad03d2 0x10540878b6b02ed 0x10a44a4854f1af2))) (q (q (w 0x24c4928a2d06c6 0x247402c813908de 0x7a428d886b16f2 0x43e00281030b5a) (w 0x1e9a09cc2fb0eed 0x10a417a8d7901fe 0x11bc04989250bb6 0x1f9c08781390eba)) (q (w 0x16b428d891d039a 0xe22049c0050206 0x1dcc3368481075a 0x1744358882b1072) (w 0x36c03c81f31082 0x4a4317814501c2 0x1b0c1e486051012 0x231c36a88170bca)))) (q (q (q (w 0x43e04987e70206 0x18e41b1806f144d 0xcc002846f089e 0x1f4c02c8093021e) (w 0x46c218833480df 0x28e448c89fb088e 0x4fc28d8c7d00fe 0x7a4435806f065a)) (q (w 0x40c2d6851b09f2 0x24942be802480ff 0x7343f3807f08de 0x1bc08185ad123a) (w 0x9e40674025800a 0x20e203fc5df0c0e 0x10642af88410902 0x142f286e912ee))) (q (q (w 0x24c237807e8127 0x9402c87e70466 0x2232012c10300de 0x9408185ad0742) (w 0x140456888e480df 0x220c27581cd0f76 0x349422b407f9082 0x24e00280ff020a)) (q (w 0xfc4364836f036d 0x36c0388045071a 0x24c317814501c2 0x1e7441585370722) (w 0x179436183c90c0a 0x258c37d410f800a 0x1f4c06783bf08de 0x13ac03f81cf0a02)))))) (q (q (q (q (q (w 0x181c36a810f1106 0x177c46386c30dd2 0x20e442084810bca 0x16fc081882b0f3a) (w 0x9403787e70a6e 0x1be03c8144804b 0x1f4c03fcca503b9 0x13fc04981cd10fe)) (q (w 0x1f9c19580570742 0x9400284e10b5a 0x37d40ee410f8206 0x40c02888388253) (w 0x40c0944051804a 0xe6c3ac4129800a 0x157c2be841908a2 0x1204119846f0ab6))) (q (q (w 0x20e442087d3019e 0x177c30385e50dd2 0x14409487e7000a 0x960818025021e) (w 0x14614b81931abd 0x1e7441580d703f1 0x15fc32140cf902e 0x1b0c02882290ab6)) (q (w 0x177c30385e50dd2 0x15540ff859a80a3 0x734568410f8c86 0x95c1178bf5127e) (w 0x2de40678051021e 0x1bf429b84e10b5a 0x1e7441585df0c0e 0x1ac440b80671072)))) (q (q (q (w 0x28540dc82a105fa 0xcc51485d10cee 0x943f38083109e 0x1c3a028c10309c2) (w 0x1f4c2f48ca508ba 0xe8427c80270a02 0x20ac3f3884f00ae 0x13dc2fb408389c2)) (q (w 0x40c2d68082819f 0x163a028c051004a 0x19a445c82e11432 0x20e00286770cf2) (w 0xcc3e9807f0655 0x213c002882b004e 0x138401281030fce 0x94427405180a2))) (q (q (w 0x1a6034855a80ff 0x43e0e7850b09d9 0x1a2094c57f11b9 0x1794374812904f2) (w 0xbf437d82790372 0x23432540699452 0x6c15181090bee 0x6e408780690fa6)) (q (w 0x1bec30286070daa 0x12042ef88c71452 0x1e7441c88410792 0x1fc17e85371056) (w 0x40c01280510fce 0x1a64a5848e8037 0x1e744208847129a 0x6e42e886fd1056))))) (q (q (q (q (w 0x213c17e8a29142a 0x1f9c00d85d10cee 0x220a00dc051004a 0x336416a84ed0a32) (w 0xbe42ff86dd0de6 0x962f286e905ee 0x940de81b30f31 0x14624086fb0f36)) (q (w 0x220c00a80450381 0xb5c16a862f028a 0x5f43798cd9046e 0x181417b82f90bfe) (w 0x1fe2f286e90792 0x2361d685050a81 0x4a628089a70685 0x1cbc056822f0c25))) (q (q (w 0x21c02b40ad8c5e 0x51202bc0ff146a 0xac3b041399bf2 0x1ba43eb80ff020a) (w 0x1446386d50bca 0x6e00d87fa8057 0x205c00288b707dd 0xd5c34c807106de)) (q (w 0x2c3e980e30a72 0xf2430288390f3a 0x193411183b88277 0x32943e985390712) (w 0x1b3c009842b0066 0x4244f388170112 0xe443ce882b020e 0xf2434e86050ba2)))) (q (q (q (w 0x106420f813b108e 0x1dcc2378d790102 0x3fc41c884f0126 0x6c3f38005020a) (w 0x5041ab40818206 0x6c00540938ea2 0x5066cc862e8277 0x1bea040c0810276)) (q (w 0xd120a7c7d31102 0xe342f8845d0622 0x12405580e108ae 0x19dc04983570722) (w 0x1407f85d10dfa 0x125c24a859a8127 0x28d408888408157 0x14e41ab8071102e))) (q (q (w 0x1e7441c87d301c6 0x1bf405583c90c0a 0x4ec3f382fd0ba2 0x3fc00d81030102) (w 0x4ec3f382fd029e 0x22c367401b8102 0x2244d48a350846 0x3fc0388a348103)) (q (w 0x1fea09dc9b50a72 0xecc2a0401b8036 0x7cc0b0414f8a0a 0x26c421d8079016a) (w 0x2d635386050292 0x6e3fd81570035 0x27da0a4c00513ee 0x8841a34159800a))))))) (q (q (q (q (q (q (w 0x1ec090415b854a 0x586002825c8243 0x11dc17541718036 0x2f144738a0c82eb) (w 0x60622e845282f3 0xe220c1c9ff08ad 0x7e403380e10856 0x6163ca88231092)) (q (w 0x44e0028113073d 0x62e2d282b90f01 0x67e1e4869d0821 0x38421588230711) (w 0xebc2058145033e 0x1ed20cfc3c90c0a 0x30c1c4811d07ea 0x1a9c1b88a991046))) (q (q (w 0x19b43da40c38792 0x1ac406183f901aa 0x30e1b885d10dc2 0xbf403380ab0711) (w 0x1ec03c81f30186 0x1ac41b88a99033e 0xf2435385d10dfa 0x1bb420c80848187)) (q (w 0x3fc58784f71af2 0x179437487890fb2 0x22220cfc0050b7e 0xbf4150857d0252) (w 0x4a63ea88e113b2 0x69e28d86c718f9 0x7cc47b83f50cd9 0x2a6434c80790bfa)))) (q (q (q (w 0x38c29c89b50242 0x1f7c3ec87bf06e2 0x174435887db0efe 0x6a61e486a70c0a) (w 0x1bcc076849119b1 0xfc08381b50546 0x38c4da80d113a6 0x18041e486050466)) (q (w 0x3d201fc5e50dd2 0xfc3e587cd16aa 0x1b0c404835b034e 0xdfc01985bf0bca) (w 0x6c0b881490352 0x207c013884281db 0xbf405581f881eb 0x174437e80e3007e))) (q (q (w 0x10ac03781f2807f 0x7e41c48a9901c2 0x1f1c3ea837100ce 0x1ac4404803f0f96) (w 0xf2435386050ba2 0x151a037c5e50d86 0x34449f80710326 0x1f1440c82330a72)) (q (w 0x180407681a900de 0x5241e485e50c0a 0x6d418940ed82e2 0x2a842ea41ab82da) (w 0x157c2be84190eb2 0x1dec06141ad8ab6 0x150a061c7cb0f8a 0x2bb41c481a10a22))))) (q (q (q (q (w 0x202c4098481094a 0x7cc01f819f101e 0x5b40da80170546 0x34404f8041020e) (w 0x30c0718539136a 0x181430086070352 0xf242f285df0dc2 0x3b40b881490ba2)) (q (w 0x1e4465587a08187 0x39a0b9c16f02e6 0x1f545e181f900ce 0x1f143e387bf0ef6) (w 0xf2434e85d10d62 0x28a40ad806881cf 0x232c326406991da 0x5c020810705fa))) (q (q (w 0x26d43c488191026 0x39c03780d10a72 0x179430286010352 0x3b406181490792) (w 0x14118406f82e2 0x6c03782308293 0xa84372419f800a 0x686237820d0eba)) (q (w 0x219c35b84230ded 0x4ca0d0c7bf0342 0x1f54033838902ea 0x1efc3e3850f0342) (w 0x1bf435886770ef6 0x122c1e4869d0ba2 0x1f143bd83570062 0x5b40cc40318f96)))) (q (q (q (w 0x6ac0684133836a 0x18bc3008041020e 0x8cc2e585e50816 0x24439e417581c6) (w 0x102c30089068333 0x42c3f341a18bca 0x4cc143410b81c6 0x4ce1198c3b020e)) (q (w 0x42a0d4c68b148d 0x1f4a085c00513ee 0x260a0d5c10b0152 0xb1c30581b78d16) (w 0x42c0d58b9f18ba 0xb1c0db41bb8152 0x6ec4c7875d0e7a 0xf2430281ab173e))) (q (q (w 0x42e054810b0f7e 0x10ba0d5c5870b71 0x12fa085c0050216 0x26720dbc0eb15b2) (w 0x38c11985cb0542 0x42c0ddc0a9132e 0x70e23789c8837f 0x52c3cb8ab70321)) (q (w 0x7162be88868323 0x71e3b281910e89 0x35ec39f81910065 0x10bc08581bf0393) (w 0x140c1410b800a 0xa840c980f28307 0x179430085cb050e 0x2742079c5df0c0e)))))) (q (q (q (q (q (w 0x108c12741bf88de 0x1f4c0e9c8670d6e 0x6fc631845683af 0x6020ecc00508de) (w 0xe442af894d0832 0x127c4bf82db05b2 0x1407f87cb16aa 0x76e11887d28303)) (q (w 0x1bf43e780010302 0x1b542f286e90ba2 0x2a43ea810b0bce 0x1ecc24f41df800a) (w 0x1f3c3e580330002 0x76c038810b0152 0x18143ea81df028a 0x77e00280a90792))) (q (q (w 0x2e9c44386b70fa5 0x176420c82db0afa 0x11bc1978d7903b2 0x1b5407f81050eba) (w 0x78600280a90bce 0xec402281f30711 0x160a022c5270f52 0x78e16f855b04ca)) (q (w 0x17dc262808d0711 0x7cc37681e3045e 0x1140e881cf071a 0x1ba42e886e101b6) (w 0x1b542ef86070bca 0x51400a85bf0bce 0x2d5431783c90c0a 0x1dec3e3810b0f96)))) (q (q (q (w 0x154c0eb40458152 0x122c0ef81e1008a 0x2a43e7810b0002 0x141c0e78526808b) (w 0x4cc240855b18e2 0x30ec14380170382 0x18040b980e30816 0x41c08485e50dd2)) (q (w 0x13cc2ad408d8466 0x1e544248481021e 0x1804119808d106a 0x179c36a85e50dd2) (w 0x23608381090216 0x36e41c815f0b81 0x4ce08588e90e96 0x117436683ff0755))) (q (q (w 0x13bc248839108ae 0x1b542e886fd1956 0x57e00285030bce 0xb640e784f31349) (w 0x1794300815f05b6 0x74607f81070212 0x5cc0e88231109d 0x4cc0f680050002)) (q (w 0x140228001011a 0x2dfc574807c811b 0xc0f9860f091e 0x181404689b48007) (w 0x23f203ec0450792 0xd3444386b7078e 0xf0c2be8ba70a62 0xb6c20c84570bb2))))) (q (q (q (q (w 0x35e4197846f037e 0x2a4474808d83b2 0x42c2f386d50916 0x13ca099c00501fe) (w 0x1d5c1c884f1039e 0x156c20c8d7908b6 0x180411984810abe 0x179c36a85e50dd2)) (q (w 0x128c0a741bf800a 0x2ba459c846514a2 0x10ac32686a30d5a 0x1a9c2e886e10d62) (w 0x4142f386d50792 0x53e1ab81070212 0xb6c12881d90ee5 0xdd414384ad0d32))) (q (q (w 0x17943618601032e 0x74607f85e70daa 0x75e0b781d90ead 0x38c29c81d1029d) (w 0x16fc1e48605037e 0x4140eb81070212 0x6fe2f386d501fe 0x4cc0df808d1621)) (q (w 0x179c36a848b0152 0x23600280ff0216 0x26d206dc0db0ed5 0xf24302807d011a) (w 0x1ea2022c001008a 0x36c3a5407d8722 0xafc1f58738811b 0x36e4ce82c7058a)))) (q (q (q (w 0x36c3a981910ee5 0x116019804502a2 0xe84407808f16fd 0x3fc2d682330306) (w 0x174435888351036 0x23e41d85e50dd2 0x1408582311071 0x176420c81c48267)) (q (w 0x23c197846f1af2 0x23a407f81330466 0x1408580a90f96 0x202c001408f808a) (w 0x279c0b680171032 0x41c084853901a2 0x18142e886b1011e 0x179430083c90d3a))) (q (q (w 0x3fc0c183a10722 0x23e022810b0b5a 0xe8404781851025 0x16b407f80450306) (w 0x23e08585d10d62 0x1f1458a807b0005 0x1f540c183910742 0x23c3e3877b0f9e)) (q (w 0x17441e486b10d3a 0x11408580a90b5a 0x1ee083810901fe 0x8c4071808101b9) (w 0x3fc040c0050216 0x8c43e9804500f6 0x1ee00280a900f6 0x181429c8bdf01a1)))))))) (q (q (q (q (q (q (q (w 0x23e2f286010792 0x100c3e283d307b5 0x115c38e83910742 0x1d74197846f148e) (w 0x3fc054808f0f9e 0x1ec1e4869d020a 0x1f4a03dc005008a 0x2a403d82310102)) (q (w 0x1ee00280ff008a 0x5bc02181f503a9 0x543f2887f01b2 0x16b409680e68103) (w 0xf2430281450102 0x138403d810b0c5e 0x2e5a073c0a9008a 0x1f1404886ab082e))) (q (q (w 0x4fc19485a918ba 0x1dec3e780e70bc6 0x51403880810f96 0x1ac4302869d0d4e) (w 0x16b42e883c90c5e 0x114270810b0152 0x502073c00500f6 0x1ec05480e70462)) (q (w 0x71a03dc033000a 0x211c1e4869d1b7a 0x39e09e81511072 0x22c04384230021) (w 0x39c0448a351352 0x46002823101fe 0x3ca045c1510119 0x1e7440b8371016a)))) (q (q (q (w 0x2a44cb80e30296 0x1a62045c08b0792 0x17cc1b7811b10d2 0xe8451a86ab122e) (w 0x4444780710116 0x8c4054899701c6 0x114085807b0376 0x1cf2008c033000a)) (q (w 0x2a4082875d0ed2 0x64c21b866e808b 0x18bc0a28071042e 0x1f2c1e48605008a) (w 0x408580a9011e 0x38c118807680f7 0x7aa03bc00500f6 0xa14150834d125e))) (q (q (w 0x1c410a82170326 0x179430080770816 0x1de00280e30216 0x22e00280a903b5) (w 0x6a203bc07b00ee 0x149a03dca4d1702 0x7c10a408d91fe 0x1d746bf8071042e)) (q (w 0x1f2c1e4860500f6 0x7e08580a9011e 0x24bc38a868f0ee5 0xa14150834d149a) (w 0x1c410b82150326 0x1ee2f2840b0c02 0x1420780870059 0x414071807a805b))))) (q (q (q (q (w 0x1dc00f808b01a6 0x7e01980010022 0x102c0388a3501b9 0x7c04780e30462) (w 0x1de00280ff0216 0x34a03dc0810289 0x116022807780ee 0x1f1401d80211945)) (q (w 0x118c139883701f2 0x1d743ea8911066e 0xe1438e834d0ed2 0x63a01dc0a9144a) (w 0x20600280a9138e 0x2a406b803b18b9 0xabc00880810c5e 0x1140858077003e))) (q (q (w 0x14054807703b6 0x2e040cd40118066 0x2a44ce835112b6 0x7e019814b0216) (w 0xb0c3a9403b8022 0x36c157895b11aa 0xec019814b133a 0x1e9a008c0110216)) (q (w 0x8d42d5403b85ea 0xe442af888309d6 0x117422a84570832 0x1ac43df87d916fe) (w 0x1b542f286e90ba2 0x646aa87e30bce 0x1f7c3f080a90816 0x116002810b0022)))) (q (q (q (w 0x7cc2f8854b15d1 0x1f6c02f82350c9a 0x11c2e886b10efe 0x1f8420580191aaa) (w 0x11402fc3d10fbe 0x1efc6aa804718ca 0x1f8c08580a90fc2 0x3192022c0ff0022)) (q (w 0x1f9a03bc0110152 0x20600280110462 0x18143df89b5008a 0xcc00880a90792) (w 0x1fa2022c0110392 0x2a2c1f9832d19ae 0x12c0f940879bb2 0x1b3429384eb0a96))) (q (q (w 0x15442a683f30a02 0x21c0c98bc90986 0x1cfc01987690ebe 0x1dfc3ed80df01b2) (w 0x1b0c3f087bf0fbe 0x2a42f386d50bca 0x42c0408d55008a 0x2345e4404b8022)) (q (w 0x85c10a8193039a 0x12c20580710066 0x1b0c3f087df0102 0x11408580110bca) (w 0x12458a401f803e 0x7a022c079028a 0x1c431780ff146a 0x1cfa00fc0770816)))))) (q (q (q (q (q (w 0x1f64505871f02c6 0xa141508353003e 0x18143df82170326 0x1c42f286010792) (w 0x2a400880770816 0x4600881c90066 0x320200fc53d0b1d 0xfe45bf837101aa)) (q (w 0x12e52786cc8093 0x1de28184630f61 0x220a03cc0050359 0x1ba42af8419185a) (w 0x115a040c0050bca 0x142284087800a 0x23600284548117 0x26fa047c0050b8d))) (q (q (w 0x1431c40b5800a 0x356002864481a7 0x2a8206bc0050ca9 0x1449440dd800a) (w 0x3ce0028a8881cf 0x20b2082c0051275 0x1442a410b800a 0x4ce002869a8237)) (q (w 0x23ea09fc0050cad 0x145c84183800a 0x63e0028902830b 0x17ca0c8c0051669) (w 0x144f5419b800a 0x6b600288268353 0xf2a0ddc00503b9 0x146bc41bf800a)))) (q (q (q (w 0x71e0028294838b 0x109a0e4c0051835 0x1473441d1800a 0x75e0028a7083ab) (w 0x14320ecc0051151 0x140f241db800a 0x77e00289b283bb 0xca002c0050d7d)) (q (w 0x2544019419d833a 0x78e5b7803283c3 0xca0f2cc830065 0x28401941c7838e) (w 0x7a64ab80328143 0xca0f5c3830065 0x26b401941ed8d82 0x7c654f803283df))) (q (q (w 0xca0f9cb2f0065 0x2c1c01941f795f6 0x7600e803283f3 0xca057c0af0065) (w 0x2fe4019416582ca 0x80e4e5803283ff 0xca035c06b0065 0x175c01941a5834a)) (q (w 0x81e4dd8032840b 0xca02fc05f0065 0x134019402d805a 0x5e60bc8032809b) (w 0xca0c5c18b0065 0x13541b64033826e 0x826008801a826f 0x177c43780111bbd))))) (q (q (q (q (w 0x3134194804a8417 0x1e0c270820b0fda 0x174435887f70fe6 0x441e486a70d3a) (w 0x17ac378404b8412 0x97c330420f9096 0x6d43c3887f03ea 0x16b461d80d100ae)) (q (w 0x1e0c3eb8279041e 0x177c32e80110fde 0x22a02bc0e30412 0x1a641c884190386) (w 0x15c6a28b3b13ce 0x2c2c6ca8d4301c6 0x1fdc1e4869d0096 0x2c2025c0110fe6))) (q (q (w 0x26d429c89d3032e 0x21bc3ef87e302a6 0x15e0b685df0cba 0x2c62ef886f0275) (w 0x1f6c3f180570501 0x30a02bc09d0efe 0x30e058804b0022 0x15c36683f90be9)) (q (w 0x9bc150845d08de 0x8240618011041a 0x55c02540578096 0x12442ad404b80ae) (w 0x5b40674057892e 0x14e406889b5002e 0x4c438282f90187 0x1974437809d0546)))) (q (q (q (w 0x8cc02b85df0c0e 0x33e15285e50dd2 0x443eb80b100dd 0x11409183888263) (w 0x1ff410587ed00ce 0x12c00887830fee 0x177c43785d10d62 0x1ba402b83c90d3a)) (q (w 0x19e09882330bca 0x37c2fb84f700f5 0x1e6c04f81fb05ee 0x15c2ef886f195e) (w 0x1ee11985e50dd2 0x21bc033813b00dd 0x1c3a033c0110bbe 0x27e1d087a513fe))) (q (q (w 0x1a644ff84190115 0x1fdc42980e30722 0x29d206fc3c90d3a 0x140404c85e908ba) (w 0x73407f84fb1b8a 0x37c17e893f0fca 0x229c0968d4506e2 0x446df889b0466)) (q (w 0x52403385ad0096 0x101c2a7404b8412 0x4dc2dd40678a3a 0x2c2a04cc50f0356) (w 0x9e400880b1005a 0x3b43eb40b18096 0x37a43f840df8022 0x1ff2076ca490a36))))))) (q (q (q (q (q (q (w 0x2de3c187ed016e 0x9c40c87a1007d 0x1ba402b80ed016e 0x8cc2d684e10bca) (w 0x2c4104801101be 0x11e41e640278096 0x174437e80d113a6 0x1ba402b85df0cba)) (q (w 0x1d4201fc2330bca 0x73427f8391027a 0xfc17e893f0fca 0x179445386c31012) (w 0x2c2c6a28233034e 0x440138dbf1136 0x16b4058804b0412 0x20ea013c2090292))) (q (q (w 0x17943618809023e 0x440318026807f 0x6cc0b6805c8097 0x1e6c57582f905ee) (w 0x15c2ef865d0df6 0x17611985e50dd2 0x9e0258159004d 0x226c008806f0fad)) (q (w 0x4444d404b8022 0x38c02f89b480c7 0x9c2ef886f0fc6 0x2c61b1846680bf) (w 0x26d202fc05300bd 0x443fa89530056 0xae01385df10de 0x12e02f80530095)))) (q (q (q (w 0x1aec0b580690db1 0x174433b8785113a 0x1984084893280a7 0x274c0b681b509e6) (w 0x177c32e80e301a2 0x1794374823300ae 0x1b54087857f00bf 0x157c20d855b0bce)) (q (w 0x8cc2f286e90902 0x229c0e1807880d3 0x18c240823300d2 0x440258de31b7e) (w 0x12e01385e50dd2 0x40a034c0c51069 0x208203cc04b0022 0x1e2062c4250f92))) (q (q (w 0x74a025c04b02b2 0x9c13c86b719de 0x8c24540798096 0x12c013820900f2) (w 0x19cc2c088f080f3 0x2574185878f0de6 0x443eb87db0efe 0x1f5c2e8867702b6)) (q (w 0x1f843f187e90022 0x18c03c804b004e 0xc16d806081a3 0x3fc083804102be) (w 0x12c07189b50a72 0x1fdc3f7878301a2 0x174435887fd0fea 0x1e42ef865d10de))))) (q (q (q (q (w 0x892020c011004e 0x27542628301060a 0x11ec23c89870dc6 0x1fbc3c180d102aa) (w 0x1043fe87f50fee 0x443f9802700f2 0x11a420f870a80c3 0x12c019c0330b0e)) (q (w 0x1bf403b87610412 0x9c3fa80d10ba2 0x1843fb80790ffa 0x1040088b0b1b2a) (w 0xc041828a5280ef 0x284c0de847913aa 0x34403b87ed115e 0x1ff43fa87f70f06))) (q (q (w 0x1e402085d10dc2 0x1842508011004e 0x1ccc0668cf08083 0x4c03a8053036e) (w 0x21ec1cd814f06da 0xa8407f8089011e 0x38c04e89b500e2 0x82428780110a72)) (q (w 0x177c437848b0096 0x20bc3d0883b1086 0x1d5408687751092 0x9c03c80d10082) (w 0xfe01f881880a7 0x14e03c804b00a6 0x28a40b98a0f1261 0xa8c37e82fd0156)))) (q (q (q (w 0x174433b8a15054a 0x1e54088883c80c3 0x14c17e80ab00c2 0x1bf402080d10096) (w 0x14e01380790ba2 0x88c201884d0e09 0x27415180330e66 0x67c08687550eea)) (q (w 0x824068804b0022 0x1b843d080530942 0x1042e8867702b6 0x123a019c0791092) (w 0x28a40b988ed070e 0xbf42e886fd0156 0x2ac025811080a7 0x34417e85d10dfa))) (q (q (w 0x9c41e87950082 0xbf437d82a300a6 0x1e406880410066 0xce0208157004e) (w 0xcc0cf83d10701 0x10600887d70412 0x5b40ca805100f5 0x177c32e8aeb00ba)) (q (w 0x8cc02b85e70daa 0x33c025c5e50dd2 0xcc29b85bf0082 0x14e07283be80a3) (w 0x177c303848100fe 0x1ba411980570d86 0x10202ec2a50bca 0x1a4c264406182ea)))))) (q (q (q (q (q (w 0x17466c816d0dde 0xa9402880610902 0x16fc29b804b0546 0xcc2f286e90d86) (w 0xae01580410466 0x181c240802500a5 0x179c36a86c30bbe 0x1794374823300ae)) (q (w 0xac0a44025854a 0xa844c4402b8412 0x1bac0c9859315d6 0xcb424388bb079e) (w 0x9c01580230996 0xcc02085df0cba 0x164c4ec402b8412 0x9c24381f10dd6))) (q (q (w 0x82426585a3065a 0x80416e40418066 0x1bbc31b81cf0a4e 0x254c1318cd91b5e) (w 0x1e0c3fa82b50fe6 0x15c36185df0c0e 0xaa028c5e50dd2 0x176059805380c6)) (q (w 0xb740b780251b7d 0x8cc02e8051067e 0x442ef860700a6 0xaf42df80330a6e) (w 0x832015c02b004e 0xac35b81d304ce 0x82401382790916 0xac01180410057)))) (q (q (q (w 0x21bc03982a88057 0x8d42e540418bbe 0x13240cb81c109ba 0x1e3c0be85f70da6) (w 0x19dc1a1830b061e 0x1462f286c30ba2 0x89c279821b10b1 0x38c29c841b0032)) (q (w 0x1974437855b0abe 0x1042f286e90bbe 0x132400c812480a7 0x8d413e827b028e) (w 0x1ebc020805100a6 0x9e406f802d0e3e 0x21bc2e886770a6e 0xcc2f286c30bbe))) (q (q (w 0x1f5c3f087db0efe 0x1f7c0138d550022 0x30a00cc02b0fd2 0x15fc08785651b5e) (w 0xad43f989530ffa 0x177c32e886f0fea 0x15c2f386d50d86 0x1462f286e90466)) (q (w 0x174433b8a150095 0x1e84012883a8097 0x7345da8e06804b 0x3d40258025127e) (w 0x8cc29b827900a2 0xcc01582090032 0x18c00cc011004e 0x15fc20d805e804b))))) (q (q (q (q (w 0x1204087855b0abe 0xaf400888a71b7e 0x1b542f286e90032 0x8cc013802b0bce) (w 0x3642fc4019804a 0x174433b87af007a 0x6546328284804b 0xc3c1ec80250c96)) (q (w 0x9e41a1879b0616 0x174433b80190a6e 0x1f6c3bf85df0cba 0xac3f487df0fae) (w 0x1c02012c0330022 0x26428781ab116e 0x6401282a1007b 0x96008801b0066))) (q (q (w 0x31943ec80930c5d 0x1dfc00c8279004a 0x1f7c00887d70fb6 0x1f72012c02b0fd2) (w 0x3fc04787610176 0x2dc07189b51b22 0x443f7801b0a1e 0x21bc00c848b0066)) (q (w 0x94013802b0bbe 0x14604e80248097 0xfc00c803d0065 0x6401580510542) (w 0x32c201ec04b0412 0x1354043836d0786 0x23c17585bb08ba 0x143c01986fd0916)))) (q (q (q (w 0x220407f82a10032 0x174433b8a1505fa 0x82401e8025004e 0x1c043ee40258096) (w 0x108c6e3403d916e 0x28c29980dd0226 0x27ec3548b8f152a 0x36546a1814b0562)) (q (w 0xcc008848b1616 0x94013802b0032 0x6610481590412 0x28d41b580ff0075) (w 0x126c38e8e19000a 0x13e427f8501039a 0x1b843e7809f0742 0x443e087bf0ba2))) (q (q (w 0x162d682090032 0x14012c1610411 0x14ec03f8704800b 0xe443cc84eb098a) (w 0x1b54687811b0326 0x29441af40278bce 0x51425b80e109ee 0x9c0388e190816)) (q (w 0x1f0421280b106da 0x1f1c3bd87bf0022 0x181400c87cd0f9e 0x179c36a83c9112a) (w 0x1f2c5aa82090b7e 0x2b2013c0050032 0x268417e81811b5e 0x443e080270faa))))))))) (q (q (q (q (q (q (q (q (w 0x1f343e787c70ef6 0x1f2c2e886fd16aa 0x1ba436180190f7e 0x142f386d50bca) (w 0x161048149004a 0x9e04488311219 0x1610481590009 0x5e2015c3670161)) (q (w 0x36546e38e19047e 0x1694019cdf51616 0x265c00881c70412 0x37ea01dc019000a) (w 0x66c1c887a9039a 0x37d45858dbf1c32 0x2c2c70c8027007f 0x4401d82bd0916))) (q (q (w 0x6400289971bea 0x640328996804f 0x1600280270022 0xa8461a85490b79) (w 0x1f7450a8363123e 0x13e40e685010106 0x1f5417e83a115ca 0x6c1e8806706fe)) (q (w 0x443e087bf000a 0x6c0a480190b5a 0xdfc09440278022 0x1f0400283d10077) (w 0x9c00c87bf0022 0x2b4a013c0110036 0xb742848397045e 0x12e087852709e2)))) (q (q (q (w 0x2ed402581cd1c0d 0x1b543bc82fd0372 0x19dc3ea89a10c0e 0xdfc2ef85e70082) (w 0x1efc3e08b550ba2 0x1f2c3e687c70ef6 0x524008801b0032 0xf4400d802d0e3a)) (q (w 0x9c00c8011000a 0xf4401d801a804f 0x1efc00887c1000a 0x8240b080270032) (w 0x1bac71384868037 0x71c01940278d1a 0xfc6f140338b4a 0x265c10480110066))) (q (q (w 0x9a019c0190036 0x62c0198e65040a 0x6c4cb80050412 0x6c4cb800b0032) (w 0xe4406a40058032 0x6401289968037 0x3a40f3829c804b 0x440b087c0804f)) (q (w 0x1bc01840338032 0x1400c801102e2 0x822002c2090066 0x16012800502b2) (w 0x333c52d401185a6 0x13fc1d081f90fda 0x1d4200cc0051612 0x13fc1c88a1f00e2))))) (q (q (q (q (w 0x640028b090b5a 0x218c1a640198b5a 0x7e400c87f30636 0x660028b090b5a) (w 0x12012c4470f55 0xce3fd8031824e 0xa6c38183a70359 0x302c6ff8ccf033a)) (q (w 0x7e4584814d11c6 0x6401987fb000a 0x6f450340198522 0x214c5bf84610a8a) (w 0x205c3b983f9133e 0x1ac43708897108e 0xe846a185d10c12 0x13fc2808b830722))) (q (q (w 0x2c242d68dcf03f2 0xce00280190676 0xee0028b0902c9 0x211c01d8049102d) (w 0x2c242708b831a86 0x174437086b10676 0xee0028609112e 0xfe1768e4d05e5)) (q (w 0x20e2020c0051612 0xba00cc0190076 0x10400c81f90ada 0x5ea00cc0050066) (w 0x37ec06b8ba51476 0x1458489670742 0x141d08ba50b5a 0x1401288988067)))) (q (q (q (w 0x31c2e980e6804b 0xfc00280251592 0x16b46e781f909fe 0x640a480051612) (w 0xba00cc01902c2 0x127c42740258b52 0x2454002403b9072 0x1d2c2408080807f)) (q (w 0x4545df89e30452 0x1c443d4041800a 0x1f544da853901fe 0x1263d4849f0722) (w 0x140c66b83f303b5 0x12441d8c270ed6 0x42ef886f0082 0x1401281270032))) (q (q (w 0xfcc1c880b48097 0x212435d8cd70f52 0x12c3b780c1106a 0x6406d80010082) (w 0x1401281270112 0x1466fe85388097 0x1d742318199096d 0x73401f80510faa)) (q (w 0x174435881270096 0x9406d85df10de 0x104000404b800a 0x58c3aa4041839a) (w 0xb9c0a283511bc2 0x220c1c8808701fe 0x20ec5bf848108ba 0x21bc2e886b11032)))))) (q (q (q (q (q (w 0x14e00281cd0bbe 0x127c40784e90ed5 0x14e0e6805300af 0x335c4a180910e9d) (w 0x10402988490ede 0x6406d80010062 0x1bb2020c04b004a 0x1064317808509ba)) (q (w 0xe44043808b01fe 0x114240845d1106 0x1e8440c883b16fe 0x21bc2e886b10faa) (w 0x1ba430488970bbe 0x15e02b80538bca 0xbcc4a78927031d 0x1d5202ec00511be))) (q (q (w 0x17e40c8de10122 0x1d9c001c0d90005 0xa030c0150eba 0x18427487c51016) (w 0x15c0b78043002a 0x1cb2001c5d10d62 0x204c4f4874f0122 0x514317805f0006)) (q (w 0xfc018805d01fe 0x406d804b0082 0x9400c85df10de 0xbbc11481a08003) (w 0xe42de808d12ca 0x38c07f874d13ea 0x177c43787cd136a 0x1eb44a484d91a86)))) (q (q (q (w 0x14e425b4003800a 0x46c22e80711c32 0xa8c6344015810e 0xe2421e85ff002e) (w 0x141428389b50a72 0x24dc3e5881b0ed6 0x21bc35287a909de 0x182436b85df0cba)) (q (w 0x46c50b8014802f 0x174435880170722 0xe66a185df10de 0x3fc020c39110f5) (w 0x20d44da804d0f52 0xc01c87cf0182 0x3140e685df10de 0x401789551a86))) (q (q (w 0x14bc5c489490362 0x1eb40128019084a 0xde46604003800a 0x5745f780fd01f6) (w 0xde1b18409006e 0x1c1457485c30935 0x1b843588e330e56 0x35a201cc7f50ba2)) (q (w 0x20941b6818501d6 0x27d41cd815d006e 0x14e4038874d10f6 0x1eb42ef886f022a) (w 0x7a01bc0050f9a 0x1db43828cd708c6 0x210c01c803711b2 0x174437e87f5107a))))) (q (q (q (q (w 0x1c402084ee803f 0x1f2c41d85390a06 0x1b5c2ef886f0092 0x1f40ec40378c12) (w 0xe600280c1106a 0x140e68115006e 0x3fc613862e8083 0x177c43780370092)) (q (w 0x4041c64037839a 0x7f40238013068a 0x1aec3b78da11a6a 0x208c3fb884900d2) (w 0x19dc01b80c10f2a 0x1043d185d10dfa 0x9400c801f000a 0x229a009c0030002))) (q (q (w 0x62415e8dbf093e 0x400c80030026 0x90c0024003839a 0x7e12280048027) (w 0x1201bc3150009 0x2c240024041863a 0x11e2c480048087 0x12024c1190009)) (q (w 0x454002404b822e 0x17e1748004809b 0x12030c3190009 0xbc4002406385da) (w 0x19e177800480cb 0x12037c3250009 0x1eb4002407385e6 0x1de3d1800480eb)))) (q (q (q (w 0x1203cc24d0009 0xb94002407b848e 0x1fe190800480fb 0x12041c2e70009) (w 0x35c002408591e6 0x23607380048117 0x12047c0970009 0x3bc00240938266)) (q (w 0x2664a78004812f 0x1204ecb890009 0x2e0c002409f830a 0x2ae0c880048147) (w 0x12056c1e50009 0x333c00240b19882 0x2d600885f08167 0x1205bc2610009))) (q (q (w 0x217c00240bb8392 0x30e32380048183 0x12062c7030009 0x286c00240cd83ae) (w 0x3460f48004819f 0x1206bc3c50009 0x7ac00240d984ea 0x37e0f6800481bb)) (q (w 0x12070c2930009 0x297c00240e58a5e 0x3a60f7800481cf 0xc22075ce4d0009) (w 0x25a400240118022 0x3be44c800481db 0x1207ac5630009 0x234400240fd8a6a))))))) (q (q (q (q (q (q (w 0x40e14d80048203 0x12083c9e30009 0x77400241098692 0x7600e8004821b) (w 0x12087c8df0009 0x59400240af815e 0x44e20e80048223 0x1208ac55d0009)) (q (w 0x694002406b80d6 0x4666e48004822f 0x1208dc1df0009 0x3984002411f943e) (w 0x20441948832800b 0x1744358883d0f22 0xf243538609112e 0x16a091c0030032))) (q (q (w 0x16e037811b08de 0x14f40be82a30f35 0xd543f687c50f12 0x35422e8b7f0d9a) (w 0xe4404e89490362 0x140424a85050a0e 0x1ac424085271106 0x5a06ac1cd0ba2)) (q (w 0x56c5bf845d0036 0x3543e587f3101e 0x42e886b10cee 0xac0918075039a) (w 0xc012805b0032 0x1f3c5118038802f 0x5c0e685df10de 0x117405d40178246)))) (q (q (q (w 0x25842778b7f0722 0x1ac402b80530a06 0x6e30486d70ba2 0x8d436680b507a9) (w 0x13405d808108ba 0x177c4378121023a 0xae44183950722 0x1ef43ad82a50c95)) (q (w 0x1dbc6d0894712f6 0x1a4293850b0056 0x1fdc40988351092 0x6c3e787951046) (w 0x5c2e886fd0cee 0x73400080190246 0x46c45340038006 0x36fc3d4849f0722))) (q (q (w 0xc0c482bd1a86 0xe0008019039a 0x1f043e788cb0e39 0x1c470c8539002f) (w 0x27406182f51bf6 0x177c437842501ca 0x309c06587c48037 0x21bc2e886b1136a)) (q (w 0x182436288970bbe 0x3fc31783c90d4e 0x28c6a1801b00ba 0xac4da87ce8057) (w 0x17407f85df10de 0x6e0518d430036 0x1c409580f71335 0x1b7c6fd809f1caa))))) (q (q (q (q (w 0x1fc49380bf0172 0x43c032807301de 0x118c6e8402b809a 0x1f043ea87cd0eba) (w 0x174437e802b00a2 0xc00d85df10de 0xae00c80250002 0x210c3b684e91021)) (q (w 0x134240810c8073 0xaf46a18dbf114e 0xc00d802b0312 0x1bf436b80250002) (w 0x600c85d10c12 0x71456e856b0bb9 0x1bc073846f1146 0x35940084003809a))) (q (q (w 0x1fec3b9838902b6 0x1f4c2e886770bbe 0x13bc24885050a0e 0x541c889371106) (w 0x1ac401888a3027e 0x1b5c2ef886f0ba2 0x3fc6cd40118c12 0x7344208011002b)) (q (w 0x211c2ef886f0006 0x3d2001c0190002 0x7cc08980470846 0x1dc03a81011292) (w 0x21046e9884e8023 0xae30486d70037 0xac1c8801510f5 0x37c0bb8a3b108e)))) (q (q (q (w 0x642ef886f005e 0xc03b81cd0002 0x405280010292 0x1adc03e8b568007) (w 0x52400140158b0a 0x52408880038002 0x111400240318002 0x25c433826f0de2)) (q (w 0x400c848b014a 0x30aa002c0030062 0x288c00e405180e2 0x14e2ef87d310de) (w 0x38c29c8051050d 0x1d72028c65d10de 0x1f3c3e287d509d2 0x15e114803f00a2))) (q (q (w 0x1f543e6895d0f81 0x1443bd87c70f9e 0x1cc17a822900ae 0x24462e405180ca) (w 0x177c4378143117a 0x1f040fe875c80af 0x26d43bd87c70faa 0x14407f804d00ae)) (q (w 0x1402985df10de 0x400c80030062 0x1604183508007 0x122c55d814b0022) (w 0x44400c80030002 0x1d4c12c87728023 0x1403a81011292 0x400181510296)))))) (q (q (q (q (q (w 0x63c071818c8063 0x36fc6a2804d06e2 0x265c03b80311a86 0x4600880030032) (w 0x4455d803f0129 0x6740e540118006 0x22c0d4817709b2 0x182436b84ef0722)) (q (w 0x1344fa80350a06 0x350c6ca8b0b0312 0x252400a8b63114e 0x52c0e6807500ee) (w 0x3ea00ac097057a 0xb2401a81e301e2 0x1cc047807f0dbe 0x3654585804d00ca))) (q (q (w 0x25c00a80db1a86 0x4001814b0022 0x6ea000c0190916 0x1dc0e840039bea) (w 0x560dd80070023 0x20c064837d052d 0x1d400a80ff00be 0xe2018c1bb03ce)) (q (w 0xc400a804d0076 0xc00581cd01ae 0x4d2001c0010032 0x6ec0f38a9313fa) (w 0xe00080030222 0x5615c84b301d9 0xe00081610005 0x6600080a91576)))) (q (q (q (w 0x33c04280270225 0x642d280150576 0x2a40018d951a86 0x302440b40018002) (w 0x21a001c7d31072 0x10c02c83a91986 0x1a9c001401580ee 0x1c041b640198792)) (q (w 0x9e51d88b7020a 0x108c20f81770032 0x1dc00080f50832 0xc6021848b004a) (w 0x2420f85570af1 0x752004c1f3004e 0xd8201acb770b9a 0x15e401a87b7098e))) (q (q (w 0x13404180030832 0xf2435385d10d62 0xc402581770012 0x454245802500ee) (w 0x62001c0430002 0x2dc0f9818f0832 0x17c03e8025008e 0xe02180770006)) (q (w 0x26c23480d10211 0x31c046855113f6 0x2608f80ef0ca2 0x18cc72283e10aa1) (w 0x17403980c71bf6 0x3ac039401981de 0x15bc017403180c6 0x6740bf80550126))))) (q (q (q (q (w 0x1e436f8dff1bf6 0xc0128031003e 0x240814003822a 0x37ec4fe80c51c8a) (w 0x2c2c02680ad0142 0xcc0688d951a86 0x52c00081150086 0x63c1b8818c803f)) (q (w 0x284071802d1a8a 0x350c5858dbf009a 0x265c00f806b1b2a 0xe00080030296) (w 0x2cc02180090189 0x10c01980d91c8a 0xbc2878597022a 0xe02004c0030002))) (q (q (w 0x1ad200fc3d1138e 0x104139816701ee 0x5a409786b4804b 0x94033826b01f2) (w 0x3a40d780290042 0x42c2d883e11a1e 0x153c2a6894907e6 0x640168115176a)) (q (w 0x14cc036802f0a1e 0x7c01e836306ce 0xb40448009022a 0x1ad200cc0010006) (w 0x16c4010816701f6 0x68c6f580e907e6 0x28ec016854f0a9a 0xd9c1b5853303e6)))) (q (q (q (w 0x4540418177004e 0xc000802f0012 0x64025804d0112 0xb41b480190166) (w 0x34a00cc0010006 0x330c2a680f30786 0x143c058800f09ae 0xdb200fc067005e)) (q (w 0x11ac26a86a9037e 0x7c0038bb501ba 0x7440c780c70842 0x454017850f0132) (w 0x640018001000f 0x233c103401f8012 0x1f343e2877d06e2 0x22f431789b5184e))) (q (q (w 0x12402585df10de 0xbc287801f01fe 0x7e00480190006 0x36c6a1804d000d) (w 0xc0048019003e 0x16b408b40038002 0x2cc02180c11bfe 0x2bc68740078086)) (q (w 0x2c400784b30013 0x4440bb80750232 0x3e0448df502c2 0xd8200cc1610011) (w 0x1d400780190966 0x40b080070222 0x2ac0e8400f8006 0x16403b80150752)))))))) (q (q (q (q (q (w 0x640708dfe8033 0x7e0038161005e 0xd8443b84b3052d 0x1dc0e8807b019a) (w 0x7c0b0800700ea 0x3c0058161003a 0x4e2000c0030002 0x3fc42d811303ce)) (q (w 0x21bc054804d1a86 0xc000804b0bbe 0x102c07180168003 0x1032001c0711c32) (w 0x52c002400780fa 0x252418f8538800b 0x2e03a80370fa6 0x6a007c4391a1d))) (q (q (w 0xe4400789490162 0x1b5c005800310f6 0x7341e486090c0a 0xbd4062800100ea) (w 0x41c04a400380ce 0xe05e80031576 0x5443b980611bd9 0x2fbc24e84bc801f)) (q (w 0x44c1c5837b1476 0x31400084870006 0x44001c0010046 0x2c0004017818a) (w 0x3c1e4860500ce 0x11409088908017 0xa8c10e882b0f3a 0x1c1440b88470372)))) (q (q (q (w 0xbd43fd87d30df6 0xc1e4869d0c0a 0x19c0058017014e 0x4011800b1576) (w 0x2e845ad400380e6 0xdec51d8183030e 0x408982530716 0x408982030086)) (q (w 0x1a005c043090e 0xc00580130086 0xe44015400780ea 0x10c0e680ab017a) (w 0xc03e800b000e 0x10c03b81d1000f 0x2c063818e8017 0x10c0018077000e))) (q (q (w 0x1e02180108007 0xe00080030045 0x2e07e810f0dbd 0xe00180af1bf5) (w 0x28ec10185590979 0x22007c38b06f6 0x10c0178d6f0962 0x19c00080030013)) (q (w 0x40fb89490162 0x1d40018043090e 0x252400781130026 0x1d4001800103ee) (w 0x22007c043090e 0x3c0018001002a 0x64001400980ce 0x1a008c00f0086))))) (q (q (q (w 0x442cc89490026 0xc000800f0012 0x1ca003c04300ea 0x147c02740098016) (w 0x31408786df03fe 0x1c000800319fe 0xbc0f08d6e8017 0xc67f800900ca)) (q (w 0x8c00580070002 0x3fc0a040038002 0x146a140078006 0x160018007009a) (w 0x3400280b30005 0x81590002 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h23 h31 h43 h44 h48 h55 h59 h61 h79 h88 h95 h97 h107 h109 h112 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u42 := (R u48 (R u44 (R u43 Z2224 43) 44) 48)
  have u36 := (R u48 (R u44 (R u43 Z2228 43) 44) 48)
  have u60 := (R u48 (R u44 (R u43 Z2229 43) 44) 48)
  have u12 := (R u48 (R u44 (R u43 Z2230 43) 44) 48)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4091,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1094 18),(R u48 Z2026 48),Z3333⟩,⟨Z330,(R (R Z1363 u31 31) u59 59),Z2499,Z3620⟩,⟨(R u15 Z619 15),Z1507,Z2753,Z3875⟩,⟨(R u82 Z902 82),(R (R Z1796 u97 97) u107 107),(R (R Z2989 u42 42) u60 60),Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,(R u109 Z2097 109),Z3454⟩,⟨(R Z403 u88 88),Z1394,Z2594,Z3697⟩,⟨Z694,Z1534,Z2787,Z3903⟩,⟨Z951,(R u109 Z1892 109),(R u127 Z3045 127),Z4015⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4160 u60 60),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1265,(R u109 Z2306 109),Z3505⟩,⟨(R u65 Z447 65),Z1436,(R Z2646 u119 119),Z3784⟩,⟨(R u15 Z735 15),(R Z1628 u31 31),(R Z2880 u55 55),(R Z3925 u12 12)⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z3194,Z4035⟩⟩,⟨⟨Z261,(R u18 Z1302 18),(R u48 Z2344 48),Z3582⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z1471 u31 31) u61 61),Z2700,Z3826⟩,⟨Z817,(R u98 Z1735 98),Z2940,Z3946⟩,⟨Z1063,Z1988,(R u127 Z3258 127),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4099 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1120 82),Z2041,Z3341⟩,⟨Z342,Z1369,Z2525,Z3637⟩,⟨(R u15 Z632 15),Z1512,Z2761,Z3882⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2995,Z3993⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u98 Z2151 98),Z3462⟩,⟨(R u1 Z408 1),(R (R Z1420 u12 12) u60 60),(R (R Z2616 u55 55) u59 59),Z3724⟩,⟨Z712,Z1539,Z2794,Z3912⟩,⟨Z962,(R Z1901 u97 97),(R u127 Z3057 127),(R Z4019 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4164,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1274,(R u109 Z2313 109),Z3545⟩,⟨Z455,Z1440,(R (R Z2673 u36 36) u60 60),Z3793⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1644,Z2897,(R Z3933 u12 12)⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R Z3200 u61 61),Z4043⟩⟩,⟨⟨Z293,(R u82 Z1319 82),(R u109 Z2362 109),Z3589⟩,⟨Z546,Z1490,Z2719,Z3837⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1740 98),Z2947,Z3954⟩,⟨Z1070,Z1999,(R u63 Z3268 63),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4109,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1176 u88 88) u95 95),Z2053,Z3395⟩,⟨Z375,Z1381,(R u34 (R u18 Z2551 18) 34),Z3665⟩,⟨Z652,Z1516,Z2769,Z3886⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,Z3003,Z4007⟩⟩,⟨⟨⟨Z172,Z4152,Z172,Z172⟩,Z1247,(R Z2166 u108 108),Z3467⟩,⟨(R u1 Z423 1),Z1425,Z2629,Z3758⟩,⟨Z719,Z1545,Z2802,(R Z3916 u60 60)⟩,⟨Z970,(R u34 Z1911 34),Z3106,(R Z4027 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),Z1283,(R (R u109 Z2323 109) u125 125),Z3561⟩,⟨Z498,Z1446,Z2681,Z3799⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3937 u12 12)⟩,⟨Z1043,Z1958,Z3222,Z4047⟩⟩,⟨⟨Z300,(R u82 Z1329 82),Z2374,Z3595⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1497 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨(R u18 (R u1 Z838 1) 18),(R u43 Z1763 43),Z2958,Z3958⟩,⟨Z1076,(R Z2010 u119 119),Z3317,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4113,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1181 u95 95) u119 119),Z2064,Z3420⟩,⟨Z386,(R Z1389 u95 95),(R u98 (R u82 Z2577 82) 98),Z3682⟩,⟨(R u109 Z664 109),Z1529,Z2779,Z3899⟩,⟨(R Z940 u23 23),(R Z1877 u45 45),Z3013,Z4011⟩⟩,⟨⟨⟨Z187,(R Z4156 u60 60),Z187,Z187⟩,Z1259,(R u43 Z2185 43),Z3493⟩,⟨(R u65 Z440 65),Z1429,(R Z2641 u119 119),Z3764⟩,⟨Z723,Z1552,Z2871,(R Z3921 u12 12)⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R (R Z3120 u108 108) u128 128),(R Z4031 u23 23)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),(R (R u109 Z2327 109) u125 125),Z3577⟩,⟨(R u15 Z524 15),Z1455,Z2693,Z3811⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),(R (R Z2933 u59 59) u61 61),Z3942⟩,⟨Z1052,(R (R Z1979 u47 47) u55 55),(R (R Z3226 u125 125) u128 128),Z4053⟩⟩,⟨⟨(R u15 Z315 15),Z1341,(R u48 (R u44 Z2448 44) 48),Z3615⟩,⟨(R Z615 u108 108),Z1502,(R (R Z2747 u119 119) u125 125),Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,(R Z2963 u125 125),(R Z3982 u23 23)⟩,⟨(R u18 Z1083 18),(R u48 Z2019 48),Z3324,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4093,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),(R u48 Z2031 48),Z3335⟩,⟨Z332,(R (R Z1364 u31 31) u59 59),Z2511,Z3632⟩,⟨(R u15 Z620 15),Z1508,Z2755,Z3878⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R (R Z2991 u42 42) u60 60),Z3987⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4145,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,(R u109 Z2109 109),Z3456⟩,⟨(R Z404 u88 88),Z1395,Z2597,Z3706⟩,⟨Z695,Z1535,Z2788,Z3906⟩,⟨Z952,(R u109 Z1893 109),(R u127 Z3049 127),Z4016⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4161,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1267,(R u109 Z2307 109),Z3521⟩,⟨(R u65 Z449 65),Z1437,Z2647,Z3787⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z1629 u31 31),(R Z2881 u55 55),(R Z3926 u12 12)⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),Z3197,Z4036⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1303 18),(R u48 Z2345 48),Z3585⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z1473 u31 31) u61 61),Z2706,Z3829⟩,⟨Z820,(R u98 Z1736 98),Z2941,Z3947⟩,⟨Z1064,Z1991,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4106,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),Z2043,Z3352⟩,⟨Z345,Z1370,(R Z2537 u97 97),Z3639⟩,⟨(R Z643 u45 45),Z1513,Z2762,Z3883⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2997,Z3994⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4149 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1236,(R u98 Z2160 98),Z3463⟩,⟨(R u1 Z417 1),Z1421,(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨Z713,Z1540,Z2795,Z3913⟩,⟨Z963,Z1905,(R u127 Z3062 127),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4165 u60 60),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1277,(R u109 Z2315 109),Z3546⟩,⟨(R (R (R Z483 u2 2) u12 12) u42 42),Z1441,Z2678,Z3794⟩,⟨Z777,(R (R Z1653 u88 88) u95 95),(R (R Z2906 u119 119) u128 128),(R Z3934 u12 12)⟩,⟨(R Z1021 u88 88),(R u98 Z1948 98),(R Z3201 u61 61),Z4044⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1322 82),(R u109 Z2363 109),Z3591⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1494 u95 95),(R (R Z2721 u55 55) u61 61),Z3840⟩,⟨Z830,(R u98 Z1742 98),Z2948,Z3955⟩,⟨Z1071,(R Z2005 u119 119),(R u63 (R u48 Z3272 48) 63),Z4065⟩⟩⟩,⟨⟨⟨⟨Z88,Z4110,Z88,Z88⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2056,Z3399⟩,⟨Z377,Z1382,(R u34 (R u18 Z2557 18) 34),Z3666⟩,⟨(R u109 Z653 109),Z1520,Z2773,(R Z3895 u12 12)⟩,⟨Z917,Z1855,Z3004,Z4008⟩⟩,⟨⟨⟨Z176,Z4153,Z176,Z176⟩,Z1248,(R u44 (R u43 Z2172 43) 44),Z3488⟩,⟨(R u1 Z424 1),Z1426,Z2630,Z3759⟩,⟨Z720,Z1546,Z2804,Z3917⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z3112,(R Z4028 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),Z1285,(R u109 Z2324 109),Z3572⟩,⟨(R Z506 u66 66),Z1447,Z2682,Z3800⟩,⟨(R u15 Z785 15),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2912,(R (R Z3938 u12 12) u60 60)⟩,⟨(R Z1044 u23 23),Z1959,Z3223,(R Z4048 u60 60)⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1331 82),Z2375,Z3596⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),Z2733,Z3849⟩,⟨(R u18 (R u1 Z840 1) 18),(R u43 Z1764 43),(R Z2959 u125 125),(R Z3959 u60 60)⟩,⟨(R u18 Z1077 18),Z2011,Z3318,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,(R u43 Z2080 43),Z3445⟩,⟨Z388,(R Z1390 u95 95),(R u98 (R u82 Z2583 82) 98),Z3684⟩,⟨(R Z665 u79 79),Z1530,Z2781,(R Z3900 u23 23)⟩,⟨Z948,(R u109 Z1880 109),Z3015,Z4012⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4157,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1260,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3495⟩,⟨(R u65 Z441 65),Z1430,(R Z2642 u119 119),Z3765⟩,⟨(R u15 Z725 15),Z1606,Z2872,(R (R Z3922 u12 12) u23 23)⟩,⟨(R u18 Z982 18),(R u34 Z1923 34),(R (R Z3122 u108 108) u128 128),(R (R Z4032 u23 23) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),(R (R u109 Z2328 109) u125 125),Z3578⟩,⟨(R u43 (R u15 Z525 15) 43),Z1464,Z2696,Z3813⟩,⟨(R u48 Z793 48),(R u34 (R u1 Z1668 1) 34),(R (R Z2934 u59 59) u61 61),(R Z3943 u23 23)⟩,⟨Z1053,(R (R Z1982 u47 47) u55 55),(R (R Z3227 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u15 Z318 15),Z1343,(R u48 (R u44 Z2453 44) 48),Z3617⟩,⟨(R Z616 u108 108),Z1503,(R (R Z2748 u119 119) u125 125),Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),Z1791,(R Z2964 u125 125),Z3983⟩,⟨(R u18 Z1087 18),(R u48 Z2020 48),Z3325,(R Z4077 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4095,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),(R Z2034 u36 36),Z3337⟩,⟨Z333,(R (R Z1366 u31 31) u59 59),Z2512,Z3633⟩,⟨(R u15 Z621 15),Z1509,Z2756,Z3880⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2992,Z3988⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1203 u23 23),(R (R Z2114 u97 97) u107 107),Z3458⟩,⟨(R Z405 u88 88),Z1399,Z2598,Z3719⟩,⟨Z697,Z1536,Z2789,Z3910⟩,⟨Z960,Z1894,(R u127 Z3051 127),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4162,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1268,(R u109 Z2309 109),Z3524⟩,⟨(R u65 Z450 65),Z1438,Z2654,Z3789⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z1630 u31 31),(R Z2883 u55 55),(R Z3928 u12 12)⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R Z3198 u61 61),Z4038⟩⟩,⟨⟨Z275,(R u18 Z1306 18),(R (R Z2354 u42 42) u45 45),Z3586⟩,⟨(R u43 Z532 43),Z1478,Z2707,Z3830⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1737 98),Z2942,Z3949⟩,⟨Z1065,Z1993,(R u63 Z3266 63),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4107,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1126 u88 88),Z2044,Z3372⟩,⟨(R Z348 u79 79),Z1371,(R Z2538 u97 97),Z3641⟩,⟨Z650,Z1514,Z2767,Z3884⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2998,Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4150 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1239,(R u98 Z2161 98),Z3464⟩,⟨(R u1 Z420 1),Z1423,(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨Z716,Z1541,Z2799,Z3914⟩,⟨Z964,(R u34 Z1906 34),(R Z3068 u107 107),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4166,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1280,(R u109 Z2317 109),Z3559⟩,⟨Z486,Z1442,Z2679,Z3795⟩,⟨(R u15 Z779 15),(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3935 u12 12)⟩,⟨Z1023,(R u98 Z1950 98),Z3220,Z4045⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),(R u109 Z2364 109),Z3593⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1495 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3842⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2953,Z3956⟩,⟨Z1072,(R Z2008 u119 119),(R u63 Z3273 63),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4111,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2059 u112 112),Z3412⟩,⟨Z381,Z1387,(R u34 (R u18 Z2560 18) 34),Z3670⟩,⟨(R u109 Z654 109),Z1527,Z2776,Z3896⟩,⟨Z926,Z1868,Z3007,Z4009⟩⟩,⟨⟨⟨Z184,Z4154,Z184,Z184⟩,Z1251,(R u44 (R u43 Z2174 43) 44),Z3489⟩,⟨(R u1 Z426 1),Z1427,Z2636,Z3762⟩,⟨Z721,Z1547,Z2805,(R Z3918 u12 12)⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R (R Z3118 u108 108) u128 128),(R Z4029 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),Z1286,(R (R u109 Z2325 109) u125 125),Z3574⟩,⟨(R Z510 u66 66),Z1452,Z2690,Z3803⟩,⟨(R u48 (R u15 Z786 15) 48),(R (R Z1658 u88 88) u128 128),Z2921,(R Z3939 u12 12)⟩,⟨(R Z1046 u23 23),Z1962,(R (R Z3224 u125 125) u128 128),Z4049⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1332 82),(R u127 (R u109 Z2422 109) 127),Z3613⟩,⟨(R Z613 u108 108),Z1500,Z2736,Z3854⟩,⟨(R u82 (R u65 Z859 65) 82),(R u43 Z1766 43),(R Z2960 u125 125),Z3960⟩,⟨(R u18 Z1081 18),(R u48 Z2013 48),Z3319,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,(R (R Z2089 u42 42) u45 45),Z3446⟩,⟨(R Z400 u88 88),(R Z1392 u95 95),(R u98 (R u82 Z2586 82) 98),Z3686⟩,⟨Z671,Z1532,Z2782,Z3901⟩,⟨Z949,(R u109 Z1886 109),Z3016,(R Z4013 u60 60)⟩⟩,⟨⟨⟨Z194,Z4158,Z194,Z194⟩,Z1262,(R u109 Z2303 109),Z3496⟩,⟨(R u65 Z443 65),Z1432,(R Z2643 u119 119),Z3773⟩,⟨(R u15 Z726 15),Z1617,Z2875,(R Z3923 u12 12)⟩,⟨(R u18 Z983 18),(R u34 Z1924 34),(R (R Z3123 u108 108) u128 128),(R Z4033 u23 23)⟩⟩,⟨⟨Z244,(R u18 Z1297 18),Z2329,Z3579⟩,⟨(R u43 Z528 43),(R (R Z1469 u31 31) u61 61),Z2697,Z3817⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),(R (R Z2935 u59 59) u61 61),Z3944⟩,⟨Z1057,(R (R Z1983 u47 47) u55 55),(R Z3229 u128 128),Z4058⟩⟩,⟨⟨(R Z323 u23 23),Z1344,(R u48 (R Z2459 u47 47) 48),Z3618⟩,⟨(R Z617 u108 108),Z1504,(R (R Z2750 u119 119) u125 125),Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1794 u97 97) u107 107),Z2965,Z3984⟩,⟨(R u18 Z1088 18),Z2021,Z3327,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),Z2040,Z3339⟩,⟨Z336,(R (R Z1367 u31 31) u59 59),Z2513,Z3635⟩,⟨(R u15 Z630 15),Z1510,Z2757,Z3881⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2994,Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1205 u23 23),(R u98 Z2148 98),Z3460⟩,⟨Z406,(R (R Z1418 u12 12) u60 60),(R (R Z2615 u55 55) u59 59),Z3722⟩,⟨Z701,Z1538,Z2793,Z3911⟩,⟨Z961,(R u109 Z1898 109),(R u127 Z3055 127),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4163 u60 60),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1273,(R u109 Z2311 109),Z3525⟩,⟨(R u65 Z452 65),Z1439,(R (R Z2671 u36 36) u60 60),Z3791⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z1631 u31 31),(R Z2884 u55 55),(R Z3932 u12 12)⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R Z3199 u61 61),Z4042⟩⟩,⟨⟨Z287,(R u82 Z1316 82),(R u109 Z2361 109),Z3587⟩,⟨Z541,Z1481,Z2710,Z3835⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1739 98),Z2946,Z3953⟩,⟨Z1069,Z1997,(R u63 (R u48 Z3267 48) 63),(R Z4063 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,Z2047,Z3385⟩,⟨Z353,Z1375,(R Z2539 u97 97),Z3661⟩,⟨(R u109 Z651 109),Z1515,Z2768,Z3885⟩,⟨(R u82 Z914 82),(R Z1850 u108 108),Z3001,Z4006⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u12 12) u36 36),Z4151,(R (R (R Z165 u2 2) u12 12) u36 36),(R (R (R Z165 u2 2) u12 12) u36 36)⟩,Z1242,(R u98 Z2163 98),Z3465⟩,⟨(R u1 Z421 1),Z1424,Z2624,Z3756⟩,⟨Z718,Z1542,Z2800,Z3915⟩,⟨Z967,(R u34 Z1910 34),Z3099,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4167 u60 60),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1282,(R u109 Z2320 109),Z3560⟩,⟨Z497,Z1444,Z2680,Z3797⟩,⟨(R u15 Z780 15),(R (R Z1655 u95 95) u128 128),(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z3936 u12 12)⟩,⟨Z1032,Z1955,Z3221,Z4046⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1325 82),(R u109 Z2365 109),Z3594⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1496 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2954,Z3957⟩,⟨Z1074,(R Z2009 u119 119),(R u63 (R u48 Z3274 48) 63),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4112 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z2063 u112 112),Z3417⟩,⟨Z384,(R Z1388 u95 95),(R u34 (R u18 Z2561 18) 34),Z3680⟩,⟨(R u109 Z663 109),Z1528,Z2778,Z3898⟩,⟨Z937,(R Z1874 u45 45),Z3010,Z4010⟩⟩,⟨⟨⟨Z185,Z4155,Z185,Z185⟩,Z1254,(R u44 (R u43 Z2179 43) 44),Z3491⟩,⟨(R u65 Z434 65),Z1428,Z2640,Z3763⟩,⟨Z722,Z1551,Z2859,(R Z3920 u12 12)⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),(R Z3119 u128 128),(R Z4030 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),Z1288,(R (R u109 Z2326 109) u125 125),Z3575⟩,⟨Z512,Z1453,Z2691,Z3806⟩,⟨(R u48 (R u15 Z787 15) 48),(R u34 (R u1 Z1663 1) 34),Z2932,Z3941⟩,⟨Z1051,Z1971,(R (R Z3225 u125 125) u128 128),Z4050⟩⟩,⟨⟨(R u15 Z309 15),Z1337,(R u48 (R u44 Z2446 44) 48),Z3614⟩,⟨(R Z614 u108 108),Z1501,Z2745,Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,(R Z2961 u125 125),(R Z3981 u23 23)⟩,⟨(R u18 Z1082 18),Z2014,Z3321,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1199,(R u109 Z2096 109),Z3452⟩,⟨(R Z402 u88 88),(R Z1393 u95 95),(R u98 (R u82 Z2587 82) 98),Z3690⟩,⟨Z693,Z1533,Z2783,Z3902⟩,⟨Z950,(R u109 Z1887 109),Z3017,(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4159,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1264,(R u109 Z2304 109),Z3498⟩,⟨(R u65 Z446 65),Z1433,(R Z2645 u119 119),Z3774⟩,⟨(R u15 Z729 15),Z1618,Z2878,(R Z3924 u12 12)⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z3177,Z4034⟩⟩,⟨⟨Z249,(R u18 Z1299 18),(R u48 Z2343 48),Z3581⟩,⟨(R u15 Z529 15),(R (R Z1470 u31 31) u61 61),Z2699,Z3823⟩,⟨Z815,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u42 42),(R (R Z2938 u59 59) u61 61),Z3945⟩,⟨Z1058,(R (R Z1984 u47 47) u55 55),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4059⟩⟩,⟨⟨Z329,Z1355,Z2488,Z3619⟩,⟨Z618,Z1506,(R (R Z2752 u119 119) u125 125),Z3874⟩,⟨(R u82 Z901 82),(R Z1795 u97 97),Z2972,Z3985⟩,⟨(R u18 Z1089 18),(R u48 Z2025 48),Z3328,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
