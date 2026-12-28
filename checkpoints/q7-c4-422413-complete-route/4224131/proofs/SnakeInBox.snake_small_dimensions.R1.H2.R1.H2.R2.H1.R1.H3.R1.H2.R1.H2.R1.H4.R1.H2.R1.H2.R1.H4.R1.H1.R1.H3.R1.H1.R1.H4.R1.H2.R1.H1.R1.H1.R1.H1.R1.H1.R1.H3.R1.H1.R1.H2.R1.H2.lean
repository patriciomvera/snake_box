import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2569732 : Store4 := (node (node (node (node (node (lf 90119) (lf 4094042157) (lf 188022327492678) (lf 3178809)) (node (lf 17043571204103) (lf 1396146674501828630) (lf 827491) (lf 3252619)) (node (lf 100615582834823) (lf 105565801365660) (lf 132507192107241) (lf 12482723870)) (node (lf 121508719730837) (lf 14832738507) (lf 139104127525053) (lf 12885770304))) (node (node (lf 2617434119) (lf 131403384971407) (lf 119311441666201) (lf 3293509)) (node (lf 44533509398543) (lf 35737953558553) (lf 127008828350631) (lf 95667175669776)) (node (lf 119307280507029) (lf 614467) (lf 134706483716307) (lf 14362001443)) (node (lf 88521156264080) (lf 6510223437) (lf 3350935) (lf 14362165334))) (node (node (lf 10268778631) (lf 11879702673) (lf 14966939803) (lf 3490135)) (node (lf 3422740499) (lf 136902151184537) (lf 16175145191) (lf 95667712540696)) (node (lf 1269787) (lf 127007083520135) (lf 136905641320661) (lf 131953073193006)) (node (lf 11745419399) (lf 131955422757008) (lf 3391773) (lf 16643981413))) (node (node (lf 9597722763) (lf 133603213598867) (lf 16980353229) (lf 3506535)) (node (lf 86321931657363) (lf 846779546229620890) (lf 68727060930667) (lf 100066027552796)) (node (lf 33537051025429) (lf 14564335817) (lf 136904768684216) (lf 105565599039546)) (node (lf 1908913) (lf 1744981) (lf 3162411) (lf 138555109113976)))) (node (node (node (lf 1138823) (lf 1433647) (lf 119311441748119) (lf 3350935)) (node (lf 25840603750411) (lf 101717107957911) (lf 1892455) (lf 3473785)) (node (lf 118209782145159) (lf 1581121) (lf 1085498367919587536) (lf 786462)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 139104060407996) (lf 138551351017536))) (node (node (lf 13355786375) (lf 1071953480082833550) (lf 1117012018962530504) (lf 3342667)) (node (lf 114908697059469) (lf 66524816023605) (lf 8781695141208057757862) (lf 9664225296)) (node (lf 101715094462601) (lf 11953940565911115726914) (lf 134156727894226) (lf 16241279011)) (node (lf 352291) (lf 7584096337) (lf 3547567) (lf 138552827412566))) (node (node (lf 13490069641) (lf 132503030849681) (lf 122060556288154) (lf 3318163)) (node (lf 5570453523) (lf 4094124075) (lf 136905372803273) (lf 10201096216)) (node (lf 32437673615379) (lf 126457260597382) (lf 138554908754132) (lf 102266795671606)) (node (lf 15503515783) (lf 47834460741651) (lf 3473695) (lf 133056342933606))) (node (node (lf 11476787339) (lf 3825639475) (lf 1135028616360984732) (lf 3342697)) (node (lf 17044108140563) (lf 35738222026781) (lf 16108069068) (lf 117658213859356)) (node (lf 51131384569877) (lf 14564270217) (lf 942187) (lf 12483076154)) (node (lf 1044936280432230536) (lf 6241820693) (lf 3506479) (lf 1044936280432230536)))) (node (node (node (lf 1105927) (lf 1360113478899417102) (lf 999917878962176198) (lf 3473729)) (node (lf 3154370575) (lf 101167352135846) (lf 1612345848116297766) (lf 3219847)) (node (lf 963870386017198214) (lf 175926222979120) (lf 1085497268139327664) (lf 16107044894)) (node (lf 1288046537603203086) (lf 15906480269) (lf 3162371) (lf 868419))) (node (node (lf 11208417415) (lf 62125695688749) (lf 1117012018828214424) (lf 3490127)) (node (lf 7674638247921714299016) (lf 12953526455) (lf 1908841) (lf 126453501706256)) (node (lf 119307817394313) (lf 14228750536) (lf 133605831098546) (lf 102266258800686)) (node (lf 1368103) (lf 53331750395921) (lf 3522833) (lf 16107044960))) (node (node (lf 1812045835) (lf 132504104607889) (lf 68725987057749) (lf 3490145)) (node (lf 12013723795) (lf 11584825526706189451290) (lf 7315742819) (lf 10201415704)) (node (lf 10537361555) (lf 4899528713) (lf 1693419988130267192) (lf 12214599734)) (node (lf 127005875298439) (lf 133605092925651) (lf 3195173) (lf 16241279082))) (node (node (lf 13624500363) (lf 4094107701) (lf 193520556802128) (lf 3375473)) (node (lf 47832447000599) (lf 35738221912093) (lf 16040911023) (lf 10469851164)) (node (lf 103914654638235) (lf 12175328511995280900106) (lf 2072701) (lf 133053390143546)) (node (lf 58827026554891) (lf 16443416787) (lf 3277107) (lf 58827026554891)))) (node (node (node (lf 4764803079) (lf 131403519221931) (lf 999917328870719638) (lf 3178821)) (node (lf 95667176464522) (lf 1515577) (lf 128108608643271) (lf 83572547584016)) (node (lf 1261038683667218452) (lf 106115490054304) (lf 7852679219) (lf 11677319203)) (node (lf 88521223381137) (lf 183623811153934) (lf 3260675) (lf 16912449603))) (node (node (lf 1188989885655097350) (lf 35737416605713) (lf 14832787611) (lf 3342675)) (node (lf 1204243) (lf 16711622839) (lf 13282160193960349040712) (lf 136349106503696)) (node (lf 7969822190145161576596) (lf 5839052807) (lf 66528306159669) (lf 11677728814)) (node (lf 10846928735012479320070) (lf 132505178579089) (lf 3490073) (lf 15435874405))) (node (node (lf 5033287691) (lf 92487031319405306755432466) (lf 68725987057693) (lf 3342691)) (node (lf 14161436819) (lf 102816351084699) (lf 7181459531) (lf 138548666662936)) (node (lf 12550627475) (lf 14027399367) (lf 136905641107641) (lf 131953610063926)) (node (lf 1368201) (lf 14430134419) (lf 3162407) (lf 136355548954736))) (node (node (lf 112710479093899) (lf 7852171285) (lf 106994141352965631956762658) (lf 3539313)) (node (lf 47830836371463) (lf 106115557187741) (lf 1657386792527921232) (lf 138548935098396)) (node (lf 103914654638221) (lf 6241755211) (lf 68727329235005) (lf 117660629778496)) (node (lf 11678343306) (lf 16443482325) (lf 3424567) (lf 11678343306))))) (node (node (node (node (lf 155655) (lf 7315267629) (lf 188022327492630) (lf 3211577)) (node (lf 25840603766799) (lf 1396146674501730326) (lf 860261) (lf 3375481)) (node (lf 118207768879239) (lf 138551351550138) (lf 132507192107217) (lf 12885426206)) (node (lf 121508719730829) (lf 15906480331) (lf 139104597410012) (lf 131954281152576))) (node (node (lf 9597689991) (lf 792729753094504590) (lf 136903762043033) (lf 3342661)) (node (lf 10035389090457605750796) (lf 66524816023607) (lf 131407143297191) (lf 100065222246416)) (node (lf 88520954929289) (lf 680003) (lf 134706483716275) (lf 786467)) (node (lf 105563922071704) (lf 7583965261) (lf 3449251) (lf 131955757547606))) (node (node (lf 110511187370119) (lf 16174686383) (lf 14161633435) (lf 3539287)) (node (lf 5570224147) (lf 16711622809) (lf 136904835915977) (lf 100065759117336)) (node (lf 17044376608787) (lf 127008023044231) (lf 139104664576213) (lf 133052584837166)) (node (lf 15503581351) (lf 131955422724240) (lf 3359007) (lf 16912449637))) (node (node (lf 11476770955) (lf 102266796662930) (lf 14832738461) (lf 3539303)) (node (lf 117108525703317) (lf 102816283967642) (lf 110016824868412175078228012) (lf 102265050841116)) (node (lf 51129237069845) (lf 15638077641) (lf 1024115) (lf 12482797626)) (node (lf 1515657) (lf 6241820755) (lf 3359023) (lf 1515657)))) (node (node (node (lf 1204359) (lf 26941189316623) (lf 122610110881943) (lf 3375425)) (node (lf 2080497675) (lf 101717107859607) (lf 57731273482311) (lf 3506553)) (node (lf 819738705199775878) (lf 35738222010417) (lf 1085498367919587504) (lf 827422)) (node (lf 8117414157133615939724) (lf 14027432077) (lf 1139544861982818492) (lf 14362001475))) (node (node (lf 10134610055) (lf 1071952929991475342) (lf 977398781112287384) (lf 3359055)) (node (lf 114909770817679) (lf 66524816023577) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 119307280507017) (lf 1679561) (lf 134156727894194) (lf 16643981347)) (node (lf 417827) (lf 6510223377) (lf 3383707) (lf 827488))) (node (node (lf 13490135177) (lf 12953460881) (lf 120960373571738) (lf 3375457)) (node (lf 12013707411) (lf 4094124059) (lf 16712081641) (lf 117657945423896)) (node (lf 32437673615371) (lf 1646665) (lf 138555110105300) (lf 105565330604086)) (node (lf 100617059360903) (lf 63227757748243) (lf 3490079) (lf 136354877866086))) (node (node (lf 13624270987) (lf 4094074931) (lf 1827031) (lf 3391851)) (node (lf 17044108140551) (lf 68723839311931) (lf 16913375436) (lf 10469769244)) (node (lf 51131384569869) (lf 8560262142083443769480) (lf 942139) (lf 126456320278586)) (node (lf 1400875) (lf 7852433429) (lf 3522863) (lf 1400875)))) (node (node (node (lf 1006706695) (lf 1360113478899384334) (lf 8191327264458147414166) (lf 3506497)) (node (lf 96216999387275) (lf 101167352135830) (lf 1612345848116068390) (lf 3342715)) (node (lf 963870385950048390) (lf 106115288670369) (lf 1990771) (lf 16241279006)) (node (lf 157232243359766) (lf 8707854109071898132620) (lf 3187075) (lf 16107044931))) (node (node (lf 13355901063) (lf 35737416622097) (lf 14967087315) (lf 3539279)) (node (lf 7674638256168252850316) (lf 106115288719513) (lf 66528037642343) (lf 9664544784)) (node (lf 119309428072601) (lf 1630279) (lf 2007157) (lf 105564793733166)) (node (lf 30239724199943) (lf 62128917192777) (lf 3326229) (lf 16241279072))) (node (node (lf 2885787659) (lf 1080969475564880016) (lf 53332555767837) (lf 3514795)) (node (lf 14161207443) (lf 103916399648939) (lf 7315742795) (lf 131951596797976)) (node (lf 102814874558603) (lf 7047094345) (lf 206716307144760) (lf 12214640694)) (node (lf 1035927981531652230) (lf 16309199059) (lf 3260709) (lf 16643981418))) (node (node (lf 7453250302387237781643) (lf 7852204085) (lf 23623114832) (lf 3457393)) (node (lf 30238650327059) (lf 68723839311917) (lf 131957436235950) (lf 131951865233436)) (node (lf 121506840682651) (lf 13758980235) (lf 8389566557) (lf 136351925076026)) (node (lf 90068884532266470469812234) (lf 14832836821) (lf 3309875) (lf 90068884532266470469812234)))) (node (node (node (lf 1543626759) (lf 131403519221927) (lf 136903762043093) (lf 3195205)) (node (lf 95667176464518) (lf 35737953558581) (lf 128108608643239) (lf 85771570872336)) (node (lf 1261038683667218440) (lf 106115489988768) (lf 64329148424243) (lf 12214255651)) (node (lf 106113677893785) (lf 183623811121166) (lf 3285391) (lf 14362083414))) (node (node (lf 84122371432583) (lf 62126769446957) (lf 14832722075) (lf 3359063)) (node (lf 1812111379) (lf 136901614297241) (lf 13282196222757368004680) (lf 138548129792016)) (node (lf 7969822186296669536392) (lf 98531217821732469624815622) (lf 68727597867061) (lf 11677769774)) (node (lf 10847144907794593103878) (lf 132505178546321) (lf 3522841) (lf 868453))) (node (node (lf 2885902347) (lf 102816619585683) (lf 12839492372788570325020) (lf 3359079)) (node (lf 29139004497941) (lf 103366643826858) (lf 7181262891) (lf 10469228572)) (node (lf 12550627467) (lf 14564270279) (lf 136905574121688) (lf 133053121708086)) (node (lf 1908903) (lf 133605092909203) (lf 3211559) (lf 138554572243056))) (node (node (lf 112710479126669) (lf 1499191) (lf 106994141370980030466244642) (lf 3277173)) (node (lf 47832447049751) (lf 139101174472891) (lf 1657386792527921200) (lf 286750)) (node (lf 121508719763613) (lf 6241787981) (lf 139104664527069) (lf 12885688384)) (node (lf 12483649674) (lf 14832803989) (lf 3473719) (lf 12483649674))))) (node (node (node (node (lf 286739) (lf 4094009357) (lf 188022327394326) (lf 3391803)) (node (lf 2080514063) (lf 1396146124410372118) (lf 893029) (lf 3424633)) (node (lf 118209782161559) (lf 138551150198940) (lf 132507192107185) (lf 548894)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 139104597409980) (lf 133053792796736))) (node (node (lf 10134560903) (lf 1071953480082866342) (lf 136903762026649) (lf 3162439)) (node (lf 10035389090457605750792) (lf 66524279136281) (lf 1071984270166999238) (lf 102264245534736)) (node (lf 101715631349911) (lf 811075) (lf 134706483585203) (lf 868387)) (node (lf 105563922071696) (lf 6510223433) (lf 3482023) (lf 133055269191766))) (node (node (lf 10268844169) (lf 106114751783057) (lf 122060556353738) (lf 3244381)) (node (lf 3422773267) (lf 1531963) (lf 16712016103) (lf 102264782405656)) (node (lf 17044376608779) (lf 126458200129735) (lf 139104933028053) (lf 136351119769646)) (node (lf 12282290311) (lf 1728595) (lf 3408159) (lf 15435907174))) (node (node (lf 13624254603) (lf 133053122240658) (lf 16980353181) (lf 3211625)) (node (lf 116558702747794) (lf 1548349) (lf 139104396091597) (lf 105563585773596)) (node (lf 33537051025421) (lf 14027399305) (lf 1024107) (lf 117660227125306)) (node (lf 1908921) (lf 7852433491) (lf 3440943) (lf 1908921)))) (node (node (node (lf 1204363) (lf 11142049619144025096206) (lf 119311441649815) (lf 3408193)) (node (lf 25840603750407) (lf 100617327796375) (lf 57731273252903) (lf 3539321)) (node (lf 963853893275631750) (lf 175926223011896) (lf 1085498367919390896) (lf 15435874334)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 1958111) (lf 786499))) (node (node (lf 11208351879) (lf 1450033) (lf 1117012018962530456) (lf 3440975)) (node (lf 6493974569610265067656) (lf 11511056563710617616408) (lf 1071984270166769830) (lf 9664462864)) (node (lf 119307280490633) (lf 1745097) (lf 134156727763122) (lf 16912449571)) (node (lf 811043) (lf 7583965201) (lf 3178761) (lf 15435874400))) (node (node (lf 900803498022609030) (lf 16174817457) (lf 122059885199514) (lf 3440993)) (node (lf 14161191059) (lf 3959840795) (lf 16175145161) (lf 10201333784)) (node (lf 10404224881745549475850) (lf 5436416071) (lf 2039929) (lf 12214362166)) (node (lf 127005875364007) (lf 12470512450370236071954) (lf 3522847) (lf 138553901154406))) (node (node (lf 11476885643) (lf 3557187605) (lf 193520556802128) (lf 3342701)) (node (lf 30238650343447) (lf 35738221977629) (lf 16175194343) (lf 10469810204)) (node (lf 10478020865789331144716) (lf 1663051) (lf 876603) (lf 12483117114)) (node (lf 58827026571307) (lf 14564368595) (lf 3162419) (lf 58827026571307)))) (node (node (node (lf 1543577607) (lf 1360112928808026126) (lf 999917878962176150) (lf 3522881)) (node (lf 96216999387271) (lf 101167352037526) (lf 1612345298024710182) (lf 3416479)) (node (lf 1253401) (lf 869298094524989600) (lf 7852679267) (lf 16643981342)) (node (lf 157232243359758) (lf 5436399631) (lf 3195139) (lf 16241279043))) (node (node (lf 13356032135) (lf 62126769446959) (lf 14967087259) (lf 3162451)) (node (lf 7674638256168252850312) (lf 136902151184567) (lf 66527500755017) (lf 131951059927056)) (node (lf 6789122479188201341064) (lf 5839069255) (lf 68727597867123) (lf 11677491246)) (node (lf 56628540203047) (lf 53331750363153) (lf 3375385) (lf 16643981408))) (node (node (lf 1812062219) (lf 1466419) (lf 68725987057741) (lf 3539297)) (node (lf 12013756563) (lf 103916399648923) (lf 7315742763) (lf 133051108442136)) (node (lf 10537361547) (lf 5436416009) (lf 206716307046456) (lf 126456051843126)) (node (lf 1450151) (lf 14295916691) (lf 3309861) (lf 16912449642))) (node (node (lf 24740957888523) (lf 4094074901) (lf 193520556802128) (lf 3482023)) (node (lf 47830836371475) (lf 68723839311901) (lf 1974385) (lf 133051376877596)) (node (lf 86322065875085) (lf 13691871370) (lf 8389566525) (lf 138550948364346)) (node (lf 102816082649227) (lf 16443449557) (lf 3326259) (lf 102816082649227)))) (node (node (node (lf 2617368583) (lf 96218744414351) (lf 119311441764505) (lf 3227973)) (node (lf 95667109314694) (lf 31339772813337) (lf 131407143526599) (lf 9663922192)) (node (lf 84122774184073) (lf 106115221553312) (lf 7718330451) (lf 12482723875)) (node (lf 106113677893777) (lf 183623408467982) (lf 3293443) (lf 14362124374))) (node (node (lf 9731907719) (lf 62126769446929) (lf 14967005387) (lf 3424599)) (node (lf 3422724115) (lf 12953526425) (lf 136905372803303) (lf 85772107743256)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 112434676543674628493180980) (lf 126455514972206)) (node (lf 10847144912192639614982) (lf 131955422757064) (lf 3244315) (lf 16107044965))) (node (node (lf 5033385995) (lf 133603213631667) (lf 16980353237) (lf 3424615)) (node (lf 46731190542357) (lf 103366643826842) (lf 13355929156955920744490) (lf 10469269532)) (node (lf 837755303000948874) (lf 15638012103) (lf 136905574121656) (lf 136351656640566)) (node (lf 1515697) (lf 16309182611) (lf 3309863) (lf 136355683172466))) (node (node (lf 112160656171146) (lf 31339772698647) (lf 1884387) (lf 3309941)) (node (lf 100615582834835) (lf 139100906021021) (lf 1657386792527724592) (lf 11677319198)) (node (lf 103914386137229) (lf 7315628109) (lf 139104664527037) (lf 12885729344)) (node (lf 3288703019) (lf 16443416725) (lf 3506487) (lf 3288703019))))) (node (node (node (node (lf 9518817198302440800262) (lf 7315365933) (lf 1540278906820018198) (lf 3277117)) (node (lf 3154255887) (lf 101717107957927) (lf 958565) (lf 3449251)) (node (lf 118209782145171) (lf 138551351550108) (lf 132507057856721) (lf 14362001438)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 139104597278908) (lf 136352327729216))) (node (node (lf 11208302727) (lf 1071953480082866318) (lf 136903761928345) (lf 3342663)) (node (lf 79724190736521) (lf 35737953542169) (lf 1071984270166999206) (lf 105562780467216)) (node (lf 119307817394327) (lf 696397) (lf 133605898215603) (lf 16107044899)) (node (lf 319523) (lf 7583965257) (lf 3514795) (lf 136353804124246))) (node (node (lf 110511187435657) (lf 132504104607919) (lf 122060556353690) (lf 3293533)) (node (lf 5570256915) (lf 4094124083) (lf 15638257865) (lf 105563317338136)) (node (lf 32437673631771) (lf 117661167575174) (lf 136355885498580) (lf 138550143057966)) (node (lf 15503646887) (lf 63227757764691) (lf 3440927) (lf 131956831289446))) (node (node (lf 10403045515) (lf 133053390676114) (lf 139103053652125) (lf 3309929)) (node (lf 1237015) (lf 35738222026805) (lf 16913400045) (lf 10469531676)) (node (lf 51131384569883) (lf 15638143177) (lf 1024059) (lf 12483035194)) (node (lf 1908873) (lf 7852499029) (lf 3457327) (lf 1908873)))) (node (node (node (lf 9799024774) (lf 1360113478899417126) (lf 118211661586583) (lf 3440961)) (node (lf 2080497671) (lf 828762948696850582) (lf 1612345848116297798) (lf 3187075)) (node (lf 963870386017198226) (lf 175926223011888) (lf 1085498367650955440) (lf 868382)) (node (lf 17044242358287) (lf 14832738445) (lf 1949918) (lf 15435874371))) (node (node (lf 13355835527) (lf 35737416622125) (lf 1117012018962432152) (lf 3457359)) (node (lf 7674566190327676371080) (lf 11511308765289750364184) (lf 1071983720075411622) (lf 9664503824)) (node (lf 119309428007061) (lf 1745101) (lf 1099011914909499570) (lf 100067235512366)) (node (lf 1315106070263595042) (lf 62128917192781) (lf 3490065) (lf 868448))) (node (node (lf 1138699) (lf 16174686353) (lf 1810525) (lf 3473761)) (node (lf 10403111059) (lf 3959775259) (lf 16712016073) (lf 126454038577176)) (node (lf 102814874558611) (lf 7047028807) (lf 206716307144808) (lf 117659958689846)) (node (lf 127005338427527) (lf 14430150867) (lf 3178789) (lf 16107044970))) (node (node (lf 13624369291) (lf 7852171315) (lf 23623114844) (lf 3285391)) (node (lf 47830836387863) (lf 68723839311925) (lf 16175194287) (lf 126454307012636)) (node (lf 10478164998020038606860) (lf 7181262859) (lf 1702428836518248506) (lf 131953878499386)) (node (lf 58827831894059) (lf 14832804051) (lf 3227955) (lf 58827831894059)))) (node (node (node (lf 2617319431) (lf 97318524510351) (lf 999917878962077846) (lf 3547567)) (node (lf 79174434898054) (lf 100617260679318) (lf 131407277777123) (lf 3383707)) (node (lf 1261021641035644936) (lf 106115490054320) (lf 7852679251) (lf 16912449566)) (node (lf 157232243326990) (lf 183623811153990) (lf 3227907) (lf 16643981379))) (node (node (lf 7305658333200028598407) (lf 62125695688721) (lf 14832787659) (lf 3277139)) (node (lf 7674638256168252833928) (lf 12416639129) (lf 66528037642313) (lf 133050571571216)) (node (lf 7969714099905612644488) (lf 6912925767) (lf 66528306159701) (lf 117659421818926)) (node (lf 56628003266567) (lf 62128917192721) (lf 3424537) (lf 16912449632))) (node (node (lf 2885804043) (lf 63225610002451) (lf 53332555702301) (lf 3162467)) (node (lf 14161240211) (lf 103916399583387) (lf 59930564976683) (lf 136349643374616)) (node (lf 12550643867) (lf 7047028745) (lf 136905641238745) (lf 12214681654)) (node (lf 1515687) (lf 16309215443) (lf 3326245) (lf 133057014022256))) (node (node (lf 86321394720907) (lf 7852236853) (lf 1859683) (lf 3506545)) (node (lf 30238650327047) (lf 95509714816837451367415836) (lf 62129454063665) (lf 136349911810076)) (node (lf 103914386186389) (lf 1679437) (lf 8389369917) (lf 12885450816)) (node (lf 12483674283) (lf 14564368533) (lf 3359031) (lf 12483674283)))) (node (node (node (lf 4764852231) (lf 131403384971431) (lf 136903762043081) (lf 3260741)) (node (lf 1187857) (lf 66524279136309) (lf 131407143526567) (lf 9663963152)) (node (lf 101715094462613) (lf 581699) (lf 7718199347) (lf 12885426211)) (node (lf 106113677861009) (lf 1712209) (lf 3326211) (lf 126458199326806))) (node (node (lf 110510650499207) (lf 12953460911) (lf 14967005339) (lf 3473751)) (node (lf 1812127763) (lf 16711688377) (lf 132506789404873) (lf 10200793112)) (node (lf 7969822190145161560200) (lf 118210990497927) (lf 139104933028083) (lf 11677810734)) (node (lf 12282355879) (lf 114912656949392) (lf 3326235) (lf 16241279077))) (node (node (lf 5033517067) (lf 133602945163411) (lf 14832803997) (lf 3457383)) (node (lf 10182981059645284720658) (lf 103366643761306) (lf 1941613) (lf 95667980976156)) (node (lf 1286173) (lf 13490512009) (lf 136905573990584) (lf 138550679928886)) (node (lf 1450121) (lf 1089988771796639890) (lf 3326247) (lf 138554706460786))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 1982691) (lf 3342709)) (node (lf 118207768879251) (lf 139101174472861) (lf 1657386792259289136) (lf 12214255646)) (node (lf 121506572181645) (lf 14027432139) (lf 139104664395965) (lf 126456722931776)) (node (lf 4094009387) (lf 1761367) (lf 3522871) (lf 4094009387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce23f1c3d70821 0x138a3f2c6ad046e 0x8f43994485890a 0x8d435344e3846e) (w 0xe5a271c4e30d42 0xc9424747e78752 0x6b424847e9863e 0xd8419847eb834e)) (q (w 0x1fbe11e86b88fdb 0x196a3f8c0830421 0x1a5c2e1465b8d2e 0x182a3fac60b0fe7) (w 0x169434447f78d2e 0x18523fcc65f0aa2 0x1fee18886158b52 0x172c18885a70c25))) (q (q (w 0x1ffe0a082dc8ffb 0x183c400c6870d09 0x201618885511007 0x17342a985a90d19) (w 0x20262108330900f 0x1932405c6970bc5 0x203e342880d8d0e 0x204e2a9881188e6)) (q (w 0x192a40ac4b30a9d 0x20660cb88178fe6 0x154a40dc6970d05 0x192a342c5a30d0a) (w 0x196c341481d8d2e 0x197e2d2865e903f 0x17da3fbc7f70bc5 0x1fe4248481b9036)))) (q (q (q (w 0x20861bf87ec8ff3 0x154a411c6970ce1 0x192c2394825901e 0x20a62d485cc904f) (w 0x194c2d7482b832a 0x20b60f582de8b5f 0x178c0ca82110282 0xa4a2e1c5ab0b86)) (q (w 0x72c14a45e384ba 0x97416d482f8202 0x20ce11a83109063 0x20d62f386750b91) (w 0x84241bc103082d 0x20e637e870103de 0x17b241dc261001d 0xa8c13f45ed8d1e))) (q (q (w 0xd641b08416907b 0x210641a8194907f 0x65a3ffc2e50ffd 0x734253484381da) (w 0x211e2118560908b 0x65a424c53f0a59 0x2136187884b8fea 0x213e3c482f90ee9)) (q (w 0x213c17f82fd0ec1 0x21463298650909f 0x215623888538c26 0xc7242bc6750c5d) (w 0x109c09f4859849a 0x18c6329863090b7 0x168c2fc485d8bd2 0x17e640b84708b47))))) (q (q (q (q (w 0x217e0a88155001d 0x1eda302c6950c09 0x188a430c76705fa 0x218e2eb83290b42) (w 0xc3a20ec41d1011 0x16942f3480990a6 0x219630882130bcf 0x154a433c6970bed)) (q (w 0x219c30548699006 0x21b62d385fc90d7 0x18f2437c5cb0506 0x21ce2e388718d0e) (w 0x1a5c31d4875880a 0x171a43bc6830c77 0x16a433c48798b46 0x21b4142487b89fe))) (q (q (w 0x33c089487d8b96 0x16a62d485ea90ff 0x1e9a440c8710c59 0x220e3bc874f0546) (w 0xcc2442c1cd052d 0x18ec325488788c2 0x169e2d385ca9113 0x1ed22e5c4230abd)) (q (w 0x222e3a8877b0546 0x6bc30186910ba1 0x64643a8190911b 0x174c12c859b0be1) (w 0x223e30c83288b37 0x16860d785a10bad 0x157a2ebc0670455 0x56c16f48918a7e)))) (q (q (q (w 0x22560ed85609127 0xb6a44bc2fb05b9 0x192a44cc2dd00da 0x7d4007489b9016) (w 0x105244fc739113b 0x91c18b48a187b2 0x229629f852a9147 0x18aa453c865061d)) (q (w 0x22a632586978d2e 0x12f43ed48ab8736 0x14fc2ad48ad8f9a 0x22c642b85c8915f) (w 0x22ce3d184bd0f3d 0x12b245ac4e50a19 0x18fa45bc1c30982 0x60407248b98cbe))) (q (q (w 0x21d40cb48bb87f6 0x22fe343862c917b 0x23060e684f10959 0x1c02461c1cd0455) (w 0x158c2b3871304ba 0xba437c48c58e2e 0xba437748c785d6 0xba43b848c98ed6)) (q (w 0x12cc24948cb8dea 0x233e3fe8196919b 0xb7a446c88d055d 0x175e2c681f50bae) (w 0x89a468c463030d 0x20d40cb48d383ea 0x76c28748d58426 0x236611f822891af)))))) (q (q (q (q (q (w 0x51c37748db837e 0xa4a377c76b0e1a 0x143a46ec0fd04b6 0x19ca46fc36106ce) (w 0x8cc18848e18b4a 0x23960ab81a091c7 0x239e03180690159 0x143c285838909d5)) (q (w 0x104a475c1e511d3 0xf3c1984413883a 0x7ac12a82da91db 0x11d6407847491df) (w 0x173c478c68f0b21 0x7c4479c1af000e 0x12c42a841ed83da 0x23d617282dc83e3))) (q (q (w 0x23de3e982a30f01 0x23e610887f7061d 0x16462c98591000d 0x164e2d585f70501) (w 0x16ae141881b0aa9 0x182c47dc2e50619 0xa8c36b48fd85ba 0x7bc3a248ff8542)) (q (w 0xa8c39941ef8ee6 0xb9441649018e5e 0x240e1528552905b 0x6d424a447588ea) (w 0x241e1518310920b 0x18aa484c4b30aa9 0x1694308462b9046 0xb942c345a58ce6)))) (q (q (q (w 0xa8c38146738a66 0x221e22e88869047 0xfd42a3490b888a 0x243e4358280921b) (w 0x14cc2c34911861a 0x5642234913889e 0x245e2a38582922b 0xf7a335c6950cd5)) (q (w 0xac418b491987e2 0x247612082289237 0xb9448fc4df0b11 0x248e25f85089243) (w 0x186431ac68f0c69 0x249e2998552924b 0x1552494c4b1091d 0x23ec16e492b8962))) (q (q (w 0x24be17d8586925b 0x1ad2498c50f0f05 0x8d4499c7410466 0x138c49949358412) (w 0x24de15287869267 0x13f249cc3d70899 0x1a1c32e493b89c2 0xc401a8418927b)) (q (w 0x25061f98330927f 0x250e28481e10a19 0x25161fa83690661 0xdd24a3c38306e9) (w 0x954171494980de 0x156c0f2855e9297 0x253e2998550929b 0x17aa4a8c5e70421))))) (q (q (q (q (w 0x75c14945eb90f6 0xa024a9c29710f7 0x23c430c49558b46 0x11f230cc329000e) (w 0x15fc2a548f189e2 0xc6c0ee831892af 0x256e23b852a92b3 0xb8a4aec25d052d)) (q (w 0x218c0d7495f84ba 0x2586172858890c7 0xc1a4b1c4cf0ab5 0x12419849658afe) (w 0x25a61ad834692cf 0x11ca404c80908dd 0x194c33b496b876e 0x25be1eb841492db))) (q (q (w 0x14a241bc41d106d 0xf4c223897187f2 0x133c20f855a92e7 0x10641ad841492eb) (w 0xa04435831092ef 0x1ccc3a2890110d7 0x166c0d749798e5e 0x25ee13785190b37)) (q (w 0x25f60c988730805 0x25fe2c1838309d1 0x64c4c0c81708dd 0x11140a0844f1307) (w 0x11341c08446930b 0x35416a815c930f 0x262e07781929313 0x12b24c6c25d0a61)))) (q (q (q (w 0x11124c7c36306b2 0x65a4a4c4471292 0xc324c8c28110f2 0x14942a3499385ea) (w 0x265e434830c932b 0x143a4ccc24d0a15 0x11ca4cdc58d097a 0x267620288899112)) (q (w 0x143a4cfc19b0631 0x155411689a18962 0xdd24d1c2ab0622 0x205c23949a580e2) (w 0xeac4d4c195134f 0x51c0c949ab810a 0x12cc4088554935b 0x262c07788749023))) (q (q (w 0x19464b68650935f 0xe5a4b6c25d0a55 0x26ce23989b19152 0x21b6140886d0c81) (w 0xa024dac2e505bd 0x26e60c989b790f2 0x101431e880d08dd 0x21cc0cb463d81f6)) (q (w 0x269c0c9480d8806 0x26f61d484f89377 0x3ec43ac8750325 0x270607d86fc937f) (w 0x270e0e384c1094d 0xc724e2c3a508e5 0xea43a049c78496 0x272e14c89969393))))))) (q (q (q (q (q (q (w 0x7144e6c2b70529 0x274617c899e939f 0x64a311c6230651 0x113c23749d38282) (w 0x275e17f899e93ab 0x65a2fbc81d0bed 0x3c44ce481d80fe 0x1906329864093b3)) (q (w 0x64a4edc3490821 0x18544c949dd902e 0x67c18e49df8caa 0x17fe30b85fe93c3) (w 0x278e20880330829 0x11b24f2c9c10501 0x2c24f3c4f90ca2 0x93418b49e9807a))) (q (q (w 0x27b62ff828493d7 0x13f24edc9e313b5 0x3ec0c949ef8752 0x1884324867c93e3) (w 0xcc24f9c3290a7a 0x12cc24749f587a6 0x27e60ee829493ef 0x27ee32688710805)) (q (w 0x15824fec2b10521 0x27fe26284a703ae 0xd1a30ec61d0651 0x280625284a7006a) (w 0x280e25281db095d 0xc32502c4bd0ab5 0x14fc2c14a078c26 0x282e2fc89d29413)))) (q (q (q (w 0xca2506c8871411 0x152c29446218c42 0x2846407854e941f 0x185c07385cd032d) (w 0xe6445484708b9b 0x65250ac0851427 0x18be31786750b92 0x19d61e689250651)) (q (w 0x1132492c8ab08e5 0x3bc4ce4a1782b6 0x286e07d82809433 0x1d024efc9df08dd) (w 0xc3250ec73d13ee 0x197250fc5551006 0x1d0450e87e7117e 0x22fe14889008cbb))) (q (q (w 0x11b250ec2f905b9 0xcdc3f34a21889e 0x28961cf84729447 0x652513c4bd0a11) (w 0xa841884a29810a 0xa4c01882909457 0x28be06580e4945b 0x24ca49cc46b1271)) (q (w 0xfe44ab49338612 0x12e624184b892af 0xcea29ec4870a79 0xc841b8433b863e) (w 0x7ce0d481f286e3 0x96225dc4830975 0x69c0dc42598356 0xf3619183cc8373))))) (q (q (q (q (w 0x6ea0dec1a70379 0x6b423c41bb834e 0x6b60d6847a88f3 0x25ea23dc101139d) (w 0x6a40f6497b890e 0x16762ce800683db 0x1a2cfc59f000d 0x165c00345958b2a)) (q (w 0x1e2cc80068b2f 0x6ba2ccc5cf035d 0x174c0d745cf8ba2 0x6be2ea81ae8ba3) (w 0xca22e9c61b0651 0x1a4c2b743298c3e 0x170634a85c08adf 0x16e22dbc6870b6d))) (q (q (w 0x185c2d845b98ca6 0x16ee30b85ba8b63 0x18922eac68f0cad 0x1a3c2ec46178d1e) (w 0x178634785e08bb3 0x173a2cac6910b29 0x1a442e945cf8d22 0x17be34085ee8ba7)) (q (w 0x18722cbc6810b2d 0x19bc003461b8d02 0x174633785d0800f 0x191a194c66f0651) (w 0x19242ce461d8c92 0x187e32486208b3b 0x16fa2d9c6090b65 0x18242ef45bf8c12)))) (q (q (q (w 0x17d630485f48bbf 0x11e22cfc6090b3d 0xc940d64479864a 0x11e62408478835b) (w 0x26520d6c4810359 0x6ac4bd448187e2 0x188614482628c13 0xc32312c30b0aa1)) (q (w 0x12d4431464785d2 0x192603681f8896b 0x35c329c1f905c5 0x16742f94657801a) (w 0x1a062ff82808cdf 0x14c2343c3ef12e1 0xe72347c52b07e2 0x13b42c746918c5e))) (q (q (w 0x1a5627585088d27 0x65c07c80f50b3d 0x25c617985a090c7 0x13f24bdc5411409) (w 0x8b4187499591c2 0xc444018554939f 0x142411684b11007 0xf142964a318a1a)) (q (w 0x20a40cb4a3384aa 0x12c40d884ac946b 0x18be3178398946f 0x256a51cc085075a) (w 0x126c148495b84aa 0xa440e8800e9477 0x162251ec25d02b6 0x13b42844a3f85f6)))))) (q (q (q (q (q (w 0x290e0fc895e9483 0x1062522c0ef12f9 0x18541864a478686 0x292e3fa830c9493) (w 0x161a526c3f10b0d 0x280c39e4a4f85fa 0x294e078840294a3 0x29562c184df09f1)) (q (w 0x154a52bc02d001d 0x1a0c52cc30d0ce6 0x190c31d861514b7 0x297e33284b894bb) (w 0x2140c84a618b9e 0xcdc5284191866e 0x1bc0074a518666 0x278c2228447019e))) (q (q (w 0x182c4d14a63882a 0x29962e387f31002 0x1514533c4e90b05 0xdb40a0844894d3) (w 0xf141b6844494d7 0x29be0a089f094db 0x169618885a509fd 0x267a538c25505b9)) (q (w 0xbc20c4a738566 0x29de00f833a94eb 0x29e618686150c65 0xcf427684bf0949) (w 0x14341b1850a94f7 0xe6453b839694fb 0x29fe128850e94ef 0xce4202801b0739)))) (q (q (q (w 0x1554139853c9503 0x150c1e885289507 0x2a0e541854e950b 0xe5a543c1c70529) (w 0x12521bcc37b06f2 0x6c2cf4a898372 0x6e1cd839700b2 0x100420280c30799)) (q (w 0xf3400d86389517 0x30e20084050186 0x1994546c4b90a9d 0x21442394a8f8ba6) (w 0x186c322845a9523 0xd0c08184188c37 0x946128831c8c8b 0xe6c1cb805906e1))) (q (q (w 0x2a4e1c280ae80b3 0x298a523c109148d 0x19a2531c46b07ae 0x214c2374a958b42) (w 0x195254cc30d152f 0x11ac2c74a9b9492 0x2a7e0278590953b 0x18a2550c1d1052d)) (q (w 0x4ea00dc0590036 0x15a439f4059945e 0x17740dd4aa38e86 0x2a9e28b8402954b) (w 0x2aa6257835d094d 0x7244cb8299117d 0xb9417d89890e66 0x3c2c185890a66))))) (q (q (q (q (w 0x56c0ab81590706 0x1d1c22384451292 0x1cfc2b687310aca 0x11062208652917f) (w 0x39c4c4c8290325 0x154c4ae868d1557 0x28f4007829903a2 0x1104225814102b2)) (q (w 0x1bf412e852d0a66 0xbec1168978947b 0xdfc2c482550a1a 0x16341ba83830882) (w 0x14b416a858692f3 0xe841f18a8f0a66 0x25f44dd846f074a 0x171c3f988010c96))) (q (q (w 0x25e4225814113a6 0x1cec51e872f01f6 0x15943a384890e6a 0x1bf439f856d0e62) (w 0x1d1439b8aa3117e 0x3ec488497989ea 0xbec39787331202 0xb7c12a825d05ca)) (q (w 0x56c225807105c6 0x1cc42b2874712f2 0x2a8c37e873f0ada 0x26ca4bcc7450e6e) (w 0x11044bf852314a2 0xea42c6873706da 0x5044dd44418e82 0x3ec220844b14a3)))) (q (q (q (w 0x15943a38a3d0e5e 0x1bf439f856d0e62 0x1d1439b8aa3117e 0x11064bc87410752) (w 0xbec3998901132d 0xb7c299825d05ca 0x112c038897f05c6 0x1d144bc844102b6)) (q (w 0x1cc42b287471546 0x194a220c73f0ada 0x110c1c185830a4a 0x97455048bf86ea) (w 0x25f407380fb0e5e 0x22fc22481410dfa 0x1cc42b28747001e 0xf741e2873f0ada))) (q (q (w 0x1ccc4808a5c92f3 0x28f617d82de92ff 0x1bf407d840312fe 0x1124038895f0e5e) (w 0x1cdc3a2897902b6 0x15b439885650e8e 0x2a8c22083c50e7e 0xa4415b810c92f3)) (q (w 0x7e400481c712ba 0xb72547c25d05c6 0xbec550c5870a4a 0x1cbc07d840312fe) (w 0x25e421f86fd151e 0x1d1422083c507ba 0x15943a38aa30e6e 0x110639f856d0e62)))))))) (q (q (q (q (q (q (q (w 0xea414c882508d9 0x127c3a085330522 0x9744c686930a5a 0x26044f848258b1e) (w 0x2a3e0a086fd12f3 0xa7c0dd82590509 0x17741e683e50aa6 0x1c2ce86390be2)) (q (w 0x100c54081430b3e 0x1a5c31d88010326 0x192c32688290bfe 0x1bf407d846f0caa) (w 0x11341b68375009e 0x1cd4412872f151e 0x144c39b87450e32 0x15b43988aa30912))) (q (q (w 0x119436f8461089e 0x1cfc2b287470882 0x14b42bf82dc853f 0x23c2ce8aa49503) (w 0x65c14281450286 0x97439780fb13e2 0x20a42ff8a8104aa 0x10d437e846f0caa)) (q (w 0x1cdc38c8735053e 0x15b43988aa30912 0x110423286df089e 0xa7e39f85650e8e) (w 0xa445488299140d 0x1ccc3a0849f0752 0xbec2c786930a56 0x97416e82e50afe)))) (q (q (q (w 0x27ee4fd846e940f 0x192c31d89c10805 0x1cbc3a083a908da 0x10cc21c8a070d26) (w 0x1104227829f078a 0x15942b687470e62 0xa7e55187370e7e 0x1cc4220c56d0e7d)) (q (w 0x281e23e898c9383 0x2a8c14f8a8f9382 0x1d1c2b2873e954b 0x2abe03881f8955b) (w 0x2ab44bf82fb05be 0x190c41489d30896 0x2a9439780fb080a 0xcdc3a289c10dfa))) (q (q (w 0x270639b829f0e7a 0x1bf2552c15705b9 0x2a3c39783370c7a 0x1cdc14f873d089e) (w 0x11ba31ec9c11546 0x15d418649c188b2 0x24041864a8f8aa6 0xb7c17282fb0e66)) (q (w 0x112445f807112be 0x186245fc6430c2a 0xde422983a50116 0x3d42378473032a) (w 0x1b7c37e801113a6 0x5040ad8157001e 0x1cfc2b68731117e 0xf7438c87350e76))))) (q (q (q (q (w 0x18fc42b86431052 0xf1420088710c9a 0x250a1bcc73d066e 0x11cc2be88bf873e) (w 0x272412e82dd0a56 0x2a8417d897f08e6 0x1cfc23e856d0e62 0x2ab41bc858d087e)) (q (w 0x21c43268aa30e8a 0xcdc31e83c50802 0x275439b829f0e7a 0xf1420088710c9a) (w 0xa7c39e83370c7a 0x39c20c429f8e6e 0x18f6548867686f3 0x994171467789f2))) (q (q (w 0x25fe19f84169203 0x11f429882d50b11 0x10c408184190686 0xcac19783830e8e) (w 0x3c39f89490aca 0x1bc220873102b2 0xf5c5318447088a 0x272614f846b1546)) (q (w 0x19fc24283271505 0x80c13985a10cda 0x200427f88150aaa 0x279c327864d11c2) (w 0x64a101c4b308da 0xa9414044858bf2 0x19b612a825d0e5e 0x14c42bd8a4108f9)))) (q (q (q (w 0x19542ff866d0a5a 0xd9c07386c108de 0x104420c842106c2 0x1c416f4a41889e) (w 0x20ec2bf815b1272 0xcf423e85310a52 0x221c52083d7067e 0xf5c2358745155a)) (q (w 0x1cf4412872e9483 0x14b4299881508ea 0x19342ff88010cda 0x39c23686c10caa) (w 0x113c20884190842 0x134432e44758752 0x1cec10189e709a6 0x1cf425983a90e32))) (q (q (w 0x11d4199833d0e82 0x1d045568571110e 0x2a8c28983d71482 0x272422784410e62) (w 0x80e14f874508d6 0xf7a14fc15305bd 0x1002220c44901ae 0x36432b4475878a)) (q (w 0x1a5232ec3df0caf 0x19b619584ed097e 0x35c34ac3750891 0x1c664a483df001a) (w 0xc3239dc25d0521 0x269417146738ce6 0x80e1018738904b 0x2726231845f0661)))))) (q (q (q (q (q (w 0x160a520c2b5062d 0x106c1984a6389ca 0xd6c500441b883e 0x10941984a01894a) (w 0xb0418e4aa1884e 0xfcc1c387ec9563 0x2ace0c0813e8fdb 0x1582220c4410889)) (q (w 0xbac1864ab58582 0x2ae60a88446956f 0x99255dc9610619 0x2af616d82df01aa) (w 0xa5a425c84b0619 0xae42b04abf84b6 0x1cba561c4c51583 0xae416186c101e2))) (q (q (w 0x2b1601989688d83 0x2922563c3dd0a61 0x12f423e4a4985ca 0x2b2e349847c9593) (w 0x1112566c0ed0325 0x2822567c38d0706 0x137c4f34ad188c2 0x221c3a08a090752)) (q (w 0x279e2588367097a 0x26ea569c1a3016d 0xdd42254ad58752 0x11ac567841a95af) (w 0x97416e4ad987ae 0x106c56c8ad095b7 0x9744f2872e95a3 0x100a4f2c29904aa)))) (q (q (q (w 0x279429683c50d82 0x195432585ff0c76 0x2b6656887370a7e 0x13b456ec24f0a1d) (w 0xea41d587410d42 0x1cc456c846d073e 0x1ce44f3855d0ada 0x80c5518aad0a7e)) (q (w 0x28cc20149e78e7e 0x182c433863b0502 0x1b0415c872f061a 0x157414c82bf0e66) (w 0x113c2c382e5098a 0x2b4439b853f13ce 0x1b061018aa3155a 0x282427287e70e81))) (q (q (w 0x123c443833109b2 0x27942ae84b106ce 0x215c32f856d0e62 0x1004321863f0bfe) (w 0x14a429583c507da 0x1b0439e847d066e 0x14fc39f8ad10e6e 0x1ce41018aa3155a)) (q (w 0x1cc629f894c8d83 0x80c5568aa30d82 0xcc42728a088407 0x1ce61e988870d83) (w 0x253239ec0090215 0xfc4198473f8a8a 0x279653483308e83 0x218e0ca814510c5))))) (q (q (q (q (w 0x11224f3c65109f9 0x39c0cb4a339392 0x2a8e240858a94d3 0x1682407c80f08dd) (w 0x3ec0cb4aad8476 0x2b7e1c0894095b3 0xc62570c0d5088d 0x15042944ae3857a)) (q (w 0xf740ac844c95cb 0xcac197842895cf 0x250c1c184ea95d3 0x14bc16a844695d7) (w 0x14be2a183d30b0e 0x2ae2576c61f0cf9 0x28442394ab987ba 0xcbc27289169423))) (q (q (w 0x1314161856095df 0x2bce15c855c95e3 0xcbc2744af5898a 0x2be632884fe95ef) (w 0x265a52ac53314a9 0x20ec16e4afb8a6a 0x2bfe078828295fb 0x2522580c0ed1321)) (q (w 0x3641ef4b0387da 0x2c1e15f8560960b 0x13942c185570a11 0x2c2e1fa85489613) (w 0x279e1db89e712d5 0x1242586caf908e5 0x34c0074b0f88ee 0x73c23e4b118062)))) (q (q (q (w 0x13440d64b138452 0x7d416f45158a2a 0x277e22c89de962b 0x2c5e17a84591011) (w 0x11c258cc2ab0eb9 0x1a5c1cd4b1b8caa 0x2c7e036800e963b 0x2a62590c5670e91)) (q (w 0x1fdc1084b238556 0x2c962b287568fef 0x2c9e0a4814b0b3d 0x2ca615482ef0619) (w 0x22d2595c22f0b31 0x8bc0d748b58772 0x2cbe0ab82de965b 0x2cc61fa83ed0a51))) (q (q (w 0x12b2599c0950451 0x7ec1154b358386 0x112406b8444966f 0x22f607788bc9673) (w 0x10ba59dc8a90731 0x2a0a216c42d065a 0xaf418e442f95da 0xb7259ec24b15db)) (q (w 0x53c0c44b3f84c2 0x12cc401414f85fa 0x207c2494803846a 0x20ec563481f8aaa) (w 0x70c1124b41801e 0xb7c06a82da9687 0x9642b3853c968b 0x17ce13785f30cfa))))))) (q (q (q (q (q (q (w 0x158c3b3825d0f65 0x221c2234b478ace 0x2d2e0d882129693 0x6c42d54b4d8b52) (w 0x2d3e25284af0962 0xefa2f5c5eb0425 0x1c42244b5186fe 0x2d5614682e296a7)) (q (w 0x14c25abc0d1001d 0xd6c1a44b5984c6 0x14c25adc419082a 0x7fc4794b5d87ae) (w 0x2d661eb8b5896bf 0xa525b0c1f51201 0x206c1404b63839a 0x2d9619e83309037))) (q (q (w 0x252a0dbc1b711e5 0x28aa4a5c28503d6 0xd7420b4a2b846a 0x15fc2a4441786ce) (w 0xb401784ae96cf 0xf7c1f7844896d3 0x6d43d64b6b942e 0xcc41e98b4896db)) (q (w 0x11745268b4896df 0xe7c4d04a4d865a 0x2dc626485089343 0x2dce04380910d39) (w 0x13fa5bac3370735 0xea433b4b77875a 0x61c18e83068cef 0x2db65b6875096f3)))) (q (q (q (w 0xea459dcb3b08e5 0x2df607d840296f7 0x17f25bfc0910e0d 0x1bca5c0c3a91522) (w 0x2e0e3b78711028e 0x2e163b385670f6d 0x26425c3c1dd0ab9 0xf5c2944b8981f6)) (q (w 0x1c0c53c8a229717 0x29e638387110e1a 0x1c0a5c6c3a90731 0x14742474b8f8122) (w 0x113c51f451d8802 0x16344a44b9189be 0x8940338a569727 0xb7c5a28a57844e))) (q (q (w 0x2e5e0ac8a56972b 0x16242c283f90a8d 0x72c08082969733 0x14ac347854a9737) (w 0x2e7e2778224973b 0xd1a407c80f0aa5 0xcdc3bc4ba19552 0x75c1124ba38efe)) (q (w 0xccc2574ba583ba 0x2ea64548472974f 0x13a25d5c26505b5 0x16140fc838d09de) (w 0x75c1114bad8b0e 0x23c42954baf83ba 0x2ece1db88109763 0xe625dac4ed11bd))))) (q (q (q (q (w 0x13c45ad4bb78d2e 0x11344c383749773 0x2ef60e582969777 0xb725dfc3ab08e5) (w 0x13b423e4bc184ca 0x2f1629f85849787 0x13a25e3c06b1271 0x36416e4bc9871a)) (q (w 0xc725e5c159089a 0xf742964bcd857e 0x2cfc06b852c979f 0x16145e4858697a3) (w 0x2f4e17d831a9793 0x2f5620a89e30215 0x2f5e5b481cf0451 0x3c5ecc1c11665))) (q (q (w 0x3a5eec1f517b7 0x89c5efc0950126 0x2541114bdd97ba 0xef25f0c2410382) (w 0xef61c483630a0e 0x141e01580310451 0xa445ab8be38b1a 0x221c2c44be5852a)) (q (w 0x2fa60ed855c97cf 0x2fa42a483f51129 0xf0419583c297d7 0xf0e2b4870e8783) (w 0x7ea5f6c3a908e1 0x2e940fdc22900d2 0x13ea5f7c1dd03ae 0xbf45974bf18966)))) (q (q (q (w 0x2fd617d831697e7 0x2384187892109f9 0x11cc32a864f0c2a 0x248e27689229243) (w 0x5725fbc56d0e1d 0x15a43894bf980de 0x1c3c5fec53f17f7 0x2bfa600c94d17ff)) (q (w 0x195438381b50bfe 0x11bc20d86fd0e1a 0x143c27284ef09da 0x77435f86ff0a22) (w 0x132c14c82c30572 0x2bfe3f68709089e 0x1c3c57f8bfd0ab9 0x2fd257fc4cb1802))) (q (q (w 0x2e4c2874bfd857e 0x294c23983c5073e 0x182c309863b10a2 0x1afc37f8707061a) (w 0x774172841b0e06 0xa6415f82c30572 0x160c2ae858709ca 0xf0c3894c038996)) (q (w 0x2bfc5ff8c028787 0x2ffe1268bf495ff 0x2bfe6008aff0e11 0x161a600c56b0e25) (w 0x2fdc3804c03910e 0x301e15f855c980b 0x1fea604c3bb0661 0x55c22347fb845a)))))) (q (q (q (q (q (w 0x303626284a69817 0x1c5a42ec85d0425 0x113c2c44c0f8ace 0x303e60787009823) (w 0x2c40ce806300f9 0x304e195835f016a 0xc7260ac2b50ac1 0x276a60bc23f0562)) (q (w 0x89260cc41106ba 0x3441334c1b80d2 0x8a260ec2950522 0x20e43874c1b9836) (w 0x8a241cc6fd16e6 0x23a260fc1e103b6 0xcdc4ce4c218996 0x30960e1847c9847))) (q (q (w 0xb7416f81f516ad 0x30a6278858e984f 0xc62615c44f088d 0x98a616c2c105f2) (w 0x30be0658a2f05f2 0x1f2618c3a90eb1 0xea44d44c3380ca 0xea42394c358122)) (q (w 0xcac197842a986f 0x2d9e1fc8b669873 0x289a3f1c46b0fc5 0x67c59e4a2789da) (w 0x30b60cd8c2c9877 0x17ca45bc4ed116d 0x13c45a145f38a32 0x2ef60848bbc9687)))) (q (q (q (w 0x2c4a5dcc58d1771 0x11742974b1391e2 0x6de0d381b68a5f 0x26a25ac4830969) (w 0x44204cc0990012 0x2f4204dc10f0016 0x345b0410f84c2 0xeac043839a8223)) (q (w 0xbec2a54b61866e 0x29d60158a7497a3 0x1642461c4f11185 0x24fc1114c3d86de) (w 0x31061d586ba987f 0x892621c3ab0d35 0xcdc2494c4583f6 0x1fc0d88228988f))) (q (q (w 0x312e2b387a89893 0xa52626c3370f99 0x2fa414a4c4f8056 0x314619988c097d3) (w 0x314e3e684b30fc1 0x12ea62ac06b044d 0xeb43564a95952a 0x1f2425987dc98af)) (q (w 0x1f1425987d298b3 0x2e865d084ae98b7 0x14d63d285350f51 0x42a62ec3f10829) (w 0xcdc58e4c5f819e 0xe4403e4b1d8c96 0x318e205842a98c3 0xb72632c0cf05b9))))) (q (q (q (q (w 0x93448d4c678c92 0x31a608282929237 0x11f2635c25d1739 0x1cea636cb9d038e) (w 0xeb435b4c6f83aa 0x181e2e8860698e3 0xafc639c23f062d 0x31de259855098eb)) (q (w 0x167a63cc3d713c5 0x112263dc1450286 0x19042034c7d82ae 0x32060ad82e298ff) (w 0x320e46e882f001d 0xb8a642c0950455 0x32261498c87819e 0x97439d80310525))) (q (q (w 0x323623584189917 0x323e24084390b0d 0x105420c835b1281 0x32461ad84309283) (w 0x151a649c3830891 0x2bde5e48b9915ee 0x11f447883430959 0x325e4788b8a992b)) (q (w 0x313a64ccacf09d1 0xd842b04c4f805a 0x9742a44c9b86c6 0x32760e5822a8a93) (w 0xa42644c25b1911 0xf146154c9f839a 0x2e860e38ba09857 0xa54093840b0219)))) (q (q (q (w 0xc640f081d5182a 0x340fc4ca19482 0x32962b2870e9947 0xe7c1cd4ca78e2e) (w 0x30e19b80c29953 0x1582655c2fb194d 0x16aa656c55d1616 0x7e22d5c2a501e2)) (q (w 0x11ac1a34caf89e2 0x1b403889389963 0x2f5e2c68bd69967 0xadc65ac1bf0529) (w 0x143c27283be996f 0x11bc3d943bf8a16 0x163459c4cb98ad2 0x15144cc85111042))) (q (q (w 0x15742b0857f0afa 0x32ee12689eb0996 0x242a65ec53f0ab9 0x158421189190b1a) (w 0x26642888c9b16a2 0x32f465d855d0afa 0x9342658bcd0342 0xcc24ccc9eb05fe)) (q (w 0x15142888c9b0772 0x132c12689eb0afa 0x2f3619b89ae96a3 0x26645a884cb0ab9) (w 0x2d4617d82da9333 0x2eea4ccc2bf1331 0x15a43b64cbb81b2 0x1b2a660c56b197f))))))))) (q (q (q (q (q (q (q (q (w 0x1d92661c0fb01da 0x3316362870101de 0x330c36180ef0e9d 0x226e44d82109987) (w 0x1f2a663c1b511a9 0x111a664c75d036a 0x11ac1eb89871282 0xd741b387e29997)) (q (w 0xd641b087e2999b 0x1f8c24c8c18999f 0x33341988adf0d0e 0x11ac22389871272) (w 0x24440c449987ae 0x8cc1874cd197da 0xe72669c77b0d5a 0x335e19b8cd58122))) (q (q (w 0x2d7a66cc0fb0505 0x15e109820f00ae 0x20f4248853312b5 0x20042d1893d0aa2) (w 0x18cc4148ad892b7 0xc3a66dc09119ae 0xa841864cdd846a 0x33860e2829499bf)) (q (w 0x3a671c2b50521 0x2c1a672c0ff0206 0x24446a4ce7898a 0x33ae235879a99d3) (w 0x33b61198083119d 0x11ac38480fb0f35 0x17d62fa867e99df 0x138e49a84e30f05)))) (q (q (q (w 0x19fe05981df015d 0x14b249ac2450635 0x243c5154cf184ba 0x704114490f8542) (w 0x33d6228861e99e7 0x25c267bc2ab0619 0x114431142ef85de 0x115467a497188aa)) (q (w 0x33e62278c7c99eb 0x6f267dc0e307bd 0x33f61078211003a 0x6ea597c1eb165d) (w 0x176467e4cff8042 0xf7448a4d018b32 0x341604a800e9a07 0x2aa42578b69068d))) (q (q (w 0x234e04988d296d3 0x1ba2683c59f12e1 0x2440ca4d0988b2 0x343625e855c9a17) (w 0x1ba2606c1c31819 0x113c2224d0f828e 0x2dde11e8b769a23 0x8a2689c19b15d9)) (q (w 0x13bc2c74d1580fe 0x7ee0fd8b429a2f 0x88a5a1c23f1a25 0x3dc2c84d138362) (w 0x2a844bd83309a33 0x25ee4cd83b90776 0x266e23884df1821 0x184c470885109fa))))) (q (q (q (q (w 0xe345504c118c22 0x14fc2af8bc50b0e 0x1d942b687a09a37 0x347e1db879a9a3b) (w 0x652690c4330a59 0xb340c94d238fe6 0xb1c4aa4d258fe6 0x255616581930b8e)) (q (w 0x2b343f9860b19bd 0x3496692860a9a4f 0x1582694c5d90b31 0x1394695c4cb1542) (w 0x131423e4d2d8586 0x34c618085869a5f 0x28a2699c53f0b0d 0x34d623886551052))) (q (q (w 0x23a269bc4c51979 0x1e8c4598d3989da 0x312c3b248b38f3e 0x237c1c683309897) (w 0x20040f84d3b8a1a 0x34f613e819683e3 0x84268cc0f31a31 0x6b424a4d3f845a)) (q (w 0x350e1f3853c9a83 0x3516276898f1245 0x1cda6a3c67b0a79 0x13146034d498122) (w 0x234044859c9a97 0x353e06c82629a9b 0x34ea6a8ccc30e0d 0xf741314d3b87e6)))) (q (q (q (w 0x11fc2554d538a52 0x355e41a82109aab 0xa52604c3b91811 0x182c073880b1696) (w 0x1e825a5c30f109a 0x141c5ab4d598aca 0x7345b182911836 0x2f9660d8be49ab7)) (q (w 0x3a5f3ca7d17cd 0x78465e4d5d81fa 0x248e1dd89229abf 0x3586172844f0b0d) (w 0x143a6b1c1b10925 0x12b225fc4bf0776 0x15826b2c42b06b6 0x359e15d84c3084e))) (q (q (w 0x2b1a6b4cd4d1659 0x24642c14ac784be 0x12cc3128bf09ad7 0x35b60df8c1c8c4b) (w 0x6c46b7c0e70529 0x8426b9c1971ae3 0x35d63c48233010e 0x1f4c6bbc5650fc1)) (q (w 0x35ee151830c9af3 0x1d626bec7890ebe 0x2024186823d0546 0x35fe23786550c2a) (w 0x1b826c0c2331011 0x307c4744d838546 0x9626bfc2e51afe 0x29c441e466f8cde)))))) (q (q (q (q (q (w 0x17fc11481b11afe 0x2b62538c46f0caa 0x29c43818d7f810a 0x29c623786551052) (w 0x265a6c2cb250ebd 0xb741728d878ae6 0xc342bc85529b13 0x20f4433860b0d06)) (q (w 0x6c41518d8904aa 0x15943c04d898452 0x33626c4cd891b17 0x1c5c15184730bee) (w 0x29c46c487891882 0x17de6c282290362 0x35e2538c3ab104d 0x17de0d281570bee))) (q (q (w 0x2e243f9825511f9 0x1c4247ec2a315b2 0x155411e84b111d2 0x2b6438182a30622) (w 0x18544148801164a 0x1fc5df86550c9a 0x1d7c47e87169b13 0x23f603f8d890f12)) (q (w 0x2b646c4c7f314e1 0x363e3ae87151b1b 0x1fc6c7815711f9 0xa6c11c81ae91fb) (w 0xbbc6c8c30d061e 0x182c238897119ea 0x364e56c87f30c96 0x17de0d288fd0bed)))) (q (q (q (w 0x84247ec233120d 0x16a4416c30f105a 0xeac23986550c2a 0x1d2c37f82330106) (w 0x36564288bbe920f 0x36343814d978c26 0x36665b98d9711fa 0x241e6cc8157120d)) (q (w 0x241c38a80831b1d 0x6942fb8203120f 0xa8c6cb83108bef 0x206640c84729b33) (w 0x3ec6cdc3ab010a 0x2c946cc87031b3b 0x2144674d99845a 0x1d7c38b82a301f6))) (q (q (w 0x36661168d990f12 0x366438a80851b1d 0x39c65b45f78bee 0x8326ccc1971b1f) (w 0xb7c14a81eb0362 0x65c172814101ce 0x16a4414830f032a 0x36246cc420d8c2a)) (q (w 0x83432a8bbe9b13 0x362410182331b33 0x7d46414d9f994a 0x1fc5b98203044e) (w 0x39c5434d9f9b3e 0x1a5c5b081970efe 0x195432582031052 0xeac04284731b12))))) (q (q (q (q (w 0x2f926c4cd9f0e06 0x6fc60d4d9f8396 0x368e6cf800f1b43 0x19546d2cc4108e5) (w 0x80c0418233041a 0x36243c487171b46 0x7d414f4d8991ba 0x8aa641cc83053f)) (q (w 0x32dc0fa80e7103a 0xc3c381800f03aa 0x18544148c8305ca 0x8b446e8bbf0caa) (w 0x20c6cc481d905e 0xa42641c203045a 0x207464181d5118a 0x158c3c2481d9b12))) (q (q (w 0x1e240ea873b1907 0x12b240ecd89103a 0x20742fb4d898666 0x15e42374d99834a) (w 0x192c2bcc553061a 0x171c3f988010c16 0x182c34185789b4f 0x15e62fe886710a2)) (q (w 0x312656c8c4919b1 0x2bec4cb853b04b1 0xb7400382e50be2 0x15400e8255018a) (w 0x27c466c82810282 0x15e434e80fb15b2 0xb1435182a31b4e 0x1a9c35d869f0d52)))) (q (q (q (w 0x39c2f186b6800f 0x195441481970ac6 0x1cec2b186b68bc7 0x1ad428781db1b53) (w 0x178c239839f0752 0x1a746d186a116e6 0x1a840ea8da88d43 0x1ae40038da391ba)) (q (w 0x1ae26cccd990d76 0x366415b85f7000e 0xbd457d8712800f 0x31245ee86db167e) (w 0x2c941518da70af2 0x277c36d45f78482 0x2c941518da713e2 0xc322fbc5f70282))) (q (q (w 0x182c4f8846f02ce 0x17f443385a710a2 0x200449581e897bb 0x312466c85c70362) (w 0x1be438b82a317ba 0x11418385f70ebe 0xc1c16e45f78482 0x8b428787da9b33)) (q (w 0x155418884b109ee 0x1fcc1cf88010c16 0x13de0c989bb0b8e 0x2b64202839508e5) (w 0x184c3f9863b10a2 0xb741728d7d0c16 0xa0412a84f70282 0x1c5c15180fb17ba))))))) (q (q (q (q (q (q (w 0x35e26bec75f0df2 0x17de00381990bee 0x16726c5cd8b0f11 0x65407c80f5028a) (w 0x20a40488da9832e 0x8bc1548655035e 0x116458b89df08de 0x1d4c38d874d0dc2)) (q (w 0x165c2de814c9b57 0x6cc04480c51b5b 0x65c0c986e70dba 0x15e44ef8cd90502) (w 0x36ac15180fb1b4e 0x1b6c15189de8367 0x36620d9c1b30dfe 0x36ae140814104aa))) (q (q (w 0x13de07d8bdd09ee 0x2f7616281b31af9 0x2b644f881431a99 0xa6c32a8b2d1052) (w 0x116458b89df08de 0x36be0488ad89afb 0x1bdc3ae8d7d0e29 0x1e5c3e0872b0fc2)) (q (w 0x362c2fb820317ba 0x8aa2fbc0070332 0x3c0fa8093037e 0x274a6bec82f11ba) (w 0x158c37a49d381ce 0x36646d9c25d1b63 0x65c41a82149b6b 0x6c407381eb106b)))) (q (q (q (w 0x36de148829305c6 0x36ce10180911b66 0x56c0078c8b1b61 0x35f446e86db1b66) (w 0x366412e87d09b63 0x1e542ce8b2c9b67 0xa4c12e87290f7e 0x22404680e701ea)) (q (w 0x3a6dcc1950326 0x1c4c6ddc15b1916 0x15946d981411b72 0xaa432a88290ac6) (w 0x116458b89df08de 0x35f410188dd1b62 0x36e61e28cf09b63 0x22aa6dec5690fa9))) (q (q (w 0x22ae19a89c5074a 0x9746dfcdbd0fbd 0x35f410180911b6e 0x36fa6e0cdb10e2e) (w 0x37040ad800f1916 0x36da6d8c8dd1b62 0x80c12e8dc18122 0x37162b187dc9b87)) (q (w 0x1f8438a8d7d1b86 0x3a6bec1991b62 0x15a43e94dc382b6 0x35f46dd8dc78fba) (w 0x35f646e81991b62 0x3662641c25d1905 0x20a4641829313a6 0x1b9422c846f0caa))))) (q (q (q (q (w 0x35f438189d38f12 0x17de00381990bee 0x1b8436f81dd1891 0x369c2bc82c50366) (w 0x6ce14c89df0db6 0x2a3a2bcc9df1b69 0x195432686151002 0xe9468346df8532)) (q (w 0x1b7c23784730116 0x64c0ca80f901ea 0x1b6c0d985790282 0x369c37386ed0dba) (w 0x6ce6c5829913be 0x1be43c4829909ed 0x13dc15b875e89ef 0x1bda0d9c1b30e2e))) (q (q (w 0x6cc3c387e113be 0x1c0cc85f70532 0x1c240428b88800f 0x182c3f98d7e89ef) (w 0x1c2416e82e5061a 0x222c0ab84f704aa 0x235227bc77b0ea2 0x39c0d882330106)) (q (w 0x23741498291113e 0x2d1c17182b708f6 0x55c3bd87090d5a 0x1c35687b709ee) (w 0x158c12c44f7834a 0x219c6d589f08af3 0x3ec4c9860b0fe6 0x1bac38487511116)))) (q (q (q (w 0x36622fbc7b70ef6 0x370a36ec7b7168e 0x2d1c46e82930202 0x17dc36e82b70f6e) (w 0x1e00384f70332 0x18e227bc4cb0eb1 0x31c1e6814d0b7e 0x1b761d586a28b7f)) (q (w 0x1b7e18f8323080d 0x165c12c81a70509 0x7c0a685bd0bde 0x1b7c2028055018e) (w 0xa6c56c89f116fa 0x18ec186875701f6 0x195432586150bfe 0x80a0a6c2c508de))) (q (q (w 0x1fc0d8820b0452 0x3143374597845a 0x15940a640c58356 0x23c062414d8ac6) (w 0xa6c05082850d52 0xc3c18684730b2e 0x18ec30a85ff0c96 0x15407d8b7d0c86)) (q (w 0x2b644f880550b7e 0x158c162814d08a2 0x1aca050c5650eae 0x18d41e680051b22) (w 0x11441a68cf5111e 0x2df4202847308aa 0x1eec07d86df08de 0x536265850e800b)))))) (q (q (q (q (q (w 0x192c2b185650009 0x171c3f988710c16 0x15943ab815f0142 0x28604286b2800b) (w 0x1d5c228c98115b1 0x16f66ab8ad888ab 0x15dc050c0a108a9 0x66422ac565000a)) (q (w 0x18ec23a844a8bdf 0x11cc4d9864b06da 0x17be2f78ca48cdf 0x1b9e07d89b713e1) (w 0x2b6217bc60705ed 0x31040428607934e 0x1c5c0cc86ed8d76 0xa522f7c5ef0ebe))) (q (q (w 0x2a3e093889f83b6 0xaec624c55f0aba 0xb7c031818c9907 0x24cc5b9884c831b) (w 0xa5407382250406 0xb4c0ed81e10996 0x11ec007818d05ca 0x152458580e30ac2)) (q (w 0x23740cc825d1906 0x49c44a418d8576 0x63444ac2930522 0x17bc00382bb02ae) (w 0x6344628894831b 0x63600385ef0576 0x28ba2f7c0831099 0x15062af813b0a82)))) (q (q (q (w 0x27c244ac29b1659 0x11c0584b0b9052 0x15942b187d09a0f 0x1d6427b88e89b23) (w 0x1d5a6d5c22d046a 0x24124bcc56512f2 0x11643784905866e 0x25e60a0856512f2)) (q (w 0x11409d4db5831a 0x155c01985409b77 0x150629184a7095e 0x15042ae8ad51159) (w 0x321410181b50f9a 0x95416c82850362 0x11f22a0c03b0282 0x7242564af195e2))) (q (q (w 0x155c2028333189a 0x1504298852d15e2 0x171c43885a301f6 0x3c6df814113e2) (w 0x56c21f81590a83 0x6940038db50ebe 0x329c00382c3031a 0x321614d859895e3)) (q (w 0x202432a859713d9 0xc2c4a849ed88de 0x159437849518b92 0x26044f68ad89b6b) (w 0x366412a8db505ea 0x23c6d649ed81f6 0x18ec5be4dc98116 0x36d622c8db49b97))))) (q (q (q (q (w 0x27b60c68af113da 0x2c926e6c981032d 0x2a842af49ed93da 0x27b64f68ca4964b) (w 0x2b62652c4590db5 0x3ec048899112a2 0x3c1208bd892a3 0x25443a381f51b9f)) (q (w 0x7ac2b487df04c2 0x95417282df0faa 0x2f6e1308bda9ba3 0x9043ea85690fbe) (w 0x2442284dd383ea 0xc1c16f8dd30406 0xe944ce4dd59b32 0x2cb44264dd7866a))) (q (q (w 0xb7c6e982030122 0x3744488829b060e 0x1cb43e18d9904aa 0x115c6eb861f01f6) (w 0x1f0c3cc8dd508a6 0x6946e8c0fb0df2 0x63457889ed0ebe 0x36624f6c9ed0e2e)) (q (w 0x16c10a4af184ba 0x11ec0074dd38362 0xaec6edc8dd1bb3 0x377e080800e9bbb) (w 0x36cc6eec15b1bb9 0x37626d9c5650ac6 0x36fa6ecc8dd02b6 0x27b46d98ddd15e2)))) (q (q (q (w 0x2b62003c007031a 0xeac0428471102e 0x1e0038d8a831b 0x1eba2f7c2330bdd) (w 0x2bc63db89ed8aca 0x17546a04007800e 0x1eb459581b5066e 0x1ec44c9897b0536)) (q (w 0x8b411a893d0c16 0x2b6442685c70fe6 0xbd439187ab0122 0x2b62391c7b301f6) (w 0x148c25347ab80fe 0x22b425649939a1a 0x310e62184729a83 0x11bc62184591b49))) (q (q (w 0x378611688e89b67 0x378e1d583a90d69 0x1aea050c5650141 0x2840c6c75f031a) (w 0x36d4376875e9bcb 0x329c0cf819b1bca 0x1d7c6bf86ba8ddb 0x39c54387c89b6b)) (q (w 0x20a434b819716ea 0x1f326f2c6550c96 0x65c5ba80e7150e 0x195432588290d2e) (w 0x20c46d82029bcf 0x2146f248db80fe 0x158c35b8db30756 0x31046f34de584ba)))))))) (q (q (q (q (q (q (q (w 0x379435d88db1b66 0x80c44e82e291b7 0x65c0c98b730282 0x39c6d986551052) (w 0xa4c0808de58526 0x23740cf819b11b6 0x379e00386ed0566 0xb7416d8101163d)) (q (w 0x379c65588c50526 0x1c37682b311ba 0x264e25e8992800f 0x1eda003c00715e1) (w 0x13142564de7968e 0x28622780a09bd3 0x6326f5c5650d65 0x286003844f0142))) (q (q (w 0x7d40c6ccf3001d 0x1fc18382df0482 0x1f4407d82611b9a 0x37326f6c5630aca) (w 0x37c62278def8122 0x113c6f6820301f6 0x6642b28757086a 0x1d7a6f6c0070142)) (q (w 0x10d42278ded1baa 0x329c00380a10332 0x5ec0b982dc8143 0x5cc21a8d9882e7) (w 0x28600380a102e7 0x15226eac85108dd 0x1c0508c8307f2 0x28440e8da28a93)))) (q (q (q (w 0x207435d4c838332 0x6640508c83103b 0x274a641c0a1056e 0x320c0d280a11afa) (w 0x37143f049d38a92 0x9744e981b38366 0x5cc2a48c830142 0x23140504549800e)) (q (w 0x28600381730a92 0x66c0cf88db1189 0x5ce05086ed0566 0xb740808de51955) (w 0x10d446e81730526 0x66c0cf86ed0566 0x1e57880070142 0x28615080f11221))) (q (q (w 0x15741f983670855 0x1ec19841738abe 0x1bb604886fe8a93 0x274e3e38cdb0eb1) (w 0x1afa641c0911711 0x1b0a66dc6c31712 0x1b1a58cc8ff1632 0x1afa49bc8ff126e)) (q (w 0x35f61ff8cc301e2 0x3bc6d1c091032d 0x9040df82289bcb 0x6fc4fc82289bdb) (w 0x328e651826493f3 0x23463d4df39a66 0x28bc068813a9beb 0x2534448854504ca))))) (q (q (q (q (w 0x4ea6fbc0450586 0x4ea6fcc0450586 0x8d43ac4dfb81ca 0x37fe0ff82109bfb) (w 0x21442a9891308dd 0x244e30786131002 0x238a700c2f1035d 0x8cc30a820d0532)) (q (w 0x381613780c49c07 0x1624299844f101d 0x37cc16e4e078b0a 0x119417e81571be7) (w 0x34ca704c1a517e6 0x1854443830f05ca 0x12c421384fb0cf2 0x14fc26f855d1122))) (q (q (w 0x21cc56c4e0b846a 0x1d64707cb7d1c1b 0xf14058807f1c16 0x11f427485290722) (w 0xef426284cb03c2 0x37dc09881330aba 0x1bd2705c1990a7e 0x2d12708c6f10ad2)) (q (w 0x384e132800d03f2 0xe0c70ac0d90895 0xb542c084e904ca 0x2a846fb4e139c26) (w 0x382c70984e51c2f 0x163400382030332 0x28242308e169c17 0x38661d489209c2f)))) (q (q (q (w 0x74c0f4822d13a6 0x80c2c6847f1406 0xdb441085090016 0x221c2c1844b0aae) (w 0x1094098813312d2 0x56406c8df7084e 0x382c70b82650016 0x1c1ff8e090332)) (q (w 0x34dc23e41318b1a 0x4ce45287310266 0x27ba0e9cc6705b5 0x8d4187861111c2) (w 0x382e2b487d693a7 0xb0c5924e178f9e 0x15f44e98e1709ca 0x137c10181d305ca))) (q (q (w 0x163400381331c37 0x10d416e4e1d8262 0x34845044e1f8b12 0x134c3ab4d218a7e) (w 0xea456c8b8d09fa 0x1fcc34b88e10122 0x8d4187860b0c22 0x132c127850a9c43)) (q (w 0x388470b8e238b1a 0x38964288c369c43 0x38a61878e278c26 0x34847104e2b846a) (w 0x4c470e8e1f05ca 0x163400382031c12 0x38762b487808263 0x1dfc69b8e2d8f0a)))))) (q (q (q (q (q (w 0x2e241428299036a 0x171c2d180fb04aa 0x38b2717c74b15b2 0x16340038e2f0266) (w 0x4c61018131171e 0x38be3d985690f5d 0xa640da87ad1a6e 0x33bc12a8b89050a)) (q (w 0x1d4456c85c70b46 0x4cc7174e318122 0x4c42c680071c62 0x8d470c41318406) (w 0x109c38888870267 0x80c0cc8df715fe 0x18f631e84fc9c33 0x2bfc38882350752))) (q (q (w 0x2a443094e3189be 0x2bfc71587109523 0x38647188e1f05ca 0x382409887090e06) (w 0x4c6101858d000e 0x7ac44dc89b08e1 0x38262c482df089e 0x3866119808711f1)) (q (w 0x3602719cd2d1c45 0xa8c3514d8185ca 0x2abc2254e358d72 0x55c2c382dd0902) (w 0x2abe5f9846505fa 0x38de3ae8daf0e29 0xea44cac9950b91 0x38e63ec8e37046a)))) (q (q (q (w 0x1d644f882a3100d 0x1c4271dc1330e22 0x182c3f989f10266 0x1d6271ec2a3061a) (w 0xb9471e8e3f8266 0x10d471d85330b0e 0x30444194e3b8282 0x1c4271ec2350752)) (q (w 0x320e1518e3d1906 0xea4413880b0421 0x1d64720c091046a 0x7ac12a8c830dfe) (w 0x1c42641c2df05ba 0x182c3f981331b5e 0x38fc099c2a3061a 0x38ec64182e50b02))) (q (q (w 0x7a26d7c4df1c72 0x3324022824f0982 0xa0414282990362 0xcc271cc75d04aa) (w 0x8b41e9847d097e 0x15f4426852d0a56 0x1f7471c81d305ca 0x3ec2e385a30ad2)) (q (w 0x1c543e98e370122 0x1394101858d0eba 0x38fe266850e9c73 0x204c2a1839f0662) (w 0x161c299824f04ca 0x390e2c6843502b2 0x39162c384810895 0xeec32a87fb0161))))) (q (q (q (q (w 0x113c443846f008e 0x1c403180691c8a 0xa8c72182df03f2 0x268423947fb83a6) (w 0x153c721c24f1343 0x1fcc29988010c96 0x10d40ca85870b8e 0x391e37f858d0282)) (q (w 0x195405885a91a7d 0x221c23780470776 0x18c0348e45089e 0xb7c0f581f900e2) (w 0x1fec37f80911c8e 0x1552023c20303a6 0x184c40088511c86 0x1634151830d0c1e))) (q (q (w 0x14b42b4875a8ff7 0x14a269fc43f05aa 0x1334260847d13ea 0x5140a1859c93eb) (w 0xc3c0ca82a9165a 0xce430a8829061a 0xe7c239866f0caa 0x15a43ad89f50a1e)) (q (w 0x1d5c048824f1a7e 0x1c6c3a686ff0dc2 0x15f42c087fb0ea6 0x139471c804705ca) (w 0x2abc101858d1b5e 0x213422789609a7f 0x24407d823519a2 0x25863ae87150fb2)))) (q (q (q (w 0x4cc186844f152d 0x113c49041338546 0x1d6411a83a91012 0x38ec64182e50266) (w 0x248c664413392c2 0x162412a8887050a 0x1f2a490c75d1c3e 0x142c1cf84c116ea)) (q (w 0xb94426822d0a1a 0x17242d188571242 0x38dc04880fb0b8e 0x24862c6875d0e2a) (w 0xa8c70382e50ff5 0x11cc58e87549247 0x1434285839f0982 0x1bfc048824f12c3))) (q (q (w 0x34fc09989211246 0x10ba58ec2030b1a 0x199454685170972 0xcdc1d483a10ba6) (w 0x1014239846f07c6 0x2004438864b16fa 0x2b6445585c70fe6 0x2e3c3c3874b01f6)) (q (w 0x2c743be87770e06 0x74a58ec2030ae2 0x1fcc305830d05ca 0x3ec4c88ad904aa) (w 0x1dec3a8888b0122 0x2abc0d28b1d0e12 0x80c2c680070262 0x251e03889468263))))))) (q (q (q (q (q (q (w 0x34cc2c489190896 0x119417e81570b0e 0x8d44f74b1d97e6 0x27bc106867893df) (w 0x112a641c091046a 0x13a45e484611232 0x97423d800f00e2 0x23746ee82df05ba)) (q (w 0x36be71983ff0576 0xaec6d7857d1891 0xcc426785609893 0x11841fc82bb1542) (w 0x3a6eec5890b0a 0x56c16a8e07945a 0x38e612e8e169c6f 0x1c440488e371b6e))) (q (q (w 0x388c721c2bb11ba 0x31246ee82e51c56 0x9747164c498406 0x3382724c8991c8f) (w 0x36da670c2bb0202 0x3384007815b1c8e 0x23746248703171e 0x38ba624c2030576)) (q (w 0x3c44c8e4b84ba 0x338615d88dd19c2 0x38cc3d882351695 0x1dec0488ce105ca) (w 0x2c740d28c490e12 0xffc09882bb11ba 0x31262c680070406 0x37ea670cd2d0a15)))) (q (q (q (w 0x37ee1df832d11be 0x393614a81c5001d 0xeec0584ddf9bbe 0x18c0348e4f910e) (w 0x7e40388e45049e 0xb7412e804515ee 0x308a6eccdd905be 0x71c058870d073e)) (q (w 0x3c031806903aa 0xb8c07381231b82 0x97439d8c8b0526 0x15a43e24e5191ba) (w 0x19bc19b8e538f92 0x320c70b850f073e 0xf0c2c084df0b1a 0x395632a84729907))) (q (q (w 0x385c11a83a9041a 0xf0c0488c830a16 0x7540e381db0b1a 0x145c3e44c83852a) (w 0x153c2028403066e 0x7a42588dc71caf 0x171c116880110e2 0xf0c0488197109a)) (q (w 0xffc2c6847f1742 0x48c080828d1cb3 0x1c1728c8301ce 0x396e46e8e370b1a) (w 0x394472d8dc10785 0x1c1018dd91c6e 0x377a72dc8dd0b1a 0x38b26efc8dd1c92))))) (q (q (q (q (w 0x396c6ef8e371ca2 0x312455781a50406 0x4c446e858d000e 0x39141278e4e9bbf) (w 0x1c4031806915ee 0x22640ad825d05be 0x2374022847b001e 0x38dc7258dc09c93)) (q (w 0x377c3848e491c9f 0x694098820311ba 0x16340038c49155e 0x37ea098c131056e) (w 0x19445f64c498b1a 0x2be45f6465193de 0x35643d44af98752 0x2be26efc46b1ab3))) (q (q (w 0x138c44d4af9846a 0x20ca44dc2031bc6 0x84a429cbed10a6 0x16a441488e31a7a) (w 0x395469ec2330c2a 0x1c1c3558dfb8756 0x4c423587790e9e 0x4c4675820316e6)) (q (w 0x39462b187a49c93 0x6542b2805b03e5 0x16a441481b5042a 0x2cac32a88b30bc2) (w 0xa6c1168235045e 0x1e744ef8b1708de 0x2443d484590e42 0x1de43a787070dd2)))) (q (q (q (w 0x33ac459c2c508d6 0x80c0988e490332 0x386402f859e9cb7 0x2714238857712e2) (w 0x195407980f70732 0x34f41d58ced0c66 0x1c1c355888316e6 0x1e6c3bc874f0f52)) (q (w 0x11ac3c5879d0e42 0x220c4ef86e880bf 0x11ac676c7790f52 0x396c02f819919d6) (w 0x2c6a02fc2030262 0xbda58dc3ab1a7a 0x37cc16f4d3d83fe 0xaa469e4df385fa))) (q (q (w 0x16a4471830f0422 0x11ac3bc4d3d8c2a 0x170e2e1860a9cb7 0x3dc13e85a900ad) (w 0x11c4668865501e6 0x137c4ca40578752 0x113c0b38589032a 0x304414d830f00ae)) (q (w 0x8d41d480911c7a 0x12c4256879e80af 0x13fc0d881b50666 0x1a5c47082130736) (w 0xc3c30586111016 0xea411a805705ca 0x1ba40488e330f46 0x1c843bc874f0e0e)))))) (q (q (q (q (q (w 0x9f62c6878b0f3a 0x38f6675819908d6 0x11e22e1c5c30621 0x144c26e85550916) (w 0x171c132866b1002 0x6543488b450b8a 0x13c0a2836f03f2 0x7b42cc85d51a32)) (q (w 0x9544c880f701e6 0x11e6101809103a6 0x1e8423c82ed1531 0x1e2c390874f09be) (w 0x2442e1822f0f3a 0x16345f3448b8406 0xbb4299899689bb 0x1e8422784790b0e))) (q (q (w 0x93c26e84df0916 0x1c843a780570f46 0x170c117879d0f16 0xdc202bc2030122) (w 0x2e345f6837d09a6 0x114c311437d93de 0x122e237847988ae 0x6544e280f718f6)) (q (w 0x184c3f98851032e 0x15c172830d0c16 0x220c38386e90122 0x1e6c3bc874f0f4e) (w 0x80c3c5879d0e42 0x66471e846b00af 0x4c4101805f1c92 0x19545a6829480bf)))) (q (q (q (w 0x19ae2b487a08bab 0x36dc12e8b458f4a 0x11ec46e800f02b6 0x1c1c5a6c091056e) (w 0x271423c4e3d8406 0x6543f985a10c96 0x24417682f102ce 0x39762cf84789c93)) (q (w 0x271405f81450042 0x202c42881950426 0x213430586130fe6 0x39260488e49061e) (w 0x187c3f9864b1389 0xbb40b38b2d032a 0x59e22984570122 0x17e0988e3d00bd))) (q (q (w 0xa52098c2331a79 0x163415b824f11ae 0x17e235805e91af 0xbac69ec0fb0bdd) (w 0x1edc3a886ad0ece 0xeac6eb8d929c7b 0x1da4352877501f6 0x364e3a4871d0ec6)) (q (w 0x1aec6ba82c90bdd 0x2b642e485670bce 0x1d7a6bacb7301f6 0x2dcc6c98d750ace) (w 0x303c6bacd1d1c7a 0x1d9c6c686a49b27 0x8426c6cb730e92 0x8cc2f78e3d8592))))) (q (q (q (q (w 0x15b42f386b31cbf 0x2dcc07d8ad90b92 0x398e2b687569cc3 0x3474732cd8d1cc2) (w 0x137c4e987109ccf 0x34cc5048aff05ca 0x694232856b0e26 0x80c6c98e670e02)) (q (w 0x80c733870900be 0x21745ba4d9380be 0x15b43ea485d836a 0x16842454e678ace) (w 0x1da43b1871d0917 0x3ec6eb82ed05e2 0x24456c87f30c96 0x8bc14d848a9cd3))) (q (q (w 0x192c734884d061a 0x2b646eb87f30c16 0x1da4371809101f6 0x1d24380871d0ec6) (w 0xb2416389508917 0x39ae19b89be9cd3 0x1f3c3e8897b0f89 0x8d437881471cd6)) (q (w 0x15ac734884d045a 0x25ee07d80910ada 0x39ae11a8aff0e21 0x398c4bdc97b17ed) (w 0x664101848b1cdb 0x1d444bd87669cdf 0x364c0cc82031cde 0x35ea4bdc05f1a3a)))) (q (q (q (w 0x182c72f86b91cd2 0x2b642e487f30bce 0x38626c9cb7301f6 0x1a8c4d582cf0596) (w 0x34746c68d930ea2 0x1c246cb88fc9b1b 0x1bfc6c9c7150d3a 0x25ec02f82031b1a)) (q (w 0x2df406486089b1b 0x8bc40088710aa6 0x2b644678b890b8e 0x3ec3b980910546) (w 0xc3415187d29b2f 0x39a42b687f30c16 0x38666cb809115b2 0x8bc72fc5a108f1))) (q (q (w 0xc34187846f0552 0x6543f9860b0c96 0x24417481471156 0x1d443a4875d0dc2) (w 0x38643a9871b0e9a 0x36340cc8c051a3a 0x25ee02f820312f6 0x36363b0856d0f01)) (q (w 0x1db24bdc05f12f6 0x17542394e198aca 0x76c60e45d5824e 0x38643ba853f1cd3) (w 0xaec2ea85610abe 0x25ec04383ab0466 0x175602f82030d4a 0x39a62b088911cd1)))))))))) (q (q (w 0x11cc23783a508f1 0x39be2d3885110c6 0xc4417682f11119 0x311a738c613061e) (w 0x12f460e876b0362 0xaec2b088910962 0x14a4587876a988f 0x32f439c8d0d0962)) (w 0xb0f8a7e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,323979887704922194188543008371870100062239),(3,76171108290306255799656535),(13,6774587275089307034896707971375122),(35,189339732056217831601025689835535432392450920294391873),(43,344406965915366295403471011574279904043094),(44,534854176828931903333271257224),(47,8228112650818930614425),(76,11678122127),(77,117659959230615),(80,3210026235790281293849),(97,6937411062853300199169060640407586),(98,282270278373146871828672757766),(135,1099011912359174291),(136,8929066404873044705419),(152,589389664995419254611488629172004578271246),(153,344406966260221737396453067484519012507695),(166,1121528814340014256),(167,76472675500278829288685715),(179,136129065544251798362395113473633438392349),(185,9187577548526832779416),(198,8781442908837230264458),(200,3800421109395924107281),(214,194621209395299),(215,1819509228529090594),(217,343045836833107745140884962953648839336023),(219,2089335797133173826439968242941962),(220,1324087980348203014),(221,1324114368627269638),(222,1324114369164140550),(233,103366643826862),(246,264949393987766175309473398790),(247,9150422825756194070571),(248,1896143544348737592),(249,10994736881380184383498),(253,8781690612866063130790),(257,1425454),(262,8782746403573205529156259024199694),(296,1085473625417711761),(300,11289920815357093109778),(318,2821383225908148375697576263715138938918846511),(335,846779546028187787),(375,15089999657227778498594),(379,307039355139028688265558638620),(404,14794739153262386675778),(413,12027736550504451858438),(440,1486246156249423882),(444,999917328870719511),(446,61151628041330302333717630304372506634),(478,15906709713),(479,76473450493253091390259344),(480,16107839632),(481,1982494),(486,1522279351851835410),(521,67103316034431699526033558),(523,1049460773398061206),(525,136903762043084),(526,119311441690777),(534,136354006220952),(535,62476231120297846563905718228315865154),(544,8929224051753341321418),(552,3579082729297818148878),(554,39548326135854760032781128951644299295),(570,188030649032774),(572,123314123386407213708361757),(573,12282175623),(576,136355885244595),(578,3579082725447916797974),(581,460568706494774975884276744239),(588,133606300901530),(602,2454431560583041301546289728946210),(604,1621357445551800392),(605,1621361843598311496),(607,8892402627246401388689),(622,9335137998564568301744),(625,8855301942176215605295),(635,1121524412534620214),(643,1071953480082710663),(650,194621410746467),(654,108211478946426867134685254),(663,9335147000266197999803),(666,9298249001915302977622),(670,13724936101522781667380),(672,103679292556985783567568898457702270014434626447908493174436716575),(676,954873082702602381),(695,1837536825339363386),(700,11289970354952994185234),(712,14351864145614343323654),(713,1860017436120989718),(714,14499438098204019736582),(715,130845172359183),(716,1747451634491162658),(717,282280554242613596177798807570),(718,14942159955973048975366),(719,15089733908562725388294),(720,1842027226665943074),(721,3449143),(722,4169432579004432842800),(723,3514655),(724,3547439),(725,4464580488031405129753),(727,3514641),(728,3547409),(729,3350805),(731,3449113),(732,3514649),(733,3547417),(734,26296165934664916056399886),(735,34457485285851971472023562),(736,3416349),(737,465521974451698924828796117006),(741,1121530462063755417),(742,238054401105934),(743,1769969632628015138),(744,1805998429646979106),(745,14499591248083033849922),(746,338958294024548290890235053332137402441786),(747,8228094636420488282251),(748,3186983),(751,3350823),(752,3186987),(753,7160153635281072251067179607392270),(755,3481903),(757,34155991687194967395319822),(758,3186995),(759,2398346971400487747601),(761,1819518576525467666),(762,3055923),(763,623996740285039763058804392023),(764,157786428899408),(767,3547447),(770,3416379),(771,3579060207451390599182),(772,526953045662466066),(778,3547457),(779,3187015),(780,2028448957264014187361744988487686),(781,307039356319737415769300418588),(782,3318109),(783,14942313105852063088706),(784,837771247530205330),(785,15052993570294320398402),(786,7627097171416228316220263823319101),(789,3023183),(791,360328654200455182),(792,3514703),(794,3187027),(797,3383639),(798,508966138030981168),(800,3514711),(802,8523395679382683197575),(803,1441187618846343197),(804,11678343323),(808,4169450602750603173935),(809,842270998531358858),(811,116011027513491),(813,3383655),(814,8929188018558074314926),(815,3481959),(821,14362239062),(822,1135039612752363721),(823,8117261000106970841158),(825,11807055738833969094712),(826,282280555201983913344918634514),(827,62129655578721),(831,936836693155233932),(832,1950089428668399638),(834,231455318769720),(835,133605831188693),(839,133605831123122),(840,333304857412976654),(841,16175128798),(842,999920077246775434),(843,3383631),(848,323985869332382134879259368004096847781904),(864,76473745663681218024734920),(878,819734303528853558),(879,188022327369750),(883,3209985700644520189978),(886,100059182391311),(887,1035930179346415643),(908,8929224051753341321420),(913,186344292125316842927280541753413240682309786668359709),(920,139104933011672),(924,9335174031211086110920),(925,1094477526137757862),(926,819738705199775883),(927,139104932790485),(928,134704336044232),(981,1288108114348269599),(1009,133605160050886),(1010,783705507583754289),(1011,1504264404458881094),(1012,196819561537603),(1013,196819561537571),(1014,14832836817),(1015,9150233644884560453681),(1016,11142049619144025038865),(1017,3383583),(1018,2629919),(1019,1445681871819456526),(1020,36574286156398625823326246),(1021,596754501900097578339226058807),(1022,157784281120816),(1023,102816283074587),(1024,3449209),(1025,4464621029224815722543),(1026,4464634540573453647920),(1027,157788039708728),(1028,436899745752383536),(1029,3383599),(1030,391858249638526990),(1031,544999333096554552),(1032,4464621029226963402808),(1033,544999333096456248),(1034,1693419988130340967),(1035,2892063),(1036,436893146400604174),(1037,1697887849535651862),(1038,23021304880204122664504039387504347270828679503959),(1039,4464580496828504932390),(1040,119311240405195),(1041,864757652734271518),(1042,918845936964616346),(1043,27649646672),(1044,3547423),(1045,238046348001294),(1046,792372905941800154085466693646),(1047,828762948495417479),(1048,1094478076094898346),(1049,1441214007528063023),(1050,1734183115005848895502),(1051,8191322754810400415879),(1052,11142671185718435774494),(1053,1094477525801844870),(1054,11437526296992653131814),(1055,999917328803635350),(1056,166578092195854),(1057,1288059732078305294),(1058,8781695141208057634991),(1059,1121523864993988761),(1060,1139547611231568050),(1061,2398346976348290072590),(1062,2398346971950243561486),(1063,851266649557827642),(1064,3514721),(1065,4169401060404111015983),(1066,176478126571600),(1067,3481935),(1068,132504104665248),(1069,75263048690878600000471176),(1070,31133049948863736691679246),(1071,10537361542),(1072,851266649558089786),(1073,1012721393541574235948121825294),(1074,1445681871819423758),(1075,3383607),(1076,176479737380920),(1077,2398328961401300058134),(1078,1544765462205054998),(1079,1292563883072208918),(1080,3449175),(1081,2810143),(1082,391851652568793110),(1083,3088727),(1084,2547999),(1085,100617260687510),(1086,1292563332980850710),(1087,963870386218524806),(1088,2810191),(1089,9150548936445525671993),(1090,1040432131183337622),(1091,16980353224),(1092,23019135056),(1093,1116998272918749241),(1094,297135834677153679078179749912),(1095,14315123807345938333762),(1096,1139547611231617208),(1097,103366643761291),(1098,1000285777286411092848720338978),(1099,1139516821147631770),(1100,103366643826827),(1101,594269253716439543481719144462),(1102,842269349062525062),(1103,128105454166166),(1104,999917878961684627),(1105,1085473625686343855),(1106,1139547611231699122),(1107,2398346971951317434382),(1108,2892111),(1109,53332153016334),(1110,9298280537558256320614),(1111,1139547611231748312),(1112,2744607),(1113,41875732739395452122928614537767338031),(1114,9335137999662871871633),(1115,132506654916783),(1116,2941271),(1117,121508719665298),(1118,391851652568784910),(1119,132507124990033),(1120,1044962120432017583),(1121,1040432130981970062),(1122,138550747488286),(1123,1134992872366907451),(1124,8486340029205837258813),(1125,8929061886975671803965),(1126,13208413754460270542886),(1127,2398328957551734079502),(1128,7563885732483294199948),(1129,8781492448984833335435),(1130,1771099121151404851214),(1131,72846008816487620311957649),(1132,1071962825931669646),(1133,2810217875899585913774945349057921607201906719),(1134,842274297670213779),(1135,1085498366644265136),(1136,3481969),(1137,1441187618644942865),(1138,842261651407437968),(1139,6494024117452704669832),(1140,1135039613222322352),(1141,1135039613221937328),(1142,118211661627592),(1143,103366642786347),(1144,16040878255),(1145,247607957051759257103510880262),(1146,102816283836477),(1147,1116998267818156087),(1148,2398346971951317467150),(1149,175934544551992),(1150,11806461178466844139537),(1151,1116976274834137143),(1152,8929066404872709161106),(1153,1693419988129865753),(1154,13208332681419566800943),(1155,41209962555020879791190316003952549905),(1156,1693419987928932408),(1157,1139532765609935048),(1158,136355885498585),(1159,34154552728568326877552662),(1160,2398346976349900914710),(1161,11843949209389470851128),(1162,999920077649698963),(1163,9335169527061367455956),(1164,1103514963975757970),(1165,132504104698039),(1166,1071952929722867854),(1167,139102986403949),(1168,2821381867769889972224858013162346558530265135),(1169,5132046388157659428759624653217847),(1170,53331683229710),(1171,206724628684856),(1172,1612416766616289350),(1173,206723823378488),(1174,11806758478171301486648),(1175,1139544860908855483),(1176,71939646493174924548374592),(1177,1080959577744744497),(1178,869298093920878737),(1179,1116998270905163831),(1180,133605092835482),(1181,13577366650333239574576),(1182,3449191),(1183,999917328870465671),(1184,8191349782456284315798),(1185,132507124990160),(1186,134704738697353),(1187,15906463915),(1188,122060556353740),(1189,93698650796001910482845718),(1190,16712106200),(1191,1693488158186733624),(1192,215421214130975408019552419871),(1193,12282380438),(1194,2250768520160596975638),(1195,136355885326525),(1196,12953551008),(1197,8539496118570289373311757392994342),(1198,1094477526070509718),(1199,1094477526070542490),(1200,4888650045272091177974957697581070),(1201,136905573990601),(1202,1103503417627091100),(1203,116561923940489),(1204,119311374540934),(1205,193521630584849),(1206,1099011914909311159),(1207,1094496769738989718),(1208,123315045737123898500644930),(1209,1094498969164882074),(1210,136905573982409),(1211,999917328870744214),(1212,55011880874743293058670623),(1213,67405510514770319869485209),(1214,391858249638559766),(1215,8191327264457543041159),(1216,19261038684),(1217,436899743470403606),(1218,67103131530935220597678102),(1219,122059885224090),(1220,238046348001302),(1221,1288077324264357913),(1222,1094498968359362743),(1223,1071983718934585510),(1224,2066283061724846407694),(1225,616567590700063592867387826342),(1226,1292595222710714416),(1227,544999330948808760),(1228,139104932995265),(1229,12987647341958657744976),(1230,436896997980028950),(1231,869298094524833945),(1232,12987593326255416352865),(1233,931027632500577751654765961241),(1234,13691871403),(1235,19261038672),(1236,436893146400636942),(1237,53328394534929),(1238,1288061931101593622),(1239,391851652568793113),(1240,194069171617862),(1241,53331683262534),(1242,102815746965565),(1243,1292563883072307222),(1244,2066283061724846440470),(1245,436893146400636950),(1246,1657386792527921249),(1247,391851654179446810),(1248,193522435891229),(1249,1085498367583994039),(1250,23623114825),(1251,106115221422225),(1252,14832697501),(1253,833232459302182972),(1254,100616455266454),(1255,175933739245628),(1256,869297544769020057),(1257,4169450602748791193647),(1258,23624130657),(1259,1139516820946133145),(1260,3579060207452397428761),(1261,8486502191785355919560),(1262,194065882890262),(1263,563003284097794077),(1264,869295894964674705),(1265,999917878962176135),(1266,9335174029560409325768),(1267,508966138030718993),(1268,7674638247921714299015),(1269,132504104698040),(1270,1024096),(1271,13577312604388260847663),(1272,1288077325875011610),(1273,2515308503280075497729613917339700),(1274,1099011915916320972),(1275,13208413754460270772294),(1276,1071957328373399694),(1277,436899747228958742),(1278,106115154460838),(1279,1121527164602958040),(1280,8781695141208057913558),(1281,130857387704518),(1282,1121530463808970968),(1283,1094501167382618295),(1284,1139547611231781084),(1285,5718927562596719779862),(1286,1139547611231781064),(1287,9298276039463033012434),(1288,544999333566357584),(1289,436899746759131150),(1290,3579082725450802520081),(1291,999914579554689163),(1292,3579060207452397232153),(1293,11437373169657520209951),(1294,869297544366366874),(1295,544992733879042104),(1296,193528878342224),(1297,12322934004627232448586),(1298,23624032353),(1299,1121528814205984976),(1300,157232243359761),(1301,11806425149669825175577),(1302,101167352135815),(1303,116560246309013),(1304,72846562344924362912047160),(1305,999910181373714586),(1306,238046347968526),(1307,1071983718195601447),(1308,508947441903681553),(1309,8597223194669492920498),(1310,1139516821147566234),(1311,1139540462862344379),(1312,1121502422705299632),(1313,8965959893570152513674),(1314,391858249638559769),(1315,8523395679382683443335),(1316,238056951521336),(1317,157784281153592),(1318,1139532765811146906),(1319,1139544860908806301),(1320,698111273925337110),(1321,1540278906819895321),(1322,111230510447903428141973584),(1323,8781442908838840983698),(1324,113650834099513976659910712),(1325,124531166476045639232266296),(1326,12655605966224876904504),(1327,1765472633627656264),(1328,277330306866276256178634063906),(1329,1139544862318362829),(1330,86749319959964239933218841),(1331,1139544862251253964),(1332,157240296464398),(1333,122060555247643),(1334,122060555313227),(1335,1288114711418036255),(1336,27649646609),(1337,869298094457725081),(1338,999917328870269063),(1339,100957333674372041076719688),(1340,4868347821979087512670609032544286),(1341,1085494518957662409),(1342,1085498367919333552),(1343,8892402627796627103889),(1344,76473524203656097062863002),(1345,113652751979878864227467348),(1346,1139544311555875029),(1347,127005942538390),(1348,886453927976544622506295017478),(1349,12619095225769386475590),(1350,113652309244507547402813512),(1351,8597160120635142447257),(1352,21542740048),(1353,62871706699349633019265160),(1354,297137347494842340577020051490),(1355,21542740060),(1356,436899745752383544),(1357,194068164870200),(1358,1949911),(1359,14352192925980401221638),(1360,136903761952921),(1361,76473708738656327737770163),(1362,103366643826845),(1363,1540295401709166614),(1364,1071983720075436198),(1365,238054401105946),(1366,123616834470152191827386402),(1367,1139547057717362845),(1368,1121502421899804825),(1369,547234786332095281645961289864),(1370,1121523865061171353),(1371,1441220604597854264),(1372,1094496770006950035),(1373,11807055747636974329912),(1374,1089974476467519658),(1375,842273746773524627),(1376,136904768684215),(1377,136904701575351),(1378,119311374540951),(1379,133605830877331),(1380,136905372803299),(1381,16175096030),(1382,1288059732078313497),(1383,130307027779789),(1384,1139547611231625431),(1385,515041091276016255618669183112),(1386,508960086287400982),(1387,990907380433895562),(1388,1288077325875011598),(1389,1094478076094898330),(1390,1085498367650955409),(1391,121510599155912),(1392,999920077649633427),(1393,106115489857689),(1394,1121529913046376658),(1395,1094496768799236243),(1396,136354006221005),(1397,1135039613222125771),(1398,106114684551321),(1399,9335169527061703000269),(1400,2064480),(1401,136905574121655),(1402,136905574113463),(1403,1139547061408891068),(1404,4169432588352093691951),(1405,4612231017208580898872),(1406,8965964399367460831366),(1407,139104932995102),(1408,2066283061724846432270),(1409,999920078119674060),(1410,1089988771796639923),(1411,136904768684225),(1412,626472924403076050965243756749),(1413,1950106471098474522),(1414,508963939007725616),(1415,59488084877572299884955055944655912998),(1416,116009685147786),(1417,1022413884181561479),(1418,846779546028163211),(1419,563003284097728541),(1420,1116992773347090489),(1421,240188175313539363203799195662),(1422,9335174015264543187090),(1423,94018647244934),(1424,102266796220470),(1425,4464548965583463874585),(1426,1121530461325557913),(1427,123615100291544634567647238),(1428,1441220608355999797),(1429,117269494144196338226946082),(1430,122105197422654854925770786),(1431,103366643654699),(1432,133605831155925),(1433,8781442908838572466311),(1434,1071984270166769839),(1435,8781487944834846146698),(1436,122060556288147),(1437,53331683262478),(1438,106113610752145),(1439,1094478076094660755),(1440,1094498966815457414),(1441,106114617417881),(1442,16242098262),(1443,100617327452256),(1444,1139532765609918618),(1445,455617245211614282398937899022),(1446,64684431255909078439157791),(1447,589329282504743856253971128342),(1448,1139516821147631786),(1449,999920075032182923),(1450,6899906535768877908119),(1451,98416425255046),(1452,8966135551548611543186),(1453,8486502191235264069766),(1454,133605831139506),(1455,2028404386888390116771249403281414),(1456,12322888965331752443921),(1457,1040432681274695830),(1458,1040449725651321031),(1459,134706416558269),(1460,8781690634858845749391),(1461,599230082293228958457462407307),(1462,1035927976296177703),(1463,9335146998065966678170),(1464,9187564047075276095689),(1465,9664061455),(1466,1504258906229702670),(1467,1657386792259166225),(1468,5111711970866040685487522242003084),(1469,62128917135374),(1470,1540278906819895327),(1471,117653515919375),(1472,20871782497),(1473,1080966175620202523),(1474,16912957536),(1475,136905574121649),(1476,3209985700644520189966),(1477,134156727894231),(1478,1504264404458881038),(1479,105557411618831),(1480,1139516821147066461),(1481,131406405189836),(1482,8781496958631842013354),(1483,8781492448984833540251),(1484,1139547061408858300),(1485,824256600088977543),(1486,1135043461848514738),(1487,1085464278964977830),(1488,8781690634858845888646),(1489,1035945574924869696),(1490,130854300278954),(1491,1071983720075149383),(1492,22482264144),(1493,8929070911221921038482),(1494,9335151511010368905354),(1495,101716571013262),(1496,1099011915781652655),(1497,4464621029226963206161),(1498,1085494518353567920),(1499,227054520451086),(1500,8818512056613516525702),(1501,122059884806282),(1502,968374537145409671),(1503,23623114769),(1504,8929070911221920907410),(1505,16175194339),(1506,1139547611231781052),(1507,1094492917286953099),(1508,139104597442748),(1509,999910180568653971),(1510,463918592455557145),(1511,134156727500947),(1512,9150688559029829476539),(1513,1139516821147615392),(1514,67103352950441142543122578),(1515,8523413698176957669511),(1516,1071953480082661511),(1517,601710797078850408706309496970),(1518,343044174283866260905994667777462110789679),(1519,96217066512527),(1520,96218677125255),(1521,1004399485672153223),(1522,71939314343690258917744806),(1523,9335137999664952344752),(1524,1121530459983372438),(1525,1135044011536875687),(1526,193521630584924),(1527,130854367469743),(1528,13577348635934797389872),(1529,139100771664029),(1530,1139516821147680944),(1531,483358),(1532,914332989407846546),(1533,16241221662),(1534,1139547607875936432),(1535,1139543209829425336),(1536,16240828446),(1537,139104597115068),(1538,1523742),(1539,136905574121665),(1540,132505379938449),(1541,999920077649698973),(1542,1121527164602957999),(1543,16912957470),(1544,97025631923314147166126128),(1545,515043812207827262307048759438),(1546,1121523865061171383),(1547,106115154436256),(1548,8597218688323234226386),(1549,1071953480082833547),(1550,1089973376754573478),(1551,130857521504398),(1552,1135044011470209200),(1553,463924093772234774),(1554,15235145895),(1555,6936818041062713122950),(1556,15503966383),(1557,122056126210131),(1558,1121502422637977753),(1559,7822288785896996495509),(1560,1080963972637270070),(1561,112163810410637),(1562,508960087361183770),(1563,23623245921),(1564,119311374590104),(1565,12953264273),(1566,117571983898560719302574086),(1567,549710364953938369084457599111),(1568,1134986279256858705),(1569,1585352840405852188),(1570,1071958977708155046),(1571,59488084877571694499644992898460213306),(1572,2821372338367970922802354640482796000332873864),(1573,138552827920470),(1574,1135033558256771143),(1575,101167351849095),(1576,1044962119425318983),(1577,9298276032309361516649),(1578,8781564506578871468171),(1579,79172421288017),(1580,9150675058121249792105),(1581,1117019159009247337),(1582,9039904513996642492566),(1583,819740354534367366),(1584,130302598029450),(1585,8228225254555254980759),(1586,846779546229465235),(1587,846779546229653675),(1588,968375087236792473),(1589,9298276039463032807607),(1590,9298276039460147052711),(1591,1094477526137757873),(1592,1089950282312196177),(1593,106115490054319),(1594,136902151209135),(1595,13872496542763753201720),(1596,1094496769738989703),(1597,123615100178952994481725446),(1598,999920077112828061),(1599,1932092074401251350),(1600,102816283967627),(1601,23112693334027202697639633417422627327550436155439),(1602,117269494144199087408644130),(1603,842270998262898835),(1604,842274297670353043),(1605,1094477526137757831),(1606,118211594469526),(1607,9335169510015715664027),(1608,1117012018828206232),(1609,1067475172243120282),(1610,8560311685525890449543),(1611,1099011915781955759),(1612,131957301952722),(1613,136903225057464),(1614,8781474434036232470663),(1615,1040432681274720431),(1616,616561544299852882825438183558),(1617,1089971177395699883),(1618,702630267856855070),(1619,2064414),(1620,183632468164622),(1621,106115557187614),(1622,1135044011537268920),(1623,131407143067786),(1624,122608969900166),(1625,133605092581515),(1626,101167352111254),(1627,100617059246230),(1628,193530287710300),(1629,999897533902905482),(1630,1139547611231748280),(1631,12483190842),(1632,1523827),(1633,963870386016215063),(1634,963872585039691799),(1635,31131869213123432016953358),(1636,9150620988537844391975),(1637,133605092442262),(1638,133606300901577),(1639,133605092892873),(1640,4169401060402902851606),(1641,11806780977473848311855),(1642,1504242962169978911),(1643,12322888959833321889823),(1644,11437373169657520111647),(1645,55011732994507992415272974),(1646,1441214007528095791),(1647,1441187618913443865),(1648,76473745654672370307563673),(1649,1121502422369714342),(1650,118207768879242),(1651,136904701575361),(1652,216198623187427350),(1653,14966063190),(1654,623996741096719020300161523798),(1655,122601989398551),(1656,1099011913835569335),(1657,1071953480082636935),(1658,122408351372412926619615298),(1659,1441218405574606873),(1660,999910180501299293),(1661,73147908243494456064647314),(1662,91284746525816695934017578),(1663,1324114368627269655),(1664,50180425894264476946820393908281098274),(1665,1094496770007195795),(1666,788210208870621322),(1667,62871559003796005113151628),(1668,7895909093815544946774),(1669,157233317142554),(1670,1121530463808970936),(1671,7895909072372517560347),(1672,122059885199453),(1673,792729753094307879),(1674,1071953480082833423),(1675,16175055023),(1676,117570471175457090184601610),(1677,9335174031207529119897),(1678,14362820694),(1679,963832448436281361),(1680,9335174031210750664882),(1681,227051231723534),(1682,1445687919401754646),(1683,2398346975798534291481),(1684,1328616869145706530),(1685,1121528812058116249),(1686,1139547611097571481),(1687,16712016099),(1688,9335151500565276999836),(1689,1139547611231649980),(1690,3579082725447916797969),(1691,1139547611231740088),(1692,1135039612819660976),(1693,8892402621749917253808),(1694,26296534923593984157933585),(1695,2821381867105012213874358324061170997150801985),(1696,5111783786199394620848090802684006),(1697,13724936101522781741108),(1698,1085497268072161446),(1699,14757953769650516557876),(1700,963865983540518927),(1701,136905574113473),(1702,122406174417886809864421391),(1703,116010960470195),(1704,963870386016665623),(1705,9003105606937009897651),(1706,1089998668676251814),(1707,1292559484488859662),(1708,16913186902),(1709,8781690611767021273263),(1710,824242854582894726),(1711,1139547611231355057),(1712,139104596238397),(1713,1612380482799722566),(1714,589329584920751820179040944280),(1715,1121523314298642585),(1716,16616688747293212372292601788047179791),(1717,76473487377727443424665746),(1718,1089973376754573487),(1719,101167352037399),(1720,101167350997015),(1721,10552366373101231136782),(1722,5111697116492337439624285869432863),(1723,138555109081195),(1724,16913465464),(1725,1441218405574606903),(1726,819738700904062999),(1727,1288077325875011601),(1728,6973306159607962787857),(1729,6715317470896962609180),(1730,16912924726),(1731,4612231005113952993336),(1732,1071984270166507591),(1733,16913006656),(1734,12886425664),(1735,100617059246103),(1736,1982589),(1737,9150233614644098228254),(1738,28790497297),(1739,614074477746186931297359093791),(1740,9298023807094353002650),(1741,53328394502161),(1742,436896996301987857),(1743,71939314343690258917744775),(1744,1071957328440713355),(1745,157233317142550),(1746,1585405616964206689),(1747,10588994114789667512376),(1748,1002817873227291193748928831502),(1749,623997044213572539170964250671),(1750,163425615864559321056148537350),(1751,42041886273540256919050272486303342679),(1752,23021304838008278337960591494194856644705373577281),(1753,1585405617769676897),(1754,86447494081193440946348063),(1755,463045192032744552131226492942),(1756,1099011912292032595),(1757,7969822186296669536401),(1758,16912449651),(1759,16913416316),(1760,56524071293059637711331359),(1761,102814740267142),(1762,136355683213432),(1763,16644980856),(1764,163425615864572832405390508047),(1765,1860034480363200543),(1766,436899743470370830),(1767,1071952928380690570),(1768,23021304838008277769981318744053401430256844726303),(1769,11142585547498675355659),(1770,28790497372),(1771,53332153016342),(1772,5132063704809771598809091552780433),(1773,842274297670213770),(1774,9335174027359238414489),(1775,16913260630),(1776,1135039613222322225),(1777,131951059804241),(1778,1288077325338140697),(1779,138550747488352),(1780,1121527164602728614),(1781,9664700432),(1782,1071957328373358734),(1783,436899744544186390),(1784,995348847117197334),(1785,626472923628083095394839666842),(1786,1012654901145611788609271324687),(1787,626472923480486623156550967441),(1788,9187451410349575798929),(1789,29318849450108159837478926),(1790,8855256846250518388783),(1791,11142108166489272328206),(1792,122105197422659802929315869),(1793,1072112598055007392770637832206),(1794,289712426013869455805281026054),(1795,828762948696686730),(1796,42041622480886404010206984958741176334),(1797,133057014005867),(1798,1544782504635129870),(1799,391858251249213454),(1800,16241623068),(1801,626470808745993715472850641070),(1802,990902980709662867),(1803,16242311280),(1804,12483272762),(1805,42041886285923888515338700945537900609),(1806,12885844032),(1807,9335115473417257050290),(1808,2776772209764991353204463484631213050683580447),(1809,1121528814205919377),(1810,28790628449),(1811,21542871137),(1812,508960088569380912),(1813,508960088569380911),(1814,16241918016),(1815,1982560),(1816,76473745636580445020086302),(1817,9335174030110366048401),(1818,9150404794861318774800),(1819,6973711534159880741010),(1820,1080966727188504688),(1821,42041703697179110246592365591158857775),(1822,11142108172536653406222),(1823,1085498366040285360),(1824,4169401045559495966751),(1825,616566682087007788258357542959),(1826,76473708666588836551614618),(1827,864793945074720832),(1828,16617317571319799604726011854659510301),(1829,102816619585632),(1830,828762946817638538),(1831,467997858921166785953501929503),(1832,133055269281878),(1833,16242229350),(1834,28991823952),(1835,931034281629443043635730505750),(1836,22655974072360464687029397873140734639598201069590),(1837,122608432103488),(1838,16617317571321613030285861654378921990),(1839,2028481148842970340620963707895837),(1840,43524539532361890814877727),(1841,12214296630),(1842,56221765875489266360246303),(1843,2064443),(1844,9335174016363987927223),(1845,9335173933341664993310),(1846,41376744796804448918835681923567149103),(1847,8701401337294084844308202759888910),(1848,8681168446197887243031481388605464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569732,get4 s2569732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c45878cbf0ee1 0x311c0938427052a 0x198473882350ede 0x45470c87751cde) (w 0x1c7415d854d04f6 0x66437187690ec6 0x175410187010122 0x17564bd805f1a3a)) (q (w 0xaec587c4cb0ac1 0x32fe16589aa988f 0x2d2a70cc5670d75 0x39d64638e738122) (w 0xb946998cbf0d6d 0x32fe5b98b4b0ad6 0x311c21384cb077d 0x119465f822d1266))) (q (q (w 0x80c15d858d034a 0x311e4bd85d51cce 0x15ac1728d1b1195 0x32fe15d80911696) (w 0x1f5c4488a8f1979 0x2c245924a8f8576 0x11cc237839f089e 0xaec2c688910a7e)) (q (w 0x2c263f9864b0fa2 0x2c960ca81470de1 0x15ac2b68a8f1612 0x66465f82350122) (w 0x17c1018e67188e 0x17545fb85d512f6 0x1d9c2b687ae8bab 0x175602f85d5151f)))) (q (q (q (w 0x348a584c1c71839 0xc3c47c860b059e 0x65c14c8d70988f 0x16a441488e30426) (w 0xeac23986550c2a 0x2c5c37181990d4a 0x20a46d44d1b8122 0xaa432a8b2d1a47)) (q (w 0x1b8c22c89df08de 0x346c11986a50332 0x2443b487630e3a 0x11cc09886549a37) (w 0x1a940d283ab02be 0x4c604887690e3a 0xa5423c80e71b99 0xbc414c81b10b42))) (q (q (w 0xc3c188821305da 0xcdc34b8ca89ae3 0x12c425c864b0a1e 0x173c2aa846f0cca) (w 0x1634176830b02ce 0x244737868b1156 0x59e1178235045a 0x32a62378d230ca9)) (q (w 0xaa459685a108f2 0x8bc3b78167061a 0x184c2f48d71046a 0x4c40cc86e31cde) (w 0x1da404888ab1a36 0x34743b9871d0ec6 0x17242f38e3c8263 0x348e16581949a37))))) (q (q (q (q (w 0x311c5b98d1b9a36 0x15b43594da996e6 0x4c46d482331c7b 0x17c101897b0baa) (w 0x346e0488d1a9b53 0x311e68d8091188d 0xba468dc56d0de1 0x39de2b687d29ccf)) (q (w 0x18d430f831f1515 0x153a73ccb2b165a 0xb4273dc4870906 0x39e40d481ab028e) (w 0x22ac37884531cf6 0x11bc23982a906f6 0x21c4305864b061a 0x171c3f986051002))) (q (q (w 0x15ac2b68b250b8a 0x311c73380911cee 0x80c0988da90332 0x17544bd805f1a3a) (w 0x17c602805f151e 0xa5202fc05f1b1a 0x84c18881b10532 0x17e235805e8263)) (q (w 0x2232168c4bd0ac1 0x8cc5a545d58ea6 0x71c39d46058106 0x25ee6ff82f6911b) (w 0x361a592c2f10b31 0xe2433f4b4b8aee 0x109c5508a0d0722 0x36c43e94d879122)))) (q (q (q (w 0x28ba6d4c58d0f42 0xfde09e813507ee 0x1cec17181d511cd 0x3ec3af4dff84ba) (w 0x138c002c84d000a 0x39e610180910b1a 0x132c474822d0009 0x80c048858d1cf2)) (q (w 0x254422a875e800b 0xb7416f825503d6 0x80c2c6800505ca 0x37ec3a7400582ae) (w 0x1404884558d56 0x34f435c40058406 0xa8c5c44d3d8eba 0x2b641518da69bf7))) (q (q (w 0x241e48386a30d76 0x1f8469e85771635 0x244483875d0d72 0x1610180051ab2) (w 0x55c55784651be5 0x132c3e34005800a 0x6c40da81e9098a 0x241c4a58214920f)) (q (w 0x182c416822d046a 0x17243f985a30bce 0x252e07d8ad90b8e 0x17526d3c58d1b55) (w 0x170c47c827105e6 0x36ae38d82df03d6 0x6546f9c05b1b59 0x3d473cc60b0fe6)))))) (q (q (q (q (q (w 0x15346d38daa9cfb 0x3e473e4dab8ebe 0x39f647c884d061e 0x1d346d582e51b4e) (w 0x454022894b0e36 0x55c0af8091058a 0x8d461087a29b4f 0xb7a73fc58d045a)) (q (w 0x39e2740c00903f2 0x23e4426830f01e6 0xb140088e8105ca 0x3a740c2030122) (w 0x4d40278e8381c2 0x169c0cb80e71a32 0x84417985e90b32 0x170c0f5829b11f2))) (q (q (w 0x1c843ce878b05be 0x3cc07b8e7885e7 0xb9447c884d061e 0x11473f8e8105e6) (w 0x1e2c390874f0f52 0x80c04882c51b4e 0xbce161815702be 0x119458e80e1029d)) (q (w 0x15d440742f385e6 0x39e618585771b4f 0x2fc6d6805d19ad 0x8540ca8197037a) (w 0x192c2d488290d2e 0x33d42ec846f0caa 0x39fe0488b2d1656 0x14ee154853b132d)))) (q (q (q (w 0x1f845968cf51301 0xa8c14d87c10e56 0x21c430586df061a 0x375c42685c70fe6) (w 0x3a0604880fb15b2 0x7cc32a805b1055 0x39fc67a85e108de 0x8bc0488b2d1656)) (q (w 0x9541858b8883e7 0x179c30582dd105a 0x3a042e487f305ca 0x37322f0c09115b2) (w 0x2cb40f98cf501f2 0x17846c241f38122 0xbcc55781570406 0x141798aaf1ab2))) (q (q (w 0x2a7c007400580be 0x2fc07c86a90d3e 0x169c0ca8197177e 0x9c415785e90c02) (w 0x170c47c82110caa 0xabe13d8091041a 0xabc1168c211265 0xb7c0f5847b05e7)) (q (w 0x23742a681150b1a 0x178610181570576 0x39f4300c4cb1bc1 0x38ac354869f0d6a) (w 0x16342f082e50c0a 0xaec0af8091058a 0x380c72a45e18406 0x2442f086ab0756))))) (q (q (q (q (w 0xaec46e8b1d0406 0x8b4473800e8bc3 0x2de467d844a9057 0x2dc0358c9b1392) (w 0x8b40078077015a 0x237458e82e51ce6 0x55c23d8dc104ba 0x272254fc0450576)) (q (w 0x1a40c580af1936 0x2a7c16f800f00ee 0x23742f0847b008a 0x17860ab82030576) (w 0x163411682330d41 0x19542bb846e8d43 0x1a84106c20d1ce6 0x163415b88dd103a))) (q (q (w 0x1a8655782030122 0x11c430282ef12e1 0x380c32a82b7138a 0x1c8435587a90756) (w 0x244350878b0f3a 0x142f08aaf0406 0x24410646a180be 0x97416f8dbf1056)) (q (w 0x1854594420d9b82 0x1ca43ca87bf03e6 0x11cc2b185650caa 0x3c03b80b7073e) (w 0x57c0488dc51156 0x38c5bc481d845a 0xee41dd89c90662 0x3c3ed8077016e)))) (q (q (q (w 0x39cc1168235103a 0x370412e820d05ca 0x11415b847b11ba 0x55c13d8203058a) (w 0x974728420d955e 0x8343d482b71b82 0x142f08aaf0d42 0x16101805f02ae)) (q (w 0x15dc2ea8b1b0d35 0x9c40d481ff05ea 0x2442e18211061e 0x170e22c8980841b) (w 0xb9410645d58d36 0x15342ea8233061e 0x1fcc30585c90bce 0x175662089a6841b))) (q (q (w 0x8cc23888511ce1 0x1b8435186dd08b2 0x83456c87530e36 0x11c2106c54d0122) (w 0x1a8c36e80a302d6 0x25442d788510dc2 0x24410888f90bd2 0x16241328e1a82d7)) (q (w 0x386c28545e19a66 0x8b449984cb197a 0x178417282d5061e 0x6543f985d50c16) (w 0x16340a0843502b2 0xefa350c2030122 0x132c4a5856106d2 0x8cc49986a30d76))))))) (q (q (q (q (q (q (w 0x5aa1dfc58d045a 0xb7416f825503d6 0x1d3473786e082d7 0x184c0d480fb0ea6) (w 0xb9418788f9109a 0x83435083bf02d6 0xb0c1018091022a 0x14101809108aa)) (q (w 0x16342a0875e841b 0x17840ac815b087e 0xefe4bc8159086a 0x167423c805302dd) (w 0x1f5c0d785a104ae 0x6a40088e330f7a 0x38cc3c98dd7050a 0x3ec14d8907042a))) (q (q (w 0x38440078e330eb2 0x8b411a822f1092 0xb54183830f061a 0x182c02283bf05ca) (w 0x1fcc2e085a30bce 0x6542e285c70b92 0x50421f815b02b2 0x83400282030122)) (q (w 0x1144a58daa80a7 0xc1c08a85710122 0x13dc0f4416f8ae2 0x85411682350362) (w 0x1b8473785e91ce2 0x252c3a9871b0e9a 0x15340488115008a 0x1d7a12bc2df03d6)))) (q (q (q (w 0x9921dfc58d1ba2 0x8d406884f7197a 0x39bc5178e71026a 0x24408a8df7084a) (w 0x1d3438d87530a9a 0x32f470d44558dc2 0x38ac3ac84f71c46 0xefc022894b08aa)) (q (w 0x14c0b7825705ca 0x14101809100be 0x22ca029c2c3041a 0x80c106805304fa) (w 0x35ec69e4053800a 0x1f043958e5e82df 0xbc40e982551bf6 0x1b7c0b782e505da))) (q (q (w 0x171c43880fb1bae 0x192c621846f0c16 0x2440a081950fe6 0x26ac351420d8406) (w 0x1f82106c141041a 0x2f7474086f705ea 0x248c49042578b1a 0x80c12b8d3f0266)) (q (w 0x34fc116850c84af 0x2f7471d8e49073e 0x1b843ae846f08e6 0x95c3a9871b0e9a) (w 0x6543f9864b041a 0x80c048858d0282 0x1ae2106c053000a 0x24cc34f86af02ce))))) (q (q (q (q (w 0x20b40b78c430466 0x179c305864b0dbe 0x171c2e487f310e2 0x80c04880fb15b2) (w 0x5ac7248d8082df 0x1d3437086a30466 0x80c0b787530e36 0x4cc116896082d7)) (q (w 0x184c2f48d3f105a 0x1b843ae8e6f17ba 0x95c3a9871b0e9a 0x2442c6820d02d6) (w 0x4ce02980050406 0x1aac1198e491635 0x1d3c67686e900ae 0x4cc3c5879d0e42))) (q (q (w 0x14101809100a6 0xa5401383f680a7 0xbca013c101145a 0x370c16f81eb0b1a) (w 0x15e18382030a9a 0x8b449984cb19c1 0x4542c682af0267 0xaec46e854d0406)) (q (w 0x39ca0b5c2df03d6 0x15c0b582e50266 0x80c08a858d1b86 0x14c15d802711ba) (w 0x370a02bc05f000a 0x36446df413391ba 0x37040b7c25d02d7 0x83615d80270266)))) (q (q (q (w 0x390a12bcdaf1bb9 0x95c1728e2b1c66 0x80c02f8057041a 0x4ca02bc053000a) (w 0x4ce02f82b7004e 0x195470185e30d75 0x35dc6d4420d9b66 0x2442c6820d1b62)) (q (w 0x1402980570406 0x366412e81b2841b 0x15c099858d041a 0x4d20d9c00500a6) (w 0x28bc02586550b9a 0x113c22e888708de 0xb7c0fc80711c8a 0x8361018dc10122))) (q (q (w 0x95e35b85690d65 0x97410682e50c0a 0x3962106c2031b82 0x320c073828d008a) (w 0x9741068dd905ca 0x9e10180271b82 0x9a106ce6f0c25 0x15c09981b3056e)) (q (w 0x2d34029800500be 0x1dba002c20300a6 0xcc2013c7db0ace 0x157c2a28053899e) (w 0x1dd202bcaa10ac2 0xc3c23782c90aee 0xec05b822d0422 0x80c048867f013a)))))) (q (q (q (q (q (w 0x4fc012887e8267 0x1ec0ba8aa10272 0x17c5128132804b 0x182c2e485e71aea) (w 0x5040ca87f30c96 0x55400282030122 0xcc426485608267 0x9409941399542)) (q (w 0x17c10180051aea 0x2b646fe40258586 0x4ce30a8829061e 0x14a0bac3030315) (w 0xc0c2b0818901c6 0x14e0ba807b1542 0x158401384b115f1 0x118c22f8aa10272))) (q (q (w 0x941618053089e 0x14101805f1aea 0x137c4f78e16804b 0x4e61728e2080a7) (w 0x139402941b38b12 0x14c161805680a7 0x238413188490366 0x54421f81950b92)) (q (w 0x119410180910282 0x4b40f080b68367 0x32f44488d21077a 0x9f40298e2084fb) (w 0x62c17281330cf2 0x98c02b807b11a2 0x4fa029c4650122 0x11403d81339542)))) (q (q (q (w 0x4e213ec0e1030e 0x1ec272818b141a 0x9f402b80530656 0x39940d982c308ca) (w 0x3474101805f004a 0xaec6954025800a 0x4e62c6894280a7 0xcc407183f90311)) (q (w 0xc0c2b0855f099e 0x15a0d9c2bb1542 0x76c65e40578576 0xa4c14a826704fb) (w 0x3c03c81870242 0x119c15d8e6908f6 0xa540ec813484cf 0x99e13380e101fa))) (q (q (w 0x226c57c82c90edd 0x386435242af8406 0x1dd42ea8d228593 0x12c473982af0aee) (w 0x2a84029856109c6 0x14e15d82030122 0x39cc1728e830311 0xe441c5813909c6)) (q (w 0x14c231817500f2 0xaec23d885f0406 0x1ec231817480a7 0x11ec42f80530366) (w 0x4e60ec829480a7 0x11ec42f82bb04cd 0x17c012805300ae 0x51c4d54025800a))))) (q (q (q (q (w 0x398437086a300a7 0x3474101848b1cda 0x1dc20bac025000a 0x18043b741b38ac6) (w 0x1b8c17a8e2b1ce6 0xaec101858d0eea 0x159c61087da84cf 0x231c73a8e2b045a)) (q (w 0xaec101858d04ce 0x1394180858884cf 0x1dbc02bc05708c2 0x2447378e71046a) (w 0x1c743b187690dc6 0x80c13d854d022a 0x11bc2278d30855f 0x65429f87f30c96))) (q (q (w 0x15c11a8b830fae 0xabc65f80910ad6 0x80c012817504ce 0x1d22012c0051a3a) (w 0x349448840579b2e 0x1f4c1518955061a 0x15c73180fb0ada 0xc4202bcd1d0406)) (q (w 0x7bc3e941759226 0x20a4534813083df 0x11bc32a86150b52 0x24458b8e7d0aee) (w 0x2cb422c8ca88263 0x159429d809103e6 0x22ac13d81311cf2 0x35c44bd41318122)))) (q (q (q (w 0x2b720f9c6150b52 0x1dbc299854f0962 0xeac1d485870d4a 0x11bc239844f073e) (w 0xaa40f986550d1a 0x1c742c682e502ea 0x1dd404887690ec6 0x39f4106830e83e7)) (q (w 0x4c404888ab03e6 0x7ce38e87630ed2 0xe7c4148a6911ad 0x9dc2a988130d1a) (w 0x1c740b3830b05ee 0x8bc04887690ec6 0x8cc35282350ede 0xa546e9859c82cf))) (q (q (w 0x65c07380f901ea 0x8362d48829032a 0x187c25883e70a9d 0x11cc1cf83a10a1e) (w 0x83432a868d08de 0x163414c82a9165a 0x99e11680911156 0x200442889a10aa9)) (q (w 0x99c186860f0c26 0x8b411a876f02ce 0x1da43b9813103e6 0x4c62c6871d0ec6) (w 0x80a0b3c2031cee 0xf9c30d41f3988e 0x350c23742678742 0x1fcc400864b0aa6)))))))) (q (q (q (q (q (q (q (w 0x15ac16581950b8e 0x1cb43e185d10cf6 0x14cc4038194855f 0xabc23285870596) (w 0x399c17382eb0616 0xabe048822f05ca 0xf9c20083371519 0xe8423c845b07c6)) (q (w 0x1954346847308de 0x187410686650c86 0xaa459685cf0b42 0x22ac11782350532) (w 0x99c237420d8122 0x184c4288e6f08e6 0x22ac106830d132e 0x1c943c887bb0122))) (q (q (w 0x7cc157856d0ace 0x9402b813102ce 0x1610180051a3a 0x143a012c34d0675) (w 0x225418640578982 0x59e42889d48263 0x120f9c58d1169 0xadc543400588d6)) (q (w 0x99e44c8e06841b 0x12f4253899308fd 0x1ec40d881b50f5a 0xa642d18235050a) (w 0x2e242e387b5109a 0x3ec56c8dfb12a2 0x7ac12a80910b1a 0x1edc58e8aae855f)))) (q (q (q (w 0xabc3a88b4704b6 0x1e6c10182dd05be 0xadc6db42af82ae 0xabc4f6886085cf) (w 0x2eaa157c005058a 0x10d40ac81eb1a66 0x1372175c82d0422 0x8b411a87b11a5a)) (q (w 0x9540e942eb85d6 0xbac3da8dfb05e7 0x182c2e485e70406 0x143a88ad90fe6) (w 0xbd43918cd285d7 0x17dc3db85630aca 0x2b643f9860b05d6 0x1bac10180910ea2))) (q (q (w 0x392c13342eb800a 0x1417582b711ba 0x158c2b2872285d7 0xbd471987b685eb) (w 0x182c3d8830d1116 0x21343f986ad046a 0x1d4407d8ad90bde 0x393a17ac2e50122)) (q (w 0xbac17a82b711ba 0x1e6c10182af0dd6 0x160028a8f000a 0x16340f281d7094d) (w 0x162358004855f 0x16345b442eb994e 0x10d4718858885eb 0x1c5415181748607))))) (q (q (q (q (w 0x32c068813482eb 0xb0c0228d8704ca 0x2dcc0ba830305ba 0x2ba065c07f0dfa) (w 0x17c065430b871e 0x266c4f740cb800a 0x202c1d488510ce2 0x2bfc10887110bd2)) (q (w 0x5d418182df03d6 0x136c1cc41758dfe 0x1bfc06581748607 0xbac38080050dfa) (w 0x9740e940cb800a 0x143878bfb02eb 0x32e00280cb0e02 0x39ac0f980470e29))) (q (q (w 0x8d4388822d194e 0x2c3a023c2330d3a 0x18ec061438b8586 0x11c38040c38d2e) (w 0x11e00286fd0196 0xe463ed85650f9d 0x224a1dec2a30aa9 0x11ec022800f11ce)) (q (w 0x1c0434e81d304b6 0x1bf40238233045a 0x11e065805f000a 0x1bda065c7ed030d) (w 0x38a438843bf9b06 0x1fec6c943f785ca 0x2bfc1fcc6ff0e2a 0xb9400286fd07ee)))) (q (q (q (w 0x115611a871087ef 0x2dc05a806118c1 0x39ac1fc445b8a1a 0x1437e83f708aa) (w 0xfde175804705ca 0xfe616184c50ab9 0x1c44127804508b5 0xe7c1d583a90d3a)) (q (w 0xc3c309885108e6 0x37fc1e144558b1a 0x8cc34e80451c6e 0x11ec46e800f08aa) (w 0xbac17e82e5056e 0x11c02f80050dfa 0x11e002870107ee 0x11e023800517ed))) (q (q (w 0x17e2948d4f0a55 0x1c2209cc1390279 0x17f2002c005008e 0x3834202404798fe) (w 0x1de45c780fb1746 0x1d2c399870308d6 0xabc69b42eb800a 0x1417585690f0a)) (q (w 0x11561618d0c87ef 0x117e2358ad90ef1 0xccc10a8a371379 0x2e341cd84db09a6) (w 0x172447085e710ae 0x11543c183a908be 0x16341fb847f0a7e 0xbac381874b0ef6)))))) (q (q (q (q (q (w 0x143998b8f0f02 0xccc2c68a0287ef 0x2b642e38871080a 0x1c0c07d8733171e) (w 0x115623587790e96 0x10be2e98a5f085d 0x11bc1d483a108a6 0x1fcc400864b08e6)) (q (w 0x1b946eb8ad90b8e 0x144c2b68761155e 0x1de407d845508fe 0x15c41fb878708d6) (w 0x1d2c3bd87770efa 0x1e0417584890e06 0xbae0028733171e 0xfde1b6844f0895))) (q (q (w 0xbac22ac5650f11 0xa12175c0050f02 0x2e9a22fc2db04aa 0x2e3c39944638362) (w 0xf1e1e3861888cf 0x9744c6843f05cd 0x119c381856d0ec2 0xbac23e85690f0a)) (q (w 0xb9e00287330f02 0x1d82233c0051c59 0xbac233856d111a 0xadc002878105ce) (w 0x15b43e8400585d6 0x3822173ccc10ee2 0x74c709826501aa 0x67c5b98de30406)))) (q (q (q (w 0xbec5fa8319045a 0x80c002899905ce 0xbec1268af685d7 0x1417582e717ea) (w 0xbae00282bd1c5e 0x1f7a233c5631b79 0x119a245c7d10aca 0xbae175848b05d6)) (q (w 0x1f4a233c1470329 0x122e3ea87cf1332 0x119a26ec2bd13ad 0x1db438786f10122) (w 0x13de15e885888cf 0x15b43a48ad90e01 0x2d84359453b88ce 0x2d8435245418f8a))) (q (q (w 0x15062a0856d0ed6 0x347429d85c910ae 0x13dc0cf8b7308d6 0x51c4dd457789ba) (w 0x1c3c37880fb0752 0x17163b687570f9e 0xcdc2e6c3a91339 0x1dbc38080fb0ba7)) (q (w 0x17142b687490ed6 0x15dc2358d1d09ba 0x129a2bbc0050406 0x1dca2e2c1e103aa) (w 0x269c29d45d59cee 0x2cf42f0cb731bc6 0x178e26e820309ee 0x1b7c202834d085d))))) (q (q (q (q (w 0x1b741bd845301f6 0x39ec239846f1886 0x175440088710c96 0x13d44cc85c70fe6) (w 0x67c5b985e10a76 0x11ac68e8c050bc6 0x144c101800509ba 0x15dc244857105d6)) (q (w 0x1e84043885c885f 0x2b8a26ec7c50d66 0xaf45fa457785f6 0x1d5a2fbc24d0bc7) (w 0xc0c10844dd89ba 0x192c2d486970607 0x181623986018caa 0x80c23584dd16e6))) (q (q (w 0x17dc5fa822d1bc6 0x142178577033e 0x2f2429185c48c3b 0x2fd430e858d03a6) (w 0xbac21785f705f6 0x10be00282bd000a 0x14ee6d988170a75 0x1415e88590009)) (q (w 0x15942b3876c8b8b 0x11ac29d8d1c8c3b 0x14ee0cd819f16e6 0x10bc10180050b8a) (w 0x15b42b2884e8ccb 0xc241258de309ba 0x1a9226ec22d0406 0x3ec6c2467b9c7a)))) (q (q (q (w 0xccc6f18c05133a 0x2cf426281d5095a 0x2ac42c68d1d09ba 0x10bc33282c10632) (w 0x1dd226ec46b000a 0xc1233fc56d0aca 0x14160831909ba 0xfd409f44dd885e)) (q (w 0x4d21fec54b07fa 0x3a350c13f158a 0xe4c03983310682 0x5f4617852d087a) (w 0x38c07081771176 0x17c23e84ad0d42 0x2641fe83190b1a 0x77c0f081d50782))) (q (q (w 0x2bb40fb84e70496 0x17e00282bd000a 0x80a039ce630e91 0x347402f8b3d0bc2) (w 0x199426e82eb000a 0x1429d846b085e 0x377a02fc42f0406 0x17142c68177800e)) (q (w 0x27420bec05f085e 0x24ec3ab41f7857a 0x20a44708ad91b6a 0x36cc32a864f0722) (w 0x378c5b98cab1ab2 0x7dc15e824b0632 0x17c0be8aed045a 0x11ac0028203085e))))))) (q (q (q (q (q (q (w 0x1634217805f02ee 0x5f62b6876680bf 0x1eda175c05f151d 0x1ebc00285770aca) (w 0xc0a1fec2eb00be 0x65c2e485e710ae 0x1ec462b87e519de 0xbac3a887af0bee)) (q (w 0x67c5b9805f0e12 0xc0e101800507fa 0xc0c217c00719d5 0x163402f82eb07fa) (w 0xbae159885880bf 0x1c3c35980530de1 0x18044b540538eda 0x14c2b6876f0d4a))) (q (q (w 0xbac59e8de316e6 0xacc4eb831d045a 0x41402c8c6885d7 0x130409181e880b3) (w 0x3122091c1c7041a 0xa5412f81db03b2 0x1502106c10518d2 0x1d941d583039752)) (q (w 0xb9c2b6820d0d4a 0xbac0cf80530246 0x17c15989d70406 0x48e002824d000a) (w 0x1dbc35282370c09 0x48c6f180530ada 0x80c175819f16e6 0x17c00282b313ae)))) (q (q (q (w 0x8360cf82508247 0x19fc3b685670fa9 0x1c02091c12304a3 0x4146ac42eb8122) (w 0x1c47481db052a 0x934159858d063a 0x1402f82b317fe 0x40465043fd8246)) (q (w 0x10f615988dd05f6 0x99c21e825d15ed 0x99e15982fb11ba 0x99c21ec1d50529) (w 0x17c1598bf504cf 0x13761fe8123000a 0x1ea4374845919a1 0x139e07381050f46))) (q (q (w 0xc7229dc46b0d55 0x5de159858d02ee 0xa5414888db09cd 0x30ec2c68cab03aa) (w 0x13740bb82b313a2 0x80c02f812307fa 0x139c3834577800a 0xc64003843d020a)) (q (w 0xff426e81770aee 0x80c2c6812313a2 0x48e002805f0566 0x23a43cd8105113d) (w 0xacc2c6831d000e 0x15b43b38bff049a 0x5de3d780050566 0xc721fec123151d))))) (q (q (q (q (w 0x142c68bf5085e 0xc6417d8af0885f 0x1a26ec0050566 0x11ac3cd84dd04ce) (w 0x48c0bb83fd085e 0x142c6805f0566 0x15ac2b387de800b 0x1c0d98774800f)) (q (w 0xa4c5168d5c800f 0x48e687876480bf 0x27520bbc24b0341 0xea44d341b38c96) (w 0x1b121fecde504cf 0x15b43b7442f8ada 0x824002842f07fa 0x139e1fe87ce89bb))) (q (q (w 0x2441d481471351 0x15de35e86d30d8a 0x142bb84dd09cd 0x48c61a44dd8412) (w 0x1daa26ec4dd0f46 0x11cc19b839f00ae 0x15b4438864b080a 0x3bc6f285c70fe6)) (q (w 0x824002858d085e 0x27d460e4057849a 0x1434287857d03b6 0x10be12682fb0b1a) (w 0x119c02b81231a15 0xe7c23986551052 0xc740d081f3085e 0x82400284dd049a)))) (q (q (q (w 0x5dc18b405785f6 0x1402b81778632 0xcdc3e340578412 0x2441fe88bd085f) (w 0x1dbc2b687ce89bb 0x15a2bbc3fd09cf 0x1c0202bc46b0562 0x140bb45c59802)) (q (w 0x5dc6558c0482ef 0x15e10480570562 0x16a44148d730425 0x17866f1847282ef) (w 0x2dcc0bb8655049a 0xc6418b819d045a 0x17de02b82ff0562 0x1c44232891f13cd))) (q (q (w 0x1a7418b822d049a 0xac417f8319033a 0x396a02bc5f700ae 0x199641485f79bca) (w 0x16341cf83a91261 0xcc41f0861a8cff 0x93c33f81f3099a 0xeac1d287830d4e)) (q (w 0x11cc23783a10752 0x19543be87770ae2 0x1c0c363815f0cca 0x7ce104800500ae) (w 0x93c33f81e708b5 0xea41d587830d4e 0x192c239858d073e 0x7cc0d185f70fe6)))))) (q (q (q (q (q (w 0x1402b87030d8e 0x12cc3bf40578412 0x1b646f2871683e7 0x11ac68487a888b7) (w 0x32946f286bc8bef 0x824002845b08b2 0x199622c86f68c37 0xf3229dc3ab0a75)) (q (w 0x1164379467f8006 0x5dc41c46a18fb6 0x19542d4820916e6 0x8b4125824d0bc2) (w 0x1f820bbc2b1062e 0x159436846658cca 0x16a459782108d5f 0x2dcc6f184730caa))) (q (q (w 0x8b4125824d0342 0x141588319062e 0x5320bbc1770412 0x112a0a6c58d049a) (w 0x21c420183c515d6 0x14ec07381970b8e 0x5c40ce829516e6 0x934287831d03b6)) (q (w 0xe7c0bb82b10b1a 0x14ee237844f08e6 0x1af6125819d0639 0xac435e853b0bc1) (w 0x6c416782148a77 0x6540738cc5052a 0x19542d48829032e 0xbe410480050a76)))) (q (q (q (w 0xac435e8b7302ee 0x5dc17c8c0f08d6 0xe7c0a686a08a77 0x53623784730752) (w 0x1ea22f0c61b0bed 0x2fac14a445b88b6 0x37040cb825d01ce 0x20a468581410122)) (q (w 0x32ac158814d0caa 0x5360bb853b060a 0xa5439d80e71cad 0x29fc25881db0982) (w 0x21c435082b10b1a 0xe7c6d985c71002 0xea42fb86650bc2 0x14ec182846f08e6))) (q (q (w 0x1b520a6c14d02ee 0x370412e87a51bca 0x11ac22d82b10ac6 0x19544148d0b0282) (w 0x14ec1828cab029a 0x362c104800502ee 0x1a4c626405780ae 0x2441fe88bd0fb6)) (q (w 0x2dcc6f18818829b 0xff61fe87d682ef 0x224459884cf0855 0x33c521445b997a) (w 0x322c149810d001a 0x1a4c2bb453b84ba 0x22f22bbc30900ae 0xac4ae45e1866e))))) (q (q (q (q (w 0xff62b183fc8bef 0x1f2430dc0910bc1 0x5341fe86930ac6 0x1f120a6c30900ae) (w 0xcdc1fec76b0ada 0x158e2768091117a 0x8242b1857709e5 0x158e18480570b1e)) (q (w 0xffc08a82090a75 0x5360a685630562 0x302c16e8a4d1609 0x5da2bbc15708ca) (w 0x5345fa824b049a 0x53607782b10ac6 0xa5420c803516b5 0x199624f85308ac7))) (q (q (w 0x128e14a84a30831 0x1132332c6650521 0x2cc450746a1930a 0x111c1eb8c4a8d7b) (w 0xc5c182817102f6 0x5c6158824d063a 0x368a36ec14d1895 0x37c422346fd9052)) (q (w 0x39c3508b5700de 0x13cc52384a30cca 0xf5c15882090b1e 0x5c436e830900ae) (w 0x5c60a6830900ae 0x7a2250c4a10831 0xcbc21844a38996 0x1c8e63689fc8dbb)))) (q (q (q (w 0x1d960838109001d 0x11f44c683d70a75 0x97415889fd038e 0x5c608a820902e2) (w 0x14ee4c383731309 0x2dea3efc3ab0d6d 0xb940c447fb8122 0x5c60b8816a902f)) (q (w 0x24440cc3a91031 0x163a415c7a3103b 0xc2402b882d89e6 0xeac5db48398412) (w 0x14ec4a448598c96 0x42408383d7001e 0x192c237844f1a3a 0x14ee0738da30fe6))) (q (q (w 0x14ec68e83d70ac5 0x15c2c784ed0562 0x319c5a8453b8612 0x218612e82fb10bb) (w 0x5c417382090a76 0xac45ff453b829a 0x2d5a29dc1710a76 0x1994350844700de)) (q (w 0x113c08480e707ae 0x368c3f9864b08de 0x15c2c780e71056 0x5341588a870612) (w 0x824279414d8a76 0x53429d88388ccb 0x10546488418829b 0x20e60a682e69057))))))))) (q (q (q (q (q (q (q (q (w 0x21fe4868c5d0a8d 0x2a1c073824b02ed 0x5de17d82b51482 0x2bda449c9410b0d) (w 0x2fd20bbc2fb02ee 0x5dc416443d887a 0x14ec18480570412 0x5360a681711072)) (q (w 0x9340b8c4c111d1 0x14ee0a68c0482ef 0x2c7a41cc3a90e21 0xb7416d8293019e) (w 0x9746458cab112b 0xac40a6853b0786 0xcc2068968829b 0x226e5b982108a77))) (q (q (w 0x227e362856d0da1 0x29cc44f48ab829a 0x22ce0a6825105fe 0x332a029c56d00a5) (w 0x26ac0a08123020a 0x14c35283ab0606 0xacc459820d09da 0xc2402b858f1156)) (q (w 0x1f3c133846680a7 0x67c35241238ada 0x18041168237063a 0x1db417583a908e6) (w 0xacc45981230ede 0x301417380531156 0x48e35786d880a7 0x30543914267829a)))) (q (q (q (w 0xa4c0ed831d024e 0xacc12e873b18de 0x129a133c05304ce 0x5aa181c1c703c2) (w 0x67c4e3426784ce 0x1abe420821088cf 0x1c8e17c819b0629 0x210636a85690da1)) (q (w 0x2fd40ea873b029a 0x2bda0a6c05304ce 0xc6421e8127182a 0x75439d81e105f6) (w 0x14c5fa824d029a 0x31e2029c2b104ce 0x824271414d88d6 0x138e27689c284cf))) (q (q (w 0x2112455c27b1af9 0x13b425f484589e2 0x22ce2c689f8897f 0x319245ac58d1b3d) (w 0x13c46ad48c781a2 0x236e2c68be491af 0x2a52483c3591825 0xae4734490d8906)) (q (w 0x15de17e85769227 0xe6248fc43b05bd 0xeac5ba49218756 0x24c60358b6a9247) (w 0xf7c1f7832f0d29 0x11f422d49339776 0x13fc3158b749277 0x252e0ab8a1c8c57))))) (q (q (q (q (w 0x1c324a8c05315e1 0xcdc3b54955866e 0x25e66f586ba92c3 0x22f24bdc0531c5d) (w 0x15ac3b349818122 0x264e2b586a4930b 0x8243d7886102f9 0x5f6029895112f6)) (q (w 0x111c222825f17f1 0x215c5ba48618a62 0x25ee4c287b292a3 0x2e124c2c3ad16e9) (w 0x14c547499b80a6 0x1b7e36f878a9343 0x3a4e1c0d31775 0x23c45ce49d784b6))) (q (q (w 0x163c12e820313db 0x27d60b5817d04a2 0x27e612e847d1739 0x280e3e382370d61) (w 0x283623e8c6b02d5 0x1eda51bc0830e21 0xac45844a4380a6 0x297e1eb8444948f)) (q (w 0x80a4cdc99b0405 0x1a1c50749a19342 0x35b2534c3d710c2 0x5f41014a738562) (w 0x27d417d8af6951b 0x20c410f89fc952b 0x246c54a858f04ba 0x87e4fa82fb151a)))) (q (q (q (w 0x15ac3b9491b85ce 0x174c3b349fd8fba 0x15b42e987ae953f 0xacc65a4a9f953e) (w 0x2a7c07380ef113e 0x139c68e8c0507fa 0xc72159ca8d043e 0x6744304ab1847e)) (q (w 0x11cc2378de3089e 0x153c3458851151e 0xf5c5c584b30a66 0x11f410f85d507fa) (w 0x87c273891b0566 0x2682159ca8d182e 0x87e1598d17043e 0x27d417d81751529))) (q (q (w 0x1a4c10f8c291342 0x33c6134175843e 0x295c5e3421f821a 0x200a159ccb3044e) (w 0x5e405848618556 0x7cc2aa4179816a 0x193430a88011066 0x27b20f9c4730caa)) (q (w 0x21ec4ae491b84ba 0x41c4a9487b84ba 0x283412849ed84b6 0x15d42b9880893eb) (w 0x25b42bf84488aeb 0xb74171847d00e2 0x28360fa8c8092db 0xb8a4b6c25d12d9)))))) (q (q (q (q (q (w 0x38743c2825d1966 0x295e007810d02b6 0x295c08384dd0ef1 0x137610186c70e06) (w 0x137452bc87b1c59 0x56c4b68e2c89bb 0x295e52b80fd001e 0x1372546c2b71b75)) (q (w 0x13764fa817514ae 0x200c155881d0d7d 0x20743864a5781ce 0x295e0738a57152b) (w 0x21022c5c4df0b15 0x7ca562c8030556 0x2b1436782ab0752 0x80c0ba8a5710f6))) (q (q (w 0xb9447c4a5789ba 0x23e617182dd03d6 0x2d141d483371365 0x2b160068b6b06da) (w 0x27d452b810512da 0x2a5610180e7152a 0x83c22481670bd1 0x10720b3c1eb00e2)) (q (w 0xf3c224805906e6 0xb944048563089e 0x7640b382df17e6 0xa6456282950362) (w 0x21ec10182351006 0x27d426e8a57152a 0x59e54a887b1ca6 0x38a2107c9d705b9)))) (q (q (q (w 0x8d40b3820f05ca 0x56c0b3c20309ba 0x158e0ac800e89bb 0x6920b3c16709ba) (w 0x4e615b8139151a 0x385a26ec15b0ac5 0x59e0b389f512da 0x3c401c25b0ca5)) (q (w 0x59e26e816714af 0x27ea40ccb8f1031 0x113422483c5089e 0x8d41d48b0c93f7) (w 0xf5c1734a8d8966 0x2b165468202952b 0x113c23288c91011 0x1fee1b687fa95bb))) (q (q (w 0x1c3411a8add0892 0x27d40ba8d8d158a 0x4d2562c1670406 0xab2571c0e10332) (w 0x6546a6860301d2 0x8c441481af0b9e 0x2c344dd865504e6 0xea42398a1103e6)) (q (w 0x12cc38f877d0eee 0x80c13d87030efe 0x76405841f38282 0x2a340f9423183aa) (w 0x9ce56281750406 0xab630587f31a15 0x9cc38688c9061e 0x7cc0aa82350282))))) (q (q (q (q (w 0x2b140ba820302ce 0x2ce43fd870c84e7 0x8d4546800f15ba 0x33c00746038406) (w 0x7cc13986028ff7 0x5d44fa8167158a 0x9ce19b840083e7 0x11bc301c64b0c76)) (q (w 0x59c27349f5889e 0x391c171416783e6 0x41434c41f383ea 0x88c0498931052a) (w 0xc3c14c822d047a 0xb940068cf7061a 0x7d4171825d05be 0x2b162748916951b))) (q (q (w 0x6fc1d48a911519 0x15520f9c17503e6 0x23340d882950532 0x14545f848cd8966) (w 0x19640dc823b0922 0x167c15485990bb6 0x20542aa85910b2a 0x20043f487eb1cf6)) (q (w 0x193c326865b11c2 0x3d40dcc4b30c96 0x30dc0278a9f01f2 0xccc54a84188a2b) (w 0x347444f8105119a 0x12cc2aa82ab0a2a 0x192c32d820904f6 0xff461b864d1002)))) (q (q (q (w 0x5d40f98d8d180a 0xf4429641f382ce 0x14560ad8d8c87a3 0x3e407a81b9186d) (w 0x34741048a9f180a 0x39c35041b984f6 0x301417383d71772 0x59c0ad806f0b1e)) (q (w 0x5d428a81b903e6 0x59c0f9815b009e 0x6e60f9815b07fa 0x2afa0f9c107157d) (w 0x14564c680d3037e 0x24542278b231081 0x287a2cac0fd01a6 0x96c2ca828f0532))) (q (q (w 0xb9428a81bf1c5a 0xb9a2cac20f08fa 0x1654350c47d158e 0x14543e445958966) (w 0xff423e87c50ad2 0x59c0ba800f0b2a 0x11dc3fc45958372 0x14c429981b10532)) (q (w 0xb9c29682970526 0x14cc4e547e98966 0x1f24464852d0526 0x1dfc3b5856b02a2) (w 0x33c06b81590fd2 0x6e42ca800f01aa 0x1194223415182ea 0x7d471c82e28373))))))) (q (q (q (q (q (q (w 0x1454705459589ce 0x139c007847d0f9e 0x59e0a881670b2a 0x5440b384dd09cd) (w 0x371c4b689f882a3 0x14543ee41678baa 0x194c23e87d30ad2 0x5440b3800f04b6)) (q (w 0x2fb44548a228b2b 0x111c226844f06da 0x3c2ca89fd07ba 0x1f2c3ec87a702ce) (w 0x9746e3416782a2 0x15a43ee459585ba 0x1fa622387d307ae 0x24c0fa81bf0445))) (q (q (w 0x8f411a86b90e8a 0x195430a830f045a 0xb943f4844f17da 0x27f22cac5d50b2a) (w 0x3c08389ed1996 0x1e1c3ec81670b2a 0x175426e817502a2 0x114058415182a2)) (q (w 0x16561218da082cf 0x90c3a2c1bf0449 0x345b547e989de 0x2c5410747eb80e2) (w 0x83c3f582de8ff3 0x1adc0b386d4841f 0x9744b6865282cf 0x14441dd82568fd7)))) (q (q (q (w 0x1604404822d0466 0x1c416f84cd05ca 0x38b41988a57089e 0x261c226845d0406) (w 0x5440b58175088e 0x1c943c884b49153 0x82c0b385690926 0xc3c1ce822d045e)) (q (w 0x215c32f82a90556 0x190c31f8a5d0c2a 0x10041cf83ab0742 0xf7c19b83e10cde) (w 0x1aca1f0c3c5168a 0x1ada249c70f0bde 0x124c2b487130bde 0x103c204836b12ce))) (q (q (w 0x107409c44b581ce 0x3a40758e5c8273 0x1c3c36884931646 0x1c943dd87910de2) (w 0x1f7c119860481d7 0x2dcc07585690d6e 0x12d409c81a30166 0x140c28085050696)) (q (w 0xf3c2c78331145e 0x38b4224836d07c2 0xb9424085831ca6 0x1945f982df05c6) (w 0x195c027806b00e2 0x22a4101817514ae 0x5ac0a88aef0892 0xf862b486b681d7))))) (q (q (q (q (w 0x4e40d180b304ad 0x39c1168233107e 0xf0c0488da30422 0x38b40f5806300d2) (w 0x1a6209cc8290b52 0xd841dd836500b2 0x8b411982990a22 0x16045918809061a)) (q (w 0x185409c82df05ca 0x38b4227846f0caa 0x221c5b580e5099a 0x5440ba8a570cae) (w 0x118422e84650406 0x22a4075843702d6 0x1660a88d1705ce 0x1012075c9f904a1))) (q (q (w 0xcdc1dd82311ade 0x20042a982990a82 0x192c32686970c76 0x4e61fe820308de) (w 0x332c0738def1809 0x1ac03281391a3a 0x113c5b7800f0a66 0x111c4c3844d0a52)) (q (w 0x1fac350820308fa 0x8c64fa84488273 0xd96266896706d5 0x18fc42b8cd71809) (w 0xdb410183370802 0xf141eb8d1d0462 0x4e407587eb07fa 0x345c02c80eb02a2)))) (q (q (q (w 0x159c4b0405982a2 0x137402c40eb989a 0x370c02c413985ce 0x11bc1e28d108463) (w 0x1fcc438864b0802 0x301404881950b8e 0xcdc007814100de 0x80c68e805907fa)) (q (w 0x35c29842318462 0x64c60240d781aa 0x39c23786551052 0x29a422784611282) (w 0x3c0378155088a 0x50411883d7131a 0x16409c847d01ae 0x276a02cc1511a2e))) (q (q (w 0xf2c1e3413987e6 0xf1e0ee82288463 0x2daa1e5c54307a1 0x11321e8c00d02b6) (w 0xdcc222440f881e 0x12d61e789da8927 0x140619783830881 0x140e1b9815b0891)) (q (w 0x1506419823510c9 0x25222b3c3d91229 0x22ac6a844938926 0x19be5b287e28c0b) (w 0x2802350cb770d65 0x24dc3a547eb897a 0x1dfc663874a9153 0x1aea455c703171e)))))) (q (q (q (q (q (w 0x216423848c9810a 0x34d2043c3ab010e 0x132c56048598756 0x18860688620919b) (w 0x2ac248ac0ed19a1 0xcfc41b4937857a 0x272e124822892db 0x12fa4edc86f0325)) (q (w 0xaa42cc49ed8492 0x25fe084897e93eb 0x24d24fcc2250009 0xb4c29549fd833a) (w 0x1ac40da86a2943f 0x28561d58a1494af 0x2bf20b8c4ed02e1 0x2cca534cbd9053e))) (q (q (w 0x20ec3294a8d839e 0x2a5603b81f89523 0xb8617281eb05c1 0x2a7e27881c31bd1) (w 0x13c41a181cf095d 0x2b762788c0c958f 0x1c8a575c0ed1b45 0xb945ca4723857a)) (q (w 0x256a576c30d045a 0xfbc09c495b8546 0x2be608f81848273 0x233a437c86f1b45) (w 0x2fc257ec085047a 0x16dc30744d189a2 0x2c26076886e960b 0x1f12576caed0621)))) (q (q (q (w 0x6d45844b0d9022 0x1c3c3e286d11613 0x2c5617d8bc8961f 0x2c5e17d82bd1145) (w 0x20c258dc1dd1abd 0x19da58ecadb00da 0x1fd466e4b1f8962 0x2ef4083800e9653)) (q (w 0x2e9414a4b2b852e 0x3272597c58d037e 0x1cfc1984b338056 0xf1c1014b3989ca) (w 0x2d363208404967b 0x181666186050dfd 0x101a5adc873080d 0x2e243aa4b61866e))) (q (q (w 0x65a5b2c79f0e1a 0x6d44374b6b9162 0x2de60ed8b9e96df 0x1c1c3a78cc70f3d) (w 0x2e7617d8abc970b 0x31c40428b6b16e9 0x1adc3d287d70f92 0x2140cb4b6b8e26)) (q (w 0x13f4103890c974f 0x6c446a4bab89fe 0x2f1e2358c28976f 0x2f76042823d1099) (w 0x80a5f2c61519bd 0xc3414c822d11ae 0xdc25f8c30f19ba 0xe8c25d84fb09ae))))) (q (q (q (q (w 0xce41cd839d074e 0x19a42ec81bd0002 0x7fc2d085990c52 0x23842f388570422) (w 0x213446785c904e2 0x2440778de519d2 0x25a42554001846a 0x6520dec4c51586)) (q (w 0x2b21b8c30d0fea 0x24438943a38346 0x157c2648740874f 0x2441cd44bb8ac2) (w 0x17661db80a489af 0x7d40ad8b550445 0x1d064588b8c8cd3 0xc423fac23d0d6d))) (q (q (w 0x7746b64b559822 0x2fe66ab819697ef 0x340864bfb8106 0x43eb4bff8012) (w 0x9c41038d008003 0x18542d48311061e 0xfa405d8618840f 0x20cc582811887d3)) (q (w 0x81400a88f28c33 0x2940ca80bf00a2 0x9c404181970146 0x16c0108b5e802b) (w 0x6541098211017e 0x9c441485a9032e 0x8402d859e814b 0x6541098211017e)))) (q (q (q (w 0x2443f9880b1b46 0xc44052830e8043 0x2ec0c940a58c2a 0x2da05dc0e90232) (w 0x3a603d8187025a 0x1fcc400860b14b1 0x61e155812d8b8e 0x20ca102c60b14b5)) (q (w 0xebc4f94a599c4e 0x12dc2ba83e704f2 0x15542a9847308de 0x183c309880110a2) (w 0x8d415588330c32 0xebe26987d084f3 0x65426d82cf0add 0x16a441480210422))) (q (q (w 0xebc27e86790ce2 0xb3e1cc87290f2a 0x162a1d7c3a91249 0x238418789ef05ca) (w 0x11cc32a864f0c2a 0x96225bc3a9046a 0x12da29ec53d0bea 0x12de3d983f307ea)) (q (w 0x454216846b1291 0x15341f983ed065e 0x141f98b02822b 0xcbc08a86d50412) (w 0x188c1a98a82822b 0x3bc5b7875a8adf 0x1c4c14c82b90f92 0x25242c6855d0fd6)))))))) (q (q (q (q (q (q (w 0x1f5c23f83ed0996 0x1e941fa83f3096e 0x109436a832f0836 0x1fc208ac1150fba) (w 0x9045b543f5846e 0x2e943f48ba111b6 0x2cbc0738b33037e 0x12de235847f0b1a)) (q (w 0x90418180e716d5 0x163410b88b30486 0x162e23584b708fe 0x1b543ef83371431) (w 0x2f5c23d80950f92 0x96c0df800f0452 0x1ecc38981f50b1a 0xcdc45e86d48beb))) (q (q (w 0xbd400787c901fa 0x8a414b807f0056 0x1c4c23587a50b1a 0x1e942c585f5037e) (w 0x12dc23f81f508d6 0x3bc0c38196896f 0xae403f86d50fba 0x6fc6b68229056e)) (q (w 0x16342328a730f0a 0x1c389846b0f4a 0x1fc1b84007896e 0x6fc6b682290532) (w 0x29cc3c288cb0b1a 0x1dc400386f5028e 0x12dc5fb84b70e26 0x1f2423f84e2800f)))) (q (q (q (w 0x207445e87d7066e 0x1404886d501de 0x11ac3d287130f66 0xf1a0c3c0070e86) (w 0x321a1b8c98d11e2 0xb6449944b784b6 0x5644e1458b84b6 0x18660358a168beb)) (q (w 0x275a3b8c25d1901 0x1f7e14a82930396 0x12ba3f4c8770aa5 0x5ec22444af89e2) (w 0x1fc62998db88fd7 0xae414948778806 0x15e02b877a9167 0x318a465cad11121))) (q (q (w 0x326c2154925800a 0x90c0ee80050ac2 0x270e2c684cb0a16 0x163403f80911679) (w 0x132c5c3850e93e7 0x51c3734a5b8b1a 0xe2e550838a9507 0x22a2581caff0e29)) (q (w 0x211410148a99632 0x2cbe60c855a960b 0x13944a44a05940a 0xdb40a0862e9667) (w 0xe7259ec4451692 0x21c442b840714da 0x2b6407d85c70b92 0xdb40a0869094db))))) (q (q (q (q (w 0x64a5afc4451692 0x236a044c0891a32 0x2dbe15c8b6b837e 0x100a52aca550aa1) (w 0x307c2534b8781de 0x2362253c58d05ea 0x1ffc4c548d98b1a 0x1ffe30a8829061a)) (q (w 0x130c55482870ac1 0xac46394aa98b1a 0x2fde238879a97af 0x309c0c280a7026d) (w 0x6161728808814f 0x2d12600c1571a39 0x2b8c0698b570a62 0x70c0fa800f08fa))) (q (q (w 0x8a41138cf303ae 0x9042c68d1d008a 0x2a40654ae3800a 0x14cc41d8bce8153) (w 0x1ea457d89970f4a 0x3c0c4814f05ca 0x203c53485348197 0x32c227818308ca)) (q (w 0x1ec55087a71106 0x1e6c0cc80a9016e 0x34740fb8779008a 0x3c07082411802) (w 0x212a065c093012a 0x4dc172829901ce 0x38406580a7027e 0x1fc04a8093001e)))) (q (q (q (w 0x6642c6800515c6 0x34740fb8779008a 0x15e2053c7071802 0x80417b85990bda) (w 0x2e4305830d04d6 0x264446781130fe6 0xa64073802b032e 0x1c843ce813f026e)) (q (w 0x1de40af82c50e9e 0x1fc3838d1d03ee 0x1e8c67c88528197 0x77405b87371812) (w 0x1dc049806b0532 0x1de4089800f027a 0x38c0538d1d03ee 0x1e6c02280cb01c2))) (q (q (w 0xdac2a442f78332 0x3cc6f94535816e 0x8443f98da3032a 0x1e8c11a88271016) (w 0x79429a839f1812 0xbc39b813d03ba 0xbdc00880950056 0x1e2c39080cb01c6)) (q (w 0x6640af82c50e9e 0x7dc3bc80450f36 0x32e03f87071a3a 0x182c1f380210c45) (w 0x1e9c44183110aa6 0x1e8c12780e91542 0xe941d483a1089e 0x1a34239846f073e)))))) (q (q (q (q (w 0x1c843ce80a50caa 0x1de43cd81990f16 0x3a66008d1d03ee 0x4f626084ed0a1d) (w 0x4bc0c482fd09d5 0x10a20afc1e90a22 0x7941b3813501c6 0x60c54a82de826b)) (q (w 0x4bc05480b702be 0x664574813503d2 0xb0c251412f808a 0x8b411a87a3025e) (w 0xac016873701d2 0x7dc3bc8045012a 0x4be03f8c011a3a 0x57e03d83b9016d))) (q (q (w 0x143c03084ef0139 0x38c604409d816e 0x1a320c1c1990152 0x155407382f7946a) (w 0x60c04e84b1026a 0x57c55087a71106 0x34740fb80450332 0x32c097807f1802)) (q (w 0x113c0a7409d8e0e 0x15d432a87a908de 0x30a439b8235014a 0x154c2aa84b30f3e) (w 0x4d63c587210f3a 0x11bc172844f0311 0x1a2c30a8851061a 0x1e9c44181350d1a)))) (q (q (q (w 0x1ec0078aa101c2 0x1de43cd819900c2 0x29c6008d1d03ee 0x1c1c065812f00fe) (w 0x1cda053c09d0f46 0x3c30a809319ba 0x62c070865505ca 0xe7c3f680a908e6)) (q (w 0x2743d180a7016e 0x1de4022879b0332 0x4bc6008d1d03ee 0x1cda04ec7070196) (w 0x274116824101d2 0x276383807f0196 0x292053cc370f35 0x29c32a80a98122))) (q (q (w 0x1de43c587210f3a 0x8b43838d1d03ee 0x220a053c2410e6e 0x12c43bc88330ac2) (w 0x8d441984ff0532 0x47c0f440b78ef2 0xd8c1ac81c1006e 0x38c0708331001e)) (w 0x197 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,22107888517408210002651508771497545159121364574233),(2,14966702233),(3,1089993717652512882),(10,3189376807222061793794119817057447900182994961),(13,6774587275089307034896707971375122),(16,124836680609126723541549087),(18,12027736550505055838214),(19,138554572750960),(35,1400667318371532822),(41,106115153797167),(43,1004408282301333551),(44,74961887318280646809296993),(47,828762948696744074),(57,12483739702),(67,436899746356256785),(68,7890565457472276409610088747319311),(76,11678122127),(77,117659959230615),(78,64684246671374754992218198),(80,3210026235790281293849),(82,8782530966338704686193726175043598),(83,64684062203934017896456278),(84,1072086299601892661888882589727),(91,61150978712034080275113890875404058671),(93,10552798648845933420563),(97,1022572930636004262534762217506),(98,282270278373146871828672757766),(101,34730219437247862246407213290905223304),(107,133605830647955),(117,1135033562417520711),(135,1099011912359174291),(136,8929066404873044705419),(138,76473487292155195501846575),(145,16912678936),(150,10589570629969407123512),(152,8194885791725961331992154069131298),(153,75263159371343042257780872),(156,8486502194534135013576),(158,132506654998704),(166,133605160050823),(168,74962256289212361784475745),(175,72845344589573134576918664),(179,599225849650637515834574176272),(181,2064626),(183,138551015956659),(184,138554640228528),(185,9187577548526832779416),(186,136354341593271),(187,1135039613222314177),(188,62871116281940435107168392),(190,12953509935),(194,851233662061518896),(195,133055873736818),(198,8781442908837230264458),(200,3800421109395924107281),(214,194621209395299),(215,1819509228529090594),(217,27650662497),(219,2089335797133173826439968242941962),(220,1139532765609566362),(221,1324114368627269638),(222,75264155684703895750492294),(233,103366643826862),(246,264949393987766175309473398790),(247,1116994973847191595),(248,1896143544348737592),(249,968376736504135827),(251,106115422724249),(253,8781690612866063130790),(257,1425454),(258,15201256648396795027512),(259,71946676307075363211022659550406066210),(262,1085473625417654417),(263,599230082293165908064625442950),(271,64684468167423723425685638),(280,19109680895795185690677187267669344262),(296,2064570),(299,16241524752),(300,11289920815357093109778),(307,1080969473349263407),(313,188023401275474),(316,20106885910746344471050343242298236950),(318,1139547611231355047),(335,846779546028187787),(342,176474770628634),(343,127008761438393),(345,73451025160138496763117707),(356,138550948528144),(359,55500177474187909695934340127959277582),(360,1121528813870317752),(368,842270997188419627),(371,1982650),(373,102258474082319),(375,15089999657227778498594),(377,103366643793971),(378,8523413698179507732623),(379,207260022390798),(385,1071983720075288753),(389,66800826302568819349110920),(404,14794739153262386675778),(413,12027736550504451858438),(434,596752388752168830615831494801),(440,601702334598140131748141645966),(444,999917328870719511),(446,61151628041330302333717630304372506634),(453,136905372565657),(456,16913399920),(465,475422173577717847109814812808),(467,133048557756431),(471,62128917102606),(478,1693419987324641335),(479,9150404801458388541468),(480,16107839632),(481,1982494),(483,1071958427885158542),(485,1139544310817661106),(486,1522279351851835410),(488,8929224048454000926859),(496,133050571513872),(500,16617236399593237087901235419493253126),(506,11142342353119804121105),(507,115459056443467),(508,136905574113433),(510,15436562534),(519,8191322753710955905175),(521,67103316034431699526033558),(523,1049460773398061206),(525,136903762043084),(526,119311441690777),(534,136354006220952),(535,1080990361923018823),(542,9334921798841802350742),(544,8929224051753341321418),(552,3579082729297818148878),(554,138551350878272),(557,76473745663672971284643992),(559,93698687838172068329078806),(561,1071983720074371111),(563,106115221364881),(570,188030649032774),(572,123314123386407213708361757),(573,12282175623),(576,136355885244595),(578,3579082725447916797974),(581,869262905857409130),(585,122060556353675),(588,133606300901530),(592,69823841904471627846181014),(595,8523413698179507806374),(599,1040455772025512102),(602,8486502191785355944136),(603,842273747041968275),(604,1621357445551800392),(605,9187564034978970435768),(607,1085494517279621265),(616,111225640025577310462435376),(619,1504246260704862239),(622,12550627462),(625,132506655146167),(627,16107651184),(635,132504104468633),(640,8929291606847666176205),(641,999920077314154635),(643,1071953480082710663),(650,8966135536155247370387),(654,108211478946426867134685254),(663,9335147000266197999803),(669,14564253847),(670,307044495029234019142147137554),(672,4169256925423617753102),(689,102814740201606),(691,999920077985243283),(695,555403304076136881680630361674517332983874),(699,9335142494467010289821),(709,599230082293161402265706520714),(712,14351864145614343323654),(713,1860017436120989718),(714,1085498364362350731),(715,130845172359183),(716,1747451634491162658),(717,282280554242613596177798807570),(718,14942159955973048975366),(719,15089733908562725388294),(720,1842027226665943074),(721,3449143),(722,4169432579004432842800),(723,3514655),(724,3547439),(725,4464580488031405129753),(727,3514641),(728,3547409),(729,3350805),(731,3449113),(732,3514649),(733,3547417),(734,26296165934664916056399886),(735,34457485285851971472023562),(736,3416349),(737,157788307988509),(738,16241868830),(741,1121530462063755417),(742,508960090045857814),(743,1769969632628015138),(744,1805998429646979106),(745,508963389251969046),(746,16644522104),(747,8228094636420488282251),(748,82211125134830995513655304),(751,3350823),(752,463918592455548942),(753,1139516821147615385),(755,3481903),(757,34155991687194967395319822),(759,2398346971400487747601),(761,1819518576525467666),(762,999901931748089994),(763,8965959893569615552647),(764,157786428899408),(767,3547447),(768,13023883245182758805518),(769,194070715228242),(770,117659959230487),(771,3579060207451390599182),(772,526953045662466066),(778,3547457),(779,3187015),(780,999914578547695755),(781,463918593529339929),(782,1523837),(783,14942313105852063088706),(784,102266997989527),(785,15052993570294320398402),(786,7627097171416228316220263823319101),(789,34155991790799201516257294),(791,360328654200455182),(792,3514703),(794,3187027),(797,3383639),(798,508966138030981168),(800,3514711),(802,8523395679382683197575),(803,1441187618846343197),(804,11678343323),(808,4169450602750603173935),(809,842270998531358858),(811,116011027513491),(813,3383655),(814,8929188018558074314926),(815,3481959),(818,131957436235823),(820,56524034368044643432644747),(821,14362239062),(822,1135039612752363721),(823,8966158070098450612428),(825,11807055738833969094712),(826,282280555201983913344918634514),(827,62129655578721),(829,12483428368),(831,1522279351851835399),(832,1950089428668399638),(834,231455318769720),(835,133605831188693),(839,133605831123122),(840,333304857412976654),(841,16175128798),(842,999920077246775434),(843,3383631),(848,13577452218726092701761),(855,1771099123350428139534),(862,9298276039463033053394),(864,76473745663681218024734920),(878,1117012018358452376),(879,188030850195478),(883,3209985700644520189978),(886,100059182391311),(887,1035930179346415643),(894,238047421784086),(908,8929224051753341321420),(913,869297544232149145),(920,139104933011672),(924,9335174031211086110920),(925,1094477526137757862),(926,819738705199775883),(927,139104932790485),(928,1292595221972467726),(930,1071957328440713386),(946,118209782145162),(952,1094477526070542475),(981,1288108114348269599),(1007,6899911046515867697290),(1009,133605160050886),(1010,783705507583754289),(1011,1504264404458881094),(1012,188574365286456),(1013,8191264199766424395930),(1014,14832836817),(1015,9150233644884560453681),(1016,1094477526070108243),(1017,3383583),(1018,8928872712701510950961),(1019,1445681871819456526),(1020,6936818045462168944774),(1021,85222285721734),(1022,157784281120816),(1023,1072112597870639041122626953241),(1024,3449209),(1025,6899906537967028691082),(1026,4464634540573453647920),(1027,157788039708728),(1028,436899745752383536),(1029,3383599),(1030,391858249638526990),(1031,544999333096554552),(1032,4464621029226963402808),(1033,544999333096456248),(1034,1693419988130340967),(1035,8117288054694580748349),(1036,58032608742547210125959190),(1037,1697887849535651862),(1038,508960087361183766),(1039,4464580496828504932390),(1040,119311240405195),(1041,864757652734271518),(1042,918845936964616346),(1044,3547423),(1045,74961592138866218084008086),(1046,131956832190638),(1047,828762948495417479),(1048,1094478076094898346),(1049,1441214007528063023),(1050,1734183115005848895502),(1051,8191322754810400415879),(1052,131947905556510),(1053,1094477525801844870),(1054,11437526296992653131814),(1055,999917328803635350),(1056,16241590296),(1057,1288059732078305294),(1058,1044962122311065775),(1059,1121523864993988761),(1060,1139547611231568050),(1062,2398346971950243561486),(1063,851266649557827642),(1064,3514721),(1065,4169401060404111015983),(1066,176478126571600),(1067,3481935),(1068,436899743470403601),(1069,75263048690878600000471176),(1070,9334921799391759450286),(1071,10537361542),(1072,4464621029224815648793),(1073,1012721393541574235948121825294),(1074,1445681871819423758),(1075,3383607),(1076,176479737380920),(1077,2398328961401300058134),(1078,1544765462205054998),(1079,2066283060076048801814),(1080,3449175),(1081,2810143),(1082,391851652568793110),(1083,103372123536944360764137494),(1084,2547999),(1085,133603213631638),(1086,1292563332980850710),(1087,9150688575524450263190),(1088,2810191),(1089,9150548936445525671993),(1090,1040432131183337622),(1091,16980353224),(1092,23019135056),(1093,1116998272918749241),(1094,1094501715594903735),(1095,14315123807345938333762),(1096,1139547611231617208),(1097,626471412544721669587952173206),(1098,6936818046012461826182),(1099,1139516821147631770),(1100,103366643826827),(1101,1360166255524700202),(1102,842269349062525062),(1103,12483493912),(1104,999917878961684627),(1105,1085473625686343855),(1106,1139547611231699122),(1107,2398346971951317434382),(1108,1116998272919207993),(1109,69520318997255801788555286),(1110,9298280537558256320614),(1111,1139547611231748312),(1112,2744607),(1113,136901480038550),(1114,8228076619823022727303),(1115,132506654916783),(1116,2941271),(1117,121508719665298),(1118,391851652568784910),(1119,132507124990033),(1120,1044962120432017583),(1121,1040432130981970062),(1122,138550747488286),(1123,103366643605651),(1124,1134986279256317967),(1125,1139547611231609016),(1126,136905372663991),(1127,2398328957551734079502),(1128,7563885732483294199948),(1129,8781492448984833335435),(1130,1771099121151404851214),(1131,1040432681274704047),(1132,1004408831521112206),(1133,8228076619823022727334),(1134,842274297670213779),(1135,1085498366644265136),(1136,3481969),(1137,1441187618644942865),(1138,842261651407437968),(1139,6494024117452704669832),(1140,1135039613222322352),(1141,1135039613221937328),(1142,118211661627592),(1143,103366642786347),(1144,16040878255),(1145,247607957051759257103510880262),(1146,102816283836477),(1147,1116998267818156087),(1148,56523849801464234482458638),(1149,175934544551992),(1150,11806461178466844139537),(1151,1116976274834137143),(1152,8929066404872709161106),(1153,1693419988129865753),(1154,13208332681419566800943),(1155,60755865109067949013082254),(1156,1693419987928932408),(1157,1139532765609935048),(1158,36271648864101102147436578),(1159,34154552728568326877552662),(1160,2398346976349900914710),(1161,1139547609419432119),(1162,34155733486824979280683033),(1163,9335169527061367455956),(1164,1103514963975757970),(1165,76171477315288311585497263),(1166,1071952929722867854),(1167,995407130697097386),(1168,1504255606821888014),(1169,12322888965331752198158),(1170,8228225254555255160983),(1171,206724628684856),(1172,1612416766616289350),(1173,206723823378488),(1174,11806758478171301486648),(1175,1139544860908855483),(1176,599230082293161386320573096075),(1177,8929224048450779365514),(1178,869298093920878737),(1179,106114617442457),(1180,133605092835482),(1181,76473745663675170307899544),(1182,3449191),(1183,999917328870465671),(1184,8191349782456284315798),(1185,132507124990160),(1186,134704738697353),(1187,15906463915),(1188,122060556353740),(1189,106115422896285),(1190,16712106200),(1191,1693488158186733624),(1192,1914086472320417806),(1193,12282380438),(1194,126449676247070),(1195,136355885326525),(1196,12953551008),(1197,1042418959786412277015595376678),(1198,1094477526070509718),(1199,1094477526070542490),(1200,1035930174715650106),(1201,136905573990601),(1202,1103503417627091100),(1203,116561923940489),(1204,119311374540934),(1205,193521630584849),(1206,8191322754810601742471),(1207,1094496769738989718),(1208,123315045737123898500644930),(1209,1094498969164882074),(1210,136905573982409),(1211,999917328870744214),(1212,16912613392),(1213,16241868896),(1214,391858249638559766),(1215,8191327264457543311495),(1216,391851653642575897),(1217,436899743470403606),(1218,12322934004626560786446),(1219,122059885224090),(1220,238046348001302),(1221,1288077324264357913),(1222,1094498968359362743),(1223,1071983718934585510),(1224,2066283061724846407694),(1225,102264246001680),(1226,1292595222710714416),(1227,544999330948808760),(1228,139104932995265),(1229,1135013221453193390),(1230,436896997980028950),(1231,869298094524833945),(1232,106115355828398),(1233,931027632500577751654765961241),(1234,13691871403),(1235,19261038672),(1236,436893146400636942),(1237,53328394534929),(1238,1288061931101593622),(1239,391851652568793113),(1240,194069171617862),(1241,53331683262534),(1242,102815746965565),(1243,1292563883072307222),(1244,2066283061724846440470),(1245,436893146400636950),(1246,1657386792527921249),(1247,391851654179446810),(1248,193522435891229),(1249,75264524664626316098306257),(1250,23623114825),(1251,106115221422225),(1252,14832697501),(1253,8892402596457726746766),(1254,100616455266454),(1255,175933739245628),(1256,869297544769020057),(1257,4169450602748791193647),(1258,23624130657),(1259,842273747645841542),(1260,3579060207452397428761),(1261,2066283055127776673814),(1262,194065882890262),(1263,563003284097794077),(1264,869295894964674705),(1265,999917878962176135),(1266,9335174029560409325768),(1267,508966138030718993),(1268,7674638247921714299015),(1269,132504104698040),(1270,1085494517279613073),(1271,13577312604388260847663),(1272,1288077325875011610),(1273,1004404432869515279),(1274,117270269065080568348508194),(1275,13208413754460270772294),(1276,8781654578571083301017),(1277,8191264180520675368982),(1278,869298093920854161),(1279,1121527164602958040),(1280,8781695141208057913558),(1281,8855473062466562695215),(1282,75264635367608206870896850),(1283,1094501167382618295),(1284,1139547611231781084),(1285,5718927562596719779862),(1286,102816284008587),(1287,9298276039463033012434),(1288,544999333566357584),(1289,436899746759131150),(1290,436899746356125713),(1291,999914579554689163),(1292,3579060207452397232153),(1293,11437373169657520209951),(1294,869297544366366874),(1295,9003105606937211265195),(1296,193528878342224),(1297,12322934004627232448586),(1298,23624032353),(1299,1121528814205984976),(1300,157232243359761),(1301,11806425149669825175577),(1302,101167352135815),(1303,116560246309013),(1304,72846562344924362912047160),(1305,999910181373714586),(1307,1080925486374330383),(1308,508947441903681553),(1309,8597223194669492920498),(1310,1139516821147566234),(1311,1139540462862344379),(1312,1121502422705299632),(1313,1135013221251383343),(1314,391858249638559769),(1315,1089998116370202807),(1316,238056951521336),(1317,157784281153592),(1318,1139532765811146906),(1319,1139544860908806301),(1320,698111273925337110),(1321,1540278906819895321),(1322,7627097211314617322301904040624184),(1323,8486322008206566809616),(1324,508960088569348143),(1325,1121530463808905424),(1326,12655605966224876904504),(1327,1094496770007425226),(1328,277330306866276256178634063906),(1329,1139544862318362829),(1330,86749319959964239933218841),(1331,1139544862251253964),(1333,122060555247643),(1334,67103499947856005578350606),(1335,1288114711418036255),(1336,27649646609),(1337,1089977225179488431),(1338,999917328870269063),(1339,100957333674372041076719688),(1340,4868347821979087512670609032544286),(1341,1085494518957662409),(1342,1085498367919333552),(1343,8892402627796627103889),(1344,76473524203656097062863002),(1345,26296313544650701335158813),(1346,1139544311555875029),(1347,127005942538390),(1348,886453927976544622506295017478),(1349,12619095225769386475590),(1350,8781690607368437637255),(1351,1523808),(1352,8965959888621007880326),(1353,62871706699349633019265160),(1355,21542740060),(1356,436899745752383544),(1357,194068164870200),(1358,1949911),(1359,136904701427887),(1360,136903761952921),(1361,76473708738656327737770163),(1362,103366643826845),(1363,1540295401709166614),(1364,616563963369134864528970277043),(1365,238054401105946),(1366,123616834470152191827386402),(1367,1139547057717362845),(1368,106115221545120),(1369,547234786332095281645961289864),(1370,1121523865061171353),(1371,1441220604597854264),(1372,1094496770006950035),(1373,11807055747636974329912),(1374,1089974476467519658),(1375,842273746773524627),(1376,136904768684215),(1377,136904701575351),(1378,76473708765688921222447308),(1379,1040455773166362759),(1380,136905372803299),(1381,16175096030),(1382,1288059732078313497),(1383,130307027779789),(1384,1139547611231625431),(1385,515041091276016255618669183112),(1386,508960086287400982),(1387,990907380433895562),(1388,1288077325875011598),(1389,1094478076094898330),(1390,136904701657263),(1391,121510599155912),(1392,999920077649633427),(1394,1121529913046376658),(1395,1094496768799236243),(1397,1288059733152096281),(1398,96722847061618768717815864),(1399,9335169527061703000269),(1400,2064480),(1401,136905574121655),(1402,136905574113463),(1403,1139547061408891068),(1404,465521373494125413362618785932),(1406,4169256925422543880209),(1407,139104932995102),(1408,2066283061724846432270),(1409,139104395132958),(1410,1044962122311065646),(1411,136904768684225),(1412,3800281511003024515097),(1413,1950106471098474522),(1414,69517699248872053776449592),(1415,8486186879327628877871),(1416,116009685147786),(1417,1022413884181561479),(1418,1139544862251032763),(1419,9335137974922652278937),(1420,1116992773347090489),(1421,139104933011633),(1422,1094478076094898315),(1423,128100688822369),(1424,102266796220470),(1425,4464548965583463874585),(1426,117269494144201286230491165),(1427,123615100291544634567647238),(1428,1292595219824869423),(1429,7932924208295196278922),(1430,122105197422654854925770786),(1431,75264635318068610969821394),(1432,133605831155925),(1433,9335137999114257268946),(1434,1071984270166769839),(1435,8781487944834846146698),(1436,9335174030111306088648),(1437,53331683262478),(1438,626464763378904289328635305998),(1439,1094478076094660755),(1440,1094498966815457414),(1441,106114617417881),(1442,16242098262),(1443,100617327452256),(1444,1139532765609918618),(1445,563016480116449336),(1446,235851083202582),(1447,589329282504743856253971128342),(1448,1139516821147631786),(1449,999920075032182923),(1450,626454483561325360477209296944),(1451,98416425255046),(1452,8966135551548611543186),(1453,1292580927314640918),(1454,133605831139506),(1455,626464763378904289327964217358),(1456,1540287703248683030),(1457,1040432681274695830),(1458,69521130654015936266649614),(1459,134706416558269),(1460,8781690634858845749391),(1461,1004403884255740079),(1462,1035927976296177703),(1463,1121518915044114607),(1464,9187564047075276095689),(1465,9664061455),(1466,1504258906229702670),(1467,1657386792259166225),(1468,1085495615113519274),(1469,62128917135374),(1470,1540278906819895327),(1471,117653515919375),(1472,20871782497),(1473,1080966175620202523),(1474,569517102317626487904107937806),(1475,1540278906819698713),(1476,3209985700644520189966),(1477,134156727894231),(1478,1504264404458881038),(1479,105557411618831),(1480,1139516821147066461),(1481,131406405189836),(1482,8781496958631842013354),(1483,8781492448984833540251),(1484,1139547061408858300),(1485,824256600088977543),(1486,9335142478522279706794),(1487,1085464278964977830),(1488,8781690634858845888646),(1489,1035945574924869696),(1490,130854300278954),(1491,157232243326993),(1492,22482264144),(1493,61146921975063847792725458119500890146),(1494,9335151511010368905354),(1495,101716571013262),(1496,1099011915781652655),(1497,4464621029226963206161),(1498,1085494518353567920),(1499,6161428719241707831310),(1500,8818512056613516525702),(1501,122059884806282),(1502,968374537145409671),(1503,23623114769),(1504,8929070911221920907410),(1505,16175194339),(1506,1139547611231781052),(1507,15503909039),(1508,139104597442748),(1509,999910180568653971),(1510,463918592455557145),(1512,9150688559029829476539),(1513,1139516821147615392),(1514,67103352950441142543122578),(1515,106115490046127),(1516,1071953480082661511),(1517,601710797078850408706309496970),(1518,4169256927621567135761),(1519,96217066512527),(1520,96218677125255),(1521,1004399485672153223),(1522,1950094376806309913),(1523,9335137999664952344752),(1524,1121530459983372438),(1525,1135044011536875687),(1526,193521630584924),(1527,130854367469743),(1528,11806956639300933394492),(1529,139100771664029),(1530,1139516821147680944),(1531,1585384722753306704),(1532,1771099123350428106766),(1533,1771099123350428106769),(1534,1139547607875936432),(1535,117657945956491),(1536,117658281533526),(1537,139104597115068),(1538,1523742),(1539,136905574121665),(1540,132505379938449),(1541,999920077649698973),(1549,1071953480082833547),(1550,1089973376754573478),(1551,130857521504398),(1552,1135044011470209200),(1553,463924093772234774),(1554,15235145895),(1556,15503966383),(1557,122056126210131),(1558,1121502422637977753),(1560,1080963972637270070),(1561,112163810410637),(1563,23623245921),(1564,119311374590104),(1565,12953264273),(1566,117571983898560719302574086),(1567,549710364953938369084457599111),(1568,1134986279256858705),(1570,1071958977708155046),(1571,292766414593712159),(1574,1135033558256771143),(1575,101167351849095),(1576,1044962119425318983),(1577,9298276032309361516649),(1578,8781564506578871468171),(1579,79172421288017),(1580,9150675058121249792105),(1581,1117019159009247337),(1583,819740354534367366),(1584,130302598029450),(1594,136902151209135),(1595,13872496542763753201720),(1597,123615100178952994481725446),(1598,999920077112828061),(1602,117269494144199087408644130),(1604,842274297670353043),(1605,1094477526137757831),(1606,118211594469526),(1607,9335169510015715664027),(1609,1067475172243120282),(1610,8560311685525890449543),(1611,1099011915781955759),(1612,131957301952722),(1615,1040432681274720431),(1617,1089971177395699883),(1619,2064414),(1621,106115557187614),(1622,1135044011537268920),(1623,131407143067786),(1624,122608969900166),(1625,133605092581515),(1626,101167352111254),(1627,100617059246230),(1628,193530287710300),(1629,999897533902905482),(1630,1139547611231748280),(1633,963870386016215063),(1634,963872585039691799),(1636,9150620988537844391975),(1637,133605092442262),(1638,133606300901577),(1639,133605092892873),(1640,4169401060402902851606),(1642,1504242962169978911),(1643,12322888959833321889823),(1644,11437373169657520111647),(1645,55011732994507992415272974),(1646,1441214007528095791),(1647,1441187618913443865),(1649,1121502422369714342),(1650,118207768879242),(1651,136904701575361),(1652,216198623187427350),(1655,122601989398551),(1656,1099011913835569335),(1657,1071953480082636935),(1662,91284746525816695934017578),(1663,1324114368627269655),(1665,1094496770007195795),(1666,788210208870621322),(1667,62871559003796005113151628),(1669,157233317142554),(1670,1121530463808970936),(1673,792729753094307879),(1674,1071953480082833423),(1675,16175055023),(1676,117570471175457090184601610),(1677,10469466140),(1678,14362820694),(1679,963832448436281361),(1683,2398346975798534291481),(1684,1328616869145706530),(1687,16712016099),(1688,9335151500565276999836),(1689,1139547611231649980),(1692,1135039612819660976),(1693,8892402621749917253808),(1696,5111783786199394620848090802684006),(1698,1085497268072161446),(1699,14757953769650516557876),(1700,963865983540518927),(1701,136905574113473),(1705,9003105606937009897651),(1706,1089998668676251814),(1708,16913186902),(1711,1139547611231355057),(1712,139104596238397),(1713,1612380482799722566),(1714,589329584920751820179040944280),(1715,1121523314298642585),(1716,16616688747293212372292601788047179791),(1717,76473487377727443424665746),(1724,16913465464),(1725,1441218405574606903),(1727,1288077325875011601),(1730,16912924726),(1732,1071984270166507591),(1734,12886425664),(1735,100617059246103),(1736,1982589),(1738,28790497297),(1740,9298023807094353002650),(1741,53328394502161),(1742,436896996301987857),(1745,157233317142550),(1746,1585405616964206689),(1747,4612231007314788196408),(1750,163425615864559321056148537350),(1761,102814740267142),(1763,16644980856),(1764,163425615864572832405390508047),(1765,1860034480363200543),(1767,1071952928380690570),(1770,28790497372),(1771,53332153016342),(1773,842274297670213770),(1777,131951059804241),(1778,1288077325338140697),(1779,138550747488352),(1782,1071957328373358734),(1786,1012654901145611788609271324687),(1788,9187451410349575798929),(1792,122105197422659802929315869),(1794,289712426013869455805281026054),(1797,133057014005867),(1799,391858251249213454),(1802,990902980709662867),(1803,16242311280),(1807,9335115473417257050290),(1810,28790628449),(1811,21542871137),(1814,16241918016),(1815,1982560),(1817,9335174030110366048401),(1818,9150404794861318774800),(1820,1080966727188504688),(1823,1085498366040285360),(1824,4169401045559495966751),(1830,828762946817638538),(1833,16242229350),(1834,28991823952),(1853,25233924197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7413b85190189 0x204c140828300aa 0xc343d389bb032e 0x4dc14c82c301ce) (w 0x2dc10180cb027e 0x1854162874f0f16 0x238432a85ff1052 0x1de41cf84730c9e)) (q (w 0xc3205bcd1d03ee 0xcc444180e3102e 0x2dc3f683611542 0x1ec23986550c2a) (w 0x2d4056839f00ee 0x1143cd8199014e 0x300468e81f70ef2 0x23ea03bc09d0e0e))) (q (q (w 0x1fb455081891106 0x13bc1e3407b8ef2 0x75c0738da30406 0x20a403d813f026e) (w 0x11cc07186550c2a 0x57c05a839f1812 0x66403b87a3049e 0x34740fb80450f36)) (q (w 0x11604e87071802 0x213203bc3fb01c9 0x65c3f9860b0262 0x27617c82de80f7) (w 0x29e29f8a2514b5 0x1c1a056c02f068d 0x1421540b59a16 0x32e2b287a8816f)))) (q (q (q (w 0x3861ad80ad078d 0x15943d488af197a 0x1e8426281c3153e 0xbec06540e389e2) (w 0x4be4f7879a81d3 0x282422788090f35 0x1ea4470812f09be 0x8d466e85650c22)) (q (w 0x1cdc3d080e90ef2 0x38e68e82e501c6 0x1ea4097c53f1791 0x38c27a87a10aca) (w 0x18144db8acc81c7 0x4c6365874f0e0e 0xb7409ac02f0ac5 0xabc0f28523095a))) (q (q (w 0x8fc46c85d717ea 0x13c46148bc90386 0x21720a7cd1d05f6 0x1b2c1528b0104aa) (w 0x347417d87a70e9e 0x13541fa415f8e0e 0x172447085e709fa 0x36542f44183846e)) (q (w 0x50451e81eb0422 0x378c11b8183032a 0x57c0cf879b0d56 0x1e8427a87070122) (w 0x38c0a787371a3a 0xbec4ac84f51ab2 0x1aaa0a7cd591a3a 0x56411e800f151a))))) (q (q (q (q (w 0x148c1d482dd16aa 0x7d40e184a70f36 0x1fda0c4c4f11852 0x66611a88330122) (w 0xea40c4822d16a9 0x6641018bc90f36 0x28a20c4c4f503d6 0x90430586ab0fe6)) (q (w 0x7de2788b9515da 0x7dc39b82ad1065 0x6260c482df0282 0x3dc1ce80250731) (w 0x846d184db0c4e 0x1fcc11a80910332 0x165c14140258d2e 0x134c1cd8d1909fa))) (q (q (w 0x12b453b833306de 0x295444784b10c2e 0x2714227845708a6 0x70c3cd83a917da) (w 0x2144012820309e2 0x219c34b880111c2 0x182c30786110c26 0xb9417e830d0dd2)) (q (w 0x1e2c390879d0312 0x1e9c2448d1d0e9e 0x220c3bc8d590f42 0x9638380e3029e) (w 0x1692071c1b11239 0x1e9c44184b31a3e 0x279c3cd414f8ef2 0x53c6af87a909c2)))) (q (q (q (w 0x90411f81dd0d56 0xbda0a7c79f045a 0x1fc2a887070c0a 0x1e9c46c85330966) (w 0xa6415e81d71792 0x34745fa82fb17fa 0x2cfc682418989ea 0x65411e81410d56)) (q (w 0x1a3430a88290622 0x2e5429981f50aa2 0x66603f84f51792 0x6c42998a1f0449) (w 0x183c400895b0aa2 0x12cc0cc82e5061a 0x16343a787a71106 0x53c6ac81890ef2))) (q (q (w 0x943cf8d1d0f42 0x2e9413e82248313 0x14fc4528bc905a6 0x33cc0fa8b408333) (w 0x6643838189044e 0x16343d0814f1ab2 0x11f468e84f5004a 0x2dfc39b414f804a)) (q (w 0x66655088908313 0x2e140ca81451a31 0x1d3c3c587210e0e 0x1ba4178859903ef) (w 0x17a436585a7008a 0x84c45382a10536 0x1e743bc82350a82 0x1d3c0da84890e42)))))) (q (q (q (q (q (w 0x116448a42f78e6e 0x2e141168bf50f52 0x1c1c37486cb0c0a 0x271c3cd819d033e) (w 0x1d3c2448d1d05ee 0xe217bc1890e6e 0xedc2ec85eb06ae 0x8dc10985e90b5e)) (q (w 0x169c0fb85ad0f36 0x3dc0da82130bd2 0x8dc0c48b8501da 0x122439b82f70d56) (w 0x5201cc7070e9e 0x1de42a088a71a3e 0x181401c86e913a2 0x1e7468e8707170a))) (q (q (w 0x16bc244878b0e42 0x8dc10985e90b4e 0x1d3c0da82f70d56 0x1b2a00ac1890e6e) (w 0x1d3c44182a10332 0x2fb43cd40398ef2 0x3641324189889e 0x1e7c0128b4483ef)) (q (w 0xedc2384015802a 0x21444b5879a85ef 0x5414c88330c26 0xdf21b1c6ab0e6e) (w 0x3dc02d8c7b0c52 0x1c8446781950422 0x202c3f982350f16 0x1844470860b0d2e)))) (q (q (q (w 0x244419861310a2 0xa643a786e90f36 0x1143838737002a 0x18146d1404586c6) (w 0x182c3f98707008a 0x5414c87371066 0xaf4302886e808b 0x1d3c012879f036a)) (q (w 0x1de400a82990e6e 0x2004481405b808a 0x2c040cb85190b8e 0xa643a787a71a92) (w 0x1b2c00a805b0f4a 0x1de400a82bf0c0a 0x1de400a82bd008a 0x166a00ac707008a))) (q (q (w 0x1a3430a830d04d6 0x11611d86090aa2 0x196c47084d10921 0x114188860b0c22) (w 0x30445287a70966 0x1e94390879d04aa 0x12cc4a78bc8808b 0xb9434184f50f4e)) (q (w 0x1de414c860b061a 0x16c0c48d3280b7 0x2144305830d05ca 0x1e7c3bc85fd10ce) (w 0xa0a02dc299004a 0x1ea402d827f008a 0xa643d0847d0aca 0x1e7c3bc82c50e9e))))) (q (q (q (q (w 0x16e68e87a5004a 0x11f42b280450f51 0x9fc141879f0f42 0x18943d34045858a) (w 0x161c69984df0a66 0x15943d481890b12 0x1a0c18682e50f42 0x219c47088510c16)) (q (w 0x1e9402285fb0bfa 0x137c33b40458f3e 0x11842588a090f36 0x15943d48039197a) (w 0x16c02288830f42 0x34743a787a5004a 0x2dda022c66b0ef2 0x2e4427e405b8962))) (q (q (w 0x1e9a108c3b705ee 0x219c34182bf1212 0x67c14c86050506 0x1d3c1228935062e) (w 0x543d280250f3e 0x204217bc0450cd6 0x31d418b87a70532 0xbdc35583b7047e)) (q (w 0x543d280250f3e 0x347407480450cd6 0x1163cd80450f42 0x4c217bc1950e0d) (w 0x8fc18b8299057a 0x4c60a0801504aa 0x2f243cf853318ed 0x15945a287a9004a)))) (q (q (q (w 0xc5c14c82bf0f4e 0x200409882db042e 0x13d403f81950b8e 0x5043d08d1d002a) (w 0x262434641318e0e 0xa6415e85510c0a 0x14cc259823f062e 0x13d44528bc90f4e)) (q (w 0x9423e879f0e0e 0x32e3d080cb002a 0x85e16c823f0445 0x6c468e80150196) (w 0x2d140988141008a 0x1ea44a78bac8197 0x219c2b282290d06 0x1814580828100fe))) (q (q (w 0xa6415e84b30d96 0x8fc63a83170f4e 0x6c43a780250f3e 0xb7412a87a1008a) (w 0x5406582df03ea 0x2bda022c7071a3a 0x1145a240cb98ea 0x1163d08d1d01d2)) (q (w 0x3a626f89bd0f35 0xc3417281890b12 0x1142b287a90ef2 0x14cc2a8868911c2) (w 0xc3417281890b0e 0x12cc2b287a90ef2 0x1145a280250f3e 0x62407485828263))))))) (q (q (q (q (q (q (w 0x200447085510a66 0x1ea4098860f0c22 0x943cf84b30aca 0x20042aa40e9968a) (w 0x1e7c25980e90c9a 0x324a074cb45004a 0x2824533813185aa 0x2f221b1c53f1a66)) (q (w 0x195430a830d05ca 0x14fc45283630312 0x1de427a80e90f4e 0x11f42b287a9029e) (w 0x540228b45004a 0x11841b140e99a3a 0xa644418039114a 0x943d4847d01d2))) (q (q (w 0x13d45a28565029e 0x560228d1d002a 0x1e82012c14105ed 0xd640564015802a) (w 0x70c09e82290952 0x201201cc4ef0982 0x1434284822d0962 0x1460288dac808b)) (q (w 0xc32056c1f10c1d 0x9422440e985de 0x1c1c048815e804b 0xc5c15e89990e6e) (w 0x1e8c1268d1d05f6 0x210c383414f802a 0x1e6c23986551052 0xe7c0afc07f0d96)))) (q (q (q (w 0xaf427782290a1e 0x93418b81d703ca 0x34743a7814f05f6 0x57a0a7c0150f46) (w 0x69446f83ab026e 0x1194443879b00ee 0x33cc04a80230d56 0x2e540fa800f0a0e)) (q (w 0x13bc2c3810f0486 0x1e6c1cf88128047 0x139419884cd0a1e 0x90c2a185330f4e) (w 0x8c1218be709de 0x34745a2874f1106 0x543d184ef029e 0x25343f68a5a8047))) (q (q (w 0x14fc6998d1700ef 0x2d1400a87a30046 0x1e6c54d80a68047 0x132c68b8cbd0532) (w 0x3dc63d410f8ef2 0x1a3a0afc195032e 0x2de423e833105a6 0x13bc287813d099a)) (q (w 0xe7c239879a8313 0x34741218b450312 0x184c42880150f46 0x1de41728883061a) (w 0x2d140878a63029e 0x53c17280150f46 0x14341cf8bf68313 0x21440c4844f0b02))))) (q (q (q (q (w 0x43c441830d0c26 0x13bc0a78779168a 0x543d1824305ca 0x142c056830c821f) (w 0x14fc2be87a71106 0xb94121810f0a66 0x543d184ef0046 0x8e0a78779168a)) (q (w 0x21443558bbf0f35 0xc3402286131812 0x2b629982e50afa 0x1aac3cd885511f9) (w 0x114227839f1812 0x14cc43440458b12 0x143a087c53f0f4e 0xc44355822d1812))) (q (q (w 0x1334087818991fa 0x2b402284e50662 0x14fc2a187a71106 0x543d1874f0a66) (w 0x1cdc0a78779168a 0xeac35540458046 0x11c41cf850f049e 0x62430988510f36)) (q (w 0xe342278331099a 0x117439b85850b0e 0x1dc2c740ad8b0e 0xa8c056410f8f4e) (w 0x11c2056c587021e 0x113c2c0879b117e 0x187c2f98552821f 0x1e6c237845708a6)))) (q (q (q (w 0x183c400878b0f3a 0xd2c186861310a2 0x20f414183310182 0x1e7c23e81b50a5e) (w 0x543d1874f0d26 0x219c3748d1d168a 0x53c3bc830d0c16 0x24442186ca8183)) (q (w 0x298c0608707000a 0x1fcc17e8737021e 0xc3430988510c16 0x543d180ad05ca) (w 0x53c3bc8d1d0e9e 0x163c053879a8183 0x184c42880c10f4e 0x1de405682e5061a))) (q (q (w 0x543d18b45029e 0x132c65e40a78e9e 0x29c056c2991106 0x2d1400a87a3008a) (w 0x1e8a022c023029e 0x53c5a28015015a 0x7ac5bf8214814f 0x50405a40ad8e6e)) (q (w 0x179c2d380ad05be 0x95413f85fb0bfa 0x1cdc68e874f03a6 0x1c1c0488024815b) (w 0x2d4c32940258886 0x14c44b2802505c6 0x219c13f82550a56 0xbf4186860b0fe6)))))) (q (q (q (q (q (w 0x6d405380ad05ca 0x16342768bc30f3e 0x1d3c0118737008a 0x34745a280150f46) (w 0x14c200ac14f0ef2 0x3562011c2dd0872 0x142c74015802a 0x182c34189a2804b)) (q (w 0xf9428b8a8a808b 0x992053c6390802 0x6a056c3d907ae 0x30c20083270792) (w 0x192c2b686970c76 0x23ca00dc33708e6 0x464009820104ea 0x65c08d83110176))) (q (q (w 0xc3411c89f4816b 0xed444740c1861e 0x56c3fc410f8762 0xac446d414f8012) (w 0x6fc4ae8e168313 0x2d605a830c83e3 0x7d45d7806705c5 0x1e8c3f48b868473)) (q (w 0x14ac5ae83c50a66 0x23c42b487d70a62 0x1c443e787d90532 0x292a13ac1f10512) (w 0x87c177c19705ca 0xf1c283807f1656 0x1c4414c80e704ea 0xac43c186d303ba)))) (q (q (q (w 0x7c414582890472 0xf145224239856e 0x8e615c823884eb 0x72c6e142f78522) (w 0x7c425b82e305ee 0x2c4450342f79c72 0xc9e0fa873b039a 0x1f3c0f882391c16)) (q (w 0xa8c3b041f185ee 0x26fc3ad42398ee6 0x2b6438942f78e26 0xa8c419437d8eb6) (w 0xe363ad87850fba 0x222a1d8c957088d 0x100a1dac299062e 0x200443885530a36))) (q (q (w 0x3b43738acd0b8e 0x8fc0df8188876f 0x6fc39d82568313 0x141c4ae83e08793) (w 0xbbc34e43e18d66 0x7cc55f80e7043e 0x7d403f83e1001e 0xadc5d281dd078e)) (q (w 0x6241e486a70532 0x2c210fc1bf0b1a 0xbbe198896706c2 0xea40ca88b1059d) (w 0x8d462343618122 0xf863058cdc8793 0x184c4288c370f65 0xdfc54943fb861e))))) (q (q (q (q (w 0x56432b8bba8887 0x9940e94491801a 0xbec24887b300a6 0x128e614874305ce) (w 0x31f2254c8890805 0xb7c03884cd88ca 0x4ea0a9c15305fa 0x211c1ef80d3019a)) (q (w 0xcac0258aa10586 0x4ea066c4cf065a 0xcac4b644d18206 0x13ae029826489c3) (w 0x8d45f680a50ca9 0x3b446745078122 0x18cc16745098542 0x1e543948091014a))) (q (q (w 0xa8458042cf8f7e 0x5040f586ae8a37 0x65229ac8f905b6 0x14d40a082e51652) (w 0x294a29ac23511f2 0xa8414145418c76 0x2194471454981da 0x2eaa2a8c2330106)) (q (w 0x2d6c56c4335866a 0x1fb469d456381f6 0x15e60298de68aeb 0x2142f045818406) (w 0xf0c7298b451082 0x11fc1818ded043e 0x404627825d116a 0xa242c689d70212)))) (q (q (q (w 0xc0e30d8840843f 0x1b543d2861b0e85 0x2d122d2c7c90e26 0x80c1e18e530606) (w 0x275c0848101043e 0x43d2421f84ba 0x1ca43df87130daa 0x87c2628d548003)) (q (w 0x275c019828d04ba 0x2d145e68840843f 0x24cc0a083c31ca6 0x16222d7c6930b5b) (w 0x221c16a89e50a02 0x11fc25584c31266 0x163c0b785af0cca 0x404146825b04ba))) (q (q (w 0x275c10f80330212 0x163c27885ac8b5f 0x424080825b04ba 0x275c2d78203043e) (w 0x16b60a08932843f 0xc3a2d7caff1189 0x7ac305815b136a 0x65c5fc87f31c5a)) (q (w 0x176404182568bb3 0x95e4cc822d049e 0x13427283b90a21 0x7a41b4812b128a) (w 0x90c12b8202809b 0x132c466855d009a 0x2414680e704ba 0x1362d78289043e)))))))) (q (q (q (q (q (q (q (w 0x4ae20d8aa10219 0x97402684cb1959 0xcbc4f2404d8512 0x2de2ab80b702e6) (w 0x221c2bf840912c5 0x1ac0b78449142e 0x56c00487f908d6 0x2d9c2814257843e)) (q (w 0x7842b0855d0256 0x11ac3fc82570cd2 0x2412d825d02b6 0x240868289043e) (w 0x95e101825b043e 0x53e101814f043d 0x7d4115858d130d 0xee6146821f05aa))) (q (q (w 0xee403580610725 0x4ac48c8b670afa 0x9042b0855d0782 0x2412d825d03c2) (w 0xa2412b8105009a 0x80c0b7814f043e 0x2dbc498822280c3 0x9740a782d500c2)) (q (w 0x95c082828d04b6 0x186101821f03ea 0x161c2ab8d5509e5 0xcbc492858f08c2) (w 0x24095853b0656 0x14235810c829f 0x95e279858f02df 0x87c004825b1586)))) (q (q (q (w 0x53c02680610412 0x87c02680610412 0x53e12e825b051a 0x95a146c409142d) (w 0x87c004825b098a 0x32b402680610412 0x53e12e814f0512 0x95e3ed82350f11)) (q (w 0xe04492828d07a1 0x157409583f306ce 0xa360048b670abe 0x140c279812b1585) (w 0x4ae004816f0b1e 0x20743f983e10ef5 0xa3409543939b46 0x1340308209029e))) (q (q (w 0x97412d8289043e 0xc3c6d18702809b 0x3352030c6151052 0x1ec2095cda31162) (w 0x6820a7cde318ae 0x92c026821f955e 0x1418c8317087a 0xa2617d8bd70562)) (q (w 0x2f5c101428d8af2 0x8fc3a2428d851a 0xa3416985810b1a 0x231c00742898512) (w 0xa245168894851b 0xf4604888348773 0x32ac0b78c8903d6 0x28b40df83b90406))))) (q (q (q (q (w 0xa4c07382910362 0x14a2144c2b10512 0xa244cd43b98866 0x2c6c60e43e18312) (w 0x133c05b43f383aa 0xa5460e840b197a 0x26644898189000a 0x2de1f082b50512)) (q (w 0x2dc13e828905cd 0x268205bc2b507c2 0x22320c4c1890512 0x64c38843e18572) (w 0x102e30a88291066 0x243221ec3ad0735 0x3c4202453b86a6 0x15e60c481748aaf))) (q (q (w 0x1ec43f288d50e11 0x16be02682948b03 0x25722ecc2b519c6 0x17da01ac0350066) (w 0x32cc5ff402d805a 0xc342a987868bd7 0x171c3f988010c16 0x17ce3f88b868bdb)) (q (w 0x1c0c3638a450ef1 0x17ee0c987028bef 0x2b02205c8290816 0x1634198841b082e) (w 0x185e1c185888c13 0x18962c684610892 0x38ba304c04d0c11 0x242768dc700b2)))) (q (q (q (w 0x151c5cc8bad09d2 0x18942c68a4d05be 0x162a314cadb02d6 0x18a4304820f0012) (w 0xb740b58a4d0c4a 0x83e2c682df15b6 0x26bc3ef82bb0da9 0xf0c0a0833709e6)) (q (w 0x83c0ad804d168a 0x4716458b9ca6 0x13c42518d670406 0x153413d858b0912) (w 0x60b5858d0662 0xa5451781d90275 0x1415d8aa10aee 0xb9c0b585a5009a))) (q (q (w 0x2fa44988bae8947 0xb541698b671266 0x345c2c780011726 0x96c1ef804d000e) (w 0x8d40c243df85ce 0x1c643eb8001089e 0x128c173858f0d26 0xf7c10180531c5a)) (q (w 0x280455440018f66 0x128c26180010b1a 0x6198847f07be 0x194432a84d5040d) (w 0x1f5c227823517da 0x38b40c386930e32 0x130c422820300a6 0x1efc394847f0912)))))) (q (q (q (q (q (w 0x9ec3d983310fa2 0x6c415c8290830b 0x196c51184d9092a 0x1f5c5f6864b0d2e) (w 0x2d1472983370fa2 0x74c5b38af2840f 0xb9c2c7820709de 0x132410343df889e)) (q (w 0xcc438c844f07be 0x60c280010f66 0xf0c10189811081 0x1c103c005066e) (w 0x2d140c28e530002 0xa645fa87848003 0x171c2d182830a92 0x61646a8197045a))) (q (q (w 0x2bbc4a483f10e31 0x128e0968acc87bf 0x21022bbc2d7172d 0xe2419b838b13b2) (w 0x143c2858e53073e 0x1d6c1218add0996 0x11ac0038b450f66 0x162e277847f1a2e)) (q (w 0xbdc0a0811115ad 0x90c01c8e53066e 0x11ac00383f1168a 0xb9c23f8d170a8e) (w 0xbde2c5816b15de 0xa8c19b8a5d0809 0xf0c3ad8e5301f6 0x11ac0038b450072)))) (q (q (q (w 0x90c2c587dd08fe 0x5ac17b892f1c5a 0x44434a43f185ce 0x169627782430aee) (w 0x11242d2859506e9 0x90c2bb858b15de 0x13bc0b582f70b0e 0x27c217bc3f105ce)) (q (w 0x394a1f8c2a3025a 0x101435b833713da 0x192c414863b174e 0x1d6c07d846f0caa) (w 0x11ac0038b450786 0xbdc3d98887089e 0x7a217bcd1702d6 0xadc020893d1252))) (q (q (w 0x65436a84d90b8e 0xf0c048861b0d22 0x1f4449983370282 0x163a2c5c00b0012) (w 0x9943294187830e 0x111c224865700e2 0x16940ad81f88b4b 0x61c312cabd0c13)) (q (w 0x342a314c2e705ee 0x18ce17b82030282 0x210c490839f02cd 0xdd4048839900d6) (w 0x18cc224836d1866 0xc3430587f30d2e 0xbec17e8e2d0546 0x2bbc1e1862905ca))))) (q (q (q (q (w 0xbdc101816b05ce 0x1ecc3ee81870eb6 0x189c0da833a8c53 0x57c1cd821501ee) (w 0x1a5c26d8da306fa 0x192c04385a91052 0x302423886b70caa 0x1d6c3ca8729073e)) (q (w 0x1f4471f80878122 0x1ecc0c382f70406 0x221c1a5845d089e 0x5ac31484650dea) (w 0x21c287433b8e26 0xd2c26487b30dea 0x113c443845d08ca 0x8cc284884089b7))) (q (q (w 0x252435b8b73019a 0x1d6c265850f1812 0x151419889991c5a 0x136c2c484e50b0e) (w 0x80c0c3833b0786 0x3360b587d105ee 0x189e19689750e31 0x189c19881150ab5)) (q (w 0x143c28583890afa 0xf0c26d80cd0996 0x1f4419d89991c5a 0x61c17b820302d6) (w 0x394c23188bc819b 0x18141038091030a 0x145a283c31082 0x61c3ad80cd08d6)))) (q (q (q (w 0x80c173816b08fe 0x118c67440cd85ee 0x2440778e53117a 0x2d141e18841040e) (w 0x80c23f846b000a 0x334116858f030f 0x192c65c40cd85ee 0x32e2103c37d0fe6)) (q (w 0x140c726433b889e 0x233415c841b0812 0x111c17382f70922 0x24021bec0cd0b1a) (w 0xbdc248837d0b4a 0xdf606682e70b1a 0x108c0818df90d6d 0x152410986d50466))) (q (q (w 0xa3a109c75b036a 0x16242ac82d5038a 0x233420d84e514c6 0x168c2f382130eca) (w 0x39400785c70b92 0x5040ab815b032a 0x12442768e5306fa 0xf0c04882e70b1a)) (q (w 0x38b417b8203019a 0x370a109c16b1332 0xbdc248820f12fe 0x8ce06682e70b1a) (w 0x8cc04381dd0a21 0x156c2b08b670af6 0xd2c26487b30dea 0x118444384650836))))))) (q (q (q (q (q (q (w 0x5ac3e88213089e 0x21e1e182f70406 0x21c19681150969 0x13b42c682f70406) (w 0x5ac4cc8e2d019a 0x2ce46b58b5e810f 0x3ec4374213910e 0x15843ad8299036a)) (q (w 0xcac19684c90002 0x1634248816b0426 0x80c1e1809105ce 0x21c5a2833705ee) (w 0x84e06684ed1ca6 0x2a84213846116bd 0x45430d865d0daa 0x21c5a283370426))) (q (q (w 0xb9c0b589991c5a 0x2442768e530b1a 0xbdc10180cd0786 0x242d68194810f) (w 0x81c32a80591052 0x1c643d9844f0676 0x13b43e8832b065a 0x244173858d0922)) (q (w 0xbdc10180cd0786 0x4565a280870fba 0x1ecc02c81c50b15 0x29b42c1875b0a0a) (w 0xcdc08a888707be 0x394c2c6816b168a 0x3341e1809109da 0x21c3ee82f70406)))) (q (q (q (w 0x81e4768948822b 0x262109c88715de 0x78c03e803715a6 0x7140fc829517e6) (w 0xcea04cc00908f6 0x141405289170caa 0xcfc41f8099045a 0x1e5439482e70212)) (q (w 0xf0c04887d10f7e 0xcb419582f70406 0x38b40b581150426 0x3342c6808702ea) (w 0x1ecc3ee84ed00b2 0x266066858d010e 0x349c007896d0da9 0x2404716814102b6))) (q (q (w 0x189430482e505f6 0xf0c17382f70922 0x21c08a82130656 0x1d6c0b580cd0b1a) (w 0x37542f442338132 0x56c48081eb042a 0x3b40c2437d8122 0x3c19f88371082)) (q (w 0x6d4119844f06fa 0xcac3d980990eb6 0x24404381150426 0x13b472984910786) (w 0xbdc10180cd0b1a 0x1e12043c2e702d6 0x8b411a86d50bc6 0x5204cc8d5030a))))) (q (q (q (q (w 0x3ec36a80cd92da 0x45613d832b01da 0x1eca066c32b0199 0x21c3eb844f19a2) (w 0xcb419583ff0e32 0xa944a78b14830b 0x12c426187dd071a 0x11fc06684ab1082)) (q (w 0x21c3eb82e702d6 0x614729834104f6 0x6c40da88010c16 0x65c04c85c70fe6) (w 0xb9c04381150fae 0x2e6204cc09102d6 0xe8a066c2fb17fa 0x45610c832b00fa))) (q (q (w 0x86427480cd099a 0x21435b803f17c2 0x21c0b5858f06ea 0x264101832b0012) (w 0x452066c07f05ce 0xb6c04a803f02ae 0x95417286b705ba 0x146c1508cdf15fa)) (q (w 0x2404387d71c5a 0x65c3f9860b05ce 0x316208ac84101da 0x13f427c822d17fa) (w 0x1ecc5c683a909a6 0x238442b858f022a 0x3b406681970b92 0x1f440b5896d1082)))) (q (q (q (w 0x80c19580870fae 0x5424482e70132 0x2b1c72940cd84f6 0x9ec23f8015019a) (w 0x24ca04cc0990406 0x2c00483a91416 0x3ec3eb844f019b 0x21c04c83ff0f66)) (q (w 0x2641ff832b0e32 0x13644fb4099865a 0xccc1a089b31ca6 0x72c03f8043006e) (w 0x3bc10181950daa 0x334283814101ce 0x1e5439489330752 0x2404387d70f7e))) (q (q (w 0x113c0ba8e2d0016 0x196c32a88290f66 0x1f745a2833b0c96 0x1d6c196832b0002) (w 0xcac38c87d10132 0x2ecc35b4001865a 0x2b1c01b8e53012a 0x21c3eb847f0396)) (q (w 0x74425540438212 0x10c10188611ca6 0x5d43d98e2d0556 0x210420d83690fba) (w 0x4244b6897f082e 0x2643ad8001067e 0xcac04387d708fe 0x10e00481f88003)))))) (q (q (q (q (q (w 0x24ca000c0010e25 0x2aea04cc00b0012 0xf0c4f887f30c16 0x38b415180990282) (w 0x279427487dd147e 0x5ac0008887010e 0x2661738b450eb6 0x1624066c2d717c1)) (q (w 0x5041e18a390d6e 0x1404220893306da 0xb9c04c832f022b 0x2c00480870fae) (w 0x2660b58001110e 0xf0c11a83610f65 0x24cc51f81411c5a 0x1f5c1738d910a02))) (q (q (w 0x221c0058009010e 0x24020c2c16b0002 0x28fa021c00b0086 0x1fcc305838d09d2) (w 0xf0c021814113e2 0x264101818513ca 0x21c3eb82e7168a 0x1d6c0b58001110e)) (q (w 0x38b413285348087 0x2e7404387d705ce 0x2c004809103f2 0x5ac17383c30406) (w 0x6164f486b68133 0x88410c8b7b010a 0xdfc1b6858f0f66 0xf0c0058901070a)))) (q (q (q (w 0x221c04387d70892 0xb9c04c816b0002 0x3343fa83fa8397 0x8f40c240cd85ca) (w 0xe243d983a90c7a 0x88410c84df18c2 0x3340048abd0b12 0x221c04387d70b1e)) (q (w 0x55c04c816b0002 0x33671682e70396 0x151c2c7821917f9 0x334497826516a2) (w 0x221c00582e7065e 0x81c04c816b0002 0x5ac00088870086 0x245c09885868087))) (q (q (w 0x2ef419788870a8e 0x2408487df0572 0xb9c021816b0002 0x21c3eb832f022a) (w 0x4443800b0012 0x299a04cc2e702d6 0xcc44a483cf1232 0x4443800b010e)) (q (w 0x1eca000c09902d6 0x4101804300a6 0x26604885348087 0x1ecc1d482cf0e25) (w 0x36440218e2d046a 0x410180870fae 0x10e0ac88028003 0x177c67e40cd801e))))) (q (q (q (q (w 0x2fb44e284d508f2 0x1ecc0a8848913a6 0x182c309880b10a2 0x163c10782e519ba) (w 0x8d43e887bf0f2a 0x1bd413d80870fae 0x824066815b02a6 0x3360b582e70002)) (q (w 0x6f4543840d1aa9 0xae456184c5038e 0x11fc066858f09e6 0x3361048001010e) (w 0x124208ac491001d 0x400782e70412 0x221c28189e48263 0x13741d388f882a7))) (q (q (w 0x8d400682650002 0xb9c04387d7019a 0x8241738001022a 0x3427587b2819b) (w 0x1e1417d82dd0262 0x426e816b019a 0x1345f440cd85ce 0xc345f8829902a2)) (q (w 0x1ecc5f686550c2a 0xb943eb844f16ce 0x299a08ac4dd0ff2 0x2ebc14a804d0902) (w 0x124c281844900d6 0xb8c0df8e2d022a 0x5ac08881f5147a 0x80c00084dd010e)))) (q (q (q (w 0x59a08ac2e7019a 0x101c5ee864317ca 0x86419b83c301f6 0x2b742c78e530442) (w 0xf1404387d708fe 0xb941718567168a 0xb7406988b30eb6 0x111c06c80cd0406)) (q (w 0xdd41c2837f001e 0x426e8449022a 0x111c1ea854705ce 0x426e8115001e) (w 0x14042c1413185ce 0x21c0b5813114ce 0x45400782e70ace 0x18ec20041318002))) (q (q (w 0xcdc5f683c50c96 0x1f5c2788e531776 0x80c17384dd010e 0x113c0008115019a) (w 0x4c45a2858f0f66 0xf645dd41319c5a 0x3c17384dd0262 0x32a000c001022a)) (q (w 0x80c00080cb85f6 0x21c173816b019a 0x5ac04380ca8003 0x207410140cb85ce) (w 0x1d6c07d80cb019b 0x21c3eb82e70512 0x1ecc1e1846b168a 0x8d40c340cb8002))))))))) (q (q (q (q (q (q (q (w 0x163404387d70406 0x4560658e2d0002 0x31c2c88c8519b1 0x2b645be808b0b2e) (w 0xce441485ff0c76 0x26744dd86550c96 0x1efc3ca872908e6 0x1c3ad823b01f6)) (q (w 0xea40658e2d022a 0x16341e180870fae 0x43d9846b168a 0x31407182848263) (w 0x1fc045808f0d6e 0x2b644f88ba70536 0x185441485ff0622 0x16343ca82e7058a))) (q (q (w 0x1d6c07d80cb1c5a 0x2d141e18115000e 0x3954098800108d6 0x21c3eb87b30752) (w 0x1ebc32a8c368003 0x15a43e780010ad2 0x129472940078002 0x3bc2028333066e)) (q (w 0x1c642c6838b1082 0x16242c384e50a8a 0x132c1ff816b08fe 0x32e277850e810f) (w 0x1acc010824f0406 0xe7c1d283ab08f2 0x1bc430584731012 0x21c17282fd061e)))) (q (q (q (w 0x1eec173816b13aa 0x42b487910e4a 0x1ebc26586550c86 0x1e0008569000e) (w 0x8619685451805 0x5ac2c389d50f5d 0x143a071c0010ad2 0x163400281158492)) (q (w 0x1f3c35986d107be 0xeac22782ab0962 0x154c2a7839f0752 0xffc0b5847308de) (w 0x15a43e9868d0caa 0x38c3d785330002 0x4c600085690caa 0x23c1ca82310801))) (q (q (w 0xe8423c88630116 0x1ebc4e2847308de 0xc3c378860b0fe6 0xb9c0b582e505fa) (w 0x190c3c887250f76 0x4c400085690caa 0x141c1014007800e 0x1624422844f02a3)) (q (w 0x12c425984df1ca6 0x5ac23f84ff09fa 0x15a43c887250f76 0x2a1c72941678002) (w 0x6160cb8b7501ce 0x1fc0428ded0d65 0x59c3e784ef030a 0x80c17282991052))))) (q (q (q (q (w 0x1eec39287910152 0x15a43e982a30eae 0x185418783110002 0x23843258697000e) (w 0xcdc28e41678c9e 0x235c2878e530962 0x1f3c35984ef0492 0x59c1cf83a90756)) (q (w 0xa64325863b0cb6 0x1c943c880a90406 0x1f4c15187570f76 0x185418880010ad2) (w 0x237444e4167800e 0x13bc124882f172a 0xea41d587cf0d66 0xb9414c816708e6))) (q (q (w 0x1e440548203061e 0xaac36887bb0e4a 0xc443e982a30eae 0x42b480070c2a) (w 0x42b487af05ce 0x3e40b2805082cf 0x2145d380a3017e 0x7d43ef40519452)) (q (w 0x504073875705be 0x15a40ca819715b2 0x37b2051c2e70002 0x164459240bf841e) (w 0x2fc13280b91b92 0x1eec162814105ba 0x42b487910e4a 0x22c03f82e705ca)))) (q (q (q (w 0x39c65a40bf811e 0x2fc4f881930eae 0x9c402886b30146 0xc3c101829905ca) (w 0x20a42d880a90622 0xb9c16280070c2a 0x15a43c887250f76 0x9145fe40078002)) (q (w 0x24404282030d66 0xb9c0b580010ad2 0x163c10d820280a3 0x6240298a410bb2) (w 0x2fe463a82028147 0x1d5c55e80fb03d6 0xbec3d780510146 0x15a417380070f02))) (q (q (w 0x1eba003c16b0002 0x14600085690c0e 0x42b489a70f5d 0xa6c17689108147) (w 0x2e46e485910b32 0x50416e825504ca 0x22c04780a313e2 0x2ff4716823b00a2)) (q (w 0x1c943dd82e7058a 0x1c11687cf0f22 0x15a43ab80fb02d6 0x308c72940518002) (w 0x15a43d782bb11ae 0x2a343fc40a38002 0xcdc0a08e53041e 0x28c4208a191376)))))) (q (q (q (q (q (w 0x8d410182e70f5e 0x2904716823d0d66 0x1c3e7822d00a2 0x32d2051c0010ad2) (w 0x39c07786d10576 0x38b411a82030146 0x15a43e780511482 0x1e003822d0002)) (q (w 0x10a028c5af0521 0x106c48c4043801a 0xf0a051c4930a06 0x11ac0028b450606) (w 0x2d9c021800f0146 0x80c72985610aba 0x6fc0e381c503b6 0x28e17382b900a2))) (q (q (w 0xf0c420861b1ca5 0x11ac0028b451742 0x2e6101847f0b1a 0x1a4c3e78e2717e1) (w 0x1f4c17287af00b2 0x42b480090146 0xb9c0b582fb1c5a 0x2e600480b9017f)) (q (w 0x182c4cb863b154d 0x39c084830d168a 0x71442082950556 0xb9405c800f08f6) (w 0x28c3e982fb1c5a 0xb9c02180010ad2 0xf3c5a4416582d6 0x2c8c3d74185865a)))) (q (q (q (w 0x37941e14187889e 0xf0a0dec46b168a 0x154c28b81cb970e 0x7464208001168a) (w 0x1ebc5778b8d0f9d 0x15a40b583750122 0x11241e1836d0002 0x744084829705aa)) (q (w 0x61c05c800f037a 0x1fcc34b863b1002 0x2104186860b0c1e 0x59414c82b703ae) (w 0x38b417282030086 0x1f4c173816b05f6 0x10e00085690146 0x394c5f084b30d41))) (q (q (w 0x11fc5de8ac705a6 0x28c3e982fb1c5a 0x5ac00085690086 0x61456240b985ce) (w 0x2e4007815b0a06 0x61c186861111c2 0xbec71682e50556 0x6fc0f980a30fa6)) (q (w 0x5ac68b87cf05ce 0x2e600085690086 0x2e436881051399 0x42b48043037e) (w 0xadc05f8dda8173 0x18ec0e540bf85ce 0x265c18685170c16 0x2d1405f88410556))))) (q (q (q (q (w 0xbec71682e50172 0x28c3e982e702d6 0x394a05cc0010ad2 0xabc4f988410bc2) (w 0x59c11688db056e 0x2e42358b450786 0x11fc0518043037e 0xb9c0b582fb1c5a)) (q (w 0x3c428f84028087 0x182c31d8b450142 0x10c3ab82a1061a 0x38b417280010ad2) (w 0x28e173816b05f6 0x1f3c05ccc370f5d 0xc3430988511a2e 0x15a402187570542))) (q (q (w 0xbec71682e50002 0x28c23582e702d6 0x80c57583c28147 0xc3430587f30146) (w 0xb9402187570542 0x5ac17382fb1c5a 0x5b2051c0010ad2 0x31ec2cf80df00ea)) (q (w 0xd4c23c85b30b42 0x15543d7847308de 0x200442880f701e6 0x184c1e189110b82) (w 0x14e429b860d0c1e 0xa8c4cb830d0a32 0x1e4439287bb0fa6 0x1bc417d8e2d05ca)))) (q (q (q (w 0x1d5c173816b05fa 0x42b480a30086 0x3c07284d080eb 0x79c5b381530ace) (w 0x172c68b873f099e 0xbf42358423108e 0x3ec1e140bf8586 0x1f3c19b83a9133a)) (q (w 0x11fc56e8d171ca6 0x2fc5a280430eae 0x15a405186d100ea 0x37e0b582e70002) (w 0x1aca082c33708e9 0xea41d587cf1c66 0x394c07d8337133a 0x2d1406f8add0786))) (q (q (w 0x10c3ab847f017e 0x15a403a80a30da2 0x2fe173816b0002 0x3ec048822d1099) (w 0x11041bf83c30a22 0x2a842128b670afa 0x38b417285610aba 0x80c021875705f6)) (q (w 0xb0c2658847168a 0x28c36882e702d6 0x1403a80010ad2 0x15a405186d1017e) (w 0x37d404440758002 0xecc23c888f02be 0x1fcc42884730786 0x182c309845308ae))))))) (q (q (q (q (q (q (w 0x1f3c11a8cdd1012 0x1eec05f820300ea 0x38b417287910e4a 0xb9c17e86f105f6) (w 0x15a4021875702d6 0x42b487af0002 0x1d626580ca8087 0x201a044c0e71b45)) (q (w 0xaac522898b0a2e 0xf0c0a080011082 0xadc14740a3968a 0x5640078101038a) (w 0x1f4a05fc2dd02b6 0x22cc0e98b2b0146 0x56c0ac800f038a 0x15a402180bf05ba))) (q (q (w 0xc32065c2e70002 0xa64237811902d2 0x182c32580510f5e 0x171c3f987d30b6e) (w 0x42401881930146 0x2fc42080cb01ce 0x56c00783c30de2 0xb740a0815902ae)) (q (w 0xb9c02180010ad2 0x163c051820e8063 0xb9c084804d0fa6 0xc402180010ad2) (w 0x2fe107858e809b 0x224a065c04305ce 0x28c647887f159e 0x5ac3e98b990196)))) (q (q (q (w 0xc402180010ad2 0xae4028404d809a 0xb9c02680a3838a 0x56c05f404d88f6) (w 0xc412d804d001e 0x2902018c04305ce 0xb9c0ba85d903aa 0xc4716404d8086)) (q (w 0x128c3e94031809a 0x2522026c8411152 0x16240ac89190a02 0x5ac021858705ce) (w 0x107c20e804c817f 0xc24018875702d6 0xf0c00085690282 0x2c3c101404d817e))) (q (q (w 0x25b425d8d170532 0xcc453d80310eae 0x11fc0008569079e 0xf3c198804d0a8e) (w 0x5640ad800f1666 0x5ac02185870b12 0x162427480bf05ce 0x68a026c16b0086)) (q (w 0xee05980b10076 0x2ce11e89951451 0x25401d82190b1d 0x74c1d480b30d66) (w 0xe2427287cf05b6 0x318413287af009a 0x10c0b5858909be 0x3c0a083090062))))) (q (q (q (q (w 0x15a40ab815902b6 0x13617383c30002 0x1b4400a833f0825 0x1d5c07380ed01f6) (w 0x10e43d780bf9306 0x1342278461110e 0x5640ad83c3001e 0x15a4173816b0282)) (q (w 0x2f02026c0310002 0x10c018804d0016 0x32ec00740cb85ce 0x32c248811105ba) (w 0xb9c0218031009a 0x10c02682dc8197 0xc4065826505ce 0x111c0fb82dc809b))) (q (q (w 0x31d468b8af68197 0x2af4065815b03f2 0x1e04018804302d6 0xb9c0008569009a) (w 0x221c21c80be809b 0x5640ad800f08c2 0xb9c1e181410062 0x5ac02687af089e)) (q (w 0x2f2a05fc0010ad2 0xb74132800d06ea 0xc40b5804d08c2 0xc605f82e70086) (w 0x122c026c3a9000d 0x5ac5cc854d1332 0x11ac5a280431b22 0x15a401887af0786)))) (q (q (q (w 0xb6470a40bf8002 0x294416e40cb84ca 0x11841c18abd0196 0x5ac3e784e90752) (w 0x3ec3d7804305ce 0xf0c00085690eae 0x37e018846b168a 0x50414c83b71081)) (q (w 0x74c16e88a3162e 0x11ac5a2804305ce 0x122c0b580310786 0x42b48d9109ea) (w 0x32c00683748223 0x228a065cabd04ca 0x368c14082030532 0x38c32a88290bfe))) (q (q (w 0x44412a80cb0af6 0x5ac05f80df09ca 0x1d5c07d804305ce 0x2d141e180010ad2) (w 0x4c205fc03108d6 0x10c2a682a30d02 0x11ac5a2875701f6 0x42b480bf1c5a)) (q (w 0x1f4a071c0310786 0x32c2bd80e300ee 0x42b482e704aa 0x37c27280310086) (w 0x21c4043407782d6 0x27c41f885c70fa6 0x1dc16e8141086a 0x10c173816b01be)))))) (q (q (q (q (q (w 0x38b43ab846b168a 0xf0c0008569017e 0x270c5b840778062 0x1f3a043c46b0b1a) (w 0x11745cc8087009a 0x1dc026c589110e 0x11ac5a2804302d6 0x15a401887af0786)) (q (w 0x1340b540778002 0x1ebc2358b450086 0xc41e180010ad2 0xea40038af6809b) (w 0x2d14021816b0f9e 0x42b487af08d6 0x12003c0310786 0x267436880e7196e))) (q (q (w 0xcdc1e187af1432 0x42b484e31ca6 0x2d14003847f00ee 0x80a000c03108d6) (w 0x79446d82950112 0x41cf850f03b6 0x4c40b38829045a 0x11ac5a2858d0086)) (q (w 0xb9c03b82891c5a 0x600380310786 0xcc402881d511bd 0x401082b9119a) (w 0xb9c0b5800709ca 0x1dc018858d0086 0xc9c1494001809a 0x861eb810c800f)))) (q (q (q (w 0x100c3d040318002 0x1cec15b80308087 0x24000887b038e 0x5bc224404d801a) (w 0xae4025885a80ef 0x6044e4817b0062 0x14ac03b896512ae 0x443d804d08fa)) (q (w 0x194c038800d0012 0x255c225404d85ae 0x33c44c6847d07c2 0x194c0388001009a) (w 0x14c3d7404d85ae 0xc32026c203009a 0xac43c04087855a 0x1c3c6458299010e))) (q (q (w 0xb940ad8159001e 0x1344af81410406 0x12dc6e1404d8002 0xb5c0008c8b0526) (w 0x3c0168bae810f 0xb5c043815b02b2 0x10a043c04d0002 0x14cc31d8cf1078a)) (q (w 0x1f4c18689970c16 0xac415c8b2b0f02 0x7d4193829903ae 0x21c43d895f01ce) (w 0x10e00082e5009a 0x1c3c016827506e1 0x2cac368828d0f42 0x1c0df82b712ba))))) (q (q (q (q (w 0x2b6c0a08831163a 0x10c0e980010086 0x10e58e828c800f 0x3c0e681f9096d) (w 0x4588898d08fa 0x21e4468000809b 0x322c02182fb1485 0x2aca044c2030002)) (q (w 0x1dc0bd89c9084e 0x34183854b0062 0x1a3c044898d03b2 0x1c4043847d0a56) (w 0xb5c39d804d03ea 0x41498c8b0086 0x1da018c0070aca 0x11f429580310afe))) (q (q (w 0xb5c0fa8071010e 0xa4c026800d0086 0x1dc40008c8b0e76 0x322c39d8293009a) (w 0x17cc2f640318002 0xc3436387790572 0x171c3f988710c16 0x154a026c2990326)) (q (w 0x183c31d880110ee 0xae418687150c16 0xbec02687070e06 0x1e22026c2e50532) (w 0x1fcc305830d0562 0x329c3d486d91316 0x1c2b28001009a 0x40417280310532)))) (q (q (q (w 0x12dc0a08dc30212 0x39c000883112be 0x33cc15c891a809b 0x21e016800903f2) (w 0xa643c48311045a 0xa240ba40898002 0x1fcc3058089056a 0x329c3d486d91316)) (q (w 0x13401880070aca 0x2260a081010212 0x1a743558a450d31 0x2bf45aa8708817f) (w 0x17dc05f83ad047a 0x318427483890076 0x10e40ab81f10b12 0x26342778175078a))) (q (w 0x774589822917c6 0xa2c073829903f2 0x401680090062 0xb5c04481410202) (w 0x226051804d0212 0x51ca790e11 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,242),(2,14966702233),(3,102816619577450),(10,14362787926),(13,2312449739784044436114456847859735),(16,8966067962917235605638),(17,8966135554847280685234),(18,15973335193),(19,138554572750960),(22,1094477526070321287),(24,102816686727346),(26,1094484123408851079),(28,8892371099301103141039),(29,515041091276016251770177159303),(33,8965964399369407094918),(34,124528251822921401642786841),(35,1400667318371532822),(38,842273747578994839),(40,1121499123901980838),(41,106115153797167),(43,1004408282301333551),(44,74961887318280646809296993),(45,1657452763560812561),(47,828762948696744074),(48,15975745091949497278486),(57,12483739702),(58,1121528812326486191),(59,66498373347121390960132230),(61,67128042189048957772431842428108062734),(67,623995228943288797387084357767),(68,6899906540166119088263),(76,6899883986427813683231),(77,117659959230615),(78,869297543829495962),(80,3210026235790281293849),(81,594280739987681568491225677854),(82,8782530966338704686193726175043598),(83,1837656672307961926),(84,1072086299601892661888882589727),(86,118211661447347),(89,34156139261156901846728721),(90,3568508561317665513108070039277691316413317130),(91,136904164516023),(92,23623245930),(93,10552798648845933420563),(96,960738189015586725194300145681),(97,1022572930636004262534762217506),(98,282270278373146871828672757766),(102,783688464079249430),(107,133605830647955),(112,71939093117878159921242278),(116,123624471534807940591976482),(117,1135033562417520711),(130,188030649163863),(135,117269494288329120636485649),(138,8892402627796626956433),(145,16912678936),(149,333304858486759446),(150,10589570629969407123512),(151,1139547611231813820),(153,75263159371343042257780872),(154,896319140586971274),(156,8486502194534135013576),(158,132506654998704),(166,133605160050823),(167,16107307089),(168,3529419075710993722792431910666271),(184,138554640228528),(185,9187577548526832779416),(187,1135039613222314177),(188,62871116281940435107168392),(190,12953509935),(193,86744597003439445391958033),(196,14966857911),(198,8781442908837230264458),(200,3800421109395924107281),(204,9335174031208602861721),(214,194621209395299),(215,1819509228529090594),(217,27650662497),(219,2089335797133173826439968242941962),(220,1139532765609566362),(221,1324114368627269638),(233,103366643826862),(246,264949393987766175309473398790),(247,1116994973847191595),(248,1080966727188471920),(253,8781690612866063130790),(257,1425454),(258,15201256648396795027512),(262,1085473625417654417),(264,7464798320403150999799123879002129),(267,58337570684929976759967886),(271,76473708517954653873438864),(284,9150449853946866901047),(296,2064570),(299,9298239982621621100591),(300,11289920815357093109778),(307,1080969473349263407),(313,188023401275474),(316,20106885910746344471050343242298236950),(318,1139547611231355047),(324,122608500039863),(335,846779546028187787),(345,73451025160138496763117707),(356,138550948528144),(360,1121528813870317752),(368,842270997188419627),(373,102258474082319),(375,65592048052411976316469388),(377,103366643793971),(378,8523413698179507732623),(389,66800826302568819349110920),(404,14794739153262386675778),(410,500915584819723043233922330186676045217826),(433,626472924476872035559049486515),(434,596752388752168830615831494801),(440,601702334598140131748141645966),(444,999917328870719511),(456,16913399920),(457,7084058664050863890454),(471,62128917102606),(472,9150688564528528466074),(474,9150431837357253328953),(476,1099011914909606109),(478,1693419987324641335),(479,9150404801458388541468),(480,16107839632),(483,1071958427885158542),(484,508942495980576799),(485,1139544310817661106),(486,1522279351851835410),(488,211692274780987414),(500,16617236399593237087901235419493253126),(505,9335173999871179284657),(506,11142342353119804121105),(507,115459056443467),(508,136905574113433),(510,15436562534),(517,130875075275160906681761814),(519,8191322753710955905175),(525,136903762043084),(526,119311441690777),(534,136354006220952),(535,1080990361923018823),(542,1504264402646474766),(545,7564079388915934544008),(552,3579082729297818148878),(554,138551350878272),(557,76473745663672971284643992),(559,93698687838172068329078806),(561,1071983720074371111),(563,106115221364881),(572,123314123386407213708361757),(573,12282175623),(578,3579082725447916797974),(584,122058341466259),(585,122060556353675),(588,133606300901530),(592,69823841904471627846181014),(595,8523413698179507806374),(596,436896998114328598),(599,1040455772025512102),(604,1621357445551800392),(607,1085494517279621265),(614,1139532765072941213),(619,1504246260704862239),(622,12550627462),(624,999917328266371207),(627,16107651184),(635,132504104468633),(641,999920077314154635),(643,2292159902540341457798651953037343),(644,2398324453952106733582),(650,8966135536155247370387),(653,2398324455051618361358),(663,9335147000266197999803),(669,36271648864106049949761570),(670,307044495029234019142147137554),(672,1860034480363200537),(680,2398328957002448101393),(683,1540278906014588953),(689,3210102802481504575502),(691,999920077985243283),(695,555403304076136881680630361674517332983874),(698,1085498366912831664),(699,8781501462231469383835),(700,16644579511),(704,594263812443230432954331349006),(712,14351864145614343323654),(713,1860017436120989718),(714,1085498364362350731),(715,130845172359183),(717,282280554242613596177798807570),(718,14942159955973048975366),(719,15089733908562725388294),(720,1842027226665943074),(721,3449143),(723,3514655),(724,3547439),(725,4464580488031405129753),(731,3449113),(732,3514649),(733,3547417),(734,26296165934664916056399886),(735,34457485285851971472023562),(737,157788307988509),(738,16241868830),(742,508960090045857814),(743,1769969632628015138),(744,1805998429646979106),(745,508963389251969046),(746,16644522104),(747,8228094636420488282251),(748,1121502422638190758),(751,3350823),(752,463918592455548942),(755,3481903),(757,1094468727896989835),(758,10589548096577771896888),(759,2398346971400487747601),(762,999901931748089994),(764,157786428899408),(765,1288135050839408662),(767,3547447),(768,13023883245182758805518),(769,194070715228242),(770,117659959230487),(778,3547457),(779,1139531665762771132),(780,999914578547695755),(781,463918593529339929),(782,1523837),(783,14942313105852063088706),(784,102266997989527),(785,15052993570294320398402),(789,34155991790799201516257294),(791,360328654200455182),(792,3514703),(794,3187027),(797,3383639),(800,3514711),(802,8523395679382683197575),(803,1441187618846343197),(804,11678343323),(808,4169450602750603173935),(809,842270998531358858),(813,3383655),(815,3481959),(818,131957436235823),(822,1135039612752363721),(823,8966158070098450612428),(825,11807055738833969094712),(826,282280555201983913344918634514),(827,62129655578721),(829,12483428368),(831,1522279351851835399),(832,1950089428668399638),(834,231455318769720),(835,133605831188693),(840,333304857412976654),(841,16175128798),(842,999920077246775434),(843,3383631),(855,1771099123350428139534),(862,9298276039463033053394),(864,76473745663681218024734920),(878,1117012018358452376),(879,188030850195478),(883,3209985700644520189978),(886,100059182391311),(887,1035930179346415643),(894,238047421784086),(913,869297544232149145),(920,139104933011672),(924,9335174031211086110920),(925,1094477526137757862),(926,819738705199775883),(928,1292595221972467726),(946,118209782145162),(981,1288108114348269599),(1009,133605160050886),(1011,1504264404458881094),(1012,188574365286456),(1013,8191264199766424395930),(1014,14832836817),(1015,9150233644884560453681),(1017,3383583),(1021,85222285721734),(1022,157784281120816),(1023,1072112597870639041122626953241),(1024,3449209),(1027,157788039708728),(1028,436899745752383536),(1029,3383599),(1030,391858249638526990),(1031,544999333096554552),(1033,544999333096456248),(1034,1693419988130340967),(1036,58032608742547210125959190),(1037,1697887849535651862),(1038,508960087361183766),(1039,4464580496828504932390),(1040,119311240405195),(1041,864757652734271518),(1042,918845936964616346),(1044,3547423),(1045,74961592138866218084008086),(1046,131956832190638),(1047,828762948495417479),(1049,1441214007528063023),(1050,1734183115005848895502),(1052,131947905556510),(1053,1094477525801844870),(1054,11437526296992653131814),(1057,1288059732078305294),(1059,1121523864993988761),(1060,1139547611231568050),(1062,2398346971950243561486),(1063,851266649557827642),(1064,3514721),(1065,4169401060404111015983),(1067,3481935),(1068,436899743470403601),(1071,10537361542),(1075,3383607),(1077,2398328961401300058134),(1078,1544765462205054998),(1079,2066283060076048801814),(1080,3449175),(1081,2810143),(1082,391851652568793110),(1084,2547999),(1085,133603213631638),(1086,1292563332980850710),(1088,2810191),(1090,1040432131183337622),(1091,16980353224),(1093,1116998272918749241),(1096,1139547611231617208),(1099,1139516821147631770),(1100,103366643826827),(1101,1360166255524700202),(1102,842269349062525062),(1103,12483493912),(1104,999917878961684627),(1106,1139547611231699122),(1108,1116998272919207993),(1109,69520318997255801788555286),(1110,9298280537558256320614),(1111,1139547611231748312),(1115,132506654916783),(1116,2941271),(1117,121508719665298),(1118,391851652568784910),(1120,1044962120432017583),(1121,1040432130981970062),(1124,1134986279256317967),(1125,1139547611231609016),(1127,2398328957551734079502),(1128,7563885732483294199948),(1129,8781492448984833335435),(1130,1771099121151404851214),(1131,1040432681274704047),(1132,1004408831521112206),(1136,3481969),(1137,1441187618644942865),(1138,842261651407437968),(1139,6494024117452704669832),(1140,1135039613222322352),(1141,1135039613221937328),(1143,103366642786347),(1144,16040878255),(1145,247607957051759257103510880262),(1146,102816283836477),(1147,1116998267818156087),(1151,1116976274834137143),(1153,1693419988129865753),(1154,13208332681419566800943),(1155,60755865109067949013082254),(1157,1139532765609935048),(1159,34154552728568326877552662),(1160,2398346976349900914710),(1166,1071952929722867854),(1167,995407130697097386),(1168,1504255606821888014),(1169,12322888965331752198158),(1171,206724628684856),(1173,206723823378488),(1174,11806758478171301486648),(1175,1139544860908855483),(1179,106114617442457),(1180,133605092835482),(1181,76473745663675170307899544),(1182,3449191),(1183,999917328870465671),(1184,8191349782456284315798),(1185,132507124990160),(1186,134704738697353),(1187,15906463915),(1188,122060556353740),(1189,106115422896285),(1190,16712106200),(1192,1914086472320417806),(1193,12282380438),(1194,126449676247070),(1195,136355885326525),(1196,12953551008),(1199,1094477526070542490),(1200,1035930174715650106),(1204,119311374540934),(1207,1094496769738989718),(1208,123315045737123898500644930),(1209,1094498969164882074),(1211,999917328870744214),(1212,16912613392),(1213,16241868896),(1214,391858249638559766),(1218,12322934004626560786446),(1219,122059885224090),(1223,1071983718934585510),(1224,2066283061724846407694),(1225,102264246001680),(1227,544999330948808760),(1228,139104932995265),(1229,1135013221453193390),(1230,436896997980028950),(1231,869298094524833945),(1234,13691871403),(1235,19261038672),(1236,436893146400636942),(1237,53328394534929),(1238,1288061931101593622),(1240,194069171617862),(1241,53331683262534),(1243,1292563883072307222),(1244,2066283061724846440470),(1245,436893146400636950),(1247,391851654179446810),(1248,193522435891229),(1252,14832697501),(1253,8892402596457726746766),(1255,175933739245628),(1257,4169450602748791193647),(1258,23624130657),(1261,2066283055127776673814),(1262,194065882890262),(1263,563003284097794077),(1264,869295894964674705),(1265,999917878962176135),(1269,132504104698040),(1270,1085494517279613073),(1272,1288077325875011610),(1273,1004404432869515279),(1275,13208413754460270772294),(1276,8781654578571083301017),(1277,8191264180520675368982),(1278,869298093920854161),(1279,1121527164602958040),(1280,8781695141208057913558),(1281,8855473062466562695215),(1282,75264635367608206870896850),(1284,1139547611231781084),(1286,102816284008587),(1287,9298276039463033012434),(1288,544999333566357584),(1289,436899746759131150),(1290,436899746356125713),(1291,999914579554689163),(1292,3579060207452397232153),(1293,11437373169657520209951),(1294,869297544366366874),(1296,193528878342224),(1299,1121528814205984976),(1300,157232243359761),(1301,11806425149669825175577),(1304,72846562344924362912047160),(1305,999910181373714586),(1307,1080925486374330383),(1309,8597223194669492920498),(1310,1139516821147566234),(1311,1139540462862344379),(1312,1121502422705299632),(1314,391858249638559769),(1315,1089998116370202807),(1316,238056951521336),(1319,1139544860908806301),(1321,1540278906819895321),(1323,8486322008206566809616),(1324,508960088569348143),(1326,12655605966224876904504),(1327,1094496770007425226),(1328,277330306866276256178634063906),(1329,1139544862318362829),(1330,86749319959964239933218841),(1331,1139544862251253964),(1333,122060555247643),(1335,1288114711418036255),(1336,27649646609),(1337,1089977225179488431),(1338,999917328870269063),(1342,1085498367919333552),(1343,8892402627796627103889),(1344,76473524203656097062863002),(1345,26296313544650701335158813),(1346,1139544311555875029),(1348,886453927976544622506295017478),(1350,8781690607368437637255),(1351,1523808),(1352,8965959888621007880326),(1355,21542740060),(1356,436899745752383544),(1358,1949911),(1359,136904701427887),(1360,136903761952921),(1361,76473708738656327737770163),(1362,103366643826845),(1365,238054401105946),(1366,123616834470152191827386402),(1368,106115221545120),(1370,1121523865061171353),(1371,1441220604597854264),(1372,1094496770006950035),(1374,1089974476467519658),(1380,136905372803299),(1381,16175096030),(1382,1288059732078313497),(1383,130307027779789),(1384,1139547611231625431),(1386,508960086287400982),(1387,990907380433895562),(1388,1288077325875011598),(1389,1094478076094898330),(1390,136904701657263),(1391,121510599155912),(1392,999920077649633427),(1394,1121529913046376658),(1395,1094496768799236243),(1397,1288059733152096281),(1400,2064480),(1402,136905574113463),(1403,1139547061408891068),(1404,465521373494125413362618785932),(1406,4169256925422543880209),(1407,139104932995102),(1408,2066283061724846432270),(1409,139104395132958),(1410,1044962122311065646),(1411,136904768684225),(1412,3800281511003024515097),(1413,1950106471098474522),(1414,69517699248872053776449592),(1417,1022413884181561479),(1418,1139544862251032763),(1420,1116992773347090489),(1421,139104933011633),(1423,128100688822369),(1424,102266796220470),(1425,4464548965583463874585),(1427,123615100291544634567647238),(1430,122105197422654854925770786),(1431,75264635318068610969821394),(1432,133605831155925),(1433,9335137999114257268946),(1434,1071984270166769839),(1435,8781487944834846146698),(1437,53331683262478),(1438,626464763378904289328635305998),(1439,1094478076094660755),(1440,1094498966815457414),(1441,106114617417881),(1443,100617327452256),(1444,1139532765609918618),(1445,563016480116449336),(1446,235851083202582),(1447,589329282504743856253971128342),(1448,1139516821147631786),(1451,98416425255046),(1452,8966135551548611543186),(1454,133605831139506),(1455,626464763378904289327964217358),(1456,1540287703248683030),(1457,1040432681274695830),(1458,69521130654015936266649614),(1460,8781690634858845749391),(1461,1004403884255740079),(1462,1035927976296177703),(1465,9664061455),(1466,1504258906229702670),(1469,62128917135374),(1470,1540278906819895327),(1472,20871782497),(1473,1080966175620202523),(1475,1540278906819698713),(1476,3209985700644520189966),(1477,134156727894231),(1479,105557411618831),(1481,131406405189836),(1482,8781496958631842013354),(1485,824256600088977543),(1487,1085464278964977830),(1488,8781690634858845888646),(1489,1035945574924869696),(1491,157232243326993),(1492,22482264144),(1495,101716571013262),(1496,1099011915781652655),(1498,1085494518353567920),(1499,6161428719241707831310),(1500,8818512056613516525702),(1501,122059884806282),(1504,8929070911221920907410),(1505,16175194339),(1506,1139547611231781052),(1507,15503909039),(1508,139104597442748),(1512,9150688559029829476539),(1513,1139516821147615392),(1514,67103352950441142543122578),(1516,1071953480082661511),(1517,601710797078850408706309496970),(1518,4169256927621567135761),(1519,96217066512527),(1520,96218677125255),(1521,1004399485672153223),(1525,1135044011536875687),(1526,193521630584924),(1527,130854367469743),(1528,11806956639300933394492),(1529,139100771664029),(1530,1139516821147680944),(1532,1771099123350428106766),(1533,1771099123350428106769),(1534,1139547607875936432),(1537,139104597115068),(1538,1523742),(1539,136905574121665),(1540,132505379938449),(1541,999920077649698973),(1549,1071953480082833547),(1551,130857521504398),(1552,1135044011470209200),(1553,463924093772234774),(1554,15235145895),(1556,15503966383),(1557,122056126210131),(1558,1121502422637977753),(1560,1080963972637270070),(1563,23623245921),(1564,119311374590104),(1565,12953264273),(1566,117571983898560719302574086),(1567,549710364953938369084457599111),(1568,1134986279256858705),(1570,1071958977708155046),(1574,1135033558256771143),(1576,1044962119425318983),(1577,9298276032309361516649),(1578,8781564506578871468171),(1581,1117019159009247337),(1583,819740354534367366),(1584,130302598029450),(1594,136902151209135),(1595,13872496542763753201720),(1597,123615100178952994481725446),(1602,117269494144199087408644130),(1606,118211594469526),(1610,8560311685525890449543),(1611,1099011915781955759),(1612,131957301952722),(1615,1040432681274720431),(1617,1089971177395699883),(1619,2064414),(1621,106115557187614),(1623,131407143067786),(1624,122608969900166),(1625,133605092581515),(1627,100617059246230),(1630,1139547611231748280),(1633,963870386016215063),(1634,963872585039691799),(1636,9150620988537844391975),(1637,133605092442262),(1638,133606300901577),(1639,133605092892873),(1642,1504242962169978911),(1643,12322888959833321889823),(1644,11437373169657520111647),(1645,55011732994507992415272974),(1646,1441214007528095791),(1647,1441187618913443865),(1649,1121502422369714342),(1650,118207768879242),(1651,136904701575361),(1655,122601989398551),(1656,1099011913835569335),(1657,1071953480082636935),(1663,1324114368627269655),(1665,1094496770007195795),(1667,62871559003796005113151628),(1670,1121530463808970936),(1673,792729753094307879),(1674,1071953480082833423),(1675,16175055023),(1677,10469466140),(1678,14362820694),(1683,2398346975798534291481),(1684,1328616869145706530),(1687,16712016099),(1688,9335151500565276999836),(1689,1139547611231649980),(1692,1135039612819660976),(1696,5111783786199394620848090802684006),(1698,1085497268072161446),(1699,14757953769650516557876),(1701,136905574113473),(1705,9003105606937009897651),(1712,139104596238397),(1713,1612380482799722566),(1714,589329584920751820179040944280),(1716,16616688747293212372292601788047179791),(1724,16913465464),(1725,1441218405574606903),(1727,1288077325875011601),(1730,16912924726),(1732,1071984270166507591),(1734,12886425664),(1735,100617059246103),(1740,9298023807094353002650),(1741,53328394502161),(1742,436896996301987857),(1745,157233317142550),(1746,1585405616964206689),(1747,4612231007314788196408),(1750,163425615864559321056148537350),(1761,102814740267142),(1765,1860034480363200543),(1767,1071952928380690570),(1771,53332153016342),(1778,1288077325338140697),(1782,1071957328373358734),(1792,122105197422659802929315869),(1794,289712426013869455805281026054),(1799,391858251249213454),(1807,9335115473417257050290),(1810,28790628449),(1818,9150404794861318774800),(1824,4169401045559495966751),(1853,25233924197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c05fc0850d71 0x1ed2065c3a916f6 0x28c065877b132e 0xdd41c2837f0076) (w 0x15fc22481f106da 0x229425784ef0a66 0x2f8c17d82fd0a56 0x7740438b130452)) (q (w 0x22456d865305ca 0x2401a802d0212 0xc414582990002 0xcac56b4035809a) (w 0x2a040f288c1068e 0x1454069810708fa 0xb5c01881f5001e 0x13400080350086))) (q (q (w 0x21c2f58652810f 0xd4021804d05ae 0x21e01882b70002 0x112a010c3dd0041) (w 0xdc44ab865300e2 0x65c03f802119e2 0x329c186860b0fe6 0xadc04382b10f12)) (q (w 0x10c17282d70572 0x39c145804d006a 0xa6400385650002 0x1e000887b0062) (w 0x2d741eb84a108f9 0x1c743b18dac8043 0x154018c01302c2 0x2ec08d81190596)))) (q (q (q (w 0x20a42dd830d032e 0x25f420186430c2a 0x1c746d6403581de 0xb2c02a801302c2) (w 0x65c05d811b0232 0x1a3441485bb0326 0x14fc2ea8553132e 0xf14191852d0a66)) (q (w 0x94400080ef006a 0x20aa009c007180a 0xb2c018404388d6 0x65c08d8119009e) (w 0x10c07387650326 0x1a3441485bb0176 0x14fc2ea8553132e 0xf5c1e5852d0a66))) (q (q (w 0x46c680131a3a 0x1c44f8c0504a2 0xad42bc40318532 0x28ec23e40318062) (w 0x4026ccbd114a 0x13e018800704a2 0x3474009c2ab0025 0x15e46c685d5113e)) (q (w 0x139a043c007009e 0x8b446b82031066 0x154c34686150622 0xf5c23e852d0a66) (w 0x3634155808716ba 0x402785d50af2 0x13e0188007113e 0x34745ae846b1595))))) (q (q (q (q (w 0x227c02780010026 0x15e46c64013800e 0x4e00385d50026 0x4c65e8ac91149) (w 0x9440008031009e 0xaec0264013800e 0x4c00382510002 0x13664f80048063)) (q (w 0x134148849f0b1d 0x4c15b847d0026 0x17c2ca84e6809f 0x29743258299186e) (w 0x14c4219858d0c76 0x1401885d5151e 0x13c0c48d8d0026 0x17e00382510002))) (q (q (w 0x39c19b888507f9 0x1402f84030802 0x347429883c50026 0x1c000804f16ba) (w 0x654535839c80bf 0x190c31f882910ae 0x13b425240878802 0x30dc2a784e70962)) (q (w 0x254a044c64b0d06 0xd7458240a381ce 0x20a40448da3068e 0x16420186430c76) (w 0x40468e85d5151e 0x34742548a8e8113 0x28c04489528197 0xc40098c0500be)))) (q (q (q (w 0x14ac299800716ba 0x40278531078a 0x4e1e28dca800f 0xc52018cd1b0dc5) (w 0x2a92027c24b057a 0x11ac52f405f85fa 0x28e29f85288113 0x13a069c46b0acd)) (q (w 0x13b40bb404f833e 0x38e2788a8c81bf 0x4e2083c00d0be9 0x120c530410d865a) (w 0x4c619683648223 0x2ca01cc2430071 0x221c59e40b3875a 0x1662a680588273))) (q (q (w 0x4c20a9c00d0565 0xd0c23e41318776 0x2d740b2c41902bf 0x54073846b07ae) (w 0x1c00089f10326 0x5ae211814c82cf 0x192c0b6c9c10f5d 0x5d60b3816f8fe6)) (q (w 0x1c3ea86f10eae 0x56400781570282 0x101a0bbc25102b6 0x14c41e28181989a) (w 0x171c438800108fa 0x56c0ac800f02ce 0x1d7c07d814104a2 0x61600381770aca)))))) (q (q (q (q (q (w 0x8a411e802f1a81 0x73c07184f10d76 0x34e20c3c489045a 0x80c11a8257115a) (w 0x8b40c28489030e 0x9440ad8159001e 0x6160bb85650f12 0x61e12c80c916f9)) (q (w 0x11bc4dd834d08f1 0xbb42d088750f6e 0x3ec0c2830f05e2 0x1e643c4816b002a) (w 0x1f0c39681570df2 0x59c3f9864b0c16 0x1c0bb85650ebe 0x9440ad8159001e))) (q (q (w 0x4620c2c0010282 0x17442f88259017a 0xa04188820105da 0x1b641508cdf01da) (w 0xb140008513030a 0x1cb40ab86f90f12 0x171c2d185b70f86 0x1d7c0b387f30c16)) (q (w 0x3c00381770aca 0x504128815b02b2 0xf5c493852c830b 0x17442f88186837b) (w 0xbb40de80150dce 0xa8c188830d0402 0x21c430581850fc2 0x59c2e387f31002)))) (q (q (q (w 0x1be43af872d0f86 0x1c0bb85650f12 0x50416280010a26 0x56c0ac800f02ae) (w 0x207425c417784a2 0x324142848d0376 0x177c3338637079a 0xf8c23c861f0652)) (q (w 0x3261a7846f08ae 0x11f406f8c370721 0x2df20c2c0010a62 0x171c4388185078a) (w 0x3c0b387f30c96 0x9440a0815b02b2 0x2df20c2c7b702ee 0x59c0c3c5c710e2))) (q (q (w 0x2e41c841c58282 0xf14298847d01be 0x59c3f9864b038a 0x9440ad8159001e) (w 0x40c285650282 0xcbc4d240b982ee 0xb8c4ab8bd10896 0xb944cb417785ba)) (q (w 0xa8c16e85330fc2 0x429681770f12 0x1f840038d8504a2 0x154c00e8e04830b) (w 0x7602a8cd91436 0x23400781f50e8d 0x15ba0e2c2510022 0x7142ce859f0cfa))))) (q (q (q (q (w 0xb8c37c814308a6 0x741518789143a 0x1edc237847306f6 0x1a0c4f88ad900aa) (w 0x18ec41485ff0c96 0xf141ee8b7d0c86 0x428987e1030a 0x361405c8251058a)) (q (w 0x1f0c3968799000e 0x1aec10687da830b 0x1644311810f0766 0x1be40a1845318f6) (w 0x1f0c3968799143a 0xdb43f341c586f6 0x13bc4fd8c4d0722 0x165c3a3858d09e2))) (q (q (w 0xa6c06282850416 0x11cc0e28789061e 0xb14000851308de 0x2b6402a879901f6) (w 0x2e416e82e513e2 0xa6412880071b0a 0xd5408b41cb8f6e 0x11bc239816308f2)) (q (w 0x213c37c8c7b0f6e 0x192c0e586d90542 0x100c31f863b10ae 0x1cb43cc80fb058a) (w 0xb744f885650f86 0x9440038d850172 0x45e1e285ff0b76 0xf1408b864316f9)))) (q (q (q (w 0x11ca08bc0071b0a 0x1b643db846f038a 0x286c062826d0232 0x18ec2dd85ff0c96) (w 0x1e2415f84030c86 0xb142898117061a 0x15940c2879901f6 0xf144f88ad900aa)) (q (w 0x2e416e82e50002 0x45e12880071b0a 0x7166d6805515b1 0x94432980e3001d) (w 0x1c43f588e68397 0x94417182dd0396 0x2134048820283a3 0x28ca0ecc22d0482))) (q (q (w 0x72c03881d10092 0x10aa024c25105c6 0xc74177819f0656 0x1246cc82bf19ce) (w 0x11241f7806300d2 0xb8c0e58071089a 0x2e40c283ff04a2 0x2a42024c0071b0a)) (q (w 0x1a6005800d1852 0x361405c80010092 0x2024c251000e 0x8a2034c25100d2) (w 0x309454f800f005e 0x9440fa84f115ba 0x8dc06f87da8397 0x80c2f78bfb0f12))))))) (q (q (q (q (q (q (w 0xe4206fc1eb0396 0x1a406f41d197ba 0x61407d80490d76 0x2e417182dd05ca) (w 0x12612880071b0a 0x90c3c481d10d75 0x2fe2034c23f0482 0x7ac07d82030122)) (q (w 0x1c6c280b905c6 0x37e024822d04a2 0x37c17280fb00d1 0x361405c82dd0092) (w 0xf42024c251000e 0x7ac07d8203036a 0x1243e6825105c6 0x37e0038d850172))) (q (q (w 0x45e30a8829022d 0x4408b86430301 0xf7406f81f5001e 0x12423e8531078a) (w 0xb8c00087d501f6 0x9440038d850172 0xccc54f8c4c8093 0x72a06fc0fb080e)) (q (w 0x4298847d00d2 0x45c32180de80d3 0x443298069078a 0x1f5407d80090016) (w 0xb8c16e82e5030a 0x9440038d850172 0x171c4388a5280d3 0x80c0028da30db2)))) (q (q (q (w 0xf141ee800f03ea 0x37e07d82510002 0x1c43f981b30895 0x3ec10186531b46) (w 0x12403480df0f6e 0x361412880b905c6 0x27cc1d74117800e 0x263c33685610722)) (q (w 0x2a7c199834712d2 0x11f426281170386 0x1edc03480df0a62 0x94417180490b1a) (w 0x1c6c280b907fe 0x2fe2024c001030a 0x944048884d05c2 0x1c6c280fb0172))) (q (q (w 0x1f4c25e88e880d3 0xc343e282a309da 0x1fcc41a860b036a 0xb940f58da30122) (w 0x2e412882dd05c6 0x15940038d8501f6 0x8d41c8822d0092 0x1242b2878100d2)) (q (w 0x37e0b7819680d3 0x2874378809101f6 0x361405c825100d2 0x1a60248565000e) (w 0x13bc1518c210fa5 0x8f43058391061a 0x65c42687f3045a 0xb7417280fb010a))))) (q (q (q (q (w 0x9440038d850172 0x15943c080690406 0x2ab44b841178092 0xe446eb8bed0536) (w 0x192c0b887af061a 0x65c42687f30c16 0x70c120822900fe 0x1eec39280fb09e2)) (q (w 0x2e416e82e50f22 0x80c12880071b0a 0x45c359878100d2 0x1eba0b7c0490aca) (w 0xf40bc839f1846 0x25416e82411b32 0x429883dd001e 0x1f1412882e303ea))) (q (q (w 0x45c359816f08fa 0x2e4024856501f6 0x1a410180071b0a 0x5b62b2816c822f) (w 0x5be19b80850ac5 0x101c31d864b02d9 0x1f1429883c5066e 0x1bc407d800108fa)) (q (w 0x2e40248565143a 0x45c12880071b0a 0x8a403f80de82db 0x8fc0b684f10386) (w 0x80c08b8a1d0de2 0x3ec024856500d2 0x1c6c282510172 0x2d745e3847c8093)))) (q (q (q (w 0x1c432940698002 0x944000893905c6 0x5d400740b980d2 0x56c0ab81590de2) (w 0x361412880b90282 0x1f540038049002a 0x1edc40e839081bf 0xd0c20c80e70d26)) (q (w 0x80c0ad8159001e 0x37c2b280690172 0x11ac1eb8b5d08fa 0x9440008049002a) (w 0x14f2024cca7000e 0xa0413783eb017a 0x3c415289030232 0x1a0c32185ff0b76))) (q (q (w 0x27ec3bd40698c76 0x37e4ea8a8e8173 0x1d8c30f41178b0e 0xdec1f38353035e) (w 0x15540d382c704d6 0xa042378e7b0aa6 0x17fc32586830506 0x32c20186430c76)) (q (w 0x1da2065c20107fe 0xc420b6c7bb0ada 0x190c30a830d0196 0x1d8a065c2a30806) (w 0x5d63c881718ada 0x11f20bcca5d0805 0x4452853f1a96 0x2f433a41818092)))))) (q (q (q (q (q (w 0x464140855706a2 0x16ec2ff863b0236 0xdec1f1868d0d06 0x14cc409880f0aa6) (w 0x144c2ea852d054a 0x3c40ba816d0002 0x2f61e2800700e6 0x6d40c2c4b30b55)) (q (w 0xb342ff8a1a835f 0x2df4522864300d2 0x15c40008513017a 0x301400380730092) (w 0xaf444f40bd8a9a 0x175414c8a8f017a 0x33427341cb857e 0x3ec18e824d047e))) (q (q (w 0xa9405e40cd980a 0x2a3c0e580cc817b 0x2562066c00700e6 0x33602480cd05f6) (w 0x7e20e5cc2903a5 0x4d425641d1847e 0x75c0f2858f11b2 0x7445fa8caf03a6)) (q (w 0xbec16e806d08fa 0xda09ac04916a2 0xaf40f183450136 0x7042748bf50656) (w 0x74c277823f0442 0x28fc007858f195e 0x14c401180d7087e 0xb740368007026a)))) (q (q (q (w 0x1241ff8b5105f6 0x19fc064406d8002 0x11cc229810f0c6a 0x153c5be840508de) (w 0x20042d188710c96 0xc46bf85c70fe6 0x144c0cf819b0cf6 0x3ec0ba816d0002)) (q (w 0x1c05e80728193 0x2f603681810baa 0x2042298591021d 0x192c56c846f08e6) (w 0x190c31d871d1052 0x100c0a381450286 0x322040c0fb12fa 0x2041e2852d0a66))) (q (q (w 0x67c0cd867b0062 0x33400080bd113e 0x5d40b6800700e6 0x1b40c085d5180a) (w 0x2a3a036c06d151e 0x301407d83c50196 0x1b46c6800700e6 0x69c13588f28103)) (q (w 0x8040638055003e 0xa0c1408b7d080a 0x18ec18889f115b2 0x1a0c30a88290bfe) (w 0x14cc4cb85530d1a 0x415180810a5a 0x1b46c6817502da 0x1c0398c0501f6))))) (q (q (q (q (w 0x2a3c61b84e6803f 0xb9418682991a1a 0x18ec30a864b022e 0x14fc07d84030c86) (w 0x14b423e83c50002 0x7c2ea88a50a7e 0x40398c051b1a 0x7e0368049000e)) (q (w 0x124040c7310001 0x1ae403f891c817b 0x31e19b816f0ac6 0x70406384a70f95) (w 0x31e1e283ff0b1e 0xc3c186823b1909 0x50c16e859105ca 0x185441489f10282))) (q (q (w 0x101c2b186430116 0x13c43ec87cb066e 0x1e5c1e280c709de 0x1bdc07d87c10e56) (w 0x2834007801100be 0x33ca045c52107ba 0xb7400782e5139e 0x31e6d18203141a)) (q (w 0x80a045c08b1761 0xc3414d808b1ad2 0x1bdc1728143061e 0x1fc063805f05ba) (w 0x50430a882915b2 0x2df41ee897d0c86 0x1e5c39587c101f6 0x438a875d0f0e)))) (q (q (q (w 0x7c0368049000e 0x504496408b878a 0x3ec321897d0c2a 0x2643ac40c796fa) (w 0x2e3c70740c9818e 0x1c22064c0c90e96 0x20cc3098851186e 0x32438187110197)) (q (w 0x125c1018cbd0532 0x33645288f11786 0x32f40eb82c31ac9 0x11f41f680cd098a) (w 0xf1404588a5017a 0xffc02480070002 0x7e2045c01f00da 0x12b444c82db0386))) (q (q (w 0x4298847d1726 0x2f61ad83670656 0xa6424b804103d1 0x163c0e486d7045a) (w 0xb94693830f061a 0x27c43f9860b0b12 0x340c5678141001e 0x1c5400f84470926)) (q (w 0x1b43c380070eba 0x150c198853108fa 0x22c42488870a5a 0x15da066c0010092) (w 0x182c002830f045a 0x27c469387f30dae 0x43e172858d0282 0x345208bc741032d)))))))) (q (q (q (q (q (q (q (w 0x45c1b981f9184a 0x1f645ee86b903b2 0xb8c1b6837f1286 0xb942be810f0896) (w 0x3ec0368787003e 0x14b438a80070eba 0x22c42487b50b1a 0x38a08bc0010092)) (q (w 0x2cc35c81358482 0x5040ac87d9001e 0xb7426f84e503f2 0x45c2c4889905b6) (w 0x7c1988887019a 0x150c03687870e2a 0x11f402488490a5a 0x2ce000808b0a62))) (q (q (w 0x112a066c4e91c3d 0x15fc0878117904a 0x1d7438a801f019a 0x14b40368787000e) (w 0x124000808b1092 0x30a40a887b48287 0x1f640a18949089e 0x1e5c03687870e2a)) (q (w 0x12442487c10e56 0x4045853108fa 0x2eda0a1c0b30656 0x29f46a28091045a) (w 0x252468b857b0406 0x10d454041458656 0x74c1a088b682a3 0x56c0ac810f001e)))) (q (q (q (w 0x2f0c0a28151022e 0x1b43c3801f0286 0x1c54003875d01f6 0x11f402488490a5a) (w 0xcac000808b0a62 0x203c384408b8166 0x1a342a940b3889e 0xa64073840b021f)) (q (w 0x10602081e9026e 0x18144548061021d 0x69412982670082 0x106101854d07fe) (w 0x22a42f689970bf5 0x43e2a683ff0c0a 0x1d2c3c180fb0725 0x1ea09bc9970e06))) (q (q (w 0x1d643c187270c3e 0x39ec1f183951072 0x100c2378473186e 0x195434686df080a) (w 0x39c0308dd70c86 0x222c0f4813b045a 0xf408781370532 0x5042c482e50082)) (q (w 0x2b3c10180e5001e 0x12444c38c0b0926 0x23c45e1849f092e 0x14cc03680070b1a) (w 0xddc00f842908fa 0x14b402485430662 0x14c4045854d07fe 0x3094256403d8002))))) (q (q (q (q (w 0x8f435180e3068e 0x1854258830f045a 0x30dc1d486551422 0xffc2968533000e) (w 0xf4000853108fa 0x90c28540418116 0x1d64030c4e50982 0x11f415180250082)) (q (w 0x222c454803d0662 0x14b42a1853100da 0x153400380010092 0xccc59a40418116) (w 0xea4508899d0962 0x94030c0610f06 0x14cc020874b01f6 0x22a401e833108fa))) (q (q (w 0x150c298806d1116 0x1c00080490a5a 0x1bfa020c08b0a9a 0x4d4351407b9046) (w 0x5040ac89ab001e 0x3960128a0d05ba 0x1840028acf0b11 0xb9407280fb0546)) (q (w 0x22a4445807b0082 0x11f4299806d000e 0x1242a18331003e 0x14c4045854d0a5a) (w 0x1a32020c03d0002 0x1842a982030dfa 0x1863a5877b01f6 0x39607d88071b45)))) (q (q (q (w 0x1a3416e882914dd 0x43e4cb855305ca 0x1d6409ac4e51461 0x1d44409839f0752) (w 0x20e2030c061021e 0x1c24409839f026a 0xf402080610e06 0x14cc03680070662)) (q (w 0x14b42a1853108fa 0x4024801f0116 0x1a744f681d2807b 0x265c41c83ab05ca) (w 0x1b438187091026 0x1a8a020c08b003e 0x28a405e80cd0262 0x265c09682e513e2))) (q (q (w 0x3c1a08141000e 0x10408b815b02b2 0x7c01e832b1292 0x14cc298847d0092) (w 0x18604580010a5a 0x1843468b0b0e95 0x1b400380410aa6 0x504045852d0a66)) (q (w 0x11f400f832b022e 0x10601e80010a62 0x140e784c70959 0x3c1a080411152) (w 0x2e4c08b815b02b2 0x1c01e832b1292 0x22c2a6801f00da 0xf6000853108fa)))))) (q (q (q (q (q (w 0x141c154822f0221 0x1d3438d874b0152 0x200456c8e7b0a9e 0x24432a864d1052) (w 0x1534445807b08de 0x203c07287508083 0x80c02080b300c3 0x221c0a8834b1852)) (q (w 0x11f4244803d089e 0x429685330a62 0x7c0368049000e 0x12fc351403d8116) (w 0x185405488e3045a 0x141c23787590caa 0x121c3a6871b0ea2 0x4442aa404180c2))) (q (q (w 0x9bc11782351002 0x2e2446785c70356 0x18402080fb15b2 0x10604884890696) (w 0x1863a580fb0171 0x442020c44f0082 0xc342aa82ed05e2 0x195432686151002)) (q (w 0x1c2436d846f10a6 0x113c02087030df6 0x106244834b08ca 0x1060208c290405) (w 0x2a63818a990e11 0x1d443d680fb16c1 0x184c31d885108de 0xc3403040b38c16)))) (q (q (q (w 0x23d422780a90166 0x7c03680070082 0x12421c83c50116 0x10601e8433086e) (w 0x131c025849f03d1 0xb742bf852b0b1e 0x1d5447a830f045a 0x18ec3a58401066e)) (q (w 0x195432580fb0c2a 0x222c03d846f13f6 0x402082991152 0x153400f806d000e) (w 0x10e422783c50116 0xf421984370092 0xf4c02484610662 0x19ca020c001007a))) (q (q (w 0xea432a88130c2a 0x324101404b986e 0x1d62030c6931852 0x143a8804b116e) (w 0xccc19b875500c2 0x5e452e8cc30802 0x22c00f83ff0092 0x1d2c020803d078a)) (q (w 0x1dda030c06d000e 0x1a0c56c801d018e 0x190c31d88290bfe 0x18407d8b7d12fa) (w 0xb1403680010a26 0xf41e2808b003e 0x1c440258708803b 0x93c25f404b8e06))))) (q (q (q (q (w 0x302451884e50662 0x29242c3406189da 0x204c23985330caa 0x1c24030869d0756) (w 0x18ec20089550096 0x1c0c1e983c5040a 0x22c0368049003a 0x760208001007a)) (q (w 0xe6407c80f51879 0x23d434b8ba70182 0x195432586151052 0xeac4d584730282) (w 0x153471a8751010a 0xa8c3a9871b0e9a 0x1434630803a8097 0x28342778249001e))) (q (q (w 0x21c03f80910406 0x30243498755066e 0x1861e983dd078a 0x80c04882350c01) (w 0x100419b87551852 0xea461b864b0c76 0x1d4402f80610eb2 0x10403d87570096)) (q (w 0x1b4000801f078a 0x741518049007a 0x373a020c0070116 0x1042c68005141a) (w 0x1ec3ab804b07ba 0x15344548001003e 0x74151803d00da 0x632020c0070116)))) (q (q (q (w 0x1e0c50684ef0492 0x368c61b807f0406 0x18ec414864b15b2 0x3ec3bd8b7d0c86) (w 0x1a9c0c38ba68097 0x1043a580fb0096 0xf141ee801d00f6 0x1b40038001007a)) (q (w 0x14b200ec08b003e 0x6f200fc53307ae 0x1c00e80150d06 0x11f45ae403d8002) (w 0x9fc10581bb0912 0x144c2e7859b0bb6 0x4003801d002a 0x64c0ca80f301ee))) (q (q (w 0xbc401e87f310ce 0xf6186831105da 0xf430788010379 0x4003801d002a) (w 0x39c26e8cca807b 0x20a4020c1670326 0xf43b48e7b0d1a 0x4003801d002a)) (q (w 0xba400f8996807b 0x4003801d002a 0x12e1a1800e803f 0x332c20c815b02b2) (w 0x1a34414819301ce 0x14b423e85330aa6 0x1d2423583d716ba 0x7400a801f007a))))))) (q (q (q (q (q (q (w 0x1fea01ec001000e 0x19bc5a4890b06e6 0x1f8c20a847d067a 0x11ac1eb8b5d029a) (w 0x7400a80490796 0x3452030c001000e 0x59c007406d845a 0x332c2d3815b02b2)) (q (w 0x15b407385fd0e3a 0x1c6c39289db107a 0x5401e81ab034e 0xf60008007003a) (w 0x140c0698645001d 0x11f4210841d110e 0x11ac1eb8b5d00c2 0x12445482a300e6))) (q (q (w 0x4003801d002a 0x12a043c3090a9a 0x11ac665841902b6 0x2b2c205404b87ae) (w 0x173c00185db0376 0xc2414182810b36 0x1c2c37d85ff08d6 0x332c0ac804a8007)) (q (w 0x144c37f800301ce 0xbc4602848916ba 0x154c4cb868d05da 0x14b423e8533003e) (w 0x7400a83d716ba 0x21c01e8001000e 0x7e249800e8007 0xc40b384651572)))) (q (q (q (w 0x11ac0248073180a 0x1c00e801507ae 0x104370403d8002 0x20a401e805f0db6) (w 0x14b429985530d1a 0x7400a804907ae 0xc0438001000e 0xf2c5e881ca8007)) (q (w 0x14b45ae847d08d6 0x1c00e801507ae 0x6f201ec0490002 0x10644008ce51152) (w 0x3c0b383430b8e 0xb74381815b02b2 0x2d7423e83d708d6 0x1d2c000801d002a))) (q (q (w 0xc003854d007a 0x171c45486848083 0x3c20c81670206 0x124c069849d0e06) (w 0x124020857f153a 0x14cc5ae847d08d6 0x7400a83d70a5a 0x153401e874b0002)) (q (w 0x572020c003000e 0x15fc2498447019e 0x2e4a025c46b05fe 0x21e1eb80890c2e) (w 0x227c045c2a5101d 0x113c230841d151e 0x127420c804b010e 0x1040398d8d0b1e))))) (q (q (q (q (w 0x184296847d0a66 0xc23583d716ba 0x1c00e80150092 0x2643ec40038002) (w 0x30a434982030e2a 0x11f42ea803d0f0e 0x11ac1eb8b5d1092 0x1c00e80150092)) (q (w 0xe00180418002 0x4643bd81610619 0x1b3430a85bb007a 0x203c3468a8f0dd6) (w 0x6e442480410aa6 0x111c2278ccb01ce 0x11ac4c3841d0092 0x14cc03080030282))) (q (q (w 0x7400a83d70a5a 0x227a01ec001000e 0x22a40bb8073054a 0x2124296841d007a) (w 0xf5c0308041130e 0x54001814108d6 0x40038049003a 0x1e0c48d168007)) (q (w 0xf62bc82b507e5 0xad42628cbd148d 0x232438b40418af2 0xd9c465842a8093) (w 0x32f45988295024e 0x29cc0df847d1122 0x12e2bc82b50082 0x15e42ec80411059)))) (q (q (q (w 0x14c13e897a8083 0x2fd405b82030082 0x2fd40258579056a 0x1062bc82b5063a) (w 0x754028403d807a 0x15e415a8041007a 0x15e45a38ce2807b 0xf410180530f6e)) (q (w 0x12e01e82508083 0x2fac2c080e710f5 0xf4101805316e6 0xad402580510362) (w 0x12c02881bf0af2 0x20b2025c579056a 0xad402881bf0512 0x67418240518af2))) (q (q (w 0xad41228a41063a 0x144025803d0af2 0xf601e80511336 0xad4020823f11ad) (w 0xf40e3803d0af2 0x5f40038202807b 0x11bc3844007807a 0xf6c1308530807b)) (q (w 0x2c00680968083 0x14603d87148097 0x1f62029c2390e91 0x1863ac87830546) (w 0x1d2c3638b8f1601 0x16345ec407b8e06 0x24438840998482 0x11f461281fa8153)))))) (q (q (q (q (q (w 0x2e9c35640b38b1a 0x2e61518910816f 0xa8c05ec8670409 0xccc5a640c7907a) (w 0x11c14240c98bfa 0x1d5407d870c808f 0x1d242b5875a819b 0x3963258c3681a7)) (q (w 0x2f0c3b581050a51 0x191c1168575176a 0x192c30a863b0622 0x119423780310caa) (w 0x107c6c68a8f1a3a 0x14fc4cc88af0532 0x13242278001197a 0x3de590875e81e7))) (q (q (w 0x18ec20180ef1809 0x2502082c46f0c96 0x18840828d1d07ae 0x221c1958003089e) (w 0x5ca082c001151e 0x43e29f8cbd199a 0x30a41018de51809 0x347423786551052)) (q (w 0xf14051894108fa 0x227c0878621020a 0xc443832b089e 0x28a082c001151e) (w 0x98c26183dd08fa 0x109c0cc82bb115e 0x221c1958003020a 0x11f46a941058002)))) (q (q (q (w 0x1e0a087c0010006 0x41412841118752 0x33143408748820b 0xa6421382870caa) (w 0x32f445784ad17da 0x1d9c07984c30ede 0x113c001888704aa 0x414128846b0b1a)) (q (w 0x347419989610002 0x66208bc10508d6 0xea450c86c50586 0x1d9c07987010ede) (w 0x347408b8461110e 0x4128810508d6 0x2a84077889e822f 0xea40a388af090a))) (q (q (w 0x1ebc3e780310986 0x221c079847d180a 0x14fc1dc846508c2 0x4142358d1d089e) (w 0x94408b856d0002 0x1d612180748063 0x3632079c4b11ac5 0x1cc26280a1180e)) (q (w 0x34cc172853f021e 0x944018846b1a3a 0x41600182550002 0x41415c8af51275) (w 0x944235853f113e 0x2c7c27341058002 0xb0c360810f997a 0x2a3c0828427084a))))) (q (q (q (q (w 0x282426f853f129a 0x416018800104a2 0xb0c360810f151d 0x282426f8427084a) (w 0x94429f8031129a 0x131449d410f8002 0x14fc4a68ad1197a 0x43e087800104a2)) (q (w 0xae41318ab90601 0x34cc001810f057e 0x41412880310002 0x100419b80cc8063) (w 0x180c61b40cd8806 0x11cc1d28970820b 0x90c5b5410f88de 0x49e11082de822f))) (q (q (w 0x1012096c4b30c55 0x181435f870700d2 0x95400141318dfe 0x4de126813c826b) (w 0x2e3c3538ded0405 0x101209dc07f0e96 0x1b9c38441438672 0x25442e441458ea2)) (q (w 0x5465d383ab010a 0x1a520acc35507d1 0xf5c53a415d94c6 0x2f6c000416788d6) (w 0x1ad20b7c8d30006 0x1af44f14173946e 0x1b342d587b482ef 0xa944db41798ea2)))) (q (q (q (w 0x10120bec0ed159a 0x113c5094181866e 0x61e226844706da 0xdb43258a210889) (w 0x5040ca862f0fe6 0x13bc4e54187830e 0x63612188d68313 0x306c007802d1b19)) (q (w 0x439984f1039a 0xb602581dd000e 0xb40ccc73b1b19 0x1c0008733039a) (w 0x40ee8198805b 0x13c40e6802d0452 0x1cca016c0070e66 0x66601680070482))) (q (q (w 0x38c007825f0005 0x401681991836 0x1c39981cd09e2 0x6660e28192805b) (w 0x20cec9b108d9 0x192c10841a596ba 0xb6400141ab8ce2 0x1d420ddc2fb172a)) (q (w 0x1d6429983ad1026 0xc5c14c80071792 0xcdc5b241bd85f6 0x1a8c0de88b7117a) (w 0x336c15f8b010eba 0xa6454e801504aa 0x6f600382fb062e 0x190420284ad12a9))))))))) (q (q (q (q (q (q (q (q (w 0x6f437f82810bfa 0x20ec0f28bd9005e 0x8740dd889704aa 0x2e540fa829900fe) (w 0x181417d8317002a 0x75c1148a9d000e 0x1c520ddc2fb062e 0x5419b81318262)) (q (w 0x2c040c886a2837b 0x336c5b28095037a 0x19c12a883b0c0a 0x88409382db0282) (w 0x144c162801500fe 0xcac1a2406789e2 0x3c51f803709d2 0xbec16c80d70046))) (q (q (w 0x5445e8cda8047 0x64604286a2824f 0x64450d8b4d0bf9 0x1c3028015024e) (w 0xccc1a289070262 0x225c12a883b006e 0x144c162809b0046 0x15c415e80070532)) (q (w 0x78c0eb8bc90a7e 0x88c0fa82fb062e 0x2f2429f81d700ce 0xc5c14c8571057a) (w 0x13c447884ef05f6 0x14944974023800e 0xaf40dd40378872 0x8fc17d83170046)))) (q (q (q (w 0x12c0ab8bc08047 0x143c11480ab0342 0x2bdc27781e503ae 0xc5c18d8bfd057a) (w 0x8c17d8007047e 0x266417d812e8047 0x256447282dc80cf 0x328c5fe824b05f6)) (q (w 0xbec0038067157a 0x23bc4c8409b8046 0x61435840ab97f2 0x20c34c86b914ae) (w 0xa94367408382e6 0x23540558cc9036a 0x6bc38640ab8106 0x1afc37f87110e2a))) (q (q (w 0x168c14c8cd8824f 0x280c2e38317036a 0x20c0558197045a 0x117a041c007024e) (w 0x20d42e381eb0b46 0x5e2055c1b5032e 0x2db43d687b10966 0x2444c8412f8f6a)) (q (w 0x92c18b82990263 0x20e00381270106 0x954041881d0eb1 0x49c302812f05f6) (w 0x5404d80230406 0x20742174083800e 0x20c16e814110ea 0x4bc17d8605024e))))) (q (q (q (q (w 0x5404d80230406 0x1c3024083800e 0xa941798990824f 0xbec38687cb0122) (w 0xa94581412f8406 0x20a42ff8aeb0506 0x6d419b84050c86 0x26c0418203025e)) (q (w 0x49c0118007002a 0x1afc04880aa8107 0x80c17d80830d9e 0x1bfa041c1270046) (w 0x8c00a82030c36 0x1c04187550d86 0xcdc1d5899c8107 0x11cc1cf81368157))) (q (q (w 0x20743f987590c96 0x1d4430286ff1b46 0x20c01180070e5e 0x19046c48404824f) (w 0x74c12a82810bfa 0x324255412f89da 0x2bdc12a85230502 0x4bc14c81d31792)) (q (w 0xc5c14c81d703ca 0x5430282fb0496 0x20c003809b0046 0x26c011821f024e) (w 0x2fd2041c2fb12b2 0x26e04182bd03aa 0x9604180230049 0x161429184ab09e5)))) (q (q (q (w 0x9404d80051932 0x2af416d803703c2 0xaf45fa8023000e 0x135a012c08305f6) (w 0x53c0ca85c910ae 0x1c441d78708806f 0x941998b73006e 0xc640cf81410406)) (q (w 0x20c15e802305f6 0x2fd412680230c92 0x6aa012c083057a 0x2fe201bc3f51016) (w 0x26e35180fb16e6 0x1c240d5880b1135 0x28f40f5869d0e22 0x1c01b809a8193))) (q (q (w 0xde51e81eb0406 0xdc3ac81730b79 0x28f40f58203000e 0x1ab407d8bfa806f) (w 0x1c06480370ea2 0x28f40f5822d0406 0xc640cf8025049a 0x8c04182bd17ea)) (q (w 0x8e003801505f6 0x3352012c8670b69 0x215c01bc31f0642 0x26e29880008107) (w 0x26a064ca9d0045 0x261204dc3c508ee 0x24e43d34127810a 0x1f645ee812f81f6)))))) (q (q (q (q (q (w 0x8fc12186b90f0e 0x8ac112809300d6 0x1d7438a82df05ca 0x21f45d3409392be) (w 0xb8c12a812f026f 0x1ac0d8875d0e2a 0x75446986b9044e 0xec2049c09312be)) (q (w 0x23c42c68b8b015a 0xcdc2e687b4825f 0x1f2c09787a701f6 0xb7c4af875d05c6) (w 0x1c5404984ef0fb2 0x2543f787d88127 0x2561168223173e 0x3ec097cccb0f4d))) (q (q (w 0x25403f802b109a 0x257c3ae81c10446 0x4ba015c2df05ca 0x2fc0cb8ad901ce) (w 0xc3c3058be10fe6 0x1c54172802b045a 0x1e1c4af82df0eba 0xac17d8d788057)) (q (w 0xb8c049883b05be 0x59c61f402b8002 0x8c6bc40938b1a 0x2fe41d8000812b) (w 0x4be006800b0006 0x59c1eb8619012d 0x25404bc46b0002 0x25a04ac12f17be)))) (q (q (q (w 0xfda04bc12f17be 0xbd449084710a4e 0x1f2c0d888570c96 0x54409b85c90fe6) (w 0x9743ae80fb15b2 0x1e9c03f800304aa 0x26a20b9c7b50756 0x1ed41d581730282)) (q (w 0x5ce35c871500fe 0x2f7409383350879 0x345c3ec83ad047a 0x172414d88e110ae) (w 0x1d7407d8ad91712 0x1cac001825504ba 0x25c3d3800102e6 0x2f7c35c80950f0e))) (q (q (w 0x25638a807f025e 0x444101824f02dd 0x3ec2288485171e 0x3634001825d0e96) (w 0x25e38188590d4e 0x1a9c093c24102dd 0x11445c780850406 0x1c0c001825d0e96)) (q (w 0x1c0c04b81470ec2 0x31ec6eb8478812f 0x31ea047c08f031e 0x93c09e41438286) (w 0x1e0c353839f1746 0x30dc4d5847310ea 0x1fcc438864b0286 0x1de43bb871f0b8e))))) (q (q (q (q (w 0x27c40478ad88287 0x3ec6eb84790286 0x3634001825d0e96 0x1b94381858d012e) (w 0x1de43be87770e3e 0x2802047c77b08d6 0x16344ff858d098a 0x75c256409788d6)) (q (w 0x17f432084050666 0x329c6c280fb1436 0x5400182550b1a 0x292432141438532) (w 0xccc1ad84051806 0x18140eb807b095a 0x542c68203000a 0x2a7a03dc55d0532))) (q (q (w 0x19c03d81c301c2 0x11ac2c6855d0286 0x148c018825d04aa 0x1ee2628003012e) (w 0x2532070c1630b7d 0xc04b852300f6 0x116c0ed89f880f7 0xc3c14c822d197a)) (q (w 0x3343218615061a 0x293c17282d3011e 0x28c1dc83c50b0e 0x542c680670a7e) (w 0x1f12033c46b04ba 0xcdc626808f8aca 0x368c03a8202812f 0x26741cf83a90722)))) (q (q (q (w 0x2bc420286431052 0x25c6538d8501f6 0x5403d847d00ce 0x11ac001803104ba) (w 0x1d662d87ce80cf 0x2e9a03dc2b7022d 0x20a1c3ab0bf2 0x14a4000416387ae)) (q (w 0x5e6296800082e7 0x20c2c5230001 0x148400041ab8a4e 0x6f629f8000835f) (w 0x20dfc5430001 0x149400041c187a6 0x71e12e8000838b 0x20e4c2610001))) (q (q (w 0x25cc00041cb9272 0x7465078000839f 0x20e9ca090001 0x1a1c00041d7950a) (w 0x76e3f1800083b3 0x20f1cad10001 0x2b9c00041e58e72 0x7ae598800083cf)) (q (w 0x20f9c52f0001 0x2d6400041f79572 0x8065a0800083f7 0x2103cb3f0001) (w 0x534000420b914a 0x83e5c58000829b 0x2108cbc50001 0x32f4000421399e2))))))) (q (q (q (q (q (q (w 0x86e65980008433 0x210ec4990001 0x332c000421f999e 0x89666680008443) (w 0x2113cd330001 0x116c00042319a06 0x8de28985c48467 0x20a9c1530001)) (q (w 0x22400040d781ae 0x8e633780008113 0x211dcb1b0001 0x28c000423d92be) (w 0x9361b180008147 0x2129c3b90001 0x21ec0004087810e 0x86010800084af))) (q (q (w 0x212cc5130001 0x2b94000416b82d6 0x34e28980d284b7 0x2020c0410001) (w 0x5dc000425d92de 0x59e0b3800082ef 0x212fcc970001 0x24c00041bb8376)) (q (w 0x603380008127 0x19e103889d05bd 0x462103c1631775 0x14ec27d4025804a) (w 0xea44d9426189fa 0x99e19586dc84cb 0x3792135c0230ebd 0xdfc4a4426d934e)))) (q (q (q (w 0x2d2137c08902c6 0x2ada138c74b1152 0x104213ac74b1152 0x33fc13f427d88d6) (w 0xf94139427f8502 0x30e31d83a90186 0x69406b80d10441 0x7e206bc1fb01a3)) (q (w 0x2fd416f823f0436 0x1d4440782991152 0x106c3ae895703a2 0x35c1078533083a) (w 0x113c4c3847d039e 0x7ee2358163088e 0x1d64351824f0161 0x674143c3a90756))) (q (q (w 0xd7c03580650ea2 0x5340ed800f0666 0x113c1b6821f03f6 0x111c0e589870662) (w 0x7240b1846b039e 0x73e23e80d7034a 0x76c05182671291 0x111c0ad82010206)) (q (w 0x58c235841901ae 0x1d7c4ee89c083f7 0x1b840a086ff03f6 0x10640738c0b088e) (w 0x35c3a8816308d6 0x106c11c81ce83f7 0x87e0b1846b130e 0x2bc058824b0345))))) (q (q (q (q (w 0x1fc20c80290322 0x1bfc0c9819501ce 0x5ac237864b0fe6 0x11a41008387071e) (w 0x87c0a0815702b6 0x35c0b1846b03a2 0x2502057c1d9089e 0x11bc23086551556)) (q (w 0x11ac37f8751015e 0x73a057c44f02c6 0x11ac49f80330956 0xce0b18221043a) (w 0xcc007821b123d 0x83c0e5821f12ae 0x76406b81a50392 0xcc0a080ae8067))) (q (q (w 0xe1414389b28067 0x7ac41083310ea2 0x59c0a6833f0052 0xdb40ad83330402) (w 0xcc044844703f6 0xce0b1846b01ae 0xcc0b1846b02c9 0x59661b8758815f)) (q (w 0x25245678267144e 0x192c4dd839f08fa 0x1bfc0c987f30ea2 0x53405780e70206) (w 0x58c22381410066 0x2cdc39740af88d6 0x1a4424e807f0dda 0xccc1ad83490042)))) (q (q (q (w 0x35437f841904ba 0x2bc0078231019e 0x111c1b6814100de 0xcc0b1846b0112) (w 0x12140af83788043 0x79c0ad800f0dfe 0x2b7c0e5814101ee 0xcc0b1846b110e)) (q (w 0x843a883a9089e 0x325440e872e815f 0x56c00786ff127e 0x33c39e8206819f) (w 0x8943a88033020e 0xcac4a080e70842 0x58c2358021015e 0x1b844d686fe819f))) (q (q (w 0x195441480f708ca 0x25040738751186e 0x11ac01080af0656 0x1d64067874902c6) (w 0x250423080f6815f 0x50437f819301ce 0x1954414816308d6 0x84227875108de)) (q (w 0x29fc13a875e819f 0x285437086a308ca 0x107437f844f135a 0x261c073836d0836) (w 0x33c10e82210396 0x1fb40b1846b0e92 0x11bc32a88290c2a 0x2f0c010844f0ea2)))))) (q (q (q (q (q (w 0x9c2067c033015e 0x65c02a86a314fe 0x39c3618193142a 0x874110841b083a) (w 0x1d4c1b6843b0702 0x18543f6874d0e36 0x11bc32a85bb1052 0x1bfc010844f0ea2)) (q (w 0x57e05780331786 0x1a8c37689cb0e5d 0x21640ca8167127e 0x79c50b8141001e) (w 0x33c37f815f0396 0x58c23580af1786 0x11bc32a88290066 0x2be010844f0ea2))) (q (q (w 0x11f419e88871b09 0x8405781db0066 0xce02b802c8043 0x2fb202bca971af5) (w 0xea40ce40af889e 0x57e1318002819f 0x6760cd8af9133d 0x107403c819b11a1)) (q (w 0x42c089812102aa 0xc7203cc0070012 0x42c094819b03be 0x4fa090c0070012) (w 0x42c0cd8121057a 0x48603c80070012 0x1da094c0650339 0xdaa03bc00902fe)))) (q (q (q (w 0x62c4e483c1081e 0x13c08e812900ee 0xc5411f800503c2 0x1e4089819b023e) (w 0x1c004810b0242 0x1c17c815e809f 0x13da027c155009e 0x24085804f0336)) (q (w 0x106c5ea404f800e 0x7745e98af080ef 0x2a3a03ccab1151e 0x44e1238af117ea) (w 0x47608984ef17dd 0x23ac08fc2bd0375 0x13bc1238113023a 0xc4c08f8af08227))) (q (q (w 0x2fd4578411d80f2 0x476547823f023a 0xbe414f8157040d 0x1e4547858d0342) (w 0x49420a411f823a 0x8fc09c83170842 0x1634578816305f6 0x1ab4042814f151e)) (q (w 0x47403c811f0e12 0x206c63b411f8226 0x95429983b50f6a 0x58c10782fb0146) (w 0x1b340768af10006 0x23c408f819f048a 0x4742788a8f0f5a 0x1c2403c81130f62))))) (q (q (q (q (w 0x2bc203cc0070ea2 0x1e654780790046 0x46a089c88b1435 0x4761bd811902b2) (w 0x31d208fc5331205 0x1b7a090c7011956 0x1e62092c78b01f6 0x1a4c23580230aca)) (q (w 0xd64658412982ea 0x22dc09e8229005e 0x30a427682430386 0x4e666a8704805f) (w 0x1c1445486050261 0x1a4c2358001000a 0xbc101800304aa 0xbe3c8812904f6))) (q (q (w 0xe7c25881150d51 0xe741cb848f010a 0x1b7c31f88570cbe 0xc94190831f01f6) (w 0x1c14017878f0f16 0x18c41908138822b 0x1cd40da84950cc2 0xbc3c7831f064a)) (q (w 0x13bc54e8114805f 0x20c308402f805e 0xbc3c982350622 0x1e5c15187050107) (w 0xde34b8036822b 0x12c427f83a90f19 0x3ec0954129908e 0xa6436481290f16)))) (q (q (q (w 0xc8418f80831456 0x182c0178793046a 0x1c1439a80370ce2 0x1cd43bb81150eee) (w 0x20e3f3878c806f 0x15943c841158c62 0x113c067878c8253 0xc8418f8087019f)) (q (w 0x8c17d802f0f26 0x4aa094c1290f32 0xc7c00287050c0a 0x163a098c7350642) (w 0x9ec01b81310252 0x4c40948a9c8263 0x1c1201bc175006e 0x1e5c4fb88b9024a))) (q (q (w 0x20e42b80828253 0x1e5c4fb81150cc1 0xc94190831f0062 0x45601787930f1e) (w 0x159410781bd0f31 0x27dc3cb879108fa 0x1e343f3862d127a 0x1e3c1928321063e)) (q (w 0x33a098c02f0f26 0x932067c321063e 0x33c09480030002 0xc7c3c885650f32) (w 0x1e3c0178793064a 0x18fa067c1150262 0xc7c38281250106 0x2a7401787930642)))))))) (q (q (q (q (w 0xbe01b80cf09e2 0x5c401bc1c70005 0xbe3c8802f0e9a 0x65a041c1e30101) (w 0x1854414831100da 0x41428b8a1080db 0x2522067c3a90966 0x1ff40ca410588d2)) (q (w 0x4960f8876e822b 0x4a61198d2f0431 0x1fc1998c1f0959 0x20a431d8ad9080a) (w 0x70c2c686550c96 0x4d4140413181f6 0x242c12841398b46 0xd0c007815b00de))) (q (q (w 0x8844bb841901aa 0x1be235800302c6 0x4f65ba86ef1351 0xcdc0a3801b10e9) (w 0x1ac4352869f0d36 0x2ea4017813d010a 0x4fe0a7846b1a3a 0x1bec34e801b0155)) (q (w 0x347409f870d0e02 0x2ae017814f08d6 0x8dc09e80851325 0x2e0c4d586b4827f) (w 0x230402d802c82b3 0x2b6419980d3005b 0x5644c98085087a 0x1954327882911c2)))) (q (q (w 0x4fc11b820908e6 0x11ac5d48d1d029e 0x16e0a78a8f000a 0x2b64199802d00e5) (w 0x2ea441488e1087a 0x139c32a864f010a 0x824239867b180a 0x53c02d80ab000a)) (q (w 0xb62358d1d151e 0x63446082991255 0x4f41cd833300e6 0x1a5c32a882915b2) (w 0x11cc32688010c96 0x16c042867a80b7 0x2a3c0168005180a 0xb62358d1d0baa))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040031),(1,178),(2,14966702233),(3,1581239),(9,1860102650419666975),(10,14362787926),(13,2312449739784044436114456847859735),(14,1458263),(15,999920077649363078),(16,14429896758),(17,139102583791803),(18,1400650272115703828),(19,138554572750960),(21,74961887160650264221007992),(22,74961628901719186158518352),(23,67),(24,2039994),(25,1040454122355482688),(26,56218260714879989416452121),(27,1532087),(28,1085494518957654191),(29,515041091276016251770177159303),(30,23623073822),(32,124259243876499),(33,9150553451042148909206),(34,124528251822921401642786841),(35,26297162157928486757777430),(36,138548129792015),(37,9866182799),(38,8523400165938068603033),(39,869281049879920779),(40,1116998272918429726),(41,9150449853955188408377),(43,4464548965583463874615),(44,8486502173637977514081),(47,139100771729565),(48,9150666030035837517881),(51,846779546028163206),(52,849264348114804446113095409689),(54,1072128011564514447572909416470),(55,15503909014),(57,12483739702),(58,1117024664419123305),(59,616561242880153808598216147090),(60,12953444448),(61,1085490118025142425),(64,16980582616),(65,16980582615),(67,1139542112129966268),(68,14765711562),(69,4464634536726974881817),(71,15436062822),(73,72241250767778478812381319),(74,1116995523670302840),(75,138553900851271),(76,122607291736199),(77,11946188883),(78,869297543829495962),(80,3210026235790281293849),(81,139104932872402),(82,8782530966338704686193726175043598),(83,1837656672307961926),(84,131948911910927),(86,118211661447347),(87,193528878473313),(89,1022439723443290287),(90,3568508561317665513108070039277691316413317130),(91,1288108664707866646),(92,4464404832802530803734),(93,10552798648845933420563),(94,11475014345507465601080),(95,102816350814342),(96,960738189015586725194300145681),(97,8376924878735887951176224786104354),(98,282270278373146871828672757766),(99,76472675202989020234006566),(100,139104194404539),(101,508942495779250206),(102,1540357528612429906),(103,4464630041924179075159),(104,15168364691),(107,124259243868342),(111,23624130746),(112,282278439581799577845237981194),(113,1040428282691068039),(114,27649777761),(116,123624471534807940591976482),(117,1135033562417520711),(121,1612416770911297606),(123,138550948839478),(130,9298158928829217341596),(131,122058341277843),(134,1035949974918717653),(135,15054128499942016950338),(136,1080969470195408960),(137,6288161053426657768778425201737759),(138,2398328957551734112270),(139,1085490118092316847),(142,3122240456194974104802940117469849163925635078),(143,1693488158186332185),(144,1121502421831860254),(145,16912678936),(146,1080964527627829306),(147,130854434496657),(148,1139547609285197976),(149,333304858486759446),(150,36574175471421786637598734),(151,1532051),(152,106696226981152008490639391),(153,75263159371343042257780872),(154,51),(155,2029367048982220685329),(156,231450956193814),(157,8781514905402197803023),(161,436899743470370833),(162,6715047236227018670106),(166,14497276039),(167,16107307089),(168,3800466176178858934289),(169,1071974920626757771),(174,76473561187222836313538698),(175,12483739794),(177,1761491),(178,1585399022444355638),(179,14429577351),(181,136903627317383),(182,1523813),(183,1071959527463968913),(185,16376414418),(187,76171477238717773950632071),(188,16376283314),(190,4464359791307088150553),(192,188023401275414),(193,86744597003439445391958033),(194,16443531443),(195,8191300177980471631886),(196,1085463728604979342),(198,1085494516138827951),(200,819734300642762767),(204,389297484450790414671770269821276755476486),(210,15168364722),(213,15235440819),(214,194621209395299),(215,16443531475),(217,27650662497),(219,2089335797133173826439968242941962),(220,1139532765609566362),(222,16980582645),(223,16980549845),(224,1745107),(226,16443400371),(227,12550856883),(228,12550824083),(229,14430060698),(233,139104932954332),(235,139103389278421),(236,15168413909),(237,14497276102),(241,139104932798679),(242,1139547611097358536),(246,264949393987766175309473398790),(247,1116994973847191595),(249,1139534965438587067),(251,122060555919507),(256,124257364426886),(257,1425454),(258,15201256648396795027512),(259,122060220350602),(261,139104932872370),(262,1085473625417654417),(263,16376414423),(264,139104932954300),(265,134154512982199),(267,58337570684929976759967886),(269,14429806731),(270,15638126746),(272,14429667478),(275,139104932823228),(285,16980582577),(286,102816619511962),(296,2064570),(297,134155587018973),(299,12550856854),(300,115),(301,136904366006482),(302,122060287959190),(303,134156459368623),(304,7464223873909382567507512227364898),(306,62128917135430),(307,136354006147224),(309,7896075761092322623542),(310,3579060207450853728281),(311,122060556394705),(313,188023401275474),(316,20106885910746344471050343242298236950),(318,118761685926086),(319,93702598165047054264844334),(356,138550948528144),(360,1121528813870317752),(373,102258474082319),(389,66800826302568819349110920),(404,14794739153262386675778),(456,16913399920),(471,62128917102606),(478,1693419987324641335),(479,9150404801458388541468),(483,1071958427885158542),(484,508942495980576799),(508,136905574113433),(510,15436562534),(525,136903762043084),(526,119311441690777),(534,136354006220952),(535,1080990361923018823),(545,7564079388915934544008),(554,138551350878272),(561,1071983720074371111),(563,106115221364881),(573,12282175623),(584,122058341466259),(585,122060556353675),(595,8523413698179507806374),(596,436896998114328598),(614,1139532765072941213),(622,12550627462),(624,999917328266371207),(627,16107651184),(644,2398324453952106733582),(653,2398324455051618361358),(672,1860034480363200537),(680,2398328957002448101393),(683,1540278906014588953),(712,14351864145614343323654),(713,1860017436120989718),(718,14942159955973048975366),(720,1842027226665943074),(721,3449143),(723,3514655),(724,3547439),(725,4464580488031405129753),(731,3449113),(732,3514649),(733,3547417),(737,157788307988509),(745,508963389251969046),(746,16644522104),(747,8228094636420488282251),(752,463918592455548942),(755,3481903),(767,3547447),(770,117659959230487),(778,3547457),(779,1139531665762771132),(781,463918593529339929),(782,1523837),(792,3514703),(797,3383639),(800,3514711),(808,4169450602750603173935),(813,3383655),(815,3481959),(818,131957436235823),(827,62129655578721),(829,12483428368),(832,1950089428668399638),(840,333304857412976654),(841,16175128798),(843,3383631),(855,1771099123350428139534),(883,3209985700644520189978),(886,100059182391311),(887,1035930179346415643),(913,869297544232149145),(926,819738705199775883),(981,1288108114348269599),(1012,188574365286456),(1017,3383583),(1023,1072112597870639041122626953241),(1024,3449209),(1028,436899745752383536),(1030,391858249638526990),(1031,544999333096554552),(1033,544999333096456248),(1034,1693419988130340967),(1036,58032608742547210125959190),(1038,508960087361183766),(1039,4464580496828504932390),(1044,3547423),(1045,74961592138866218084008086),(1047,828762948495417479),(1049,1441214007528063023),(1050,1734183115005848895502),(1054,11437526296992653131814),(1057,1288059732078305294),(1059,1121523864993988761),(1062,2398346971950243561486),(1064,3514721),(1067,3481935),(1071,10537361542),(1075,3383607),(1077,2398328961401300058134),(1078,1544765462205054998),(1079,2066283060076048801814),(1080,3449175),(1081,2810143),(1082,391851652568793110),(1084,2547999),(1086,1292563332980850710),(1088,2810191),(1091,16980353224),(1093,1116998272918749241),(1102,842269349062525062),(1103,12483493912),(1104,999917878961684627),(1108,1116998272919207993),(1109,69520318997255801788555286),(1115,132506654916783),(1117,121508719665298),(1118,391851652568784910),(1121,1040432130981970062),(1127,2398328957551734079502),(1129,8781492448984833335435),(1131,1040432681274704047),(1147,1116998267818156087),(1151,1116976274834137143),(1153,1693419988129865753),(1154,13208332681419566800943),(1157,1139532765609935048),(1159,34154552728568326877552662),(1160,2398346976349900914710),(1169,12322888965331752198158),(1179,106114617442457),(1182,3449191),(1183,999917328870465671),(1186,134704738697353),(1187,15906463915),(1189,106115422896285),(1194,126449676247070),(1195,136355885326525),(1196,12953551008),(1211,999917328870744214),(1212,16912613392),(1219,122059885224090),(1224,2066283061724846407694),(1228,139104932995265),(1230,436896997980028950),(1237,53328394534929),(1238,1288061931101593622),(1241,53331683262534),(1244,2066283061724846440470),(1245,436893146400636950),(1247,391851654179446810),(1248,193522435891229),(1252,14832697501),(1257,4169450602748791193647),(1258,23624130657),(1263,563003284097794077),(1264,869295894964674705),(1269,132504104698040),(1270,1085494517279613073),(1272,1288077325875011610),(1277,8191264180520675368982),(1278,869298093920854161),(1282,75264635367608206870896850),(1286,102816284008587),(1288,544999333566357584),(1290,436899746356125713),(1291,999914579554689163),(1292,3579060207452397232153),(1293,11437373169657520209951),(1310,1139516821147566234),(1321,1540278906819895321),(1324,508960088569348143),(1326,12655605966224876904504),(1330,86749319959964239933218841),(1331,1139544862251253964),(1336,27649646609),(1345,26296313544650701335158813),(1348,886453927976544622506295017478),(1351,1523808),(1358,1949911),(1361,76473708738656327737770163),(1366,123616834470152191827386402),(1370,1121523865061171353),(1382,1288059732078313497),(1386,508960086287400982),(1388,1288077325875011598),(1391,121510599155912),(1392,999920077649633427),(1397,1288059733152096281),(1400,2064480),(1406,4169256925422543880209),(1407,139104932995102),(1408,2066283061724846432270),(1411,136904768684225),(1412,3800281511003024515097),(1414,69517699248872053776449592),(1418,1139544862251032763),(1420,1116992773347090489),(1425,4464548965583463874585),(1427,123615100291544634567647238),(1430,122105197422654854925770786),(1431,75264635318068610969821394),(1433,9335137999114257268946),(1435,8781487944834846146698),(1437,53331683262478),(1441,106114617417881),(1444,1139532765609918618),(1445,563016480116449336),(1447,589329282504743856253971128342),(1448,1139516821147631786),(1451,98416425255046),(1455,626464763378904289327964217358),(1457,1040432681274695830),(1458,69521130654015936266649614),(1460,8781690634858845749391),(1462,1035927976296177703),(1466,1504258906229702670),(1469,62128917135374),(1472,20871782497),(1475,1540278906819698713),(1476,3209985700644520189966),(1479,105557411618831),(1485,824256600088977543),(1488,8781690634858845888646),(1489,1035945574924869696),(1491,157232243326993),(1492,22482264144),(1495,101716571013262),(1500,8818512056613516525702),(1501,122059884806282),(1508,139104597442748),(1514,67103352950441142543122578),(1527,130854367469743),(1528,11806956639300933394492),(1529,139100771664029),(1532,1771099123350428106766),(1538,1523742),(1540,132505379938449),(1549,1071953480082833547),(1556,15503966383),(1557,122056126210131),(1558,1121502422637977753),(1560,1080963972637270070),(1563,23623245921),(1564,119311374590104),(1565,12953264273),(1568,1134986279256858705),(1570,1071958977708155046),(1574,1135033558256771143),(1576,1044962119425318983),(1577,9298276032309361516649),(1578,8781564506578871468171),(1583,819740354534367366),(1606,118211594469526),(1619,2064414),(1624,122608969900166),(1627,100617059246230),(1636,9150620988537844391975),(1642,1504242962169978911),(1643,12322888959833321889823),(1646,1441214007528095791),(1655,122601989398551),(1667,62871559003796005113151628),(1673,792729753094307879),(1675,16175055023),(1678,14362820694),(1683,2398346975798534291481),(1684,1328616869145706530),(1688,9335151500565276999836),(1699,14757953769650516557876),(1712,139104596238397),(1724,16913465464),(1725,1441218405574606903),(1730,16912924726),(1734,12886425664),(1735,100617059246103),(1741,53328394502161),(1742,436896996301987857),(1745,157233317142550),(1746,1585405616964206689),(1747,4612231007314788196408),(1750,163425615864559321056148537350),(1761,102814740267142),(1778,1288077325338140697),(1792,122105197422659802929315869),(1810,28790628449),(1818,9150404794861318774800),(1824,4169401045559495966751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a3c01683ab0cf5 0x11ac450402d8062 0x139a02dc0ff0846 0xa055c003038e) (w 0x11ac10340d381aa 0x1f6404587b081ab 0x2eea045c44f083e 0x139a069c0d3001a)) (q (w 0xb946bd413d825e 0x34e06c80d2827f 0x167206cc02f03d9 0xbc1944159805e) (w 0x5d6017859082e3 0x6da0bfc02f164d 0xbc6d6419d805e 0x31601780c48347))) (q (q (w 0x9e2052c02f0149 0xbc05a41b7805e 0x6e017801a816b 0x662087c02f021d) (w 0xbc0614199805e 0xbe017811c8187 0x221c2c782fb010d 0x21e19e846b0722)) (q (w 0x10742048373142d 0x58c043827c823b 0x11ac006810b023a 0x4f40074087800e) (w 0xb8a043c087023b 0x6ee08e84dd0436 0x261c51e810d08d1 0x58c26e821b088e)))) (q (q (q (w 0x6ec08e81c9009e 0x882027c46b010e 0x13e027808789ba 0x110c04483870615) (w 0x1ec44d586b5033e 0xa40a68167083a 0xa623581630832 0x78c2c381bf1055)) (q (w 0x11bc3ed844f05f6 0x5340b1846b1382 0x1fcc32587b1009e 0x1d6401486d3159a) (w 0x1f62014c04f000e 0xbec0f18587023e 0x270423787db089e 0x1fcc400864b0f62))) (q (q (w 0x40c0c986d30b8e 0x1bcc0a6802901ce 0x50402780070eb2 0xa02014c71102ae) (w 0x19540bc85ff04aa 0x22c23780898a66 0x1b4c3d887d9054a 0x40c2278adf00ee)) (q (w 0x884223898701ce 0xa40b1814d089a 0x1c3ac804f0016 0x1540c9400b88d6) (w 0x20a42dd80b51086 0x11bc47f86550c2a 0x113c03b87590da6 0x261c07381090206))))) (q (q (q (q (w 0x1c9c3de8221088e 0xa609e816308d6 0x192c08c816908dd 0x2b342e387f30b6e) (w 0x13e15080ed1a4e 0x1de0e38109052d 0x2a401d82410405 0x242c35a8b5f070a)) (q (w 0x1f6c4d5846104de 0x18420c89df0666 0x13840b58103083a 0x55c379804f0da6) (w 0x2c3c180290282 0x1d640a681670f62 0x11ac0b1893f00ee 0x211c4ab400b8e22))) (q (q (w 0x9040a98baf04be 0xccc095820300ce 0x285420e86b504fa 0x113c11e87110216) (w 0x39c10d836d00d6 0x11342238987043a 0x2c26e8087001e 0x4f40b1846b0f62)) (q (w 0xa6235825c8017 0x9a019c0070065 0x363c4ce83a9022e 0x142358d1d0f6e) (w 0x1e2415586d9058a 0x1012013c299000e 0x1140cb863b072a 0xe7c07787e114ca)))) (q (q (q (w 0xea43ed80310077 0x1b6400387890b1a 0xc43f0404f9a3a 0x20a42dd80b50556) (w 0x26ec32a814b0c2a 0x1b64077804f08e6 0xb1468e872d0f86 0x1f6a027c0070f12)) (q (w 0x3bc136881d0076 0x163410180050db2 0x1b203bc7b70f52 0x313432a8087839a) (w 0x1c3c48a1908e6 0xec092408b81de 0x13c155808b0752 0x1f843d4858d0db2))) (q (q (w 0x29a01dc0070f12 0x2ab42588c5318a2 0xc34188855504ee 0x1f8439687c31026) (w 0x1dd2027c0070f12 0x2d5c4dd85d70596 0x2d8c02682e501ce 0xa6441781cd17e2)) (q (w 0x18ec3268801009e 0x30dc32a86150c96 0x1dc01d87a90752 0x1edc00080070f12) (w 0x30a027c46b0e2e 0x13c3e68815019e 0x30dc325864d1002 0x43f087a90e5a)))))) (q (q (q (q (q (w 0xea027c7b708d6 0x1e2403b87b7196e 0x11ac38b8001000e 0x18ec6c781808117) (w 0x1c3c480770076 0x1f3438b87b70002 0x3a053c46b0f52 0x20bc3ba80fd11a6)) (q (w 0x155414c80270116 0x3104124850f0962 0x192c3418473073e 0x1dc01d87e10b1a) (w 0x1edc00080070f12 0x313402787db0e2e 0x9e053846b0f52 0x3c35d82491835))) (q (q (w 0x39c07e8101174e 0x192c1248da48117 0x22c00787f31836 0x73465b80fd0202) (w 0xec02787db004e 0x1634003878900ee 0x11ac00087b70e2e 0x126c036868c804f)) (q (w 0x32c42588b4f077a 0x9244f680e30a1e 0x3ec2c6839f1882 0x1edc38b846b0f52) (w 0x1f84013875f0546 0x4e4326403b8002 0xa8c01d804f88e6 0x3ec00087e10f6e)))) (q (q (q (w 0x1ea438b80270ebe 0x3ec027403b88d6 0x1de3d4875f009f 0x3104045c2bd0419) (w 0x29c0988472814f 0x29e3d4875f0f6e 0x6c441487ab0311 0x12c42aa85ab0d1a)) (q (w 0x1dc1cf8c410a1e 0x91c05386d9054a 0x1ea42c6803b0f12 0x43f087b70e2e) (w 0xee013875f08d6 0x210c15281390b8d 0x80c00280910db2 0x9144f040a781f6))) (q (q (w 0x1e2436c8ad90092 0xa6415182a51052 0xea461b80770caa 0x1ea4053803b0fb6) (w 0x43f087b70e2e 0xee013875f08d6 0x9240c480f30a1d 0x368c56c820300fe)) (q (w 0xea4414865f0fb6 0x190c31f86bb073e 0x31340c08151133a 0x1d7c07d803b0f9a) (w 0x1ea438b87b7004e 0x111a013c58d08d6 0x10406b403b82c6 0x1245d48b748083))))) (q (q (q (q (w 0x1263d483ab013e 0x21442018c2b08dd 0x1de30586130c76 0x2ec20280190331) (w 0x16e42d386410236 0x660768a1b0bfa 0x61a04fc2c30265 0x2a604880a78752)) (q (w 0xcc205ac39f14c9 0x80a061c46b12ee 0x7dc0af40cf8446 0x7540f084ac81c7) (w 0x2440b1818681e7 0xea42358c290406 0xb0438782d10f9e 0x1046e141018846))) (q (q (w 0x11f40b5821d01ae 0x108c55a80070202 0xeac04586b28203 0x58c1018091030e) (w 0x22e235870f1a2e 0x2a623581630151 0x14cc086c3a91421 0x1f3c23e87d3041e)) (q (w 0x22e080808b00ea 0x1c03780ff02bd 0x8fc62a40ff8116 0x80c44e8a1709e2) (w 0x2a4097810316ae 0x1f3c387800300de 0x22c23580ff0d26 0x8fc391408b82c6)))) (q (q (q (w 0xb7c0c5806303f2 0x9440cd82f902ae 0x113c2b884590de2 0x1c00280e280c7) (w 0x113c03187d50046 0x2a60cd89370116 0xb461481510f89 0x2a415e84670d66)) (q (w 0x3ec03187d50046 0x1c3ab808b0f42 0x2b840af40ff8e1e 0x113c20183c50006) (w 0x1bc44d685c710e2 0x1f54011876d0152 0x22c3d080fb00c6 0x1438780070eae))) (q (q (w 0x30ec359406381fe 0x22c3d080fb0286 0x18c38780070eae 0x24085802880c7) (w 0x36031800d000e 0x1f3c04b83a91431 0xc468b8c290046 0x22e3d080630da2)) (q (w 0xa02006c70f001a 0x345c12a87cf1702 0x1b443e982a50006 0x2a6003875700c6) (w 0x1b443ab87a101e2 0xa207fc00700c6 0x3407f80a901ce 0x2a4073806e801b))))))) (q (q (q (q (q (q (w 0x345c3e783a9161a 0x1d5c3e9842d054a 0x3403186d1000e 0x72c62f8bb88053) (w 0xdcc0048163153a 0x3403180070836 0x22c090400d8052 0xa40068031058a)) (q (w 0x1f142e987ce801b 0x1e840788c291a2e 0x1c3ab80630da2 0x59c49f82168053) (w 0xc405f816301aa 0xa600680290006 0x2262378089101d 0x1a0c23785731205))) (q (q (w 0xa042fe886710a2 0x1e8401180f10faa 0x1d5c03186d1054a 0x22e0018255000e) (w 0x2a7404982d901a9 0x2fc11f808b02c6 0xc01487d3001a 0x17f43208180801b)) (q (w 0x35c3d080f10502 0xa43e982a5001a 0x1c3ab80630da2 0x1f1423e800304aa) (w 0x11ac045400d9852 0x43e94029801a 0x32014c00d0052 0x27f4359408b8002)))) (q (q (q (w 0x2a0c378808505fe 0xc12882551602 0x1db404587d3054a 0x11ac3d0870f0052) (w 0x1b440038757001a 0x106c583400d80c6 0x40ad8987043a 0xc40038003015a)) (q (w 0x2bac2e187d48053 0x53438786f103c6 0xa406a80bf02ae 0x80c36880070eae) (w 0x18c0188003001a 0x1bc42e18de48053 0x1b440ab808b8e1e 0x24e006820300c6))) (q (q (w 0x157c32182990d01 0xf140e28c3914a6 0x3c412a8bbb06ea 0x1c404e808a8153) (w 0x1f5404989fb0152 0xa43d0802301e2 0x1d5c00180010062 0x80c03186d1000e)) (q (w 0x4d44dc4029801a 0xba045c0ed054a 0xa0c239846f002e 0x16dc2d1864b0236) (w 0x2bac15285c70fe6 0x1eec392808b0296 0xa43e9800d0406 0x1c3ab870f01da))))) (q (q (q (q (w 0x68a00bc0630da2 0x2342dc85a70176 0xa0458085fd00aa 0x1db44a5825502fa) (w 0x1c9438780ed002e 0x1d5c152800d0406 0x1b4401487d3000e 0x1c3a006c6f100c6)) (q (w 0x1b44003875701da 0x5c46a3401780c6 0x37406d835706f6 0x11bc4e089030aaa) (w 0x1a0c08c811b08e6 0x17f443385b910a2 0xc12c82550502 0x3400b802f854a))) (q (q (w 0x18c36880290fa6 0x363dd80070eae 0x14cc30a813f0b0d 0x5e23988130caa) (w 0x241414282550135 0xf141094029836a 0x1a345c385530a66 0xaac0e387ff0c86)) (q (w 0x24e01b85d48117 0xde23580371a39 0xaac5a58da71645 0x16345f7818c8137) (w 0x2d4136409d838e 0x27410180a99bca 0x21c101409d8b1a 0x139c61b81b70caa)))) (q (q (q (w 0x5b4155858d013a 0x21e0778003038e 0x5cc0c085330fd1 0xf14043847d07fa) (w 0x71c60280ef006a 0x4ea01ac2ab0006 0x1dfc07788bd02a2 0xd401987031746)) (q (w 0x11ac2c68093006e 0xce003827b04b2 0x1e6c384808b151d 0xcc3bd87b508d6) (w 0xf142a04033800e 0xd623780890c96 0x18ec01bc39f0089 0xcdc2c68181133a))) (q (q (w 0x9542c98204808b 0x1d2a043c003089e 0x21b42ab408b84d6 0xcc039409384aa) (w 0xd40438026813b 0x17543028b190136 0x11ac0198015013a 0x15b438e8018810f)) (q (w 0x5b4017800d04aa 0xa946c68c050006 0x5404e85d5010e 0xbe019846b0c0a) (w 0x642043c58d0151 0x22dc19988bd02de 0x163404382030486 0x11ac2b8808b002a)))))) (q (q (q (q (q (w 0x1a8c0938202810f 0x1d4c2c68afd036e 0x11404387548137 0x22c454809b0eb2) (w 0x1bfc6c285710046 0x181400a82590eba 0x116017803308d6 0xa0400c81610049)) (q (w 0x22a43c380a10dce 0x35e4001802304aa 0x6616280150e56 0x294c48183eb01c1) (w 0x16e432086830232 0xa0402a85fd10ce 0xc12a817d1322 0x96400c82a5006a))) (q (q (w 0xcc2358605002a 0x66022802f058a 0x8c14080bd0e05 0xc653844f04aa) (w 0x6438a82a5006a 0x181400a802f008a 0x4e200cc03308d6 0x49c5474025854a)) (q (w 0x171c05b8da30406 0x1ed4384858d004a 0xcc30280190ea2 0x264033401988d6) (w 0x21417282030d32 0x264448881410122 0x1b0c45486050dce 0x227c0018255038e)))) (q (q (q (w 0x1b1c23586cb0d7e 0x8c44f40258032 0x64012802f8246 0x96a00cc00108d6) (w 0x6c414140258382 0x644491403380da 0x56459640358d46 0x6a40d38214808b)) (q (w 0x21661d802c80db 0x2d8a03dc07b0031 0x4c3254087878e 0x17fc01940138112) (w 0x2cc01c40338b1a 0x311201cc46b0486 0x142c681c30482 0x64016808b8032))) (q (q (w 0x12e025815e805b 0x13a412884650b05 0x6140798cb10656 0x1ec5d0804d11ae) (w 0x11ac2c682b708f6 0x299a026c019000a 0x32c4225832b035e 0x8ac004815500e2)) (q (w 0x134232804b166e 0xe4253802d0116 0x70c62280f308d6 0x9442c68019000a) (w 0x1bfc0288016805b 0x2aa00bc7030e2a 0xcdc4ce83a900f6 0x347400c800507fa))))) (q (q (q (q (w 0x640028d8f08d6 0x60201cca8f005a 0x3ec025c0330c86 0x17541fe80730546) (w 0x347400c80051b1a 0x301401c802d08d6 0x3f412b402d8062 0x71c5068b9b001e)) (q (w 0x8aa01cc019000a 0x113c0d8858705a6 0x9542c68143026e 0x1ee2c68126809b) (w 0x2672045cd9b0d45 0xeac09b818508c6 0x2546bc86b9009a 0x13600182550b1a))) (q (q (w 0x38d44888d610111 0x6ac0c282550d4e 0xccc5a740898006 0x9c3218089080a) (w 0x1a9c71a85650066 0x22c0268d9b0d66 0x5400c80050b1a 0x1ec016803908d6)) (q (w 0xce0168019000a 0x3802026c44f0409 0x68c0ac80c105da 0x19541b7861502ea) (w 0xeac4d584731676 0x1d5c03d86a30322 0x1d2c3a9871b0eba 0xcc07a80fb01f2)))) (q (q (q (w 0x541628019000a 0xce016846b0072 0x9dc1788d2904fd 0x195402b86db0bfe) (w 0x11cc409844f08ca 0x1ec34e83ab002e 0x144653800304aa 0x1bec38187150dfe)) (q (w 0x1410480330e16 0xb401c84890032 0x171c03d80b68067 0x1d444458cef0272) (w 0x1401980578e12 0x401680390032 0x1a8c34b8a708067 0x234c1004035806a))) (q (q (w 0xd423e82410132 0x64002858d0eaa 0x11ac0168039002a 0x38d402540358066) (w 0x3ec6cd86b10d4e 0xd403d846b002a 0xe40198019000a 0x14cc1294035805a)) (q (w 0x1a741d58813002e 0x14423e8ca700f6 0x6400280350e2a 0x15c01680390066) (w 0xb401c8019000a 0x21400c40018002 0x159403140178002 0x645a18004805b)))))))) (q (q (q (q (q (q (q (w 0x1e200bc0170002 0x9c00c8005005a 0x11ac00080170046 0x13c40e680868003) (w 0x5e0008d16800b 0xa9c00cc5a1021d 0xb6000858e804f 0x171c6bd82cb13e1)) (q (w 0x183a019c1390c1e 0xca01acd7b0272 0x1c459b40338546 0x7bc72040399186) (w 0x12e10187b50fb2 0x12a02bc0010d25 0x12e00080571852 0x734461821b166d))) (q (q (w 0x1fc175820309e2 0x18e0008163030e 0x13c40e680390899 0x80c03f8141078a) (w 0x20740cb89bb0952 0x61a01cc0010752 0x1403f8b690356 0x1600084f1039a)) (q (w 0x80c04882350149 0x20a401c80e7000a 0x347423980030caa 0x15c3b783a900c6) (w 0x163b4871d0ece 0x2aa01cc0011851 0x1401c82030792 0xe4101400580ae)))) (q (q (q (w 0xce07d80328073 0x4e2031c2211a39 0x30dc037864d01ce 0x3472038c0530e92) (w 0x1dbc1d48071009e 0x15c002874900a6 0x26e41658034809f 0xc037825501ce)) (q (w 0x1ca01ac0210546 0x13c01a8d1d0066 0x1654780050096 0x4e07d801308dd) (w 0x80a002c0051b19 0x12435d40339a26 0x12e00b8202806b 0x13e000810900b1))) (q (q (w 0x1d9c027847d01ad 0x6ca038c1410442 0x7141398d310c76 0x5040018bbb078a) (w 0x1c468e876b0eea 0x1e600080590012 0xdb4139888119a9 0x11940dc8449078a)) (q (w 0x347419b814100f2 0x5c101876b00e2 0x1dcc3b380010eea 0x63c4ce4079800a) (w 0x299a03dc3a9075e 0x1ec3b340858706 0x1dac19b80790ede 0x143b980711a3a))))) (q (q (q (q (w 0x161c0e2844680f3 0xc00982e5089e 0x407d80771af6 0x1d2468e87730ece) (w 0x1dd4038807900a6 0x4e0a080050ee6 0x572029c04f0441 0xc5dd8465038a)) (q (w 0x50402c80090de2 0x2a3c00081470ada 0x6c40f440718baa 0x123c24a82990962) (w 0x8b430a865b061a 0x202401f86550c96 0xfe22789c908de 0x215c32f8cd71511))) (q (q (w 0xdb4139863f00ef 0xfc2238449078a 0xb2432c85dd035a 0x1240bf815901d6) (w 0x16402980111a3a 0x5240a5856d0282 0x1cb43e6827b0596 0x1edc00081470df2)) (q (w 0x1ea01fc0710fc2 0x12637786f3066e 0x2dec1d4818f0951 0x18fc0d6807680e3) (w 0x56413986590bba 0x1c9c3e3842f02fe 0xdb40a4814b00e2 0x11940dc8449078a)))) (q (q (q (w 0x14c0088d1d0092 0x9ec0a3814100b2 0x15b42ea8a8f0002 0x964002803f04a2) (w 0x3ec03140118026 0x1b8401fc91101ce 0x11940714049877e 0x3dc151803e80a7)) (q (w 0x4402480530fc2 0x4c0a382cd0596 0x7a008c0010282 0x13c3b340138002) (w 0xfe1998b5e803f 0x7c4bb8419110e 0x1dcc00b82030122 0x29a024c00102c6))) (q (q (w 0x9943b340538002 0x1064485833306da 0x1243b7801f12ee 0x7e000877302c6) (w 0x16430d847b0d89 0x80c3b380010ed6 0x7c68e8773002e 0x19dc26982648093)) (q (w 0x12cc3b6876700b3 0x347419b80490ede 0x7e3b9876b003e 0x25dc20c844f007d) (w 0x40b1804f08de 0x1fcc32585d5151e 0x5c1018091032a 0xf1406f8444807f)))))) (q (q (q (q (q (w 0xff466b827306da 0x1fcc43888570c96 0x140ca85c70b92 0x468e80170406) (w 0x5c101803f0122 0x2a3a00bc0050022 0x11f41078533021a 0x6a01fc0ab0baa)) (q (w 0xcdc43a8a8f0752 0x1d4392803f1a3a 0x15b400b83fd0156 0x9640088005003e) (w 0x30dc3e3401784a2 0x1b9c68e401b8302 0x1cc06b82550546 0x5c23e85d50006))) (q (q (w 0x363430e80050022 0x16a403680a4800b 0x6f40f18a048023 0x2cba00bc00102c6) (w 0x40b181bd03c6 0x3600687ae803f 0xa1414182690189 0xfe02a81b5011a)) (q (w 0x1c00180d304c5 0xfc0cb40498002 0xfe41485ff0326 0x1132027c0010891) (w 0x449f40558002 0x1c6000898680c7 0x285a039c00103e5 0x448540758002)))) (q (q (q (w 0x1e60008b4880ef 0x2eea043c00117a9 0x44fd40898002 0x23600081b88117) (w 0x2cca04ac0010925 0x408340998002 0x27600084908137 0x61a050c00102ed)) (q (w 0x408240a58002 0x2a600084cc814f 0xea055c00112ed 0x8240fc40018002) (w 0x2ce0fa82028077 0x27205ac23f0405 0xac101409d8412 0x19e03382028057))) (q (q (w 0x12cc2aa8e250d15 0x214405781d2816f 0x33744e9861309be 0x113c26f8650815f) (w 0x2bc17282270422 0x1240028c04815f 0x1c240578710800b 0xc400240498e06)) (q (w 0xc612a820a800b 0x1201ac0350f99 0x32400240bb858a 0x2344a38aa2817b) (w 0xbf4054805f08ca 0x1202fc00502ae 0x56c002408d817e 0x2fe0ab80048153))))) (q (q (q (q (w 0x12060c2d90009 0xb7c00240c585aa 0x34e0e380048193 0x12059c0b30009) (w 0xb4c00240d785f6 0x1ce039800481b7 0x1203ac0750009 0x2fcc00240dd947a)) (q (w 0x386616800481bf 0x12071cb510009 0x26c00240eb962a 0x27604e80048137) (w 0x12034c0bb00d1 0x4bc00240238046 0xae015800481df 0x12033c0670009))) (q (q (w 0x2ec01f40058016 0x69406080d48017 0x2240e28bc8807f 0x2cc00180c101b6) (w 0x25c03d89be8177 0x36141c88af1194e 0xfc00a80bb00f7 0x3a01fc47d0166)) (q (w 0x2860b180410142 0x2340b38063019d 0x58c06e80b50152 0x221c30b80768167) (w 0xa0203bc0ab0186 0x1dc07381031152 0x23406280e510ce 0x58c010825501aa)))) (q (q (q (w 0x2cc23e801f03ae 0x2542bf80668157 0x26e2033c0090152 0x1c24445807701ce) (w 0x3540558141018a 0x75c00f80b300ce 0x140108163041e 0xc12a803f08fa)) (q (w 0x21c4325801a80cf 0x3ec4f885c70fe6 0x12cc19b80588037 0x1d643ae87550eae) (w 0x14405b4059802a 0x2ae388870d0e2a 0xdb40888ba31365 0x324172808b0172))) (q (q (w 0x6c07d81410056 0xc12a80590156 0x504064401b802a 0x3ec05c814505ca) (w 0x1c243da877b1116 0xc12a801b0ea2 0x214027401b802a 0x192c237844f03a6)) (q (w 0xf140de80cd0c76 0x89a015c47d0146 0xca027c0c50872 0xcdc406804700fe) (w 0x1c243d6823b01f6 0xf14027802b0ea2 0x54011801b0146 0x11f4001825500ce))))))) (q (q (q (q (q (q (w 0x76404a401b807e 0x83c0b180a10a96 0x76c1af809e8057 0x29c20d833102f6) (w 0x1c4004810b1176 0x32406a82210002 0x3b456a400182c6 0x5ac0918af1194e)) (q (w 0x40a080a9011a 0x1040d2802b004a 0xfc23e80050042 0x1ec00a40098036) (w 0xa004c01b0012 0x26004801b81a6 0x22019c0cd0029 0x2b6465340098096))) (q (q (w 0xfe32188291b0a 0x2201ac0350f6d 0x44c3a840098072 0x10607389908073) (w 0x101a023c8710065 0x17c06f40298052 0xaa4176830c8097 0x1660088654809f)) (q (w 0x3a202fc6650059 0x9e087822f004e 0x19e6d188730301 0x1b0a014c3370051) (w 0x1c64c88b650c36 0x255438a80690aad 0x1a62b886bf0dfe 0x1c0c3a58b090efd)))) (q (q (q (w 0x444136407b8d8e 0x1d6203fc77b0d8e 0x233c2e382350272 0x21600480911b46) (w 0x20d432581fd0031 0x3b40da87f31156 0x1dfc03d8843053a 0x1d2c3638789171e)) (q (w 0x1c0c38f877d0ef6 0x1ee401387cc8033 0x21bc5b681b50d9e 0x192c3058091119e) (w 0x1d7a045cda30fe6 0x1d4c3a886c3004e 0x182c325806d0116 0x368c2e487f30bce))) (q (q (w 0x1b3a013c091119e 0x168c00482a10052 0x1d52036c93d10e2 0x171c03686c30c36) (w 0x22a2036c0091b46 0x2b4140808703c6 0x22e00180ef04aa 0x2bac2e385a301da)) (q (w 0x24363874b0e06 0x5402b807e812b 0x11540048703012a 0xc4142407f8f02) (w 0x1ec00c81b51152 0x168c03f847d0efe 0x1b1c57580ed0b8e 0x6600487030e96))))) (q (q (q (q (w 0x2bc36685090ea1 0x24400b8005046a 0x10401040318012 0x106001806f04aa) (w 0x2404880311152 0x1fe09a890e80f7 0x15c50d88330eb1 0x5400481290532)) (q (w 0x1b0c01b875c812b 0x21450d847309da 0x192c04a88a90072 0x1fcc12a85a30c16) (w 0x246d1801d0b8e 0x6403d8605002a 0x48c1508040806f 0xe600480911b0a))) (q (q (w 0x88406a809b0e79 0xdc01c80188083 0x48c12a851a8073 0x240488d85003a) (w 0x6401b8039002a 0x368c43c808a806f 0x58c02140398012 0x11f40eb803901ce)) (q (w 0x8400c8031006e 0x9c15081228063 0x9c0768122804f 0x6401880210012) (w 0x9540384027806e 0x24048806d003a 0xdc0138605002a 0x32c00240278032)))) (q (q (q (w 0x1bfc150800900ae 0xc601386bf0032 0x214438a804d0079 0x1c442fe8867002e) (w 0x329c150807f0506 0x10a00bc0090d7e 0x75c00180ad003e 0x6d400b80e708fa)) (q (w 0x2465380310e1a 0x5e01380190dfe 0x1c4457f805700d1 0x54302807f194e) (w 0x9c35f86ff002e 0x6c00482590032 0x7404b8092802f 0x244029401981e2))) (q (q (w 0x12ac0c280e2803b 0xd9c08580630076 0x21c0218431081a 0x10404e81630152) (w 0x3ac0df8009000e 0x2f427680230106 0x59c058401f802e 0x3024133894500fa)) (q (w 0x684043824f011a 0x58c10781a50152 0x34400380410096 0x26644ac802303ae) (w 0x199423e801701ae 0x5c05e8009003e 0x9e0148008803f 0x241c8881d15e1)))))) (q (q (q (q (q (w 0x3b401684ed003e 0x329a014c01f0246 0x8400a4031803e 0x1d4400483a904da) (w 0xc401486c30eb2 0x5c016800709da 0x3142ac89ea8053 0x58c0d2820f010e)) (q (w 0x199406880070082 0x24014847d005a 0x25c2ab402d802e 0xb400a803f005e) (w 0xa400f8017000e 0x1f32016c0090122 0x178400a402f811e 0x1b0c00387550042))) (q (q (w 0xa4003802d0dda 0x7c6538009002e 0xa9400c87a8805b 0x35e409185650056) (w 0x5c006800708fa 0xb4014801f1b0a 0x1dfa00bc017000e 0x30c4096401980ce)) (q (w 0x1d643aa86ed046a 0x7e3a587510eba 0x190c6d18879004d 0x2407d800b0cc6) (w 0xa8c664400b84b2 0x5c0de83f8804f 0x20421381e48053 0x52016c0170146)))) (q (q (q (w 0xc607380fb0442 0x1400ec01d0011 0x3ec40e400582c6 0x19e413040378722) (w 0x4414d81ff09aa 0x3ec5c4884d17f2 0xdc0044039846a 0x2bc400280150052)) (q (w 0x2201bc0570052 0xe04234403b80be 0xea009c01300ea 0x4c046403b806e) (w 0x5ac0b1805b034a 0x2009c025002e 0x4c42f808d0436 0x5c0b5805b034a))) (q (q (w 0xba000c47d004a 0x400a800b8016 0xdc23e803b005a 0x960148d848003) (w 0x242b280af0ebd 0x1d643ab87510e96 0xa40168d848053 0x6000802508fa)) (q (w 0x9665380490011 0x40128aff194d 0x760b1801c8003 0x7400a80fb1031) (w 0x763bd87830012 0x1f0439580910071 0x8d443588f70546 0x9607d800304aa))))) (q (q (q (q (w 0x122401280610109 0x1400a80fb0012 0x3ec0378014800b 0x222c11a886b01ce) (w 0xc12a80050f62 0x16000801d0012 0x1d4c376805902c9 0x1d2c0048759046a)) (q (w 0x1602b80050ea2 0x1da00ec87d1b45 0x960738031018a 0x9540b18009003a) (w 0xa6004877f036a 0x24400e80271321 0x69412a8009003b 0x75c0b1802508fa))) (q (q (w 0x694014847d034a 0x14000847d03ae 0x3ec00c8008804b 0x9e4ea80c68033) (w 0x2400182550039 0x9400a801901f6 0x275200cc001000a 0xcc0238a5d0c9a)) (q (w 0x182c027819c803b 0x1b843f9822f06de 0x2fc0ca81150d22 0x341a012c7530282) (w 0x1e402a806b00ca 0x9412780298112 0x2941cf83ab0d46 0x1d2c00b801d078a)))) (q (q (q (w 0x7c19b86ed0eae 0x1d743a8806701ea 0x2400287550002 0x9600c8021002a) (w 0xe74117805d0339 0x171c3168011032a 0xcdc01980470c86 0xdbc0224011802a)) (q (w 0xa2016c6910d5e 0x1a8c127802d0282 0xf14052839f0756 0x9415480d90022) (w 0x1d2c3a9871b002e 0xcdc00f86ed0eae 0x1d4403380f501f2 0x143aa80010eba))) (q (q (w 0x6401080150012 0x2642bd81728023 0x12c41278c090a22 0x7440f86a3078a) (w 0x1d743a8874b0aa2 0x7c0398755066e 0x6401080150002 0x44002847d0012)) (q (w 0x125426c839c803b 0x17942f4893d0c62 0x7415480d9042a 0x1d5c3a587530022) (w 0x3d407c83370dda 0x1d54000875d00ce 0x8400a8009000a 0x2c6c240118032))))))))) (q (q (q (q (w 0x11f4008802b002a 0x1c42002c001000a 0x2e0048a5900ae 0x20f42fe8851004d) (w 0x954005870d036a 0x1c0c37f80090006 0x1c24653871500a2 0x600d8001000a)) (q (w 0x8c054821b01b9 0xd0c64640038002 0xc00780058206 0x5c004809d02c6) (w 0x232005c0010046 0xc0d280770206 0x75c06b801702c6 0x2c23e80010046))) (q (q (w 0x5c61d80008007 0xc40c18da28017 0x329c1c88d8512f2 0x2a400080070012) (w 0x5c0b18005001e 0x2404e800d0006 0x402b800b029e 0x36146ce8978800b)) (q (w 0x540018ca715e2 0x2c0028001000e 0x361407d8066800b 0x1c0048ca7005e) (w 0xd2004c0030002 0x5c07080130aca 0x1423e800b0006 0x52005c001001a)))) (q (w 0x11f4005802b0012 0x40038003000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h16 h31 h39 h44 h55 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569732 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1087 18),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3581⟩,⟨Z305,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z546,(R (R Z1547 u86 86) u90 90),Z2886,(R Z3965 u79 79)⟩,⟨Z716,(R u98 Z1936 98),Z3223,(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z102 1),Z1171,Z2258,Z3639⟩,⟨Z363,Z1400,Z2636,Z3900⟩,⟨Z595,(R u34 (R u1 Z1666 1) 34),Z2946,Z3995⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z2013 39),Z3328,(R Z4119 u117 117)⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z1214 84),(R u109 Z2317 109),Z3722⟩,⟨(R u1 Z420 1),Z1439,(R u84 Z2680 84),Z3922⟩,⟨Z618,Z1782,Z2994,Z4030⟩,⟨(R u84 Z949 84),(R (R Z2061 u103 103) u112 112),Z3452,Z4149⟩⟩,⟨⟨(R u65 Z221 65),Z1280,(R u109 Z2363 109),Z3791⟩,⟨Z486,(R Z1498 u125 125),Z2755,Z3944⟩,⟨Z677,(R u98 Z1836 98),(R (R Z3122 u123 123) u128 128),Z4050⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2117,Z3517,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1129,Z2200,Z3613⟩,⟨Z314,Z1370,Z2594,Z3862⟩,⟨Z558,Z1606,(R Z2906 u128 128),(R (R Z3972 u79 79) u112 112)⟩,⟨Z720,(R u98 Z1943 98),(R (R Z3227 u125 125) u128 128),Z4078⟩⟩,⟨⟨(R u65 Z118 65),(R Z1180 u95 95),(R Z2270 u112 112),Z3670⟩,⟨Z383,Z1407,Z2643,Z3904⟩,⟨Z599,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2019 39),Z3339,Z4123⟩⟩,⟨⟨(R u84 Z186 84),Z1218,(R (R u109 Z2326 109) u125 125),Z3756⟩,⟨(R u1 Z426 1),(R u61 Z1456 61),Z2690,Z3926⟩,⟨Z630,(R (R Z1795 u97 97) u103 103),(R (R Z3016 u90 90) u114 114),Z4034⟩,⟨(R u84 Z953 84),Z2068,Z3464,Z4155⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),(R Z2381 u112 112),Z3800⟩,⟨Z513,Z1503,(R (R (R Z2802 u86 86) u114 114) u117 117),Z3950⟩,⟨Z690,(R u98 Z1840 98),(R u63 (R u61 Z3135 61) 63),Z4057⟩,⟨(R u84 Z1021 84),(R u34 Z2135 34),Z3542,(R u84 Z1021 84)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1153 u31 31) u55 55),(R Z2217 u123 123),Z3617⟩,⟨(R u39 Z320 39),(R (R Z1389 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨(R Z563 u79 79),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2911 u128 128),(R Z3977 u79 79)⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1950 98),Z3317,(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1186,(R Z2275 u112 112),Z3686⟩,⟨Z402,(R u84 Z1425 84),Z2647,Z3912⟩,⟨Z609,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨Z917,Z2026,Z3399,(R Z4137 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),Z1228,Z2341,Z3762⟩,⟨(R u65 Z446 65),(R Z1468 u31 31),(R u61 Z2705 61),(R Z3935 u117 117)⟩,⟨(R u109 Z651 109),(R u34 Z1803 34),(R (R Z3093 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨Z963,Z2093,Z3489,(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3826⟩,⟨Z522,Z1514,(R u127 Z2850 127),(R Z3956 u117 117)⟩,⟨Z700,(R Z1877 u45 45),Z3177,Z4062⟩,⟨Z1039,(R u98 Z2151 98),Z3559,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1159,(R Z2222 u123 123),Z3632⟩,⟨(R (R Z350 u79 79) u103 103),Z1394,Z2623,Z3895⟩,⟨(R (R Z588 u16 16) u44 44),(R (R Z1655 u95 95) u128 128),(R u61 Z2919 61),Z3981⟩,⟨Z814,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3323,Z4101⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1196,(R u109 Z2309 109),Z3706⟩,⟨Z406,(R u84 Z1429 84),(R Z2670 u20 20),Z3916⟩,⟨Z614,(R u39 Z1764 39),Z2969,(R Z4025 u112 112)⟩,⟨(R Z938 u20 20),Z2053,Z3437,Z4141⟩⟩,⟨⟨(R u1 Z207 1),Z1260,Z2345,Z3774⟩,⟨(R u65 Z452 65),Z1490,(R u61 Z2717 61),Z3939⟩,⟨(R u109 Z663 109),(R u98 Z1826 98),Z3113,Z4046⟩,⟨(R u84 (R u82 Z999 82) 84),(R u109 Z2103 109),Z3498,Z4163⟩⟩,⟨⟨Z282,(R u18 Z1308 18),Z2512,Z3832⟩,⟨Z530,Z1529,(R (R Z2880 u55 55) u64 64),Z3960⟩,⟨Z711,(R u34 Z1910 34),Z3196,Z4068⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R u98 Z2160 98),Z3575,(R (R (R Z1072 u81 81) u86 86) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1089 18),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3582⟩,⟨Z308,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z547,(R (R Z1548 u86 86) u90 90),Z2888,(R Z3966 u79 79)⟩,⟨Z717,(R u98 Z1937 98),(R (R Z3224 u125 125) u128 128),Z4075⟩⟩,⟨⟨(R u65 Z115 65),(R Z1176 u95 95),Z2259,Z3641⟩,⟨(R Z377 u16 16),Z1401,Z2639,Z3901⟩,⟨Z596,(R u34 (R u1 Z1668 1) 34),Z2947,(R Z3999 u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),(R u39 Z2014 39),Z3333,Z4120⟩⟩,⟨⟨Z176,(R u84 Z1215 84),(R u109 Z2320 109),Z3724⟩,⟨(R u1 Z421 1),(R u84 Z1440 84),Z2681,Z3923⟩,⟨Z619,Z1792,Z2997,Z4031⟩,⟨(R u84 Z950 84),(R (R Z2062 u103 103) u112 112),Z3460,Z4151⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1282 u81 81) u90 90),(R u109 Z2364 109),Z3792⟩,⟨Z498,(R (R Z1499 u95 95) u125 125),Z2778,Z3945⟩,⟨Z678,(R u98 Z1837 98),(R u63 (R u61 Z3125 61) 63),Z4051⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u34 Z2122 34),Z3536,(R u84 (R u82 Z1010 82) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1135,Z2203,Z3614⟩,⟨(R u39 Z315 39),Z1375,Z2597,Z3863⟩,⟨(R Z559 u79 79),Z1617,(R Z2907 u128 128),(R Z3973 u79 79)⟩,⟨Z721,(R u98 Z1944 98),(R Z3228 u125 125),Z4081⟩⟩,⟨⟨(R u65 Z125 65),(R Z1181 u95 95),(R Z2271 u112 112),Z3680⟩,⟨Z388,Z1413,(R Z2644 u123 123),Z3907⟩,⟨Z600,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2020 39),Z3341,(R Z4133 u112 112)⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1225 84),(R (R u109 Z2327 109) u125 125),Z3758⟩,⟨(R u65 Z440 65),(R u61 Z1457 61),(R u84 Z2691 84),Z3929⟩,⟨Z632,Z1799,(R (R Z3017 u90 90) u114 114),Z4035⟩,⟨Z960,Z2080,Z3465,Z4156⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R u127 (R u109 Z2420 109) 127),Z3803⟩,⟨Z517,Z1504,(R (R (R Z2804 u86 86) u114 114) u117 117),(R Z3952 u112 112)⟩,⟨Z691,Z1850,(R u63 (R u61 Z3137 61) 63),Z4059⟩,⟨Z1023,(R u34 Z2137 34),Z3543,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1154 u31 31) u55 55),Z2218,Z3618⟩,⟨Z329,(R (R Z1390 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3872⟩,⟨(R Z564 u79 79),Z1649,Z2912,(R Z3978 u79 79)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1955,Z3318,Z4095⟩⟩,⟨⟨(R u65 Z129 65),Z1190,(R u109 Z2303 109),Z3688⟩,⟨Z403,Z1426,Z2652,(R Z3913 u117 117)⟩,⟨Z610,Z1746,Z2965,Z4019⟩,⟨Z934,Z2028,Z3420,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1232 u86 86),Z2342,Z3763⟩,⟨(R u65 Z447 65),Z1478,(R u61 Z2708 61),Z3936⟩,⟨Z652,(R u34 Z1811 34),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4042⟩,⟨(R Z969 u81 81),(R u109 Z2096 109),Z3493,(R Z4160 u117 117)⟩⟩,⟨⟨Z244,(R u18 Z1303 18),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3829⟩,⟨Z524,Z1515,(R (R Z2855 u103 103) u117 117),Z3957⟩,⟨Z701,(R u109 Z1887 109),(R u61 Z3183 61),Z4063⟩,⟨Z1048,(R u98 Z2154 98),Z3560,Z1048⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1162,Z2252,Z3633⟩,⟨(R (R Z351 u79 79) u103 103),Z1395,Z2624,Z3896⟩,⟨(R (R Z590 u16 16) u44 44),(R (R Z1656 u95 95) u128 128),Z2922,Z3983⟩,⟨Z815,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3324,(R Z4115 u112 112)⟩⟩,⟨⟨Z172,Z1197,(R u109 Z2311 109),Z3716⟩,⟨(R u1 Z411 1),Z1430,(R Z2671 u20 20),Z3917⟩,⟨Z615,Z1770,Z2978,Z4026⟩,⟨(R Z940 u20 20),Z2056,Z3439,(R Z4143 u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1273,(R Z2354 u45 45),Z3784⟩,⟨Z471,(R (R Z1495 u95 95) u125 125),(R u61 Z2720 61),(R Z3940 u79 79)⟩,⟨(R u109 Z664 109),(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),Z4047⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2106,Z3500,Z4164⟩⟩,⟨⟨Z288,Z1341,Z2513,Z3847⟩,⟨Z531,Z1530,(R (R Z2881 u55 55) u64 64),(R Z3961 u79 79)⟩,⟨Z713,(R u34 Z1916 34),Z3220,(R Z4070 u112 112)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R u98 Z2161 98),Z3577,(R (R (R Z1074 u81 81) u86 86) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u18 Z1093 18),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3591⟩,⟨(R u39 Z309 39),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨Z548,(R (R Z1551 u86 86) u90 90),Z2889,(R Z3967 u79 79)⟩,⟨Z718,(R u98 Z1938 98),(R (R Z3225 u125 125) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z116 65),(R Z1177 u95 95),Z2265,Z3642⟩,⟨(R Z378 u16 16),Z1404,(R Z2641 u123 123),Z3902⟩,⟨Z597,(R u34 (R u1 Z1669 1) 34),Z2948,(R Z4007 u117 117)⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z2016 39),Z3335,Z4121⟩⟩,⟨⟨(R u84 Z184 84),Z1216,(R (R u109 Z2323 109) u125 125),Z3745⟩,⟨(R u1 Z423 1),Z1447,(R u84 Z2682 84),Z3924⟩,⟨Z620,(R (R Z1793 u97 97) u103 103),Z3003,Z4032⟩,⟨(R u84 Z951 84),Z2064,Z3462,(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1285 u81 81) u90 90),(R u109 Z2365 109),Z3794⟩,⟨(R (R Z510 u66 66) u90 90),Z1500,Z2793,Z3946⟩,⟨Z679,(R u98 Z1838 98),(R u63 (R u61 Z3126 61) 63),Z4054⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u34 Z2125 34),Z3539,(R u84 (R u82 Z1011 82) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1150 u31 31),Z2205,Z3615⟩,⟨Z317,Z1381,Z2604,Z3864⟩,⟨(R Z560 u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2909 u128 128),(R Z3975 u79 79)⟩,⟨Z722,(R u98 Z1948 98),(R u127 Z3260 127),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R Z2272 u112 112),Z3683⟩,⟨Z400,(R Z1415 u20 20),(R Z2645 u123 123),(R Z3909 u112 112)⟩,⟨Z606,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z4015⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2021 39),Z3351,(R Z4135 u112 112)⟩⟩,⟨⟨(R Z189 u66 66),(R u84 Z1226 84),(R (R u109 Z2328 109) u125 125),Z3760⟩,⟨(R u65 Z441 65),(R u61 Z1466 61),(R u84 Z2692 84),(R Z3931 u112 112)⟩,⟨(R Z643 u45 45),(R u34 Z1800 34),Z3071,Z4036⟩,⟨Z961,(R Z2089 u45 45),Z3467,Z4157⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1296 18),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3817⟩,⟨Z518,Z1512,(R u127 Z2837 127),Z3953⟩,⟨(R Z692 u16 16),Z1852,(R u63 (R u61 Z3139 61) 63),(R Z4060 u117 117)⟩,⟨Z1027,(R u98 Z2145 98),Z3553,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1155 u31 31) u55 55),(R Z2219 u123 123),Z3619⟩,⟨Z332,(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3875⟩,⟨Z565,(R Z1653 u95 95),(R u61 Z2917 61),(R Z3979 u79 79)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u39 Z1965 39),Z3319,Z4097⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R u109 Z2306 109),Z3697⟩,⟨Z404,Z1427,Z2655,Z3914⟩,⟨Z612,(R u39 Z1751 39),Z2966,Z4020⟩,⟨Z935,Z2029,Z3432,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1235,Z2343,Z3764⟩,⟨(R u65 Z449 65),Z1479,(R u61 Z2709 61),Z3937⟩,⟨(R u109 Z653 109),(R u34 Z1812 34),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4044⟩,⟨(R u84 (R u82 Z997 82) 84),(R u109 Z2097 109),Z3495,(R Z4161 u117 117)⟩⟩,⟨⟨Z255,(R u18 Z1305 18),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3830⟩,⟨Z525,Z1516,Z2859,Z3958⟩,⟨Z702,(R (R (R Z1901 u97 97) u103 103) u117 117),(R u61 Z3184 61),Z4064⟩,⟨Z1063,(R u98 Z2157 98),Z3561,Z1063⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1167,Z2253,Z3635⟩,⟨(R (R Z352 u79 79) u103 103),Z1397,Z2632,(R Z3897 u79 79)⟩,⟨Z593,(R (R Z1657 u95 95) u128 128),(R u61 Z2929 61),Z3985⟩,⟨Z817,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3325,Z4116⟩⟩,⟨⟨(R u84 Z173 84),Z1202,(R u109 Z2313 109),Z3719⟩,⟨(R u1 Z414 1),(R u84 Z1437 84),Z2678,Z3918⟩,⟨Z616,Z1780,Z2990,Z4028⟩,⟨(R Z941 u20 20),(R (R Z2058 u103 103) u112 112),Z3445,Z4145⟩⟩,⟨⟨(R u1 Z212 1),Z1274,(R u109 Z2361 109),Z3787⟩,⟨Z472,(R (R Z1496 u95 95) u125 125),(R Z2723 u55 55),Z3941⟩,⟨(R Z665 u79 79),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),Z4048⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u109 Z2109 109),Z3505,Z4165⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1349,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3848⟩,⟨Z541,Z1536,(R (R Z2883 u55 55) u64 64),(R Z3963 u79 79)⟩,⟨Z714,(R u34 Z1922 34),Z3221,Z4071⟩,⟨(R u18 Z1077 18),(R u98 Z2163 98),Z3578,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1094 18),(R (R Z2196 u47 47) u59 59),Z3602⟩,⟨(R u39 Z310 39),Z1369,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z554,(R (R Z1552 u86 86) u90 90),Z2897,(R Z3970 u79 79)⟩,⟨Z719,(R u98 Z1942 98),(R (R Z3226 u125 125) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z117 65),(R Z1179 u95 95),Z2269,Z3651⟩,⟨Z380,Z1406,(R Z2642 u123 123),Z3903⟩,⟨Z598,(R u34 Z1723 34),Z2958,Z4009⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2017 39),Z3337,Z4122⟩⟩,⟨⟨Z185,Z1217,(R (R u109 Z2325 109) u125 125),Z3747⟩,⟨(R u1 Z424 1),(R u61 Z1454 61),(R u84 Z2683 84),Z3925⟩,⟨Z621,(R (R Z1794 u97 97) u103 103),(R (R Z3015 u90 90) u114 114),Z4033⟩,⟨(R u84 Z952 84),Z2067,Z3463,Z4154⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1286 u81 81) u90 90),Z2375,Z3799⟩,⟨Z512,Z1501,(R (R (R Z2801 u86 86) u114 114) u117 117),Z3947⟩,⟨Z681,(R u98 Z1839 98),(R u63 (R u61 Z3128 61) 63),(R Z4056 u112 112)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u34 Z2134 34),Z3540,(R u84 (R u82 Z1012 82) 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1151 u31 31) u55 55),Z2211,Z3616⟩,⟨(R u39 Z318 39),(R Z1388 u95 95),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨(R Z561 u79 79),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2910 u128 128),(R (R Z3976 u79 79) u117 117)⟩,⟨Z735,(R u98 Z1949 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4091⟩⟩,⟨⟨(R u65 Z127 65),Z1184,(R Z2274 u112 112),Z3684⟩,⟨Z401,(R Z1418 u20 20),(R Z2646 u123 123),Z3910⟩,⟨Z607,(R u98 Z1739 98),(R Z2963 u125 125),Z4017⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2025,Z3397,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨Z194,(R u84 Z1227 84),Z2329,Z3761⟩,⟨(R u65 Z443 65),(R u61 Z1467 61),(R u84 Z2693 84),Z3934⟩,⟨Z650,(R u34 Z1802 34),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4039⟩,⟨Z962,(R u109 Z2091 109),Z3488,(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3823⟩,⟨Z519,Z1513,(R u127 Z2841 127),Z3955⟩,⟨(R Z695 u16 16),(R u39 Z1868 39),(R u61 (R Z3149 u45 45) 61),Z4061⟩,⟨Z1038,(R u98 Z2148 98),Z3557,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1158,(R Z2221 u123 123),Z3620⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1393 u95 95) u123 123),Z2621,Z3881⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z1654 u95 95) u128 128),(R u61 Z2918 61),(R Z3980 u79 79)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3321,Z4099⟩⟩,⟨⟨Z139,Z1192,(R u109 Z2307 109),Z3703⟩,⟨Z405,(R u84 Z1428 84),Z2664,Z3915⟩,⟨Z613,(R u39 Z1763 39),Z2968,Z4023⟩,⟨Z936,Z2031,Z3434,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),Z1251,Z2344,Z3765⟩,⟨(R u65 Z450 65),Z1481,Z2710,Z3938⟩,⟨(R u109 Z654 109),(R u34 Z1815 34),Z3111,(R Z4045 u117 117)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u109 Z2102 109),Z3496,Z4162⟩⟩,⟨⟨Z275,(R u18 Z1306 18),Z2488,Z3831⟩,⟨Z529,Z1525,Z2878,Z3959⟩,⟨Z703,Z1905,(R u61 Z3187 61),Z4065⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R u98 Z2158 98),Z3572,(R (R (R Z1071 u81 81) u86 86) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1168,Z2257,Z3637⟩,⟨Z353,Z1398,Z2633,Z3898⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),(R u61 Z2931 61),Z3987⟩,⟨Z820,Z2011,Z3327,Z4118⟩⟩,⟨⟨Z174,(R u84 Z1213 84),(R u109 Z2315 109),Z3721⟩,⟨(R u1 Z417 1),(R u84 Z1438 84),Z2679,(R Z3919 u79 79)⟩,⟨Z617,Z1781,Z2992,(R Z4029 u117 117)⟩,⟨(R u84 Z948 84),(R (R Z2059 u103 103) u112 112),Z3449,Z4147⟩⟩,⟨⟨(R u1 Z213 1),Z1277,(R u109 Z2362 109),Z3789⟩,⟨(R Z483 u2 2),(R (R Z1497 u95 95) u125 125),Z2753,Z3943⟩,⟨Z671,(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),Z4049⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z2114 u97 97),Z3506,Z4166⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3849⟩,⟨Z542,Z1542,(R (R Z2884 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨Z715,(R u98 Z1932 98),Z3222,Z4073⟩,⟨(R u18 Z1081 18),Z2170,Z3579,(R u18 Z1081 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
