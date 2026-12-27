import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2577999 : Store4 := (node (node (node (node (node (lf 155655) (lf 3825639449) (lf 6241869901) (lf 3309923)) (node (lf 100066162573463) (lf 1026937276964864194) (lf 1908841) (lf 100065759117336)) (node (lf 1482925) (lf 12322848423588720590862) (lf 66528306077785) (lf 16643981347)) (node (lf 96768768655502) (lf 52232775721031) (lf 3522863) (lf 15704342629))) (node (node (lf 5033517067) (lf 1414163272302936090) (lf 6510338139) (lf 3457393)) (node (lf 50031738707987) (lf 1035941177416278210) (lf 1630362445917470762) (lf 13087506460)) (node (lf 3288670247) (lf 53331750412305) (lf 208914994659388) (lf 13087752250)) (node (lf 63225878470707) (lf 972895731106496662) (lf 3522875) (lf 63225878470707))) (node (node (lf 113811198713999) (lf 4094124061) (lf 1843421) (lf 3391869)) (node (lf 1288081172555022350) (lf 50033081294923) (lf 7315529777) (lf 13087522846)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 3482023) (lf 1876163)) (node (lf 4094107701) (lf 66526963769369) (lf 3342663) (lf 4094107701))) (node (node (lf 17044108140551) (lf 680003) (lf 1876195) (lf 100065222246416)) (node (lf 15100747921) (lf 5436448843) (lf 134156727894226) (lf 1335363)) (node (lf 12684992683) (lf 5973385299) (lf 3195173) (lf 14362124374)) (node (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3178841) (lf 1396146674501730326)))) (node (node (node (lf 1543626759) (lf 8120639513) (lf 6510321741) (lf 3424615)) (node (lf 10330573028832560988180) (lf 56630687899719) (lf 66527500755017) (lf 117657945423896)) (node (lf 56628540203047) (lf 113813078204559) (lf 1693419988130136120) (lf 136351119769646)) (node (lf 401455) (lf 52232641470487) (lf 3391797) (lf 16643981413))) (node (node (lf 17043571204103) (lf 103366643826858) (lf 6376087639) (lf 3391859)) (node (lf 120409073885339) (lf 5973286983) (lf 129758144512202) (lf 123155772080156)) (node (lf 7046897705) (lf 6510223433) (lf 2031840) (lf 123157785346106)) (node (lf 92487031301390908245950482) (lf 53332287348821) (lf 3440961) (lf 92487031301390908245950482))) (node (node (lf 1812111379) (lf 103916399665309) (lf 63229100089443) (lf 3359103)) (node (lf 10671546511) (lf 50033081278475) (lf 202317387923504) (lf 123155906297886)) (node (lf 129205167038635) (lf 102157552558725185994768402) (lf 3244303) (lf 16241942642)) (node (lf 93091568025198314593337364) (lf 123709622509781) (lf 3293515) (lf 93091568025198314593337364))) (node (node (lf 30238650327059) (lf 1728707) (lf 1892455) (lf 117657408552976)) (node (lf 352291) (lf 7315628109) (lf 2007157) (lf 14362632278)) (node (lf 15906250925) (lf 7852466261) (lf 3326245) (lf 123159932829786)) (node (lf 828762948696850582) (lf 120410684874907) (lf 3490139) (lf 828762948696850582)))) (node (node (node (lf 4764917767) (lf 136901614297241) (lf 6241755165) (lf 3342697)) (node (lf 32437673631771) (lf 56630151012359) (lf 108807751456828358694338600) (lf 128653061865496)) (node (lf 100617059377319) (lf 114363102445710) (lf 16712016089) (lf 113261912113206)) (node (lf 401449) (lf 12617996332616565440534) (lf 3506487) (lf 136354877866086))) (node (node (lf 25840603750411) (lf 102816283967642) (lf 6376054815) (lf 3252619)) (node (lf 1286173) (lf 7047159881) (lf 1941613) (lf 128653330300956)) (node (lf 15637749927) (lf 114912858316945) (lf 3227907) (lf 136351925076026)) (node (lf 133603213631667) (lf 53332287348761) (lf 3547567) (lf 133603213631667))) (node (node (lf 3422773267) (lf 175925887434800) (lf 133606435250403) (lf 3473791)) (node (lf 10671595665) (lf 99740291233316286277107722) (lf 64329148555315) (lf 133051511095326)) (node (lf 1053944579064422562) (lf 133605092925651) (lf 3490077) (lf 119860592590926)) (node (lf 16443187381) (lf 136904298930391) (lf 3490127) (lf 16443187381))) (node (node (lf 47830836371463) (lf 1646787) (lf 1612345848116068390) (lf 126453501706256)) (node (lf 1400995) (lf 15906611405) (lf 8121131093) (lf 15033720928)) (node (lf 1360113478899417126) (lf 16443416787) (lf 3424553) (lf 133055537627226)) (node (lf 100617260679318) (lf 990912328639266970) (lf 3375457) (lf 100617260679318)))) (node (node (node (lf 2885804043) (lf 33539064487963) (lf 123709890977949) (lf 3457387)) (node (lf 50029859659795) (lf 127007486189767) (lf 1117020815994978472) (lf 10469269532)) (node (lf 819750800968704162) (lf 5436465229) (lf 7852630077) (lf 12214640694)) (node (lf 1466419) (lf 118211661586583) (lf 3359035) (lf 1466419))) (node (node (lf 43433863667727) (lf 4094124061) (lf 53332555800657) (lf 3539321)) (node (lf 1302559) (lf 13490512009) (lf 892973) (lf 10940039198)) (node (lf 1400875) (lf 1008921229187940496) (lf 3326211) (lf 14630469699)) (node (lf 1482805) (lf 53332287332377) (lf 3293509) (lf 1482805))) (node (node (lf 117108525703317) (lf 175925887434800) (lf 827491) (lf 85771570872336)) (node (lf 15100797073) (lf 129207314800843) (lf 1666395641519816754) (lf 12215148598)) (node (lf 4094042157) (lf 1089988771796639938) (lf 3473695) (lf 128656685744206)) (node (lf 31339772796951) (lf 136903762026649) (lf 3342675) (lf 31339772796951))) (node (node (lf 100615985504407) (lf 1745097) (lf 127558852821158) (lf 85772107743256)) (node (lf 1384611) (lf 44535523106831) (lf 136905641320629) (lf 15436374118)) (node (lf 97318524477583) (lf 9003002018649834406036) (lf 3359023) (lf 128657893703776)) (node (lf 3825655833) (lf 53332555817037) (lf 3490145) (lf 3825655833))))) (node (node (node (node (lf 9518817198302440800262) (lf 8120639541) (lf 6241869853) (lf 3342691)) (node (lf 117659959230615) (lf 1630279) (lf 8121032807) (lf 102264782405656)) (node (lf 1026919682631073954) (lf 12322848423038629232654) (lf 66527500640313) (lf 16644333688)) (node (lf 96218677297294) (lf 52232775720983) (lf 3162419) (lf 15705350250))) (node (node (lf 94568470151309) (lf 1414162721943142426) (lf 6510338135) (lf 3482023)) (node (lf 85232590957988797898440714) (lf 1035945575462789314) (lf 1630362445917274154) (lf 113260167282716)) (node (lf 3825541159) (lf 5436465169) (lf 208914457788476) (lf 113262180548666)) (node (lf 63225610002451) (lf 118761685827734) (lf 3350935) (lf 63225610002451))) (node (node (lf 113811198828687) (lf 499765) (lf 1843417) (lf 3416479)) (node (lf 10551960965571011592206) (lf 58829174317131) (lf 7047094321) (lf 113260301500446)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 3514795) (lf 15436636262)) (node (lf 7852204085) (lf 66526426767385) (lf 3162443) (lf 7852204085))) (node (node (lf 30238650343447) (lf 811075) (lf 1908965) (lf 102264245534736)) (node (lf 123155906789520) (lf 6241755211) (lf 134156727894194) (lf 1597603)) (node (lf 11611234445) (lf 6241820755) (lf 3227941) (lf 126458199326806)) (node (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3211609) (lf 1396146124410372118)))) (node (node (node (lf 2617368583) (lf 94300641405253634983526424) (lf 53332555702301) (lf 3457383)) (node (lf 10330573028832560988168) (lf 56629748359175) (lf 66527500754985) (lf 119856968712216)) (node (lf 56628540137479) (lf 114363102478534) (lf 1693419987324829752) (lf 102266795671606)) (node (lf 3288719377) (lf 12617996333166656897094) (lf 3359031) (lf 16644874360))) (node (node (lf 25840603766799) (lf 103366643826842) (lf 6376087631) (lf 3424627)) (node (lf 120409073901723) (lf 7047028807) (lf 129758144512170) (lf 10469810204)) (node (lf 89464347826477860678582280) (lf 5436416017) (lf 3162371) (lf 12483076154)) (node (lf 92487031319405306755432466) (lf 66526426882133) (lf 3473729) (lf 92487031319405306755432466))) (node (node (lf 1812127763) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 87421577519247) (lf 58829979607051) (lf 202317119488048) (lf 10604027934)) (node (lf 129205167055019) (lf 102158438002440724053245970) (lf 3211543) (lf 16643981379)) (node (lf 12416622771) (lf 136903762043093) (lf 3342667) (lf 12416622771))) (node (node (lf 47830836371475) (lf 1859779) (lf 57731273482279) (lf 119856431841296)) (node (lf 417827) (lf 14027432139) (lf 8121131123) (lf 14630469667)) (node (lf 1433647) (lf 7852499029) (lf 3162407) (lf 14630559834)) (node (lf 101167352135846) (lf 120960977617098) (lf 3342685) (lf 101167352135846)))) (node (node (node (lf 4765048839) (lf 1116994424628740264) (lf 105180088500219139439820828) (lf 3359083)) (node (lf 50029859676187) (lf 98530627489893313900199942) (lf 136904835915977) (lf 133051108442136)) (node (lf 127005338443943) (lf 113813011087502) (lf 16712016057) (lf 117659958689846)) (node (lf 401425) (lf 119311441748167) (lf 3522871) (lf 133056611369066))) (node (node (lf 43432789794827) (lf 1548349) (lf 6375989279) (lf 3375481)) (node (lf 10478164998020038606868) (lf 14027399367) (lf 893035) (lf 133051376877596)) (node (lf 12416589993) (lf 123709085573321) (lf 3260675) (lf 13825065027)) (node (lf 837769598330101922) (lf 66526426882121) (lf 3178821) (lf 837769598330101922))) (node (node (lf 5570256915) (lf 21475328056) (lf 8634112179769926238370) (lf 3506559)) (node (lf 15100797085) (lf 120410416455883) (lf 64329148424243) (lf 136350046027806)) (node (lf 3288703019) (lf 133605361361107) (lf 3359007) (lf 123159127523406)) (node (lf 16443220149) (lf 123709622509721) (lf 3539279) (lf 16443220149))) (node (node (lf 47832447049751) (lf 1679555) (lf 1612345298024710182) (lf 128652524994576)) (node (lf 1466531) (lf 8707854109071898132620) (lf 8121131061) (lf 1335397)) (node (lf 1360113478899417102) (lf 14832836821) (lf 3162411) (lf 136354072559706)) (node (lf 1515577) (lf 120410617757850) (lf 3408225) (lf 1515577)))) (node (node (node (lf 5033287691) (lf 33539064422427) (lf 121510733455517) (lf 3285391)) (node (lf 32437673615371) (lf 127008023060679) (lf 1925227) (lf 10940022812)) (node (lf 1035923583082487970) (lf 53331750412361) (lf 7315628093) (lf 126456051843126)) (node (lf 32439284441139) (lf 118761685926086) (lf 3391803) (lf 32439284441139))) (node (node (lf 81605370723237347941498886) (lf 499771) (lf 1585320401457348696) (lf 3187075)) (node (lf 17044242358287) (lf 14564335817) (lf 130307833233580) (lf 100066161770526)) (node (lf 58827831877675) (lf 1728595) (lf 3350935) (lf 14631329882)) (node (lf 3825639475) (lf 66526426865689) (lf 3342661) (lf 3825639475))) (node (node (lf 116560313417877) (lf 1597507) (lf 860261) (lf 86871082516496)) (node (lf 10537345169) (lf 981897982156300482) (lf 1666395641519685682) (lf 12482723875)) (node (lf 7315267629) (lf 1089990970819895490) (lf 3490079) (lf 133054732320846)) (node (lf 31339772698647) (lf 1794139) (lf 3408215) (lf 31339772698647))) (node (node (lf 118208171548823) (lf 1876169) (lf 1044962122311188646) (lf 86871619387416)) (node (lf 1417379) (lf 43435743043599) (lf 1103514964915290292) (lf 15704342563)) (node (lf 96218744414351) (lf 1761367) (lf 3408175) (lf 136354475212896)) (node (lf 8120639543) (lf 6510321755) (lf 3514795) (lf 8120639543))))) (node (node (node (node (lf 1589410) (lf 3825541145) (lf 6510321749) (lf 3359079)) (node (lf 117659959279767) (lf 47834058006599) (lf 7047274569) (lf 13087473688)) (node (lf 1368103) (lf 114912858300615) (lf 1693419988130267224) (lf 100067235512366)) (node (lf 1450033) (lf 48934106488855) (lf 3277107) (lf 16241279077))) (node (node (lf 1171471) (lf 103916399648923) (lf 6510338127) (lf 3539313)) (node (lf 102815008792731) (lf 1646665) (lf 1630361895557480490) (lf 117658213859356)) (node (lf 3825606697) (lf 6510223437) (lf 3129438) (lf 117660227125306)) (node (lf 63225878437907) (lf 118211594469526) (lf 3375425) (lf 63225878437907))) (node (node (lf 113260302041231) (lf 499757) (lf 1843409) (lf 3441021)) (node (lf 10671579287) (lf 58829979623499) (lf 202317388120144) (lf 117658348077086)) (node (lf 102816082665643) (lf 50033618214931) (lf 3547567) (lf 15704342595)) (node (lf 4094074901) (lf 103972048106303450790821912) (lf 3195211) (lf 4094074901))) (node (node (lf 47830836387863) (lf 1630403) (lf 1941733) (lf 13087408144)) (node (lf 1335331) (lf 6241787981) (lf 134156727763122) (lf 13825064995)) (node (lf 15906218155) (lf 7852433491) (lf 3260709) (lf 128657222615126)) (node (lf 101717107957911) (lf 12765570287955624935450) (lf 3359067) (lf 101717107957911)))) (node (node (node (lf 4764852231) (lf 136901614297269) (lf 6510321693) (lf 3539303)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 8121032777) (lf 123155503644696)) (node (lf 88859811084653856798556166) (lf 936862535504150670) (lf 16712114393) (lf 12214362166)) (node (lf 401453) (lf 12617996333166656897046) (lf 3408183) (lf 128658296356966))) (node (node (lf 43432789811215) (lf 103366643761306) (lf 6376087583) (lf 3309941)) (node (lf 102265185861787) (lf 5973352521) (lf 129758144315562) (lf 15369207836)) (node (lf 11879653543) (lf 6510223377) (lf 3187075) (lf 126456320278586)) (node (lf 102816619602099) (lf 53332287348809) (lf 3506497) (lf 102816619602099))) (node (node (lf 3422740499) (lf 103915929829532) (lf 106994141352965631956762658) (lf 3408255)) (node (lf 87421510402190) (lf 99739700883462732043010058) (lf 1990771) (lf 126454441230366)) (node (lf 837765199746654370) (lf 102158438020455122562727954) (lf 3490073) (lf 16644595832)) (node (lf 12685058227) (lf 119311441764505) (lf 3359055) (lf 12685058227))) (node (node (lf 47832446984211) (lf 630857) (lf 1612345848116297798) (lf 123154966773776)) (node (lf 811043) (lf 14832738507) (lf 7852679253) (lf 14631067738)) (node (lf 26941189349391) (lf 14564368595) (lf 3211559) (lf 126458467762266)) (node (lf 101167352135830) (lf 120960977617050) (lf 3211615) (lf 101167352135830)))) (node (node (node (lf 22541666230281) (lf 1116994424494424216) (lf 123709890978005) (lf 3391851)) (node (lf 50031738724379) (lf 98531217785703672605851654) (lf 136904835915945) (lf 136349643374616)) (node (lf 127005875314855) (lf 1712209) (lf 1121530463204868280) (lf 119858981978166)) (node (lf 97318524526737) (lf 119311441748119) (lf 3211577) (lf 136355146301546))) (node (node (lf 25840603750407) (lf 4094124085) (lf 105784551419033653416149022) (lf 3424633)) (node (lf 103914386186381) (lf 14564270279) (lf 7315742765) (lf 136349911810076)) (node (lf 15637815465) (lf 114912858284177) (lf 3285391) (lf 13826023502)) (node (lf 1089971177462849698) (lf 66526426882073) (lf 3195205) (lf 1089971177462849698))) (node (node (lf 5570453523) (lf 21475328048) (lf 8929260084949279064226) (lf 3539327)) (node (lf 10671562897) (lf 129206509478091) (lf 63228563054643) (lf 11678277678)) (node (lf 4094009387) (lf 133605361377491) (lf 3408159) (lf 13825253454)) (node (lf 1499191) (lf 119311441666201) (lf 3162451) (lf 1499191))) (node (node (lf 47832446984199) (lf 1745091) (lf 128108608413863) (lf 133050571571216)) (node (lf 1859747) (lf 1695823) (lf 112434528969722038816768052) (lf 1876131)) (node (lf 1360113478899384334) (lf 16443449557) (lf 3244331) (lf 15033213024)) (node (lf 3825655861) (lf 1810525) (lf 3440993) (lf 3825655861)))) (node (node (node (lf 2885902347) (lf 1414163272303001642) (lf 121510733389981) (lf 3375473)) (node (lf 50029859659787) (lf 127008023109831) (lf 58830516477995) (lf 100066027552796)) (node (lf 1035927981128999074) (lf 5436465225) (lf 208914994790492) (lf 128655075131446)) (node (lf 63225610018867) (lf 972895731106496662) (lf 3473723) (lf 63225610018867))) (node (node (lf 96217938927759) (lf 4094124085) (lf 1585320401457348688) (lf 3219847)) (node (lf 1288081172555055126) (lf 15638143177) (lf 130307430383788) (lf 102265185058846)) (node (lf 58827831894059) (lf 50033618231379) (lf 3416479) (lf 15033983072)) (node (lf 4094074931) (lf 66526963769417) (lf 3162439) (lf 4094074931))) (node (node (lf 1237015) (lf 581699) (lf 893029) (lf 9663963152)) (node (lf 15100780697) (lf 1053955576194228418) (lf 1666395090623021106) (lf 12483584058)) (node (lf 7315365933) (lf 1089990970954113218) (lf 3522847) (lf 136353267253326)) (node (lf 1396146674501828646) (lf 51133398278219) (lf 3424599) (lf 1396146674501828646))) (node (node (lf 118209782161559) (lf 1745101) (lf 127558852591782) (lf 10200834072)) (node (lf 1482915) (lf 12322848423588720623686) (lf 1117027413064843444) (lf 15704809578)) (node (lf 96768768688294) (lf 52232775721043) (lf 3457327) (lf 15435874405)) (node (lf 66524279136297) (lf 53332555816989) (lf 3539297) (lf 66524279136297))))) (node (node (node (node (lf 1006706695) (lf 8120639529) (lf 53332555767837) (lf 3408231)) (node (lf 1253401) (lf 56630151028807) (lf 7047274537) (lf 113259898847256)) (node (lf 56628540153895) (lf 114912858267791) (lf 1693419988130267192) (lf 13087653934)) (node (lf 3288719377) (lf 52232641470535) (lf 3309875) (lf 16242221170))) (node (node (lf 17043571204107) (lf 102816351084699) (lf 6510338079) (lf 3359091)) (node (lf 120407194837147) (lf 5436416071) (lf 129207851638955) (lf 119857237147676)) (node (lf 3288670217) (lf 5436448785) (lf 2040033) (lf 119859250413626)) (node (lf 92484965266054652776169490) (lf 1777753) (lf 3408193) (lf 92484965266054652776169490))) (node (node (lf 1543675923) (lf 499741) (lf 1859683) (lf 3539325)) (node (lf 10671579279) (lf 58829979639883) (lf 202317388120112) (lf 119857371365406)) (node (lf 129204361732267) (lf 63227757748243) (lf 3383707) (lf 15705071722)) (node (lf 7852236853) (lf 103972048137830297449857048) (lf 3244363) (lf 7852236853))) (node (node (lf 47832447000599) (lf 1663171) (lf 2007269) (lf 113259361976336)) (node (lf 319523) (lf 7315529805) (lf 133605831098546) (lf 13825761358)) (node (lf 12685025453) (lf 6241853525) (lf 3309861) (lf 136353804124246)) (node (lf 100617327796375) (lf 12765570287405265141786) (lf 3391835) (lf 100617327796375)))) (node (node (node (lf 2617434119) (lf 136901614297257) (lf 6241820701) (lf 3211625)) (node (lf 1269787) (lf 47834057990151) (lf 8121032745) (lf 126454038577176)) (node (lf 88859811120682653817520134) (lf 114363102478478) (lf 16712114361) (lf 13087719478)) (node (lf 3288670225) (lf 12617996333166656798742) (lf 3424567) (lf 133056342933606))) (node (node (lf 43433863553039) (lf 846779546229620890) (lf 6376054863) (lf 3342709)) (node (lf 119857371906203) (lf 7047094345) (lf 129207784521898) (lf 126454307012636)) (node (lf 12416524455) (lf 123709085573325) (lf 3195139) (lf 128655343566906)) (node (lf 133603213615283) (lf 66526963769431) (lf 3522881) (lf 133603213615283))) (node (node (lf 5570224147) (lf 4094107697) (lf 106994141370980030466244642) (lf 3441023)) (node (lf 10671595673) (lf 99740291179273090748661770) (lf 64329148555347) (lf 128653464518686)) (node (lf 1053944578930204834) (lf 120410953392339) (lf 3244315) (lf 117661569302606)) (node (lf 16443154611) (lf 123709622509769) (lf 3457359) (lf 16443154611))) (node (node (lf 30238650327047) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 9664503824)) (node (lf 1368227) (lf 15906480331) (lf 7852679221) (lf 15033172003)) (node (lf 26941189316623) (lf 14832804051) (lf 3309863) (lf 128657491050586)) (node (lf 101167352037526) (lf 120960977551514) (lf 3318163) (lf 101167352037526)))) (node (node (node (lf 1812062219) (lf 1531963) (lf 123709890977997) (lf 3441003)) (node (lf 32437673615379) (lf 118211393167559) (lf 1049465172316979368) (lf 86871887822876)) (node (lf 127005875364007) (lf 53331750412365) (lf 7852630109) (lf 123157516910646)) (node (lf 97318524493969) (lf 119311441649815) (lf 3326265) (lf 136355683172466))) (node (node (lf 43432789794823) (lf 4094124077) (lf 1843297) (lf 3449251)) (node (lf 121508719730843) (lf 15638012103) (lf 893005) (lf 10603487262)) (node (lf 15637881001) (lf 123709085573265) (lf 3293443) (lf 14362894422)) (node (lf 1089973376486105250) (lf 66526963769429) (lf 3227973) (lf 1089973376486105250))) (node (node (lf 29139004497941) (lf 21475295280) (lf 8929278099347788546210) (lf 83572547584016)) (node (lf 15100797081) (lf 129207314784459) (lf 1666395641519816786) (lf 12214255651)) (node (lf 7315234859) (lf 981902380739748034) (lf 3440927) (lf 126457662455886)) (node (lf 31339772796967) (lf 136903762043033) (lf 3195219) (lf 31339772796967))) (node (node (lf 84023517546404981246148614) (lf 1679561) (lf 127558852821190) (lf 136349106503696)) (node (lf 10773348927599370633250) (lf 44535523139599) (lf 136905641320661) (lf 15435874339)) (node (lf 1360112928808026126) (lf 16443482325) (lf 3309867) (lf 126458870415456)) (node (lf 3825655849) (lf 53332555817045) (lf 3473761) (lf 3825655849)))) (node (node (node (lf 5033385995) (lf 1414163272303001626) (lf 1008927826794610844) (lf 3441009)) (node (lf 50031738740763) (lf 963883583378350274) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 1384489) (lf 6510223439) (lf 208914994790460) (lf 136351656640566)) (node (lf 32439284424723) (lf 118761685926038) (lf 3506491) (lf 32439284424723))) (node (node (lf 113810124972175) (lf 4094124077) (lf 1585320401457315920) (lf 3375485)) (node (lf 1288081172555055118) (lf 1663051) (lf 7315726385) (lf 10603749406)) (node (lf 58827831861259) (lf 63227757764691) (lf 3449251) (lf 1597541)) (node (lf 7852171315) (lf 53332287234073) (lf 3211591) (lf 7852171315))) (node (node (lf 17044108140563) (lf 614467) (lf 958565) (lf 10939924496)) (node (lf 15100780689) (lf 1053962173263995074) (lf 133605898215603) (lf 1597475)) (node (lf 11879686315) (lf 1744981) (lf 3178789) (lf 119861129461846)) (node (lf 1396146674501828630) (lf 51133398212635) (lf 3490135) (lf 1396146674501828630))) (node (node (lf 118209782210711) (lf 1876173) (lf 127008761233574) (lf 10939990040)) (node (lf 1482921) (lf 12322848423588720623630) (lf 2039929) (lf 16241680498)) (node (lf 96768768688270) (lf 48934106587159) (lf 3506479) (lf 15436914790)) (node (lf 66524279136281) (lf 6241869909) (lf 3162467) (lf 66524279136281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbf23ccc3550735 0x11ba3cdc31f084a 0xa023cec0e701da 0xacc187479f8576) (w 0x192c30247a18626 0x154e32585528c0b 0x27c05e47a38b4a 0x1e9e2a285ae8f4b)) (q (w 0x150c2d647a984ae 0x18d23d5c55b04ae 0x1ebe2d487ad8c6e 0x18dc30f47b18a0e) (w 0x64c12b461f8c6a 0x1ed604f87288f67 0xa023dbc45108ed 0x192c2bc43d587aa))) (q (q (w 0x18d431b85f48af3 0x18d6213843e8beb 0x1cb23dcc4830a09 0x17c23ddc76d013e) (w 0x194c29247bd8aa6 0x1f062ad85430f7f 0x192429247c38182 0x1f1e31987c58a8e)) (q (w 0x19223e4c64b0c65 0x1f2e29285f10c96 0x181431947cd887e 0x1f3e24187b908da) (w 0x159a3e8c64b0b31 0x9bc07b85b90bde 0x1f563e385088fa7 0x11cc305c5410c15)))) (q (q (q (w 0x4be09781ec8faf 0x162a3e3c7c70f71 0xb641f547c98f92 0x99c13584a88fb3) (w 0x1f760f981ec8fb7 0xfaa3efc1310931 0xbac3cf47e186aa 0xa023f1c3110f3f)) (q (w 0x1572198c331066a 0x52c0c143358a8a 0x1f962bc861c8abb 0x95a3f3c1b10451) (w 0x8e435347e98312 0xcb421f47eb84a6 0x1fbe04f80be8fdb 0x132a3f1c7e30625))) (q (q (w 0x95c21f87f18a06 0x1fce2d285f10c3a 0x160a3fac0f30009 0x6a42af85838c76) (w 0x1fc06647f781ee 0x1fee0fd81dc8ff3 0x13f23fec23b04a1 0xaec1d141d183a2)) (q (w 0x187c26342bb8566 0x1f442d247ff8a16 0x200e08b84789003 0x1ba639b86e90009) (w 0x1b6638786d90009 0x16b42fcc5fb0bf1 0x188c2e74805887a 0x17462fd85d08b9f))))) (q (q (q (q (w 0x14fc2c7457f8afe 0x163e3de843c8a7f 0x1ef632086430b4d 0x10a4363480784aa) (w 0x179632585e49013 0x12405c6430b35 0x12406c7210dba 0x2a4376c73b0dda)) (q (w 0x1cf4002480f901a 0xa7418548118de2 0x193e32785249027 0x1d7a1eac3cd07a9) (w 0x15f240ac42b085e 0x108c37448178a82 0x7cc0f048199022 0x207619782809037))) (q (q (w 0x207e36184310e9d 0x207c219842f0d89 0x1bd637a8004903f 0x9a41f548218502) (w 0x192c2c5482384ce 0x209e3d78508904b 0x784412c8250b49 0x20ae0cc821e9053)) (q (w 0x156c0f085430b21 0x177631b85dc905b 0x14fc2ab482f8aae 0x132c2a286249063) (w 0x1f142d245af8b5e 0x1942419c2550c4b 0x5d4292857d0c46 0x16062a285808afb)))) (q (q (q (w 0x45c0f8483582ea 0x1c4c1d7871e906f 0x190c32048398e2e 0x150e2a1855a9077) (w 0x16942a38599043d 0x1dea41ec2550b33 0x158241fc71703f6 0x165607b85950c7a)) (q (w 0x1612420c04302fd 0x14d62b281ab0a6a 0x15a22b2c5b304dd 0x10f229dc0f70a76) (w 0x108437645698f96 0x3cc0f848439022 0x2ac376484581de 0x99413483a4908f))) (q (q (w 0x212e02180cc9093 0x17c42e6c64b0b99 0x179e32185e6909b 0x135423945db8bb6) (w 0x15662e78558909f 0x1b12428c2650545 0x10b43af48099012 0x1cda404c8090862)) (q (w 0x60a429c6c10862 0x91c4194855822e 0x994135847e90af 0x216e241847090b3) (w 0x217636984310ecd 0x16563c485950415 0x1b5636a87070009 0x1c1e42488450009)))))) (q (q (q (q (q (w 0x1b9e39a86e70009 0x1b44422c4490d9d 0x2186224877890bf 0x1bc637884270d71) (w 0x218e230846709c1 0x194a08dc0ef0235 0x156e2ad86538bf6 0x1da2432c5410c41)) (q (w 0xce2433c6a90806 0x184a434c27904fa 0x21ae31986138c96 0x21b615f833b07e5) (w 0x189a315c6370c55 0x21c62d2886f8c96 0xe7613282690739 0x1484439c7bd04a5))) (q (q (w 0x21de437861c90eb 0x94a43cc5a504a5 0x18ec29545998b32 0x3dc001855f10f7) (w 0x21fe240850690fb 0x18a2440c4eb0da5 0xe0c0ef48838c86 0x14f4319858d0a12)) (q (w 0xe0e31386290a8e 0xdf40ef87c90a11 0xe0e1c184db0712 0xe2631486430c0d) (w 0xa0f4c19903d1 0x2142295c52d0a56 0x13ac26d42b38566 0xc4c159830e8a5b)))) (q (q (q (w 0x162c2a388788567 0x57c0a7453d83c2 0x7e40fd8694829f 0x1cc409e87088a8f) (w 0x5de08481768b17 0x14822a2c5450b41 0x174066458d89d6 0x181e08484728b43)) (q (w 0x115607a846108a9 0x6841c1c4eb0705 0x18a60fd82568c4f 0x16aa34ac4830a15) (w 0x1d322a0c6210a82 0x109c360470983f6 0x1bc637880051022 0x1f26129882503bd))) (q (q (w 0x5fa30cc6230c31 0x5fa0b0c16102ce 0x68410f4879825a 0x18563218614910b) (w 0x221e40884250dcd 0x872444c4490949 0x1f940b9488b8a8a 0x223605582308fcb)) (q (w 0x223e133826907e5 0x16cc2eac63b0ba9 0x170e31d85c29123 0x1b72449c0430da9) (w 0x1b7600280f10462 0x148a44ac10503c1 0xd541f948978966 0x226e25984c89133))))) (q (q (q (q (w 0x46a304c6370c11 0xa74189411b825e 0x227620b83ee825f 0xfaa44fc4170501) (w 0xdcc14048a1882e 0xbb617683ec9147 0x22961e483cf0501 0x18e2453c415113d)) (q (w 0xed42844639906a 0xc141cd483589d6 0x22a630c84a2860b 0xc4a199c3331039) (w 0x207613283f30196 0x22ae19b803f0619 0x1a52456c0430625 0x46231cc1090c72))) (q (q (w 0x1d0c42c84770262 0x1a143a681ff0c72 0x1ec1d383d10e1e 0x1b8c424839b00fe) (w 0x9436a826b04ca 0x22b436a818b0626 0x10a439b88ab0cca 0x1ba231cc2650e76)) (q (w 0x7c2455c6ed0852 0x19fc00248af8236 0x9a431c467f8d0a 0x21ec2d9463984ce) (w 0x21f22d9c26f0006 0x1dca0cfc19b033e 0x1243dc75d0856 0x10ac38840f981f2)))) (q (q (q (w 0x10ac34548b18e2a 0x6c40f848b38d0e 0x1d44214874e916b 0x10bc3744815902a) (w 0x6c411848b78dce 0x1d6421787649173 0x19a421786669177 0x9a440e86388cd3)) (q (w 0x100c291463984ce 0x1184229481d8966 0x22f61aa839e88a7 0xd4c1f6837709c1) (w 0x1c14015866086ef 0x14d629a80f6917f 0x2f2176c2ed07e5 0x139a460c43100ca))) (q (q (w 0x13ac3ea48c38362 0x1f2e3e5843a8fab 0xf84462c5e70c99 0x10841fd88c78a4a) (w 0xb0416485b29193 0xb2612382528583 0x127a413c82704a5 0xcf42d948cb8966)) (q (w 0x24c1f2433d868a 0x24405e48cd858e 0xa041a782da919f 0xa741d248d184ce) (w 0x21e643c818291a7 0x156e292855b017d 0xb3c29c85a30b95 0x6c427148d58006))))))) (q (q (q (q (q (q (w 0x121419484c491af 0x1f063e080bc91b3 0x1312418c83103bd 0xc6c21f48db863e) (w 0x237e18f843e91bb 0x1494324864b0be2 0x192e04f87c08c93 0x194e29286530bbd)) (q (w 0x1f2a470c64d0a49 0x190c32648e387f6 0x1474320c5250c82 0x16ee2dd826e8c9b) (w 0x148a471c42111c5 0x194429247bd8f7a 0x302311c6230ca3 0x188c31048e580e6))) (q (q (w 0x15a2311c4c50c43 0x239e215831f07f6 0x19522efc5fb0bbd 0x23a629282230a8a) (w 0x1312475c64311c1 0xb2230fc7b90c3e 0x164a476c5fd0f4e 0x77c32a85938b62)) (q (w 0xa841cd45b18a4a 0x23c618f843c91df 0xc2a479c3a70735 0x1cc05e42a38546) (w 0x23de241846c91eb 0x9ba47cc11508f1 0xc7c2b445b78b6e 0x11dc3ef847e91f7)))) (q (q (q (w 0x166e475859a8fbf 0x8ec10e48eb8442 0x23fe04f822291fb 0x22821d0c2830741) (w 0x4c424b48a185ae 0x240604f83e4892f 0x13f22dcc5b904dd 0x240e27084e7039e)) (q (w 0x9ba2fac5f50a09 0x17ec2f448919122 0x241603981de8bd3 0x87a02cc05906f1) (w 0xfc19c43798b36 0xce6476843a807f 0xf8a2cdc3f50ad1 0xbf2462c525118a))) (q (q (w 0xa343cd48ed851a 0x241e14e839a8f37 0x1152484c02d017d 0x3d4229445584d6) (w 0x6de07981b688a7 0xd5a08cc0ef0231 0x119c27d435784d2 0x115e07a845689f7)) (q (w 0x6d214fc265053d 0x9a41ad41b581e6 0x536078814c86b7 0xd6216dc26705b5) (w 0x9a41ae435984d2 0x476077811c86bb 0x6ca150c2650541 0x119c0e840f381e6))))) (q (q (q (q (w 0x74623384fc8367 0xb7a0a8c0f102a1 0x99c16e42df84ce 0x13f6133879e85bb) (w 0x12f224cc4630931 0x119425d44bd88ca 0x53e078814e88cb 0xb420a1c0e90285)) (q (w 0x97c16742d184be 0xb3612f82cc859f 0x13d2248c45b0921 0x3ac0d544bb88be) (w 0x6a607581a88357 0xd320d3c0eb034d 0x9841a4434d84c2 0xd2e130834a8693))) (q (q (w 0x43a0a0c0e90281 0x39c086410f81ce 0xa5612e8294821b 0x1132149c25d0525) (w 0x3b4225444d81da 0x113e076844e8897 0x1fba27ac42d0f49 0x3ac3fb479f884e)) (q (w 0x165638085948f4b 0xb023fbc25f11a9 0x98419e42c184be 0x14de29b8002867b) (w 0xa29cc5390005 0x14c4001452f8a5e 0xe29980028a63 0x3da299c55f01ed)))) (q (q (q (w 0x158c07b455f8ac2 0x3de2b380f68ac3 0x722095c5710255 0x16d413741c98b12) (w 0x10d62f6843484df 0x722292c6550a49 0x18dc09541c98c86 0x15362fd854c8257)) (q (w 0x17fa2a8c5fb0aa1 0x18ec2de45638c76 0x15ae31d856a8acf 0x17122b8c63b0ae5) (w 0x18f42eb45738c7a 0x14be31e852e8b13 0x9ba2afc63d0abd 0x18c4298426f8c7a))) (q (q (w 0x158631885608a63 0xa2dac6310b6d 0x17bc2e440038c36 0x14de2f785368b6f) (w 0x165a2dcc5ef0b71 0x168c29c45978b46 0x3be07780048a73 0x1207ec0fd0009)) (q (w 0x39400240f581ea 0x3c6078800481cb 0x1207dc0fb0009 0x1bcc00245a38dc2) (w 0x171635c80048b7b 0x122e4c6f90009 0x1a6c00245d78dfe 0x17be38180048bdb)))))) (q (q (q (q (q (w 0x122fdc6fd0009 0x1b8c08140058cbe 0x1136131844c8207 0x113a225c2630895) (w 0x1164226426384c6 0x112e22c844a889b 0x1bd2131c45904c5 0x9ac229444f8e82)) (q (w 0x115e230845688a7 0x39207ac26b01e9 0x96c2d140e58dbe 0x168e39f85bc84b7) (w 0x1712081c7410205 0x1d0c2e445bd8d82 0x17263a485d68b8b 0x17ba2ebc6a10bd9))) (q (q (w 0x1d1c2fd45ed8e9a 0x1633280048bdf 0x16e22fdc43111e9 0xc3a2ffc3b30756) (w 0xa0c185461b9126 0xe4405d83028c63 0x179c2ee85cf07ce 0x18de470864f0ca2)) (q (w 0x141a31dc2c711d9 0x18cc263851f049e 0x23843e288651076 0x8e4129463d8ca2) (w 0x195616388c68c87 0x132232fc2ad0fa5 0x14dc2c346218c42 0xa8e16982a28b0f)))) (q (q (q (w 0x1a6e271837109cd 0x15661818559017d 0x14ea35cc2df0615 0xa142d946e1848a) (w 0x150412a46e3851e 0x219426446f38476 0x1be631282568deb 0x1bf612b87af0a15)) (q (w 0x139237fc5390bb1 0x4ec3e947038676 0x1d060cc87dc8e7f 0xb32310c4b30c41) (w 0x1ebe24f84a10042 0x9623eec62504a5 0x12f212cc6470f4e 0x12a425788c782ca))) (q (q (w 0x156e016855a91ab 0x11243dc886b1195 0x12dc3e9486b89d6 0x12cc26248ed8972) (w 0x14e42e0829491eb 0x235616c88d48b83 0x20ca485c33b073d 0x16bc12b490d8476)) (q (w 0x91c403881c921f 0x16be2d78254900f 0x147240ec8910695 0xd6c1cd48918966) (w 0x244e22384d89223 0xe8a48ac29b08ed 0x1144481491780f6 0x246e22884a89233))))) (q (q (q (q (w 0xbf248ec07d0745 0x14e248fc2e505c6 0xc0417e801b0012 0x244e0cc89129243) (w 0x136426b80550691 0xb42491c86f00ab 0x249618082fd0036 0x127a493c2830745)) (q (w 0x1842494c2e905c6 0xadc23c46118a76 0x74c0e8492b88fe 0x8b40e681b483a7) (w 0x163c05e492d8462 0x1ec63d882528b1f 0xe2a497c5a504ad 0x52425e4931851a))) (q (q (w 0x24420a4c4af0952 0x242a488c2790536 0xb741f7490b80ba 0x24d60d881ea9267) (w 0x24de20e841b0501 0x12a425782f1118d 0x15842ba814285e3 0x24942e185648ac3)) (q (w 0x7bc0e581b68aeb 0xdb427e48c783e2 0xd1c035839089fb 0x124e24989149273) (w 0x94a1acc35907d5 0x11d40f749158476 0x8ec12a493b8746 0x6d60da8228927b)))) (q (q (q (w 0xcc01b85390b95 0xa3449c8301124a 0x14cc2b88140927f 0x193c31584d69283) (w 0x1bce37984ca9287 0x24c24a2c6131195 0x2f2329c6530686 0xc7c47a493180c6)) (q (w 0x13e40d784e4928f 0x2526121825289cb 0xd62318c2bf0c61 0xbc646a82f104fa) (w 0x5321acc29d08ed 0x170c167494b82ca 0x7cc28a494d8aca 0xb64178494f89d2))) (q (q (w 0x24de49b83ee85e3 0xe341c580110529 0xa5613785be8023 0x16fe0c681910a75) (w 0x122e245810708dd 0x12ea4a8c2bf061d 0xda4316c5b90c5a 0x254e291851d038e)) (q (w 0x13d23d4c7a90bf9 0xa5c35c495580e6 0x25662c281a692af 0x1f224adc19909c5) (w 0xdb41ad495d8342 0x11dc15e87de86b7 0x17d62fa843e92bf 0x10fc28584c304ad)))))))) (q (q (q (q (q (q (q (w 0x1f142fc87ad0b4a 0xe324b0c7bf0c9e 0xf5448b49638686 0x25961a1838a922f) (w 0x8aa4b3c4eb104d 0x13c447649698fea 0x2541f1496b89e6 0x25be18f871092db)) (q (w 0x20ca4b8c3d30745 0x103419c49738472 0x25d6104871e8673 0x10f24bbc14b0461) (w 0x201449e497987f6 0x1144257480587f6 0x25f61f4831292f7 0x25fe246848f11d9))) (q (q (w 0x226a3dec7bd1279 0x26c29c45418a82 0x80c4a44981812e 0x94c0e185209293) (w 0x80412949838486 0x2ac1f94985846a 0x8b40e68230930f 0xdd41b684e09313)) (q (w 0x262e0a5822c86eb 0x60a1bac45106e9 0x1fda08ec879023a 0xdcc44f498d8036) (w 0x6040a78182913f 0x263e0218310829f 0xe2a4c8c2eb05bd 0xb6a2edc3e70bb6)))) (q (q (q (w 0x264e25784ab05de 0x62437ec4830df9 0x6bc27c84e2932b 0x265e14c828089f3) (w 0x7e441f83d70d19 0x21de43b84c49333 0x14521c4c38909ad 0x12c4264499b89d2)) (q (w 0x226c09e87e4933b 0x1f260fc87c88fcb 0x7360b381cd0499 0x8c24cfc2390f91) (w 0x20a412b49a183ce 0x13840e780f29053 0x264418849a389ce 0xc4427e83a29323))) (q (q (w 0x269625a851e89fb 0x139a4d3c7ad0a0d 0x73c27349a986aa 0x21f24d5c35509c2) (w 0x3cc27349ad82aa 0x24f2079c3551356 0x26be19681930a82 0x7ba4d8c07f0e0d)) (q (w 0x1fc37449b3822e 0x14f62a3853c936b 0x26de07880ef0305 0x22b613282671159) (w 0x22b44dcc043136d 0x26f637888871377 0x4624dfc1f91051 0x46623b847f0262))))) (q (q (q (q (w 0x12a24ccc9990e2d 0x17224a5c4af1296 0x270e07a89c181e6 0xa7423f48199032) (w 0x271e1418472938b 0x4624e4c29b0501 0xb6425749cb853a 0x11cc22489cd8bde)) (q (w 0x8e410f859d0c16 0x167608481a101ea 0x17124bec97d0749 0x25f4141829d0b3a) (w 0x1c1c36c80f30b92 0x175c07a880d01e2 0x23c05580a70daa 0x6240b840f39092))) (q (q (w 0x31407988428b3b 0x2652079c6f1137a 0x112426b497d8412 0xafc25884ac932b) (w 0x97414a8292939f 0x4240c489be8527 0x3cc3fc86d8852b 0x16040b849bf8de2)) (q (w 0x1b5414a867e93a3 0x1bc44de805d00f6 0x6840ee49bf937e 0x1bc44df80cc93a7) (w 0xd643bf49bf81e6 0x4624eac46108c6 0x1fe42e2829d01ea 0x3cc37889bf137a)))) (q (q (q (w 0x4bc27e88d281e7 0xe4c3f144fd853a 0x3cc443436d86da 0x129443684dc81e7) (w 0x5dc2bd86151106 0xfd444b41778892 0x1fe61d389268af7 0xe8a0bbc13d02ed)) (q (w 0x6840bb486d8536 0x17144068819139a 0x224c36c89cb0462 0x1c1c3fa80f501e2) (w 0x21240638025137a 0x1bc407988870192 0xaec4ab40f39086 0x3cc374417784ee))) (q (q (w 0xcb444d40f38846 0x108e18a89508577 0x7aa079c0f31021 0x8f410e46f18fea) (w 0x10a4376419b8336 0x20662758770847b 0x1bf2421c1a1133d 0x136237ec209076a)) (q (w 0xbbc25748878892 0xe432d42ef8956 0xac3334927805e 0xc02493c9270d86) (w 0xc7c3334957851a 0x26f619184ca933f 0x15f24dfc0390f85 0x91c354457d8212)))))) (q (q (q (q (q (w 0x227616b889c939b 0x14924ebc31f05fd 0x15da445c23b1116 0x5f24ecc1410a6e) (w 0x96444b49db81de 0x6ca12cc2470806 0xa7a4eec4e30d36 0x114423f429f9256)) (q (w 0x2786228847893bf 0x8b24f1c28308fd 0x1a2a0b0c14502c2 0xbf24f2c7730782) (w 0xf400249e7858e 0xfcc17682dc93d3 0x2ac44780f085bb 0x136e43784da93d7))) (q (q (w 0x27b61fd840d0d4d 0x1e4a4f7c4eb0eb5 0x13ac33a49f189d6 0x27d6224871a93e7) (w 0x1c0a4c9c14b1325 0x27b4433470389d2 0x27b625986ce90cf 0x197a4fbc081073d)) (q (w 0x56409281c105ca 0x131c28f851d098a 0x27e624184c68cbf 0x3cc3e549fb8312) (w 0x185425049fd886e 0xb1c36349ff91c2 0x280e16383e49403 0x11b2502c0a907d9)))) (q (q (q (w 0x12cc31143898712 0x281e1fd86c68c47 0xaf615e82b50f6d 0x5d2504c49508f1) (w 0x27740f6457f8afe 0xcdc020830e9417 0x11243eb8650941b 0x1cc41da86828faf)) (q (w 0x1c7c1da8680941f 0x19fc1da85ec9423 0x1a1c1d8874e9427 0x1c1e38386e8942b) (w 0x6020dbc1b703d5 0x1e8209ac1350262 0x227a16fc27705be 0x9ac22b47a1879e))) (q (q (w 0x227e13480ee88af 0x125a31cc63901e5 0x10436a449788c6 0x24062168900942f) (w 0x23324b1c42912c5 0x10ac31d48cd8856 0x242621989088c77 0x24e23f7c42d0fdd)) (q (w 0x10c447249398862 0x240e431890291cb 0x18b240ec2611039 0x97c4a6462d88be) (w 0x194e2158652929b 0xdb24ecc0e913b1 0x9dc151436d84d2 0x23b622e88ec8547))))) (q (q (q (q (w 0x176a402c4211009 0x116c4bf45db8852 0x25ae22e896a92ff 0x237a31bc4330c6d) (w 0x10cc49f48df884a 0xb6e16d84a8927f 0x259250cc1030fe9 0x10944eb44298852)) (q (w 0x23c621288f092cb 0x96232ac42b0ca9 0x152401d42598326 0x74427149d78a62) (w 0xfd41f64a1b8d36 0x287e224846e943b 0x28862f9883b112d 0x176a16fc2df10a1))) (q (q (w 0x176e1878283057e 0x11e623c892b0931 0x1bc2308c6110921 0xc8c3a9485181de) (w 0xbbc25e4a238cda 0xa7c23f4a258956 0x2676432899c853f 0x289e37489b51091)) (q (w 0x7b2514c2c70949 0x6c44ee4a2b80fa 0x28b61a184d693bb 0x28be3c584eb0f0d) (w 0x28c62f684eb0b91 0x3ba0d6c1ad1431 0xdc427d4a338206 0x19d4191875a86e3)))) (q (q (q (w 0x19d60aa894089f7 0x141a508ca110e25 0x9cc0a44a358906 0x13820a4c26b04ce) (w 0x28844784a3786aa 0x18603085389443 0x8b251cc247112d 0x6b611881ad0496)) (q (w 0x228a51dc5bf0b75 0xe7c1d28849056a 0x28f605486969147 0x12aa51fc3b512c5) (w 0x7aa0b4ca2502d2 0xcec50e44ab822e 0x1636320858c943b 0x19061f187030a41))) (q (q (w 0x1412381c28d0d85 0xece476897f0766 0x1bc2520c1a103bd 0x11040794a43826e) (w 0xc4406483a2948b 0x64c2d74a47879e 0x42438845af848e 0x2443534a498eae)) (q (w 0x1d4c16387689497 0x292e04f8a4a949b 0x1a2603980630d11 0x293e04a809f0d2d) (w 0x1c4a528c0930d3d 0x196344868100ca 0xfb2344c9d10a49 0x228e1aa82ed1146))))))) (q (q (q (q (q (q (w 0x7822acc4330ab1 0x143c46b49d180e6 0x62412a450f93ba 0x48c0e180f691af) (w 0xe43a949dd88be 0x295601c80c094a7 0x240a37cc1fb0df1 0x295e135826904ea)) (q (w 0x16e252cc3230c41 0x90c3704a5b880a 0x29762df862e8dc3 0x297e20484050b75) (w 0x29760e18a5d0975 0x1bc2530c4e912b5 0x227c49a46f1822e 0x23761de88dc926b))) (q (q (w 0x43a52dc40914b5 0x298e0b881730016 0x11e2532c00f0219 0x290e40181171486) (w 0x14662838519098d 0x298e299856b14c5 0x147a533c02512a1 0x1864250487390e6)) (q (w 0xedc1de88ec94d3 0x29b604d852a94d7 0x27fa504c1131411 0x109c3ee49ff8966) (w 0x29c6154846c94df 0xd5a4dec1931379 0x1902539c4e70d36 0x602320c83b0bce)))) (q (q (q (w 0xcbc1514a75804a 0x25e619689788547 0x163a53bc06f0a55 0x109e213809f07f6) (w 0x28ea2c7c4e910fd 0x15ac299487f864a 0x29e60d083789477 0x29b253dc1891219)) (q (w 0x29f62998a6d812e 0x11ba53bc06914ed 0xfec2904a7f84c6 0xd401885369503) (w 0x2a1603286c49507 0x20ac1fd809f0c81 0x178c1e2482b813e 0x4f410e4a8784de))) (q (q (w 0xa1c18d82fc9513 0xa1e2e585bb05a2 0x23e2168c44909b9 0x18943f44137826e) (w 0x238430a84a48c4b 0xe43f748f98892 0x299e53384a29517 0x1dca2c3c5870355)) (q (w 0x153c0514a8d87f6 0x60436a40a38a62 0x94082816f0a9f 0x1442c34a8f830a) (w 0x20c42fd458781d6 0x91c3514a9180e6 0x2a560fa85329527 0x2a5e01980370145))))) (q (q (q (q (w 0x11f24cfc32d133d 0x36c336447d892a 0x5140ca817e9533 0x151c4ba86809537) (w 0x28e37580a292eb 0xdec03280670cf5 0x2a7e0c48832953b 0xf8a550c10301e1)) (q (w 0x1fda551c5e906fe 0x2a8c3e04aa585c6 0x19823e5c7cb0f7e 0x19aa551c67703f6) (w 0x101c2dd4aa787f6 0x27c3e544078816 0x4242bf89568817 0x45608a81b68aff))) (q (q (w 0x6de22f845b0a09 0x1d7e3af80730e29 0x11da3e5c0990b65 0xf92554c26b04ca) (w 0x23842b485e705c2 0x1b8452f42e187f2 0x2ab604f870a9557 0x1da2c5c58b0f29)) (q (w 0xabc3164aaf8a96 0x2ac60c486f88c5b 0x11ca109c1330425 0x12cc3ac4473851a) (w 0x1c440fd875c9567 0x1b640fd85ec956b 0x1bac39c87d2956f 0xfec3b747d38ed6)))) (q (q (q (w 0xb6e22882da9573 0x2aee18a80250619 0xfc255ec19903c5 0xcfc2d943f18676) (w 0x23fe09e88fe957f 0xf9a466c3fd1199 0x2a82560c09d0596 0x42450f415f82be)) (q (w 0x2b1650c8a729587 0x2b1e39180390d79 0x1d72562c0f51589 0x1cc2564c6870782) (w 0x59448d43c18782 0xf04341491b92f6 0x25ee20686a28783 0x148a565c3b10d1d))) (q (q (w 0x227c4834acd9566 0x11a414e89d512be 0x3fc08a490788f2 0x2b3e2318476822b) (w 0xe4563809f0ea1 0x1f8a563c0c1017a 0x27c23f1c31304ce 0x12cc32649f18966)) (q (w 0x2b4e133885095a3 0x2b4c185826510a1 0x1a0c1d8872495ab 0x2b6603d867e95af) (w 0x277256dc0790cfd 0x75454e49dd81ce 0x255e2178956953b 0x2b024f3c42b13cd)))))) (q (q (q (q (q (w 0x109446e4ac1885a 0xa8e13982a291bb 0x18424bcc42112f1 0x3a44a0461188b6) (w 0x19d607486749283 0x24da051c7390145 0x3ac0cf4937911e 0x26fe21989be833f)) (q (w 0x20aa2adc4330ab5 0x10ac50144218842 0xa1e21282869057 0x1b32212c4b30ef1) (w 0xc8c4ab47038e06 0x1f9619187e49407 0x1ca256ec11708f1 0x276a56fc725075e))) (q (q (w 0x25620a4c14b0292 0x197c28349598006 0x45c42c86f095c3 0xcae19585b895c7) (w 0x4e23780130525 0x28c428384830b89 0x16e601089408527 0x197a193c3270655)) (q (w 0x4c4483432b91da 0x1f9232fc359138a 0x24410f47e58316 0x100c3a842418482) (w 0x15b4000810e920f 0x43e075855f0f4a 0x7222afcadf0e61 0x3c4512456d80ae)))) (q (q (q (w 0x3ec07e824c944b 0x6c408d88b49463 0x22d606785d68237 0x1124141833b0711) (w 0x23b256fc48309d6 0x14a2572c6fb0e8a 0xc7c3614ae7886e 0x2bae11b853a95d3)) (q (w 0x2bb607580ed09b9 0x19aa168c34305a1 0xae40464aef81b6 0x7cc537408d856a) (w 0xae62248a28856b 0x87a1a3c347157d 0x16b42cf82530e82 0x1b3c21887648b3f))) (q (q (w 0xdf41c083888e83 0xe0622180f286fb 0x1a7a1c4c24712cd 0x8ec41e4443848e) (w 0x1db42158756907b 0x2afe215866a94df 0x20664f7842b1031 0x16f2438c8710a59)) (q (w 0x17ba578c6e90862 0x8ec5444af39122 0x149c0d98ad49513 0x3cc34d84e30666) (w 0x1fd4578863908a6 0x6ce2278af10c72 0x3cc29387f51415 0x214e0d9845310a6))))) (q (q (q (q (w 0x624447808f1079 0x66436a880d0fea 0x214c4dd811b115e 0x235208dc8b70366) (w 0x3cc08d82a301ea 0x149c481411b916e 0x79456983eb082a 0x6ce1aa84e701e6)) (q (w 0x139c0d988490fe9 0x10cc37341b386aa 0x3d40d941e58b7a 0x10b4376411b8236) (w 0xccc18541b38b7a 0x146412842a38732 0x18143d3861d0c66 0x1fc0d942518c1a))) (q (q (w 0xc2a216c11b1156 0x8f438343938726 0x3ca08dc42d0236 0x10c4366442d888a) (w 0x21bc4ca44338ec6 0x1ee43e78633070e 0x1b4442f888106fa 0x1ba442e84310906)) (q (w 0x10cc08d80f30a4e 0x18fc570437d8e82 0x185c30987ad0c3a 0x120c43588cb0776) (w 0xdf21c3c4490966 0x202408d845505e2 0xd3c15142f1903e 0xa8e079882307d6)))) (q (q (q (w 0x1414141833b11e5 0x21bc3d688f7132a 0x112431f86450c0a 0xafc1c3437d8906) (w 0x113c03e82a30cfe 0x13ac12d85a301ca 0xdf457983f50e0e 0xa8e2f7837b09d6)) (q (w 0x17b2182c30507d5 0x17140f282a30a4e 0xbc408d80f30b92 0x9cc25e42a38366) (w 0x12bc25480f102ca 0xbc60f282d902cb 0x6cc151811b08aa 0x1e2c1be851c8237))) (q (q (w 0xa8e2598787145e 0x112443586310f9d 0xdf63c38783145e 0x10ce13282670615) (w 0x1e0c51784b30c3d 0x9941cd44458906 0x21dc4ca439b84d2 0x1bf434344bd8966)) (q (w 0x1d9c217875c8a33 0x7c403c82148a3b 0x3e407787f510a2 0x1836411821581fa) (w 0x1d7230bca450236 0x146621787570a32 0x22ac07985270c2d 0x1a5208dc11b1362))))))))) (q (q (q (q (q (q (q (q (w 0x181424184710ff2 0x185e2d487ad0b4a 0x5d230fc247104d 0x2b3c4af46318312) (w 0x3cc293860c8c8b 0x18364558a4515e2 0x18042e3844d0f5d 0x226c20883270b6a)) (q (w 0x184c41d8865159a 0x169c2d5848d09e2 0x259c3ff88270b4a 0xed412381930f66) (w 0x1a1c35186690412 0x3cc06b80d301b2 0x1ccc3aa881507b6 0x10462178ab31176))) (q (q (w 0x123607780f51389 0x183408d881304ce 0x624263411b83ca 0x46c4d8860c8b6b) (w 0x10ac191866a8237 0x183655f86668b8f 0x184e351842b0d4d 0x1af208dc42d0235)) (q (w 0x45234ac7250862 0xcec26d4115826e 0x229428488a10c66 0x14b209bc0f3074e) (w 0x16941cf886f0676 0x4dc4ae825300ba 0x7ec27581a10476 0x68443887fc826f)))) (q (q (q (w 0xb4c45244db83f6 0x7ec313450984ce 0x1c1e08d84310d76 0x20a2222c4450efd) (w 0xfaa392c1fb0212 0x2b7c2f743938726 0xc2c2f685c50b92 0x46c4fb474187d6)) (q (w 0x19fc27583868ec7 0x39412d85a30bde 0x79424685c50b92 0x2b41f643879046) (w 0x140c984da8ecf 0x1d9c19d86d90b92 0x46c1c380e101ba 0x8a226dc21701e6))) (q (q (w 0x1d9c3fa80f11462 0x1fd436e47679046 0x136c06e876707d2 0x1d0415f85ed070e) (w 0x3cc0f2848d0a4e 0x123422a82f11046 0x1c4a178c82303ca 0xe1e08d86bb0862)) (q (w 0x1a5421887070da1 0x28f411544db8dd2 0x269a34ac233048e 0x94c1d585a912fe) (w 0x67434a8873104e 0x1b4444083830332 0x136c0fd86bf0d6e 0x149c374885d0862))))) (q (q (q (q (w 0xbc607982f1070e 0x1e2c46a865f0889 0xe9c1e888a508c2 0x120c25e438781e6) (w 0x1e2c51787830efe 0xcec1a783330f0e 0xd3c23083328757 0xcce19787d911aa)) (q (w 0x149c32f83ab0609 0x208c1c3833308ae 0x794178832f062a 0xbc60d98af101e6) (w 0x14243b180dd0ecd 0xfac43180f303ca 0x79657882f106aa 0x6ca178ca9d1509))) (q (q (w 0x1d3414041b383ca 0x7961e883cf0f16 0x6ce07984410365 0xc163c783890d5d) (w 0x14373802f0fc9 0x2ac36a880d0bde 0xcce40c861e865f 0x132429185c7120d)) (q (w 0xe262598ae4870f 0x16ac19181930de9 0x209c12989ef13e6 0xbcc0b180228757) (w 0x10ac3b74023895a 0x25d20b1cab30966 0x46c079843181ae 0x27c41d544458366)))) (q (q (q (w 0x6cc06c8247104e 0x1543c944ad81e6 0x158c2ea84b30896 0x1404241856510e6) (w 0x13ec262405588b6 0x112e28389f109d6 0x12cc25b874500a9 0x2194225850110e6)) (q (w 0x16a42d5886f0f5a 0xdec16482470b4a 0x12b41dd83c307b6 0x15607981b301b2) (w 0x12cc12384eb10e5 0x15434886930897 0x15607981b301ae 0x1ecc256c3230a81))) (q (q (w 0x1a8c32c86b10326 0x136e06283ec897b 0x12f402a8355117a 0x6cc07980d301b2) (w 0x21d202ac381088a 0x28dc25ec247145e 0xa0423084670d5a 0xfd420b84150832)) (q (w 0xe6c22280f300aa 0x64c25640558702 0x36435a86770592 0x11140d980f301a6) (w 0x15602a875d0f2a 0x14044f789bd13e5 0x6cc06c83ab10e6 0xb5c01143ab81e6)))))) (q (q (q (q (q (w 0x6cc26d839e8047 0x12c40118820895b 0xb242d588650756 0x34c4118445048e) (w 0x6cc256834f01b2 0xeae1c0805501e6 0x4dc44e80ab0d3d 0xeac35686b30502)) (q (w 0x34c08d86d91046 0x3cc256834f0366 0x12b41aa838100aa 0x12f435641378702) (w 0x1744218ad88757 0x211c40685d70db2 0xa041ce8749111e 0xf6c0d9811b0756))) (q (q (w 0x218c48c88ee8757 0x10641d5835514ae 0x4dc1fa8417082a 0xe04222805501e6) (w 0x16ac4ce8022826f 0xb240c983230502 0x12b435a8677069e 0x6cc07980d301b2)) (q (w 0x229c222874d0f16 0x4dc3ae878b0e9a 0x8e1c080f300aa 0x1dc4476819d0ad9) (w 0x100c24787390dd6 0x148428383bb0786 0x20ec12388190666 0xb242d487ad0b4e)))) (q (q (q (w 0x15608d88b103f6 0x72409bc45112b5 0x6e402b8a6f03a2 0x1bac283897f0906) (w 0x100c20785170e72 0x2784537405790f6 0x1264095848b020a 0x180408f801504c6)) (q (w 0x16bc1e1832711da 0x1ccc372897f0a16 0x64c08d88b103f6 0x58c259845d0f5a) (w 0x21ec27984f1099a 0x1ce4375897e823f 0x13cc08f842b137a 0x29ba08fc87b09e2))) (q (q (w 0x15c241827d05b6 0x15408f85210a0e 0x21941c384b102c6 0x16ac302883b0f5a) (w 0x64c2d285a70b52 0x22cc30682470592 0x34c06b80d90c26 0x22c40fd81b301e6)) (q (w 0x8e011887b0236 0x19a402ac1930df9 0x35c06c84110d0e 0x1ba421781b301e6) (w 0x13a409b40578046 0x64c41387c90a32 0x19a41238067076a 0x35c06c86a30d0e))))) (q (q (q (q (w 0x10bc0d980f301a6 0x15c37486d903f6 0x8c28e80230236 0x209c1da868680af) (w 0x2ac115823301ae 0x189c1c187230332 0x10bc0fd875b13de 0x147402b86e90db2)) (q (w 0x46c0798023102a 0x96433840238366 0x1fd407e8a1a80af 0x1c9402e8616823f) (w 0x6cc31c8848826f 0x35c4ba82c8833b 0x6e60d9811b01e6 0x15e3b680570d5d))) (q (q (w 0x6cc36a8893136d 0x4dc3f441c9833a 0x46c36c81090312 0x4dc02b878c826f) (w 0x35c2a380d901a6 0x123408d81b30db2 0x1ad202bc19d01e6 0x15c3b98795100e)) (q (w 0x6cc06981c90312 0x47a02bc02301e6 0x3ec512411f81ea 0x123408f8455026f) (w 0x8c02b81c9833a 0x1d04169882080af 0x12b4246811f069e 0x15c0ce81c9114e)))) (q (q (q (w 0x248a08fc02301e6 0x28bc31983670892 0xa4c151837d0f0e 0x2adc51b85ef06b2) (w 0x118c3c589d511aa 0x46c230846704fe 0xbd41ed84350b12 0x2e41bd80f3086e)) (q (w 0x14241c941d18366 0x15c0e888a7023e 0x15e01180f3033a 0x5600a81070255) (w 0x6cc1f780c7061d 0xddc05589a2823f 0x4ae0d9811b06a6 0x67607780f908f1))) (q (q (w 0x17b42f7886b0b91 0x4ac0ce85c51426 0xb64169828101ea 0x229c06b811f057e) (w 0x1ba411e80f30866 0x8e0d9802300ae 0x8a02bc0f50339 0x11440b14023889e)) (q (w 0x219408283871256 0x169c2d5853d1076 0x183416482470326 0x17406980d90c26) (w 0x244414d89170746 0x9ec13b82710366 0xf3c222811b1162 0x4ae0798023102a))))))) (q (q (q (q (q (q (w 0x141c1c3801512d5 0x1eb443287330dca 0x16a42d585c71076 0x91c2d781930b4e) (w 0x184c459860d0592 0x3cc06980d701b2 0x120c08d88b10366 0x1114152812b14de)) (q (w 0x1ae200ac02310f6 0x9dc37482970392 0x5600a823d0046 0x24cc06389b7065d) (w 0x6cc06c827704e2 0x4da063c0f30882 0x9c4063812b81ea 0x6ca063c023002a))) (q (q (w 0x31c14b80f3148e 0x15435741378046 0x6cc06982470d4a 0x34c123865901e6) (w 0x58e07981b301b2 0x58c3e48a61104d 0x1b643748067076a 0x25d409b867f0236)) (q (w 0x15c07a811b01ae 0x6cc079802304e2 0x263c08c419d8bda 0x8c0d9811b0532) (w 0x1544f94023818e 0xed40b18827060a 0x3cc0d980d901a6 0x1a4c225867880ab)))) (q (q (q (w 0x35c06980550d22 0x169202ac0f30366 0x1e540dc8449128a 0x1543cb86b50f22) (w 0xb640ce84570046 0x1ba4220811f057e 0x34c09b80c7002a 0x3cc0d980d712ea)) (q (w 0xe6c4e440158236 0x149c00a40238f32 0x198a00ac42d01e6 0x9a44d140558326) (w 0x27c1f140c784d6 0x5421e40f3802a 0x47e02687a48237 0x243202ac0d100a9))) (q (q (w 0x154c5454137802a 0x41c0f041638b4a 0x202c210419d83fa 0x6e600a859a8367) (w 0x120e4c0150ad1 0xc7c3a841d1805e 0x8f616388ca83fb 0x2f212cc0150f89)) (q (w 0x10ea131c015105a 0x544194277802a 0x9fe00a87dc84f7 0x2862149c015153d) (w 0x8b411581af028a 0xa6e19d83a0852f 0xa8e3ac8ab30941 0x8a216dc11308f9))))) (q (q (q (q (w 0x23ea182c7f501e2 0xdcc4774327802a 0x6144ed432f86de 0xd6647187168667) (w 0x5ca1b7c0150c49 0xdde01283738312 0x1be21bec0150c9d 0x545584381802a)) (q (w 0xcce19982568707 0x1b3a1c3c0151189 0x6642cc43939402 0x45c4d981f103e6) (w 0x2f600a80bc83e3 0xe2a060c0150181 0x5421f438b802a 0x2fe00a80be8743))) (q (q (w 0x1fb2061c0150185 0x541f243ab802a 0xf0e00a83e28777 0xe3a1e7c01507c1) (w 0x541c8438f802a 0xe3600a838c8723 0x1fca1f0c01507cd 0x5417f43e3802a)) (q (w 0xc0600a830085ff 0xc0a17ec01505f9 0x543e14303802a 0xf9e00a885687cb) (w 0x233a207c0150fa9 0x542d84411802a 0x10ae00a863c8843 0x2382216c0150a49)))) (q (q (q (w 0x543df442f802a 0x10de00a8650886b 0x248221dc0151249 0x54474443d802a) (w 0x110600a87c0887f 0x15d2222c015123d 0x54008444b802a 0x118600a87cc8023)) (q (w 0x25b2231c0151115 0x543114467802a 0x11f600a87d688f3 0x17d2247c0151285) (w 0x543e344ad802a 0x136e00a8930897b 0x1632278c0150c99 0x541bc44f3802a))) (q (q (w 0x13ee00a8a5886f3 0x1882280c01513fd 0x5453d450b802a 0x146600a86408a2f) (w 0x1a2228ec01511f1 0x542054521802a 0x149600a857c8817 0xce229ec0150afd)) (q (w 0x541704339802a 0x150600a88ea85c3 0x29e22b4c01512e5 0x54568456d802a) (w 0x15f600a8ac68aeb 0x25822bfc0150c91 0x543254589802a 0x5600a8a548b1b)))))) (q (q (q (q (q (w 0x1b522ccc5e90869 0x94017859b82fe 0x16ae2ef838e8b53 0x19603282f10d75) (w 0x2942178c82f0721 0x16ea2d7c0bd09ea 0xc021dcc3b9077e 0x1bc436a45b18506)) (q (w 0x171e46b825303e6 0x17d62d285530821 0x187408d82e90991 0xc02300c3250be2) (w 0xfe408d460d8072 0x73c1b84613862e 0x2fa0e7c1ed073e 0x17c29c43718122))) (q (q (w 0xd8c02985b28c2f 0x5c609181708c3f 0x7400781231359 0x2fc0ba81730096) (w 0x70419a85810182 0x3c00e85388c43 0x2fc0ba81730096 0xe42a98579002a)) (q (w 0x56426811a801f 0x298a2bcc1290c21 0x188412a462382e2 0x2f2310c7a704ae) (w 0x12405e46258a86 0x1452024c05f0112 0xcd421641cf839e 0x10ba313c0c30a2b)))) (q (q (q (w 0x1e9c21646399076 0x19062f584128c7b 0x10fa324c18504f5 0x8cc13d464b827a) (w 0x193e4c883128c9b 0x11fa2bdc2330af5 0xd0c1c34651822e 0x19a61a183e08cb3)) (q (w 0x174e2e98335017d 0x1cda33cc2bf0cd1 0x5c29546898736 0x174e2e982fe8d27) (w 0xf0a34ac259125d 0x941f243c38686 0x1ab61a183908d4b 0x1a52359c07307c9))) (q (q (w 0xfd408d46bf83e6 0xcce0a583328da3 0x10d236ec865086d 0x64c26446f18bbe) (w 0x1a5443287f08deb 0x37434346f9886e 0x164631285908dfb 0x10b2312c6f10721)) (q (w 0x1cc22047078b26 0x1c9631c851e8e27 0xe421a8543017d 0xf8456087ca8e67) (w 0xa142f3840107fe 0x18dc2178655051e 0x11642474285858e 0x3b4252440188be))))) (q (q (q (q (w 0x974142473981d2 0x1ce41a186370802 0x976163842f0c2a 0xf8406182fb0721) (w 0xa162e784368187 0x9da200c8a9086d 0x186421b473987f6 0x1c9625987248e83)) (q (w 0x16e646585b90941 0x265a3a2c3fb11e1 0xcc4187831105a6 0x1d8e196811a8e93) (w 0x14d23b3c0e100c9 0x7740f08243009a 0x6343d3859304a6 0x1dc634a842d0322))) (q (q (w 0xaea29ac1bd0a69 0xb1c20042bb8326 0x1dfe1fd81c88803 0xd0c3c1c2c707c1) (w 0x1e1e38a87110e3a 0x16ca3c5c6390a45 0x240402783610036 0x242f482e108ce)) (q (w 0x110421a8543017e 0x7244fe82ad0122 0x2409d887c88cf 0x110405f82210032) (w 0x10bc40584350a86 0xea41d685ba8b67 0x18ee142863a8f1f 0x1e4e18e83190b75)))) (q (q (q (w 0x15023cbc40d0391 0x1ece04a87af8472 0x10d23dfc19304f5 0x1f0614685ab8b56) (w 0x21f23e1c193026d 0x49c0038159038a 0x22c12b80490112 0x8ec3c540078182)) (q (w 0x1e00382528093 0x1cc2044c7410949 0x1fac393408b83f6 0x5660d0843e824f) (w 0x71652088251229 0x12ea31ec63d1229 0x8ec024851f06d6 0x1fba3a0c2590c7e))) (q (q (w 0x29f405f478b8a2a 0x1bc0fa81f7046e 0xf9434a827b066a 0x8d429947c5885a) (w 0x1f1e05d8a77043e 0x11042108a6d1529 0x10b42a2819f0f8e 0x7dc01980370f8f)) (q (w 0x95412b87c5046e 0xe8a3e2c2590b4a 0x18c2c645b18b62 0x5fc096855c8f93) (w 0x384335412d8296 0x7b40cc837882ff 0x1741f285bc83db 0xec440847cb804a)))))))) (q (q (q (q (q (q (q (w 0x223c376852712c6 0x1fd402e837d0bba 0x26d456d81b10b92 0x1f3606487ca8363) (w 0x1b5418989bf0dcd 0x1fd4133826500ba 0x142a3e7c5bd0f9a 0x20440c287d5863e)) (q (w 0x17bc37385270302 0x79c3e7855d0626 0x1f343fa826704ca 0x79c06281b083cf) (w 0x1d5c168874e8363 0x79e3a8875b0eb2 0x1b0a3adc8610eed 0xe323e6c6cf128e))) (q (q (w 0xdf42ee89fd143a 0x1f5e0c4889a8f9f 0x1ab23ecc9ed098d 0x1b7426546ad851a) (w 0x1f96443876e8fbb 0x288a3f5ca070d91 0x1fac0e447ed933e 0x225a3f9c6c90fe3)) (q (w 0xc7c50a46398c72 0x7b602e81ec8ff3 0x102a3ffc4330e69 0xabc2bc480787f6) (w 0x204e08b829e9013 0x131615382ab0989 0xc4a40ac067071d 0xc4240cc26504ce)))) (q (q (q (w 0x2a02175c31305d6 0x1102079c0f309a6 0x11d424b41ed83da 0x6c60d881ee88eb) (w 0x230a24bc36f0da9 0x134e07880f504d2 0x3d4461850f1269 0x207e1d783a08a1f)) (q (w 0x7920d8c1b103d5 0xe6c47741e58792 0x15f605c857c83d7 0xcba412c39b0919) (w 0x40c4db427984f2 0xcbe07485608207 0xd1a2b0c2610c3d 0x13fc573426184c2))) (q (q (w 0x9e613a8278868f 0x198a30fc0390da9 0x210436a482781aa 0x20a612b87e9030a) (w 0x29d2416c1fb0d75 0x8fc4d2482f830a 0xf8426a8a28847f 0xade15b84749067)) (q (w 0x9fa23ac2851405 0x18c38a483d83f2 0x82439848438d16 0x2a6c36a484d8d06) (w 0x1d4404f872290a7 0x27c3c148578d86 0x1a343e487288f07 0x217636487690e2e))))) (q (q (q (q (w 0x10023e4c7c90d0d 0x1da43a98779084a 0x21860dd858690bf 0x1b4a431c1930df1) (w 0x22c385486b905a 0x1b3451a86d28117 0xff61fe846690df 0x16fa233c7c90e45)) (q (w 0x7ec48a47c983ea 0x1c42439c77310e3 0x119e361875108ce 0x1b2243ac1930cb5) (w 0x2b244be487794a6 0x21ee3ab86870eba 0x1d42221c23b0885 0xa341c5487d87f6))) (q (q (w 0x1ef611d87bc910f 0x222e38d80730d99 0xd543fa80f509cd 0xb8c12f844a913b) (w 0xc6c52f425f85fa 0x14ca13bc2770742 0x494291898302b6 0xcba225c25504a6)) (q (w 0x87c10e801d02a6 0x1941da87c09143 0x24ea032c67b0d8a 0x14f233dc07d0422) (w 0x1e52017c02f0316 0x20aa29ec71d0c52 0xb1c17f46298b32 0x24c527869e8d8b)))) (q (q (q (w 0x1a8a049ca4b0e4e 0x242433046a38472 0x10d403985430e22 0x61c2b448a58882) (w 0x22a609e8540914f 0x198a455c0df0cd5 0x2ab438a48af81be 0x22ce19186f49163)) (q (w 0x101a009c01308d9 0x101e08d8635075a 0x52c1358267095d 0x4a4091846e916f) (w 0xd441e6839e88df 0x1cbc224872c9177 0x233e4fa871c918b 0x47246ac3af08c1))) (q (q (w 0x174418148e18086 0x23ae3fa897691d3 0x11de23b85110c89 0xaf61ba82bd0501) (w 0xdd61a1809f07c1 0x61e0c3802b0c41 0x14463bc875b1195 0xdba289c5130361)) (q (w 0x28b43b0464583e6 0x117c22c876b0f0a 0x1a3c06e86ae8ec3 0x19a41f386a68d1f) (w 0x61e0c3842c8f0b 0x13d2476c5170e51 0x1223d1c9150f46 0x23be09b81c90982)))))) (q (q (q (q (q (w 0x1402479c5170da9 0xe9c2bf48f98892 0x6140c4859a91f7 0x240e0c986949203) (w 0x1be60c486f908c1 0xcaa483c3af0b11 0xcae10182070a06 0x76438c870d0b65)) (q (w 0x63c0dd80e9009a 0x9fc2a083790882 0x19da0c7c23b026e 0x64c339450381b2) (w 0x275417582809213 0x2b2c3bb4281853a 0x2436012830085d7 0x3a40768a290df5))) (q (q (w 0x1de431487529223 0x1d063178740922f 0x128423185bf09a2 0x10dc30c84b30336) (w 0x8ec392842d0a8a 0x1d062df87409233 0x1e9c48fc1f51229 0x27c2094921885a)) (q (w 0x68444283290482 0x16fc3a085eb0b76 0xb9411d842d0a8a 0x131a209c9210092) (w 0x118c48c84d10c5a 0x1864432819b0942 0xdac2168545086e 0x124172823b0e4a)))) (q (q (q (w 0xabc39f419b8966 0x131c0fb82e50336 0x10dc43287fd0a16 0x1c941b5842d0f4e) (w 0x66e25980490476 0xe2c3ae865f0dd1 0x174424e84cf05fa 0x241c742af8bbe)) (q (w 0xb341a485370602 0x137446583dd00a6 0xac42428791055e 0x1d2c38085bb0556) (w 0x10d42ef85d10f12 0x10bc44184370c32 0x12411d872506d6 0x172c398813f0966))) (q (q (w 0x112430842af8bb2 0x130c157826d1252 0x16fc02484370c32 0x3dc39884b30e82) (w 0x1e240c88701031a 0x1b4c420875c84db 0x9b423c84130f26 0x13340d0888508ae)) (q (w 0x16fc3a086d50272 0x66c0c281891232 0x15143c4874b0e02 0x8ec392836b085a) (w 0x1cc43ca84b30092 0x1cc421687a7123e 0x130453584ac84db 0x5a40a442af897e))))) (q (q (q (q (w 0x7fc41842cd8296 0x299a0ffc06309b6 0xe2e21b83e50c32 0x11841fb831b0b75) (w 0x17e430983b913fa 0x13c1f043dd886a 0x10d42f480990882 0xfd400a82fe8827)) (q (w 0x561f983ed057e 0xafc2f886d107d5 0x23c05f85d30aa6 0xc7c3cb4015802a) (w 0xed61da881487d7 0x30e1a2806b0185 0x15fc18f83850601 0x72e0e588368603))) (q (q (w 0xee203cc0791365 0x70c13f43458c2e 0x70e2df86e10e4a 0x110413f82190841) (w 0xfbc2bd822c8433 0x232c25082bf0272 0x13ac39243ef8966 0x12ae0cc84aa893b)) (q (w 0x195a142c28513cd 0x112411e44ad8326 0x133e4ef85c88987 0x13461fb83f90ac9) (w 0x172226dc9a90b91 0xb438841b38366 0xb43ae457b8cc2 0x18c33f45d38cee)))) (q (q (q (w 0x139e27385c88bd7 0x7aa0cfc19f0439 0xf46134827107a2 0x1722308ca1b0b91) (w 0xc8c01744e389c6 0x185e06f86b4805f 0x17aa316c0cf0d69 0x21d434a46d181ba)) (q (w 0x8ec10f473f90d6 0x264061474b813e 0x1e4e47b872c8187 0x4940d081f51141) (w 0x7460e886e68ffb 0x205636080390e69 0x17221aac3550b91 0x13842e441af835e))) (q (q (w 0x114622885c889c3 0x172222bc4cd08ad 0xd442e444df89be 0xd4e1a985c886a3) (w 0x17221aec4cd06b9 0x22642e444f789ee 0x115626684549063 0x1722420c8c30b91)) (q (w 0x1a6c2e447b78f6e 0x1e663cc85c88d37 0x231a44cc9ab0b91 0x13e42e448c3899a) (w 0x1f9e3f385c889f3 0x1722463ca570b91 0x268c2e444e589ca 0x22f645e85c891ef))))))) (q (q (q (q (q (q (w 0x1722451c8a30b91 0x14642e4491994e6 0x6d626681b48a33 0x45248dc91b0b91) (w 0x1f842e44115899a 0xa5e14b85c88fc3 0x1722011c0230b91 0x22e42e440c7818e)) (q (w 0x73e26681ce9173 0x172248fcac50b91 0x143c2e4492193c2 0x79e26681e68a1f) (w 0x24b2269c4d30b91 0x13341ad4923899a 0x227644e85c886b7 0x1d8215ec2bd0b91))) (q (q (w 0x22ec2e444cd899a 0x1d86481866c8b93 0x1442419c2c71065 0x100c31448bb949a) (w 0x3f4052824c8807 0x3c43fa822901f6 0x32e06588488c53 0x32c08e84770735)) (q (w 0x26c4314826501ea 0x2b640fc84208197 0x1864419447780ba 0x10d421b84210bd2) (w 0x139c02e8ad903f2 0x32c09c82271092 0x17bc42386e7011e 0x3d405589bb1326)))) (q (q (q (w 0x26c436c862904d2 0x7e444a847e8197 0x112402e8ad90b8a 0x3c404482651092) (w 0x32c16389230272 0xdf429f80f503aa 0x248a314c9bb0dce 0x32c31486ed13d6)) (q (w 0x11dc424462983aa 0x3c223bc1990fea 0x11dc11884e704d2 0x11de07a80cb0c52) (w 0x11dc2f788b711d5 0x26c436c40cb8196 0x3ba065c0cb08ef 0x1c1c0f046299092))) (q (q (w 0x1c1e4ba869483c3 0x20ce03d81f90cfd 0x17441981c51019 0x112453448338196) (w 0x1d5c3ac8895886e 0x24ae2418a1e924b 0x20262648809098d 0x1c8a43fc32910fd)) (q (w 0x258a496c7290afe 0x6c334492f8de2 0x65c01e81809263 0x12cc2dc41978226) (w 0x914166871d119e 0x80438282550e16 0x64c3e18257040a 0x37c3408661030e))))) (q (q (q (q (w 0x10dc2d2861901ba 0x1c3436b871904b2 0x81622a80d30d76 0x1c7c207832310c5) (w 0x37c29389750cc2 0x20d22dcc71101ba 0x18cc06e868112ea 0x1ba4293871f04b2)) (q (w 0x81438785b9091a 0x37c3e18660840b 0x4e448045b98e16 0x1c1622882cc8d03) (w 0x1492386c1fb04a5 0x7ec3d848358056 0x77c53281dc8f63 0x218e02e80bc83bb))) (q (q (w 0x123a499c57f0e2d 0x4219fc33f06d6 0x72442f40118686 0x27f249ac8670fda) (w 0x1c4249dc1c90ff2 0xebc20749339266 0x3f438486d89287 0x25162ae84568e13)) (q (w 0x217a4adc0f5053d 0x1dea49dc8671276 0xb1c373495d951a 0x23c42386690bde) (w 0x257e06685998b32 0x13ea4b0c9bb12b5 0x27a437385ef0326 0x26ec4b081790292)))) (q (q (q (w 0x5e6384827e8293 0x22dc2cc44fb8466 0x19240c04961936e 0x13ec324c1030226) (w 0x3bc2ae44fb8466 0x5e43244963916e 0x4140f086d882f3 0x1ba44af870900ba)) (q (w 0x250c40841e192c6 0x16aa324c5ed0e12 0x1924374470993c6 0x664062822a8c93) (w 0x25d43848a110842 0x115c32480d70dd2 0xb1c3b940c592c6 0x14f41c087851526))) (q (q (w 0x23c05580a50f0e 0x1e9c21785e7019a 0x17406240ab885a 0x6144b186e90156) (w 0x3e2055c1e10302 0x44c09a847b04ca 0x115c0bc80ab0206 0x5244dd84fb12c6)) (q (w 0x115c4dd829e8157 0x8ac55e86d8818b 0x35449d4135820a 0x4e42938249126a) (w 0xdf429f8989026a 0x227c16e86e90b32 0x3144af805d0b32 0x1ba422b8a090206)))))) (q (q (q (q (q (w 0x25844c440c59376 0x52c2ae812d1466 0x26ec37480ab018a 0x251440940ab8292) (w 0x26ec0a480ab022e 0x34c2eb40ab8daa 0x4d60f981ec818b 0x241a0a4c4191409)) (q (w 0xcb437a417983f6 0x7b60c5883483c3 0x2b605684191045 0xe32115c0dd0d2d) (w 0x1741f242498de2 0x13ee01583e4853f 0x125a29ec7cb0625 0x1a9413481f3136e))) (q (q (w 0x9a442885bd00ba 0xa0c19d8624892f 0x15761cc805d0dd2 0x19843388ac30ce5) (w 0x21624b80848b33 0x16f22f3c2690255 0x192602e80250182 0x14f604283990a79)) (q (w 0x1204247899b0ced 0x19cc2cc84491256 0x4241be860903da 0x10b42c981091036) (w 0x13ee27d867083db 0x13ec0f688bf07c9 0xe5419d805d0daa 0x7b4078818283db)))) (q (q (q (w 0x9a421a85430c92 0x179c22b889f138a 0x7b60428355092e 0x10d42a186490621) (w 0xd3c1cc81ed0662 0x7b6227808504d2 0x68409c89230d79 0x18ac30a84dd094a)) (q (w 0x1b341be842f108a 0x27140f686bb0d9e 0x14f415f83e9113e 0x125c19d835508ae) (w 0x21ba0f6c5e7010a 0x193a198c6d3105a 0x1741f28395804a 0x16f42f381ed0732))) (q (q (w 0x9445614085810a 0x2adc30885c50906 0x17b402b86d50312 0x1fd407e85ef01ea) (w 0x4ac04282691376 0x7b613486d90a4e 0x7b413485270429 0x9a44dc41ed810a)) (q (w 0x19144284215810a 0x85613482150daa 0x94643380d1154d 0x1b642e282950da9) (w 0x1742468ad91376 0xa56042821504d2 0xd5a08ec11d0da9 0x20a13ec27d05a6))))) (q (q (q (q (w 0x247a041c215052a 0xd7407d80f901fa 0x20c03d826905b2 0x21a435c40f9810a) (w 0x35419d86250506 0xd5c37481ed00ba 0x214041807b04fa 0x229c002407b81f2)) (q (w 0x3c4446880d01aa 0x9a43fa89bb0daa 0x22d4042808300f6 0xc4a03dc0850106) (w 0x21403d855d0192 0xe5c1e687e280f7 0x113c1ea4083889e 0x32622788d0810b))) (q (q (w 0x1f8a07cc44f0fbd 0x113c27e41ed889e 0x9f6227836c842b 0x24da14ac44f1145) (w 0x113c28442d3889e 0x8e227802286af 0xaf21aec44f0e91 0x113c3d042bd889e)) (q (w 0x14c37f834c86db 0xa343e0862506c2 0xf942208017006e 0x9ec1b58a5c80a7) (w 0xd36392863904fe 0xd8603985f50c85 0x24f21b5c87504a9 0xe5e11d89150ffa)))) (q (q (q (w 0x32616b80c907d9 0xcd412b882f0181 0xf240f643998f4e 0x3ba0f6c29d104a) (w 0x1edc098849904e2 0x20821e4c527099e 0xa66132829905aa 0xb561e482650255)) (q (w 0xf26019809d017d 0x17e12d805f00c1 0x186236829b09b9 0xfb214dc7ab017d) (w 0x187a13cc34f04f2 0x9437385bd136e 0x5844c48102869f 0x20c2096c14b025a))) (q (q (w 0x5c43042d985b2 0x17ec47281e313a2 0xf3612d83350b26 0xf56119873d0609) (w 0x113e36088e50e1d 0x138a246c7a90ec5 0xaf443644978b1e 0xe7a252c8491042)) (q (w 0x212415e84a506a2 0xbbc42480f0857b 0xdba15ec451057a 0x17410a42ef956a) (w 0xd40b783cc86a3 0x1cc1f2842d0d2a 0x26400685c082df 0x110431283ad002e)))))))))) (q (q (q (q (q (q (w 0x96c1a1892f07ca 0x11b41548504879b 0x36433144898912 0xf3c21c82fc894b) (w 0x13ee06a87ec899f 0xc0c1f086930bc1 0xf1e12d82c1078e 0x39c07684730ded)) (q (w 0x13f646a875c88e7 0xe8209ac13504fd 0x29dc26845098762 0x27f42a1831b0792) (w 0x14f612d843508c2 0x10e426882a90509 0x96c371443984b6 0x94047812c8abb))) (q (q (w 0x77a2c7c8e50bf6 0x264409745918b22 0x20941eb865e825f 0x16ac17c84608b33) (w 0x2774085853685f3 0x96c039890503c6 0x7e403181c48b83 0x179e11d81348bc3)) (q (w 0x17fa2fac0e10bd5 0x96c29845ff84b6 0xe12d80028a63 0x14e229bc25b0a6d) (w 0x96c2b2453984b6 0x16ee12d85ba8acb 0x14aa137c25b04dd 0x96c297452b84b6)))) (q (q (q (w 0x10f612d843c8a5f 0x24fa30fc25b12a5 0x96c4c0464584b6 0x19c612d89d88c93) (w 0x296a1d9c25b0765 0x96c52f469384b6 0xa1e12d82868d4b 0x29da35cc25b1505)) (q (w 0x96c53646e384b6 0x161e12d85868de3 0x188237ac25b152d 0x96c1dc462184b6) (w 0x3e12d800e8773 0x1f1a2d9c25b0b65 0x96c00346ff84b6 0x1c2612d87c4800f))) (q (q (w 0x1e3a3a4c25b150d 0x96c1fe478584b6 0x1e3e12d89d687fb 0x9da3d0c25b10fd) (w 0x96c203427784b6 0x61e12d8186880f 0xcaa0cdc25b0335 0x96c1ee432b84b6)) (q (w 0xabe12d82ae87bb 0x2aaa3d4c25b12b1 0x96c0cf47ab84b6 0x134612d84d0833f) (w 0x14a1a2c25b0689 0x2e4049405384b6 0x20941ad88d28127 0x95410d817284b7))))) (q (q (q (q (w 0x150c3d38581017e 0x171a0b9c435085a 0x2442a0435b8b4a 0x94c0c98aa28f6f) (w 0x1f1621687a704f6 0xbc603982f10bf5 0x1c7439788710f29 0x1ace01286b28f8f)) (q (w 0x19c23e5c35507d9 0xb1c514849f02ae 0x1f7e310842c82af 0x15823f1c4450f09) (w 0x1882172c2a705ca 0x158636a81890072 0x8ec1adc25906b5 0x206e06e86828ffb))) (q (q (w 0x14ca417c0df124d 0x9ec34a8245040e 0x20c612c85a51292 0x1bd235fc6bf03dd) (w 0x20d6356828d1272 0x87a430c8c70255 0x110210ec21d003a 0x1ba20ecc37903b2)) (q (w 0x14ac2994869842a 0xf4021866690db 0x21be0a581188087 0x3c243fc4b30801) (w 0x33436040c7818e 0x1ba244fc05d00e6 0x17444f88a39092 0xdf4047853f03c6)))) (q (q (q (w 0x20340d0813902b2 0x99423f817b020a 0x54244fc0f501e2 0x3d444f88a79296) (w 0x229a44fc0f104ce 0x3d444f870f0ca2 0x227e078826704ca 0x19440a8891b0299)) (q (w 0x99407a889f018e 0x1482063c0f104ce 0x54609c814d8312 0x194423f81050daa) (w 0x227e07880f504ca 0x11fc0a281311465 0x4c613281191552 0x126200ac31f0029))) (q (q (w 0x4c455480ff0a4e 0x208c054841f04e2 0x9cc13a80f5111e 0x9d607880c7113e) (w 0x78a24cc1af09cd 0x14fc26a884900ba 0x19541be80890dd2 0x1b9c163849904ba)) (q (w 0x17bc082817b1032 0x21bc098811908fe 0x99413480f50272 0x227c36c80c701e2) (w 0x9d4376881107f6 0x9a424c813089ab 0xe6c1e980808933 0x22fe37488b59092)))))) (q (q (q (q (q (w 0x5ec32786e704ba 0x21bc08c847f0bde 0x126413a86ed04ca 0x3d407880c7113e) (w 0x1a1213ac4d50172 0x32c055447f81ae 0x4c408c810102d6 0x3d424c82750d82)) (q (w 0x227c06380f104ca 0x4240a686d4818f 0x9418941018daa 0x4e408086d88233) (w 0x2062080c0c70b8a 0x1b5421b881706ee 0x10dc40b83728263 0x19620a6c1390daa))) (q (q (w 0x23c06c827590ce 0x189402e80cd01a2 0x1bb4374828d0686 0x20540e8898708ee) (w 0x4c4373814d004a 0x4e4453810103aa 0x3c4133826901ea 0x40606385c50daa)) (q (w 0x542098c0d903a1 0x229c26986d90212 0x40407a80f104ce 0x40636a80c70b8a) (w 0x2b41fa81c91021 0x1e2c39d83f31046 0x22b42de826704d2 0x4040788819004a)))) (q (q (q (w 0x174451414d901a 0x10d42a183e5089e 0x5340a8c4d30b7a 0x1ffc40c8315004a) (w 0x4040788735115a 0x2fc047888e829b 0x10d42a185bd03a3 0x3c40808735115a)) (q (w 0x22dc47c85ee86e7 0xdcc376878b0e42 0x53445685bd0272 0x3c439a80c70b8a) (w 0x99439a81190202 0xb020a6c0f104ce 0x30c31b83ad0752 0x150c14686530686))) (q (q (w 0xb0621a85e90bbe 0x1de16083dd00ed 0x1cf4160c0df0bad 0x14e42a580770472) (w 0x10fc2a081a50a5e 0x203404f858d02b2 0x186415c87470296 0x168c0728139086e)) (q (w 0x17140a6810101e2 0x22fa03bc6ed018e 0xdce05c81d500e6 0xb9c156833d0c49) (w 0x100431d828d0f82 0x22dc45a85ef0dd2 0x2ec04f872109a6 0x3c42d180e50272))))) (q (q (q (q (w 0x2e406385c50202 0xb9e0a68033006e 0x203421f819909cd 0x11041b9870f09a6) (w 0x9a407a813905ce 0x199403b86ed01e2 0xdc01980f1005a 0x36c34242e7829a)) (q (w 0x104c2eb853907ba 0x22dc2f782c7119a 0x10d42f485a301ca 0x1bb40a680f10202) (w 0x1ba41d3839c86e7 0x16140d489550a7a 0x17402681bd0006 0x27c2c6843f0a82))) (q (q (w 0x10d42a18373101a 0x5342d180e50272 0xb9c40880f10dda 0xdc019866500ee) (w 0xe078814d005a 0x1514273819911f9 0x3d409c880d085a 0x1e6a03bc0f104d2)) (q (w 0x1ba421a82c70ba2 0x1dc45b80cb0bde 0x1bb406385c5029a 0x40407880030d82) (w 0xa341da847e80ef 0x32c36c874d0dd2 0x10d42ef84d30a4e 0x17140a680f10202)))) (q (q (q (w 0x1ecc06241a9818e 0x1dc39e81a9101a 0xc36086ed0272 0xbdc3bf407781e2) (w 0x175c0698811099e 0x1ecc14686530686 0x17a42e889b10dd2 0xf7433f40c5886a)) (q (w 0x78c08580cf0a72 0x175c06988110b42 0x23c00b80a1012a 0x31436c81590342) (w 0xae43a3814b101a 0x10dc1be86190a7e 0x4e400186c100ee 0x17140a685a301ca))) (w 0x4043768025018e 0x381e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14631133199),(2,1179664),(3,435608955238972847604334823372807269957642),(7,124836680667673518697365535),(8,6937391256114866212516770131591240),(9,59485062437019639940397353020015870024),(10,8080619713538147213326),(17,69823546729544850863652978),(23,3800421135786149535761),(31,67707557569799330850922639),(33,788217355561451536),(36,7248511035),(41,282281462117727569246540783638),(42,837756952401887281),(43,16644890818),(44,73752592536779443454320793),(47,15089589791725851959306),(48,61484056442545548688442607980019204146),(50,529893348768790964247219265566),(60,8523224525002308313241),(61,14161666199),(65,8006855315719552426126),(66,977399330331181209),(68,58830449360938),(69,1116994974383554617),(70,7416487435122425118868),(73,981886983817388059),(81,539769060099315557196938428422),(85,69823362131476081516896302),(86,8302021228702559617179),(94,157232243359766),(95,157232243359758),(96,157232243326990),(97,856757880895007686586643243027),(99,1892523),(100,581898317464849825275187888282),(101,118210050777247),(114,35),(119,1589415),(120,1589419),(121,63145347798261896322271409214503411743),(122,227),(123,14905419600110310195234),(124,1117019716349132998),(125,1589421),(126,1589429),(128,1425579),(129,810744151738220686),(134,10847144907794660253702),(135,2312447264809442618846977190068263),(138,8523413677836462268531),(140,113813011087375),(141,193520556802128),(142,1035927981263011886),(143,282280554095039643588122443799),(147,11806898094157930905656),(149,1925314),(150,1058448728514576526),(151,70730683825120790693068942),(152,1013423176526716943),(154,824191721117311002),(155,483376),(160,10994520702001000833034),(161,10994736874783114616842),(164,1013430326775996573),(166,1400910),(167,1053944579131490446),(168,7195072455895891722254),(171,60149737269758787654810196241998233606),(172,517946396431958042),(175,98967926169768),(176,842269349196808334),(177,11843219566322291957791),(178,15772434634),(180,129207784317098),(183,34457595853725325345546271),(184,11142090152090762821673),(185,265738769448296462),(187,8634058129426230091926),(188,66526963753015),(191,1013429773194182672),(195,450385803542257681),(199,6715096760428079038481),(203,1040427732532715665),(205,297137951883780514666198204450),(206,11437526317883373985814),(207,52174227224088951577941800193437548550),(211,11289668611578937106450),(213,11289920815357093109778),(214,6899906535768945041562),(215,102816485367922),(216,1121499123901980838),(217,126034722989373092901904415),(218,6936818044912748806259),(219,206716307021912),(220,14831853648),(225,15089918592433411915810),(226,517946396499173398),(228,6510313552),(229,8523229028602338467990),(230,103915862761628),(231,616564265231618840321659682931),(232,1288149903037685774),(233,136355885252797),(236,2213875032562933686298),(238,767611684168065468537604784168),(240,202317388062737),(242,1013429227600052344),(243,7505070978810781986970028349177906),(244,828762947891413043),(245,8486475169637500305608),(246,1040455223410811022),(248,69822218379288214724108314),(254,981897974974726225),(255,4464359791307088150553),(258,1013409982253522998),(265,1116994424628740273),(266,1040449725315334286),(268,265743168031678486),(270,1414163272303001611),(277,1013396787844857884),(286,1630361895557619791),(287,1711431637256331309),(288,1414162721943052317),(292,48384350765078),(296,8265123217158330621968),(300,413),(301,8523377664983972364403),(302,4243233072146943696927),(303,55497419007054343473973257905663180870),(304,2332724718724998253256490438705158),(305,2066283055127776673814),(310,1117021362931564599),(311,1769969634775760968),(314,67707889381460141044064282),(315,15054128486197920202831),(316,8486488680436583743642),(317,491568),(318,977399330801049742),(319,491576),(320,571993285735001815661434486886),(322,481935193277063238),(323,555396320233986056471815510634630555992074),(329,491567),(330,986406526230118514),(331,6936818041063652671602),(332,8671010162719537586375),(333,252227969492402190),(335,10133692430),(336,126457663258823),(337,13356496664934795034666),(343,299616552377657936594782715938),(345,1035945575932575886),(346,101711335620639),(347,15637995687),(348,109412029908202684592807978),(349,202317320953873),(350,1058472920454709362),(352,15100682268),(356,21475295261),(358,129207784399023),(359,12175328513094859710474),(360,111829881547431942942285874),(361,986399382491603098),(362,129208120254578),(364,8670956121173276180594),(365,1121523314097250473),(366,1053962723422486682),(367,70730646931632093518160014),(368,53332421484570),(370,2028471242300673572443619741220870),(373,8486511163792654278743),(374,120410617782426),(375,1117005969499996207),(376,3210102802481504575514),(380,3579064714900919205903),(382,1504246261309063238),(383,1504246261309063182),(384,12322861938235893014542),(385,1504245711217672206),(386,13020659899),(403,6510313551),(405,63145794026134199823227380016511131682),(407,262473513392659557448776220682),(408,113648177664763682817474590),(409,11806974659751723786296),(410,3547423),(412,53332219985949),(414,2028466291749516060052333485178886),(415,517967839459205205),(418,16617317561419300461217300369379508230),(419,991329),(420,12470404365078758055954),(421,12470512451469814947858),(422,4427732046878396088354),(423,113262718074895),(424,1040449725315268631),(425,120410819158130),(426,120410953375858),(427,8302021240799134081227),(428,1008906378196746294),(429,127006613626940),(430,69823546711526053099217038),(432,3209999211993493659677),(437,1441238751841320990),(438,8302030249098034733250),(439,458799),(440,1288061931101593614),(442,104576326557677776622018591),(444,32989308665882),(446,420),(448,8120623152),(449,8120623151),(451,50583642456090),(452,8633567165039774171176),(453,62871780058454819286016022),(454,1540279456911474710),(455,1540279456911376406),(456,1540278906820018198),(457,8634058098081557733406),(458,1053962173465280527),(459,792376530062711697818893344814),(460,15975668589030484992022),(461,14497276099),(462,118761685803158),(464,193520556769360),(469,193520556769297),(473,7626485627525405692322357379924002),(476,15052993577442018426905),(477,1558296054712582170),(480,9150422813660022513722),(481,12765664863547799822362),(483,17377065107396725235215872413134773559489896203139951542550534),(484,1288079526508879883),(486,2332729673507765141262236760924182),(487,1558296054712647754),(488,9187514500331140137155),(490,123157852454973),(496,1558295504352788506),(497,1855549573440340016),(498,2080555022),(499,393245),(501,6510207005),(503,114861309292490270379434082),(504,990912328102002771),(510,30226724568576032986357789),(513,481935193209544730),(515,1010265461218782103424949542941),(517,3579082731498989117471),(519,66528171720760),(520,1288061931101593622),(521,50032745373715),(528,30790016974870),(529,113808983597131),(530,128657893728352),(531,3579078221850168516630),(532,12618090910408166268998),(533,66528238993512),(534,432),(535,416),(536,1117016414861123641),(537,13960339651),(538,428),(539,424),(540,960673812940915499691307376719),(541,827043686533867342118183862342),(542,1012735900393213761052850970642),(543,32438948806682),(544,2080587798),(545,12483526717),(546,1504253408134668358),(549,117279825469321911720181794),(550,194621209362531),(552,129208120270962),(553,15705358563),(554,15436898419),(555,15705333875),(560,6510280784),(561,3959832618),(562,15906717868),(563,65894058065325255210238030),(567,1612345298024603689),(569,1612415116274950179),(570,463918595676708878),(571,14429708342),(572,7181500496),(574,517972787932479526),(580,113652235457531251960594505),(581,13208413748962376736809),(582,436899745148305425),(583,63779392733266),(584,13282196222757367775272),(585,1121523315976626377),(587,113647624244424871515144248),(590,66528171876412),(594,1013412181410529296),(597,1040432681274695731),(598,83572547788824),(605,13724918087124272185396),(606,66528238952536),(609,13355960682153648021583),(610,202317387866183),(614,1666451723256750181),(616,14315123814493904920648),(621,1017933926738837618),(623,124808731189362),(624,134155586912370),(625,134155586650226),(626,1121511768487010418),(627,124258908258418),(632,7785513052),(633,66528171753532),(634,1288079525166702614),(635,136905641074802),(636,1121520564580032626),(637,1008919576900214865),(638,9150512855415328997454),(640,7181451306),(641,1117016413317300240),(644,1585320400987488281),(645,7181303856),(647,12550856818),(648,109416420787301503696896074),(649,1121524412870746278),(650,287),(651,483375),(652,126037084249176273226006554),(654,517972787932512298),(656,26391433527334),(658,463901001410535438),(661,1751918947952836614),(662,1666398390298755122),(663,1769933346462318598),(664,1787947744971800582),(665,14315123789751604543522),(666,2312442301262406305528384630046738),(667,1823976541990764550),(668,1841990940500246534),(669,15089887040847405711394),(670,2028481148239097785172451578339351),(671,3449143),(672,32989308600346),(673,3514655),(674,3547451),(675,136349642858551),(678,3514649),(679,96768164479022),(680,3514653),(681,3383583),(684,2914918868503522131982),(685,43432789884945),(686,2028456387322359838346022978994186),(687,9150593984536695742522),(688,15975664049148517433375),(689,3187043),(690,1747451636638908488),(691,3187015),(692,3959816221),(693,3186983),(694,517946946456313882),(696,3186987),(697,3219787),(698,7785504860),(700,297137347494716231541116469282),(701,7600878292668978028559),(702,86446239810705904330072086),(703,6510280783),(704,3547439),(705,3186995),(707,34456525915544701768908806),(708,66526963761208),(709,9150639005139001606187),(710,50031738740758),(711,86446866914429972905386015),(712,2066283061724846440470),(713,3547447),(714,614054529363309102598229131288),(715,3350841),(716,1040455773166624921),(717,96768432914478),(718,166029410254886),(719,15791237168294584082458),(721,101),(724,792726998207307791),(725,48384350666774),(727,10552375365460568563734),(728,100953275899617767240359950),(729,17780452833154253255857309269266481170),(730,202317388120111),(731,3318091),(732,1013412182954844214),(733,1837523629186318408),(734,1294366),(735,1842027226665984034),(736,421969577030705656456758333513648002187274),(737,3187019),(738,1884262),(739,1441278887372185660),(740,968391028141899890),(742,3383631),(743,3481935),(744,3514703),(745,9150512881256066441231),(746,3187027),(747,1277980),(749,4219253764885110406635521900691482),(750,3449175),(751,3514711),(752,517946396431867929),(754,3383643),(755,100609273618458),(756,3514715),(757,83566574952471),(758,2031736),(759,1917034),(762,1013389634442616855),(764,3514721),(765,1288077325875011610),(767,14942407690241203429452),(768,226505905512496),(770,3383655),(771,13208332681418425950255),(772,3449191),(773,3481959),(774,12322785372643577421855),(776,1117016964482875506),(777,1585320401255915597),(778,3416427),(779,1117016412377776156),(780,3481963),(781,936862535503831086),(783,7707612789455434058513330266013768),(784,130869909538296972991258638),(785,411078048925822023393198867443441444667426),(786,47834259308566),(787,17044175241230),(788,14429773974),(789,3449203),(790,1116980129030930460),(792,166029410222094),(794,1585320401054597151),(796,7181402172),(797,3948067152569081397327),(798,483384),(800,123313975794438577060413468),(801,175925820325917),(802,3813882065300745560858799776979029577131376671),(804,15089702383366206349318),(805,481917599077490714),(806,1548336),(807,1053962173465280654),(808,1040455772025577647),(809,4243215057748501389391),(810,481935743771099215),(812,517964540790104090),(815,1117019716349255887),(820,12765664862997775466522),(824,17531121683048928624328710),(826,247606446115881703097323814922),(828,12766061192959392145434),(829,75264229494199290384801945),(831,1245208),(832,9529860139),(836,14497112150),(839,1035951616198672408),(841,1824012831176761416),(842,458800),(845,124259109585010),(849,927827290380279867),(850,1837523630058872904),(854,103367400792108542871592982),(857,78620920307743),(860,14942074387581001416719),(863,100616455241776),(866,12322906976431257542670),(872,1013396231512383511),(874,1425454),(876,1490998),(878,369),(880,1842027227269890082),(881,14351814606019314769930),(883,1687630),(884,1753174),(886,1785946),(888,14351832620417824284678),(889,57179973836848),(890,1825612476385536330874805383479311),(892,66526963695663),(894,1013423176392753176),(895,16616546745664767841152857628687286278),(897,8486430102296889712670),(898,1058472918575865970),(899,136351656902704),(900,30226060341671993282936863),(902,175929981108279),(905,47832447049754),(914,7785504828),(921,43433863667738),(924,193520556793944),(927,1116992773750390814),(928,297140067799297395230352220194),(930,193520556793935),(932,297135835857889432578000748568),(933,1414180314733232159),(941,8634112177563386011744),(943,8043744286519219970071),(944,123154966773816),(945,193520556802065),(947,8301998703555718029335),(952,34458075469071241793814562),(959,6510305360),(961,104576031409769848825667615),(962,15052993577442018517068),(963,7018293144695921571928420030791706),(965,50031738740750),(967,193132550029904561722414415878),(969,108207347195519275251580986),(971,6510215197),(972,986407080079966322),(973,12322888965331752706122),(974,196819561537571),(975,10551974509357457203214),(976,30226724537062931430776866),(977,409860005442084886),(978,282280554095039643588122443794),(979,3547457),(980,143617366974359995321851920390),(981,30226724577590380878692386),(982,3449209),(983,32438411829274),(984,544999333566054455),(985,50031738830877),(986,8264979067335235330075),(987,270248416054075421),(988,1693419988130259032),(989,8486484160886587252763),(990,59379802398768),(991,491537),(992,463919145969901590),(993,483345),(994,136351656837180),(995,11807033228537045106794),(996,15089887043596923052066),(997,990912328974418034),(998,111229809408600771780157470),(999,8080367511959618904086),(1000,3383611),(1001,539769061058762446553242501160),(1002,58830382293040),(1003,202317320814639),(1004,13577857567431432994846),(1005,15839617219),(1006,6979977264),(1007,3689565013364829315086),(1008,990912328974811250),(1009,8276050092462848744593839612354630),(1010,916146359274931756155043266610),(1011,846779546565165170),(1012,21475295279),(1013,1008926173902381086),(1014,123159127916625),(1015,1288079525166702606),(1016,8265123216608574701598),(1017,1008926173902274590),(1018,1589427),(1019,262466865186225991416331452422),(1020,7896134288640320413777),(1021,1396182408629731366),(1022,127006613626939),(1024,2629947),(1025,1044962122311065775),(1026,436899197003194416),(1027,436899197472956447),(1028,7464223872398003729398358012690466),(1029,3416379),(1030,1523770),(1031,86322065391674),(1032,1835104),(1033,8523413693231168676015),(1034,927848736225615887),(1036,13893132430),(1037,1013412181276311576),(1038,282280555275775397087943393298),(1039,1585333595798167632),(1040,116561924391106),(1041,14765744323),(1042,127008090284239),(1043,837756952133451792),(1044,1441265691621843000),(1045,12765628834750780792858),(1046,819742001720664094),(1047,8301962661564491620367),(1048,1747463182584512546),(1049,7932888169051205820471),(1050,3813583975953095399874167421898407295639011343),(1051,1040432131183337622),(1052,9150593984536427307062),(1053,3416445),(1054,4026982425),(1055,1117015865104793657),(1056,1017928977057505394),(1057,8043600154838469697559),(1058,8633787858466026315806),(1059,102815008776282),(1060,14430003350),(1061,932341340804694166),(1062,1116994972370288697),(1063,108203104070562660382826534),(1064,13020627127),(1065,842268247806033966),(1066,1040432130981970062),(1067,8043708259925788049435),(1068,15503745190),(1069,1612355193964904486),(1070,67707889516604968001536096),(1071,8634085152673193787434),(1072,16644923506),(1073,157240296464410),(1074,3481969),(1075,123159933321309),(1076,1040445323443552342),(1077,1116992773749678110),(1078,247603725516224686323537100806),(1080,175929981100087),(1081,11807033219734508625975),(1082,86871082672158),(1083,8265069173412978876431),(1084,96218677321870),(1085,74961887246206007857758255),(1086,981897974974750798),(1087,58829979639850),(1088,1116979576859156510),(1089,3416435),(1090,11585073225236054728730),(1091,12618036865563303231567),(1092,13355960682153647882282),(1093,8486322015906839584791),(1094,986391134678106271),(1095,14698438810),(1096,208914994782300),(1097,113810124955694),(1098,517973337956999210),(1099,208914390679612),(1100,1017933926738862194),(1101,202317320814640),(1102,120410953236594),(1104,52174349017582079009859655311515041832),(1106,7600878292671192621082),(1108,481918149437284378),(1109,1013429773462618128),(1110,113812541137055),(1111,1013412181276311568),(1112,8043618185727237677083),(1113,202317387915281),(1115,129205704024239),(1116,842273747041992818),(1117,7342811701981790002521733363228768),(1118,986407080079573106),(1119,1013417130757177430),(1120,1288077324264357913),(1121,837770147146154099),(1122,8634112156672665083962),(1123,16644595826),(1124,53332421525578),(1125,199018786078794),(1127,8634112154473641828406),(1130,66526963753040),(1131,21475328047),(1132,1657384043413250121),(1133,1657384043480358991),(1134,1585333595798102089),(1135,193520556769359),(1136,8486434619096563007647),(1137,6510305368),(1138,1288077325875011598),(1139,6510305359),(1140,1932087675817869326),(1141,1058452577610752154),(1142,123157785346095),(1143,6510313531),(1144,193520556802127),(1145,1425467),(1146,202317321011280),(1147,1017928976990388338),(1148,63229100089386),(1149,14563418191),(1151,94904624852840169098043423),(1152,11409670193),(1153,458769),(1154,11437373169657520209951),(1156,128652524994609),(1157,118761684885527),(1158,1504280895992488006),(1159,57179973812272),(1160,1630431714076123171),(1161,1666456668710273139),(1162,21475319864),(1163,70730425516595134570651674),(1164,1017933376915914866),(1166,972895730301067417),(1167,8043744285425212391538),(1168,1058473471284396146),(1169,842273197286178931),(1170,70730646877534465519370282),(1172,1630361895557636173),(1174,1008919578711621690),(1176,104576326557677773400432651),(1177,1008919578443186230),(1180,12618090908207934595091),(1184,247605539200129040543652315146),(1187,1657383493724545103),(1188,21475827765),(1190,262473514573395310948597170186),(1191,1121523865060548665),(1192,114363101986891),(1194,10551947485560669921311),(1195,12322888959833724805134),(1197,127007955992742),(1198,1117015867520909405),(1202,1504255607157899278),(1204,106665245892762),(1207,927841585306673206),(1208,1013428126947156118),(1210,136351656902713),(1211,1058448728716075162),(1212,193520556793873),(1213,927827291655610446),(1217,208928684867637),(1218,175925820301337),(1219,986403780672577695),(1220,102816485294234),(1221,1058449279075868826),(1222,262466865186225991416331493382),(1225,8670987648019868377263),(1228,8265118744350733107257),(1232,6899906535768877908119),(1239,58830382129169),(1240,14429905055),(1241,1040432681274695830),(1243,13020553358),(1245,13892968607),(1247,43433863667734),(1248,8338914727845095194738),(1249,986406528377864306),(1251,1612398074918617126),(1253,8523413693780991590574),(1254,123155772080189),(1255,129204025663563),(1256,11437373169657520111647),(1257,11437499272096421175334),(1261,106664440488106),(1265,127008760971335),(1266,9150566928848098377817),(1268,96217938911248),(1270,128653464543262),(1276,1657391190574424112),(1277,1657391190574424111),(1278,6510313560),(1284,1121523315976298665),(1286,1013423729169260689),(1287,9150422813659485626426),(1290,7896134288640320413774),(1291,113809185431598),(1296,481938492617252924),(1299,107214665932886),(1301,968375087236792473),(1308,208914390679581),(1309,10884029392041627942946),(1311,103367622207080622914215958),(1312,11437499272096421175318),(1313,9150625516331694743727),(1316,8486430115490425069607),(1318,8265123242997524987979),(1329,411078048925814595148352666896638757109794),(1336,13208337187768711716937),(1343,108211921663782136115421222),(1348,1414189110826254383),(1351,3288653839),(1352,3209985700644520189978),(1356,1008892638462214160),(1360,98967590625448),(1361,1116992772810154000),(1362,262471398731836522570574807046),(1367,118477903405421912725274630),(1369,128656685768782),(1370,1117005969499996217),(1372,1053962166686457949),(1373,932356186828316687),(1376,12765628834200420605963),(1382,14020579451587936239676),(1387,7896044216647773003834),(1389,100615985487896),(1390,9150625516330956480680),(1393,127005942538415),(1395,2031713),(1396,927828391167139870),(1397,123616354679162591376637986),(1398,203417369329699),(1399,981871040697942032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577999,get4 s2577999 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577999 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c22080470a55 0x18fc04783f50166 0x208c12385510b4a 0x175c21a825905ba) (w 0x9a42d180e50292 0x208c1fa88f0808f 0x11c40884350bf2 0xdc0198101116e)) (q (w 0x53417a80030b7a 0x8ec2a0404781e2 0x3c4001888f011e 0x11e023880d0272) (w 0x223a03bc10508f9 0x1ebc2eb4095815a 0x4e4447808f014e 0x11c050c987101a))) (q (q (w 0x3c4001826704d2 0x99c13480a08007 0x23c05f404781e2 0x10d42a181d08143) (w 0x3c402385bd0006 0xa344748434808f 0x2242248150815b 0x2b437480cb0272)) (q (w 0x53406385c5058e 0x3c445b85ef0006 0x2ce02386ed0202 0x1b04513831f12ad) (w 0x17442a180030f3e 0x1bb4059880d086a 0x17140a680f1008e 0x9a407a88f7018e)))) (q (q (q (w 0x16f2062c0f10166 0x34433241018fde 0x175c3ed84b11166 0xae43a381010f66) (w 0x150c30e8619018a 0x203421a8259086e 0x17140a681390166 0x11c3768003018e)) (q (w 0x150c08040c581e2 0x175c069880d086a 0x1cf4059880d0f66 0xc02386ed018a) (w 0x15e2001c13901e2 0x237c0e080b38562 0x16942f8825504ae 0x31e23584d8818b))) (q (q (w 0x7fa080c1cb1365 0x2004386414d8342 0x1b8c2684151910a 0x163401b87a88353) (w 0x10d42a183c907ca 0x13240ae80c48397 0xa44181415d8996 0x14ac26841d1806e)) (q (w 0xbf417f800d0552 0x7fe1e4809907be 0xdc15cc52f155d 0xb761e487ef09ea) (w 0x1b8c29e83b70ac9 0xb9e21a85430792 0x1a2217ec7330da9 0x796139837b03ca))))) (q (q (q (q (w 0x78a17fc6b901ed 0x20c4124373820a 0x12043ee4083842a 0xed634980f686ef) (w 0xf7607a87f50c21 0xbce184830705e5 0x57a183c14f0da9 0x4ce0c081830266)) (q (w 0x20920afc4430ad9 0x6442994181874e 0x100629d85ba8613 0x8440e782b71185) (w 0x73a15bc07d123a 0x73e03e82110cf6 0xe92225c1890fbd 0xe1a13ec3a304fa))) (q (q (w 0x11021d2c4411216 0x17441fc81ff05ce 0x10d41de81c90a86 0x1bec3ac857f063e) (w 0x1cc2c642e78f02 0xe3c15383a087f3 0x113e20486a50f0a 0x1922235c08f0f9d)) (q (w 0x7c044447d806e 0x6840f1401d803a 0x5c609281708113 0x11fe03583850879) (w 0x1b5224cc05d0b3d 0x58436a4145828a 0xb6e16d86d482c3 0x132637580530ed9)))) (q (q (q (w 0xf92267c23b1079 0x8dc31142f985f2 0x95611b825489a7 0x1b5226ac58f0da9) (w 0x1c1436a412d825a 0x7600e80be8a5f 0x11843aa86e505c9 0x5c00682f913fa)) (q (w 0x177c1c6844107ca 0xe362d582e5886a 0xe3a2a5c23b0b8d 0x1f042ef875305ca) (w 0xbe43bb42e5886a 0x1e3a172c2e50eae 0x1eac41e438f801a 0x442b384d08aa3))) (q (q (w 0x11842ef8429054e 0x1b52008c43513fa 0x17542b242a79026 0xb9438185aa8acf) (w 0x2fc00f80ac8af3 0xc6c44382610066 0xcd42ee85cf088a 0x10dc4fe846100e2)) (q (w 0xa343e0842d06fa 0x15be29b856e8637 0x1ed43b44585821a 0x19a44c680be8b1f) (w 0x10d42f4854305c2 0x45608a8adc8b3f 0x1912044c0730111 0x23c418f828d088a)))))) (q (q (q (q (q (w 0x59613381648b43 0x16ae369886b0b11 0x14e22e7c7eb11dd 0xb843c2806b00e2) (w 0x2b02008c011079a 0x175621a80110bd2 0x1c421f8c3f507e1 0x1c6403986d70636)) (q (w 0x222c1e645dd80e6 0x184636686f70eda 0x23c231bc57f0ead 0x15e2322c47f0fc6) (w 0x16941cb45798bba 0xe5e217880b04b2 0xe5a2eec0dd0125 0x24c43c546658a2e))) (q (q (w 0x1c5c38588b10022 0x220c57684350bd2 0x163a33dc343085e 0x19ec03985fb079a) (w 0x150c44184cd15da 0x1ba41a18435085e 0x1a162fd87868cf7 0x1a9c3b981fb06c1)) (q (w 0x4cc4d943618e2a 0x1a9e0fd82188d27 0x1de4381c23b0699 0x1e1e37787750e0b) (w 0x1e23cfc7030edd 0x28ec0ee40798422 0x11fe23f87848423 0xcf20dbc1b70f11)))) (q (q (q (w 0x40434947a9813a 0xff438a4101822e 0x1c6436b870b0d3a 0x72417b83ba87fb) (w 0x1ebe10486428d27 0x4021fec3fd0e2d 0x110405f805d004a 0x10e23d9c4350a86)) (q (w 0x1c7c3ca853d0dc6 0x10d42a183c90f12 0x2fc1fd86928a7b 0x14aa349c4350a86) (w 0x159416387b58826 0x150c1e487190e3a 0x38433147cf886a 0x1c7c2fa85d28fb7))) (q (q (w 0x1f7e02e81f08ba7 0x1a7407089750c85 0x7cc25547e38af6 0x155440587a30e96) (w 0x27c11d87df09ea 0x1cc15e86e88957 0x941a8455580ba 0x19a45768aa486a3)) (q (w 0x1ba41a1865900d6 0x940188035042a 0x1e2c2f4888300ba 0x27c21a842f0b1a) (w 0x6060c086e88f47 0x103e398808b081d 0xd462c683510f15 0xc423efc0dd141d))))) (q (q (q (q (w 0x6f42c345db8bb6 0x110421080270052 0x20da014c27f07ca 0x45c1cc805d0fea) (w 0x1ca42af8738837b 0x1b540ff87b28733 0x1be40e485430ba2 0x1ca418f857f086a)) (q (w 0x1cac36d87230e62 0x12ac17e47eb8e4e 0xb3c20942fd813e 0xae42e182cf827a) (w 0x160400885330c46 0x8241018207046e 0x10b41708031006a 0x112c1b782930b1a))) (q (q (w 0x1d7425586d50312 0x11a417e87550dca 0x1b522e1c09f03aa 0x1d4c3ffc7330f66) (w 0x230a2e1c09f0b86 0x1b54374807d022e 0x15fc37c88d513ca 0x1d443b98769063e)) (q (w 0x202e43e88ee9003 0x170e3f585c31001 0x1c8c3f5c8e70e51 0x204e37185329003) (w 0x8dc11a80190322 0x10fc384878b0b1a 0x1c0438f81a106f2 0x1a4a21fc09f0f12)))) (q (q (q (w 0x1a4e04f84350bd2 0xa6c24680270351 0xef406d86670326 0x16242c886870d46) (w 0x2ad40d0814d02a2 0x1d54372875d0e22 0x170c400809f0d26 0x12360c886fe8353)) (q (w 0x1bc3c583810066 0x6840a88591046e 0x20fc37787750ef6 0x27c0d487530e2e) (w 0x49a0d4c5c31002 0x1e9c0c989e515de 0x10b41c0857f03f6 0x1d443b987690e2a))) (q (q (w 0x4520d4c5c30352 0x72c36a84d9088e 0x1ffc04c81d5137e 0x45448988368397) (w 0x17405d844b0daa 0x1ffc27589490396 0x10b421787a71106 0x1cac36d87230e62)) (q (w 0x1ecc41786d48397 0x1e9c2e385c38d46 0x27c05c842d0f16 0x6a40e582fd0e6a) (w 0x17ac06f85ae8397 0x240c2a1866301c2 0x16be385808b086a 0x19bc1c082370919))))))) (q (q (q (q (q (q (w 0x12362bd87c50cba 0x3842f582050fc5 0x1e9c0198037091a 0x156c216878b0b1a) (w 0x72c2d7809f087e 0x1bf4351443f8352 0x1d743888151029a 0x72c2d7809f087e)) (q (w 0x1cec2a5414d8352 0x54621687a70e4e 0x2904481817f1085 0x164c0a8871503f6) (w 0x5343938773085a 0xcb41f1414d8352 0xf04003417f8326 0x1ba40418683109a))) (q (q (w 0x11a41f283cd004a 0x153436d872b05ea 0x10b43d384350a86 0x1b540208100800f) (w 0x1c02e80bb0896 0x198c36d872b013a 0x1e398825902fe 0xc410a80110dd1)) (q (w 0x4636a805d004a 0x1c3d98441017e 0xbd423484350a86 0x157a003c6db0e56) (w 0x1ca20d4c3a7104a 0x7cc5714007800e 0x198c0c389030daa 0x21520c3c6db0e56)))) (q (q (q (w 0x4540208457094e 0x38442641cb941a 0x61c0e586d506de 0x1e0a68727000e) (w 0x1e2c2c687b30021 0x1dec04f82f508d2 0x188a008c7890e02 0x1334325813d01d6)) (q (w 0x6243d18203046e 0x1b543f488d7042a 0x1604441802500ba 0x1e2c2c687b30f4e) (w 0xbd4234842d085e 0x440e5c09f03aa 0x452008c007029a 0xd7c14c43cd81ea))) (q (q (w 0xc4418787d30ede 0x180418a8329027a 0x1be401282070c46 0x1b54225836f0312) (w 0x171c11b8235079a 0x10b412c87a70b02 0x1c0ea814d08d2 0x1dcc39d876b0dd6)) (q (w 0x19da008c0110ed2 0x171c01582390c2e 0x1ecc3a687a70daa 0x27c0e5842d0f16) (w 0x460a680070022 0x1c008873b0ff9 0x22c2c48728800f 0xe9c1a880118e62))))) (q (q (q (q (w 0xbd4234867b104a 0x4209ec007029a 0x6042c441cb8352 0x1da438a817903f6) (w 0x1c0a6813d0ee6 0x1ad406e8706827b 0x60639881930ad2 0x3844ba85eb0b21)) (q (w 0x27c0d081810cee 0x24a0c0c7310e3e 0x1ba41a182f101be 0x10418881ed0506) (w 0x1b544818663066e 0x604385808b0706 0x6060a68007027a 0x1ba44aa82050d39))) (q (q (w 0xcd4012823903da 0xa66216878b0f8a 0x7b418786790dd1 0x10d43c585e9004a) (w 0x60414c8337013e 0x60609e8007029a 0x7b437480df06c1 0x1b54481866b0082)) (q (w 0x1dcc38a81fb0706 0x1c09e81810e4e 0x940414007829a 0x7b437440838f16) (w 0x1e2c2c6802500e6 0xc7c06284ca827b 0x5362288a42818b 0x6063ae82fd0e61)))) (q (q (q (w 0x72419a85d103fd 0x1ffc21684350afe 0x1cac36d8729063e 0xb3c35c429985fa) (w 0x8dc07b8a630b6e 0x6240188203040e 0x1b542c0836f0526 0x1e2c3d9842d05c2)) (q (w 0x1b9439188570ea6 0x2e40c082990eaa 0xa6637681d508d2 0x1c0438f85550a79) (w 0x1f3c3c182e6859f 0xaf41cf89110676 0xb3c46e88d50dd2 0xb8447883a706ce))) (q (q (w 0xdc04f831f0afe 0x17c42c6805d0f16 0xaf621a85e904b2 0x1b8c11b82350611) (w 0x20fc38b827f0d2a 0x185415e86ef0eea 0x1e2c2c6842f0066 0xaf600382990fd6)) (q (w 0x17a43ac8ac10f1d 0x242aa8069103a 0x163417084351206 0x1c8c37287550f16) (w 0x5e42c483bd076e 0x1d4c38882ef156a 0x2e415e88570eba 0x1c9a034c0070532)))))) (q (q (q (q (q (w 0x1dcc38a81fb0c7a 0x20c2034c29900d2 0x113430185630b7e 0x1cbc16388cb1292) (w 0x1ffc488809f0e56 0xb5421687a708d2 0x171c2e1878a82f3 0x5e439a872310ae)) (q (w 0x10bc0c087a70c2a 0x1c03480b9085a 0x1bc2b7417982a2 0x104c29a842103ba) (w 0xe0c163818d0322 0x22c39783810e1a 0x1e9c39587310e16 0x10b419a83c90b26))) (q (q (w 0x60621786151222 0x1f8a14cc5f50e39 0x17641a580730b72 0x20ac20983630a72) (w 0x123414c82c70f06 0x16342ad80370ba6 0x24440c0809f0f16 0x10b419a87a70792)) (q (w 0x10bc30a84350bd2 0x240c45581268303 0x1e9c3b9871503f6 0x49e0348179085a) (w 0x119c48180e10ccd 0x5e40938181156a 0x11a405c806905aa 0x4042c54069800e)))) (q (q (q (w 0x13d4110802500ba 0x16942a987d10fde 0x27c3a6823b0b8e 0x13444a687b481c3) (w 0xc4192832907ee 0x112c37c89fd006a 0x1ca40d4814d0daa 0x1c8439586db0e62)) (q (w 0x532080c49b05ea 0x88a093c11710b2 0x176c3d2833d01d2 0xebc18a8329036e) (w 0x10b42a282e1103e 0x53612c86330be2 0x534377877510d9 0x40409388f2829b))) (q (q (w 0x1ca40d488e28203 0x8dc11a810e824f 0x23fc0c4852102e2 0x1b542c585c70fd2) (w 0x1ecc3d385810a8a 0x1e243a68795085a 0x43e04f81d508d2 0x854374806b0299)) (q (w 0x81c11b802500ba 0xd4018858d0406 0xdbc149818902e6 0x27c08787b30daa) (w 0x7540038101024e 0xc541c5403180d2 0x19d4259889b00ba 0x80c103824f1366))))) (q (q (q (q (w 0x1ecc0de809d03e6 0x1874397872b02d6 0x10b43d385c704b2 0x1f6c42640358e42) (w 0xdbc0c486210056 0x1cc421680350daa 0xc416a872b0db6 0xbfa015c00700d2)) (q (w 0xd63d2864b0df6 0x40622d845d098d 0x7b4374806b006a 0x81c11b80250c3a) (w 0x5cc12c858d0406 0x1b541b782930312 0xac04f80e10f66 0x754003803105aa))) (q (q (w 0x4ba015c15100d2 0x72c03440318082 0xd600382d50056 0xac38f85550b19) (w 0x2a8a070c035000e 0x9641fe817f01b6 0xb5441f897503f6 0x36e00380e10056)) (q (w 0x43e38b88390b11 0x66449087ad092d 0x255454881050aae 0x1144087855504c6) (w 0x197c06d86e9013e 0xb54228803501c2 0xd60158069000e 0x104c37485351209)))) (q (q (q (w 0x283402082bf03da 0x164c0c681910cc6 0xe0413f89030daa 0x22c1c181cb085a) (w 0x1cac36d87310e16 0x1e0158069000e 0x9402e807310d1 0x36e38f878b0b1a)) (q (w 0x1d82041c08312e9 0xdbc2c486d50062 0x209414e83a70106 0x16ec57585b28063) (w 0xb841fb832900d6 0x1c7420588d50b1a 0x80c10387190dae 0x20e04f81fb107e))) (q (q (w 0x1ba404183f9021d 0xac03480db0062 0x1b62018c007006a 0x1a40038031027a) (w 0x10410a40078056 0x1b5402e875f0cd6 0x7ec1c182191206 0x1c39387730e2a)) (q (w 0x46a003c0690056 0x9da015c3170812 0xac100853b0772 0x50c29b85768063) (w 0x1a606482d2806b 0x2142041c61d0189 0x64410840c583e6 0x1e12064c237046a)))))))) (q (q (q (q (q (q (q (w 0xdc2f886490056 0xf9417c82590882 0xcc01b86fe81b7 0x1c241f2818d0322) (w 0x169412a808281c3 0xe601c844a8107 0x4aa087c7f509b5 0x1c29480b9012a)) (q (w 0x49e0d186f4812b 0x1b52097c0730d4d 0x684120413d8ca2 0x50e398871f0d6a) (w 0x236a0a6c8770895 0x1c320b8c45b08ba 0x3ac23140c98192 0x1cc42c584d282e7))) (q (q (w 0x70436a87890e02 0x8e40ec864282f3 0x24612c85a50122 0x1dd437780b90299) (w 0x60603780c0829b 0x17404782950dd1 0x22c4df873302de 0x11020d1c7230e16)) (q (w 0x39c2ce41a988d6 0xf9423e8440836f 0x105c1b68022837b 0x110c2e34023882a) (w 0x72e12c85a50832 0x137c012829f106d 0x290c04783ed029e 0x53e46381170f66)))) (q (q (q (w 0x110c06f8517030d 0x45436a85290526 0x14a206fc09508ae 0x1c06f88c70396) (w 0x37c463835a822b 0x145c40d41878886 0x6243f481790412 0x16942c086d50b8e)) (q (w 0x11a412c842d029e 0x4540c388c703aa 0x1c06f8529012a 0x1b6c093872281bf) (w 0x71421083e50882 0x12740a141158162 0x1b4408a41278886 0x49c102826d03f6))) (q (q (w 0x10b42d285450f8e 0x25400383db04b2 0x6aa08ac0df0a52 0x160c0ee810d0002) (w 0x9140c885330ad6 0xe0438687711292 0x1cc4385808b0346 0x1c234872b0db6)) (q (w 0x16941be853f022a 0x22f2000c0df04b2 0x1ba402e85eb07a6 0x9b40fd812f0432) (w 0x1c08a80010db2 0x606f8529012a 0x1f82020c04106b9 0x37c36c410d86ae))))) (q (q (q (q (w 0x1cc424e872e822b 0x49e2eb84430122 0x1ba429487df081d 0x49c22b80010cbe) (w 0x37e04a80df022a 0x864093c1fb04d9 0x1ba408a807301be 0x25400084570cbe)) (q (w 0x2094011810c81bf 0x5c028878e8047 0x110401484210016 0x1b6c3b8816f07ca) (w 0x86403982f50e56 0x8c3748073024e 0x1c06f88c7022a 0x60008529012a))) (q (q (w 0x1eda003c9170ed1 0x15a435a40238472 0x1bc43b585328053 0x2a3c35f4095813e) (w 0x9f4141885b020a 0x37e012837d0c12 0xdd403582e31319 0x2fa086c0090cb2)) (q (w 0xe0c06441158066 0x1c6c0d0838103f6 0x9642d2877d0dee 0x1d2a064c37d0a7e) (w 0x1f442f2883b01e6 0x3ce11d85a50b4e 0xedc1de832b0a0d 0x12f430e86330c7e)))) (q (q (q (w 0x1cb424184eb04b2 0x4be39586db0e62 0x6640a1ca2b0dd1 0x82445083b30d1a) (w 0x6441b381f30406 0x9fc38b86330a8a 0x964216813709e6 0x120c11d842b0f62)) (q (w 0x1ddc47684eb097a 0x1ca437787750ef6 0x53e000849b15ce 0x5be09d84b50941) (w 0x70c25988d90d49 0x1e443ca889702f3 0x18fc30e87890e02 0x1bec157418784b2))) (q (q (w 0x13ac4a4851f093a 0x4dc48a8125030e 0x9642d2863f0476 0x4be0a78001025e) (w 0x49449483630801 0x13cc4a48489047e 0x18fc304861504fe 0x4dc24785a50c66)) (q (w 0x9641be842f0476 0x1dd43bd877709d6 0x1d6c3bc87290dde 0x4be000814f025e) (w 0x6400481a50069 0x904074816d02a6 0x150c011841106e2 0xb042168545086a)))))) (q (q (q (q (q (w 0x4dc3e186770936 0x131423640238e62 0x24a427685bb090a 0x112431c87250386) (w 0x49401187950966 0x9fc432860b0c32 0x1cc411d8437026e 0x8e3c487010f22)) (q (w 0x216c296810503d1 0x24741cf82830676 0x3dc2ff86e900fa 0x213410384b70972) (w 0x10ac4a481f30116 0x18cc304862b0a0e 0xdf424183a70b4a 0x1b6c39684bd04b2))) (q (q (w 0x50a01ac4eb0e56 0x228428281990bfe 0x1bdc28b84bf01ee 0x1f60ad845d0476) (w 0xd9c0cc83b30285 0x120c3dc88a10f3a 0x18cc36c807d0a2e 0x10b42a2837d0c12)) (q (w 0x80c0fd81f3024a 0x13cc174845d04fe 0x8ec12c863f0a3e 0x12cc09b802309d6) (w 0x18fc104851f0cfe 0x8ec275825904fe 0x40978023006a 0xd608387fa8047)))) (q (q (q (w 0xcc0c8818d0dfd 0xb7c1ca407d8e12 0x14e42ec40f7804a 0x8c43041078696) (w 0x2740858586824b 0x22c2fd89d1120a 0x439687270e16 0x64c457412f8046)) (q (w 0xd1c2c784b313f2 0x1cbc39687310126 0x41a0a1c2590c3a 0x20ac20983e107fe) (w 0x242f48033058e 0x110421a8543017e 0x41c06f8722820f 0x50c22080bf00ba))) (q (q (w 0x1c9c39784350a86 0x436d87310e5a 0x37e1bd8023024a 0x1a2c2ee83470b1d) (w 0x27c3b9827f0412 0x41e11d81350476 0x1f7c3e040df81be 0x2b616380ad0176)) (q (w 0x198c25182bf1419 0x6340c881931282 0x12cc4fd89f90daa 0x24c04e80ad10ae) (w 0x1c9c395861d0172 0x9642d287311292 0x100c06e869e8127 0x1c8a056c8c10d06))))) (q (q (q (q (w 0x24c05f80ad01ee 0x1cb4393872f0732 0x150c12c85f10dd2 0x10bc30a8107086a) (w 0x24e092800101be 0x2b60ce853503bd 0x1b8c2c380350a65 0x27404c80ad00de)) (q (w 0x238c1d383a4806b 0x37439440ad87f6 0x11040318683015a 0x1c342218245006a) (w 0x1c9c385808b1292 0x1cac36d87310e5a 0x9642d2837d0a7e 0xd601180930002))) (q (q (w 0x37e458809f10e5 0x243c782dd0e29 0x764075804d0032 0xde42a080bf1152) (w 0x21c06f818f0882 0xd411d891512ea 0x1f1c21a854306f6 0x24c09282590b4a)) (q (w 0x1cc44a4812e8033 0x37c2fd86d8806b 0x14fc00c86e9006a 0x10d41be85a50a86) (w 0x147a00cc09304b2 0x9fa01ac45f08ba 0x8c463804d818a 0x1bd2043c80d0476)))) (q (q (q (w 0x24e21083e500a2 0x1c2c36d841f0162 0x1e4a058c72300ba 0x1c3414185a50c0a) (w 0x10641b684430f32 0x114c16c82790162 0xa543e582ed088e 0xf6c00083551382)) (q (w 0x1cc439080230032 0x23c043808b0e16 0x1440ce85348163 0x9fc210853f048a) (w 0x2c4374807306fa 0x1cc436d872b0046 0x22c38580010e5a 0x2c62208051810e))) (q (q (w 0xce43f0841d0d3d 0xf4c042872905ae 0x18c45e8683074e 0x270422980b100ba) (w 0x1c8400c80230002 0x66043808b0e16 0x14400c87130dd1 0x17b200cc0870e16)) (q (w 0x9642d286d910e2 0x148a00cc0870032 0x1f2011c3bb139e 0x1c5c070878b0012) (w 0x1bbc3ba87530ed2 0x17542cf40518e52 0x1834576875110ae 0x2e4230838506fe))))))) (q (q (q (q (q (q (w 0xdf431584cd0ba2 0x150c2be806b00e2 0x2160a686e9086a 0x5c2043c1471541) (w 0x3cc2e3408b8dba 0x1cd4391887d0476 0x37e0fe831f0163 0x12ac2e381630da9)) (q (w 0x1cf43a987690476 0x64412b40eb8e52 0x5f4106808681e7 0x23d40c2872f15c6) (w 0x45c24084950996 0x21c07a8802810f 0x17f42fb88650ac2 0x1b6c39383fb0236))) (q (q (w 0x62440240878e56 0x302083c4ab0daa 0x26c324805f006e 0x17c43181f080bf) (w 0x1bac0e7868b0772 0x1a9202fc3a70ed6 0x3c30686f30556 0xac02f86d50312)) (q (w 0x17342fc86350236 0x171c2d285ad0aa6 0x1cec375876b0476 0x1d42007c087020e) (w 0x8ec393405f8162 0x169442c85c70efe 0x21436a8259022e 0x3ac06f805f001e)))) (q (q (q (w 0x6843a5400f88d2 0x10b418f85450e46 0x1c9a02fc96f03fa 0x15b436c40858efe) (w 0x7d404a4087813e 0x9fc0c8818d00de 0x1c542b6870901c2 0x22c11d80870dd6)) (q (w 0x8ec0434095810a 0x17c04280950ea2 0x3e00c800f00a2 0x23ca028c31f0e45) (w 0x17e0fe80510956 0xaa415888f50875 0x542043c57304de 0x17e075805f0efe))) (q (q (w 0x256028831f1015 0x602058c1f701e5 0x2543bf40df806e 0x1dac37580e0812b) (w 0x15543cf40eb8e4e 0x1bac00c84ff01d6 0x1d4439387150ed6 0x25602f800f012a)) (q (w 0x1c5c2c685550e09 0x1ca437787750ed2 0x13fc007805f012a 0x6cc2f9400f8032) (w 0x1443bf405f8236 0x109c2fc8498812b 0x2b2075c31f11e2 0x41e04a80f3813e))))) (q (q (q (q (w 0xa4420983c90a55 0x72416385430872 0x1cbc21a8461050a 0x1b6c396872300a2) (w 0x1e14214411b8e56 0x1ac086855d0a72 0xb841fb801b0012 0x102c1ba858d0f16)) (q (w 0x177c24d8095013e 0x18ac57684350bd2 0x10a2086c34306fa 0x16ec3c286370512) (w 0x6c004806b0a72 0x16343c582e107ee 0x46c04f840b06ea 0x18ac2668aed021a))) (q (q (w 0x10d41be85df0bd2 0x3c08386e90686 0xaa421e81bc8013 0x25c01883c5050e) (w 0x6440c685e30136 0x24540158087026a 0x1bac27f823b026e 0x11840e483670ed6)) (q (w 0x168424d84350ba2 0x18742f885a50936 0x10d42ef85d104b2 0x12044a740318dd6) (w 0x8ec23c8725122a 0xe9c018876f020f 0x1d4412c84610b4a 0x24393876d03fa)))) (q (q (q (w 0x17a004c019001e 0x3e18f823b07f6 0x3e00787350255 0x252018c8070dd1) (w 0x3aa007c009001e 0x25404f823b07f6 0x1d2c0dd811e80bf 0xcd42a2891509ea)) (q (w 0x191c0c8818d0f4e 0x8ec55988970f7a 0x17c3ac875510fa 0x24007809503aa) (w 0x179c39440098dda 0xcf2004c0090b1e 0x212007c31d0632 0x3cc018405f80a2))) (q (q (w 0x1f42d8403180be 0xe9c2e8805d0ebe 0x118421a80e100de 0x1dac0fe87510e2a) (w 0x2402f80310dd6 0xb454c86a88063 0x1c5c42e878b0122 0xc439487530ed2)) (q (w 0x152a004c0b90012 0x16944068009111e 0xb63ff808f04b2 0x203401687350ff9) (w 0x36c05d8134805b 0x1824239877d0476 0x1e1418d403186fa 0x4dc2df86a480bf)))))) (q (q (q (q (q (w 0x1bec3488985077e 0x5c41d382b7020e 0x18742d2831f0afe 0x2034095832704b2) (w 0xc041f240958032 0xc4075c4350ba2 0xac01a805e81e7 0xdc01985390476)) (q (w 0x17c4146893901d6 0x10d42ef82590c7e 0x182423980f3021b 0x203404a86e906fa) (w 0x1a2204ac6e7005a 0x1c8436f810d11f6 0xb404a87430e6a 0x3ce004889d012b))) (q (q (w 0x1114035843d0f09 0x14c322857e821b 0x1cac3968051051a 0x10d42e882590be2) (w 0x46e1be860908e6 0xc4146810d00a5 0xc7c2bf88f102e2 0x1ba4239811b01d6)) (q (w 0x18742e8860901e6 0x96421a837d0be2 0x2404a802d07b6 0x8ec5108746805b) (w 0x208c02384af07ea 0xb413582670e42 0x31448a402d8012 0x1c8c12c85a50063)))) (q (q (q (w 0xb6408802d0e6a 0x101a029c0930881 0x20d429c8261062e 0xeb449c86250066) (w 0x1cc47285fb01be 0x1c8c3858579051a 0x2e439586db0e5a 0x177c2a182590be2)) (q (w 0x1e041cb4093886a 0xe6c1eb8080812b 0xd406d40eb9092 0x96431f80730476) (w 0x192408a853881e7 0x36c3c2893900e2 0x1c642bc828d0056 0x2e423980f30e36))) (q (q (w 0x177c2a182590be2 0x4361be8609086a 0x96430e815d04f5 0x1f432480be822b) (w 0x37e21a854301be 0x124208dc02d0db1 0x4ac39784790562 0x23c420280870c1e)) (q (w 0x24b4028802b0162 0x11a41ed84ff0e56 0x17c42d280b901d6 0x10d42e882590c3a) (w 0x46c00c8009005a 0x126c0458664810f 0xe408380948173 0x22c18f82590b4a))))) (q (q (q (q (w 0x3b428086fa8073 0xe9c01c40ed81d2 0x21c05c857f01da 0x41a01cc0190236) (w 0x1a1c0fa83d70f42 0x23bc09b8915080a 0x1c8c37285e10cca 0x9642d280390eaa)) (q (w 0x11fa01cc0190236 0x24cc4b780db0056 0x1c4438c870b0dae 0x10d42e882590be2) (w 0x14c3e48784810f 0x1441f5802b022a 0x9642f8872b0db6 0x39c079405380e6))) (q (q (w 0xdf429f80530112 0x1e3a05cc073071a 0x25c11d87bf0016 0x1c8c37280890a2e) (w 0x23942fd80170172 0xdf42a1853f010e 0x11a401c86e9086a 0x241ed801909fe)) (q (w 0x23643a44039805a 0x12a422084b100c6 0x7ac03483e9011e 0xe9c1bd82590c3a) (w 0xd9c2a8874880d3 0x11e4034872e8173 0xd9c05c82a5090a 0x2c4478869f07ea)))) (q (q (q (w 0x24b402883eb0056 0x13fc39586db0e5a 0xdec12c85f10b4a 0x1992034c4550db2) (w 0xe9c12c85a5020e 0xc7c04580db8afe 0x5e2034c6d900d2 0x22e47781370162)) (q (w 0x1d5439186e50cca 0x169436c80690eae 0x1e3a034c2590c3a 0x5c04b823b0f7e) (w 0x17ec372800b1492 0x21c086808911ca 0x14fc03486e90126 0xe421a837d0a86))) (q (q (w 0x5e01680090032 0x5c01689c30011 0x21e04386e88073 0x5c403e80e902e5) (w 0x1cc1f2803700a6 0x113a029c2590c3a 0x86409b88ef0f92 0x14c3aa87230dca)) (q (w 0x96421a85f10bbe 0x1ba404380730352 0xf6c27f84690072 0xe600c802d0012) (w 0x14e09180e70b09 0x1f61d0873903f9 0xf5c42188e30d19 0x14c0f14087874e))))))))) (q (q (q (q (q (q (q (q (w 0x14e0d08a41012e 0x11a441283cb0501 0x99407c40939032 0x21b2079c26b04e2) (w 0x18402781c7090e 0x182410f84dd09b2 0x10b42a2837d0c56 0x10242b3404f80ba)) (q (w 0xd942e088970692 0x1f9426e816f0436 0x18fc0d0844911f2 0x18541be862b0a7e) (w 0x1bac04b809b085e 0x12cc46c809f0ed6 0x1db204bc2590c3a 0x25744fe409f815a))) (q (q (w 0x14cc1d380870916 0x1b8c22f81c7009e 0x11240aa813f09b2 0x18242b681a102b2) (w 0x18c037837d0c56 0x1d8c01d404f8882 0x14e42a486a511e2 0xafc28e403b8a62)) (q (w 0x21e1a282b880c7 0xcc05f801f12c9 0x1c9c4bc8662803f 0x1b1c4bc865a81f3) (w 0xa340b8825e821b 0xeb41d4831f11e2 0x47e57487f08237 0x9c4219803f1031)))) (q (q (q (w 0xc843cb403f84e6 0x48e331869f0e46 0x13ac4e980c70a0d 0x17403040c78342) (w 0x164c42281a11482 0xdf43158609085a 0x44608886d480c3 0x1b52092c14b0da9)) (q (w 0x60c36a412f82fa 0x45e08b86d4826b 0x1b5201ec03d0da9 0x44c36a413f82f6) (w 0x50e0ca86d48227 0x1b520a3c8790da9 0x5ac4e5414b936e 0x53e45686d4829b))) (q (q (w 0x1b520a8c9db0da9 0x27a436a41599326 0x57642586d482b7 0x1b520b1c8030da9) (w 0x282436a416b852e 0x40e08186d482db 0x1b520b9c98b0da9 0xccc36a417992ee)) (q (w 0x5f64dd86d482f7 0x1b520c0c8e10da9 0xb3436a418391d6 0x63e45b86d4830f) (w 0x1b520cac8330da9 0x32c36a4197832e 0x1e603c86d48197 0x1b52099c1330da9))))) (q (q (q (q (w 0x10436a40438086 0x59613581648083 0x5fe0bf88270781 0x243a0cec8270d05) (w 0x64c25241a38646 0x120c0c981a2834b 0x68e39687230cc6 0x13620d4c1930a05)) (q (w 0x1a0a0d5c45f08b2 0x1a7a0d9c1f901ae 0x1694164869500aa 0x173c364405584b2) (w 0x2408f86c88377 0x33c06a81228013 0x1b241d785aa81ab 0x16ac36441238da6))) (q (q (w 0x7160d28380837b 0x8d409080e70421 0x9fc34a89d3046e 0x18ac0d5842d0b26) (w 0x4aa073c1a106fa 0x13ec3fc412182ca 0x1ca400b86bc82cb 0x16ec154843a8397)) (q (w 0x69434a41cf8b96 0x120c03041a58366 0x48c0de86e9074e 0x1b4c36686bd10d6) (w 0x18609081d50032 0x4e43318a170239 0x1cbc39488f90576 0x96430e81d50e5a)))) (q (q (q (w 0x22c2f741238242 0x169440885c501ca 0x6840d582590c3a 0x4841be862b0246) (w 0xafc09d88888117 0x2c15986ff00a6 0x17ec04480250136 0x164c19a807311ca)) (q (w 0x1ba42178615085a 0xdf431581a10356 0x4ee46c83b48247 0x137416183630c81) (w 0x1d6c288804901be 0x24437784250ea6 0x10bc30a81d500d2 0x18ac0d081ab07b6))) (q (q (w 0x2e2034c12106fa 0x15fc058802b090a 0x1adc36187cd11de 0xdec03486cd0d92) (w 0x96430e85f10b4a 0x6840d5806109fe 0x4840e5837d0c56 0x1bbc070875280d3)) (q (w 0x6840d5801700e6 0x36a00bc37d0c56 0x5c36486c315d2 0x6ac04a80690dd2) (w 0x18ac04581cb0342 0x5e030812106fa 0x2144658a170845 0x2314397872901f2)))))) (q (q (q (q (q (w 0x10bc30a82590be2 0x13a030c0170242 0x48407681d5012e 0x13c3dd809e809f) (w 0x1a63a58768809f 0x2c4034804f0245 0x9642d2809501da 0x5c090842d0a8a)) (q (w 0x1840dd80610342 0x2600b8009002e 0x198c09c803d0239 0x1cbc39482bb11f2) (w 0x96430e81d50e5a 0x1e4200bc0090242 0x29c0af404f8192 0x1741b94061811e))) (q (q (w 0x484449815d060e 0x137415f83f080d3 0x13c063826c810b 0x96431981d5024e) (w 0xdf4315842d0b26 0x13bc09d404f8242 0x13640b784b311de 0x10bc30a861d0892)) (q (w 0xdf431581a10356 0x25e12c85a50162 0x251c053c18d0165 0x18dc3ab808303ea) (w 0x1874076809701ce 0x13c27f809504b2 0x184216859300d2 0x5c09081a10012)))) (q (q (q (w 0x14440428048809f 0x18402784250eb6 0x10bc30a837d0c56 0x5c0d080090242) (w 0xaec12888ee8093 0x25400482590c3a 0x22ec00b81210092 0x5c024808b012a)) (q (w 0x26090842f0c2a 0x69435e85270031 0x90c33a40178012 0x7e4048868e8093) (w 0x2202027c0e70d9a 0x112426c85270032 0x13c0d0837d0c56 0x5c09080950012))) (q (q (w 0x18611d836a809f 0x35c26784ad026d 0x26027800901b2 0x9642d2870d0bd9) (w 0x260048016809f 0xc54012830d0e45 0x18c414182bf05f6 0x42430388cb0fae)) (q (w 0x187439688c50e5e 0x1824216858104b2 0x484217861506fa 0x145c00440178012) (w 0x2c0294009802e 0x1cc47285fb0136 0x8e4316400b8112 0x4027854710d6))))) (q (q (q (q (w 0x11a407381fb03aa 0x285c1d586568003 0x166404983a71332 0x204a00bc493104a) (w 0x8ec070818d043a 0xe437787530336 0x6ac21685450012 0xe61be862b0342)) (q (w 0x4dc3e680a711bd 0xe436486b70d86 0x18742f8800908d2 0x7d40fd812104b2) (w 0x285c340403983ee 0x2c030813708c6 0x75401c80170dd2 0x9642f885a508ae))) (q (q (w 0x6842168593066a 0x39c0fc8121012a 0x24406800108d2 0x2440680010a4e) (w 0xaec0fc819c8017 0x96430e872900aa 0x694090872f0016 0x18a409740178016)) (q (w 0x4dc23181850272 0x19b201cc1950342 0xf402181e30602 0x4bc2cd8105004a) (w 0x118c0c281930272 0x17442168593026e 0xe437481a1086a 0x2005c0170016)))) (q (q (q (w 0x2400b800b0a4e 0x2e07481b68003 0x7d425982451011 0x6243f482930706) (w 0x2423486db0e5e 0x412c861d0b4a 0x6ac33240098242 0x5e1be862b0342)) (q (w 0x5c0d085451511 0x6000842d0012 0x1cc4008817f0d79 0x2612c87290032) (w 0x6439881c50d79 0x27f41b484ba8023 0xac423c40178aea 0x5c3d5832908c2))) (q (q (w 0xd3412186e10c5e 0x1b6c394800909fe 0x2c400880098e56 0x48439782590b4a) (w 0x2c4004852703aa 0x48439782590b4a 0x2452004c1d50002 0x2412c85a5024e)) (q (w 0xd4c02c40118242 0x10427b841b07b2 0x42c1458470802f 0x67c1c484bf0f1a) (w 0x1d043818405065e 0x151407688ef031a 0x4dc1be8609085a 0x7d431f823b006a))))))) (q (q (q (q (q (q (w 0x9642d2891503ee 0x1e340eb8a7e8073 0x1c0c10e84bf0c06 0x3b401c87410b7e) (w 0xdf4304842d0a8a 0x18fc11d8035026e 0x9642d2891503ea 0x4004801109fe)) (q (w 0x73c55940398242 0x1a443398461002e 0x13043a38ab90d62 0x103420283fb0812) (w 0x1efc3a085bf0e06 0x4dc27f80ed11de 0x18fc01a84350ba2 0x9fc0fa823b04b2))) (q (q (w 0x440908001099e 0x1e1c004823b0072 0x13fc09080090002 0x145c00440178022) (w 0x1a643814017802e 0x24406e86b10d56 0x13fc00b80090002 0x1c0a01cc1210022)) (q (w 0x10636786b70d96 0xd4348867d0e05 0xe401ac23b099e 0x13fc02082590c7e) (w 0x48400080090022 0x96431f80348073 0x48400b800901ae 0xe4000801109fe)))) (q (q (q (w 0x261c1874c8003 0x10b419a80270039 0x5e00086d88023 0x19aa00ec8190295) (w 0x12013c76f0576 0x17bc4068811135e 0x7600e8a170242 0x214201ac14f0255)) (q (w 0x1b040a54039841a 0x21d409b40418032 0x6435e8041142e 0x104293801c8083) (w 0xb7c327401d82fa 0x1bb451f85ec8083 0x2132021c05d15b6 0x145c00e404f81ae))) (q (q (w 0x34407c401d901a 0x7401685bc80a7 0x1dfc38a402d802e 0x5c4d8802c80ab) (w 0x2854067897a80b3 0x1abc06782ea80c3 0x1843bf87970236 0x18742f884610392)) (q (w 0x1a621a85d104b2 0x1fb447780d112f5 0xb400e831f00a2 0x21642a58ad680a3) (w 0x1184034811700f2 0x7412c85a500a2 0x126c02c86e9005a 0x18a203cc01715ce))))) (q (q (q (q (w 0xb403f88c300fe 0x1840e4407f802e 0xb4028801d08c2 0x6440e1406180fe) (w 0xeb403487d50d4a 0x11cc2bf88f102e2 0x18743048061063e 0xa9c12c837d0be2)) (q (w 0x1e422b807f0dd2 0x18600b802d003a 0x9642d2873d0061 0x184018c7170e52) (w 0x13ec43d40618002 0xb400e806109fa 0x165203cc07f0dd2 0x7042af83b1046e))) (q (q (w 0x15fc37c87dd0252 0x1e418f836f0526 0x62403f86e90002 0x145c391407980c2) (w 0x1c0408a4083803a 0x20c18f81890df2 0x1e6030807908d2 0x82a042c08300c1)) (q (w 0x4543c284870b2e 0xc7c2bf87dd0a12 0xdbc14981c10c02 0x62412c861d0202) (w 0x160400580850113 0x13fc21a842d0bf2 0x403f86e900f2 0x18603088ed00c2)))) (q (q (q (w 0x23c444e805310cd 0x1841bd8a270e46 0x7412c85f1005a 0x41c06a868280a7) (w 0x11840348509074e 0x96402885a50be2 0x164573801d0dd2 0x45c4ad402d805a)) (q (w 0x7402c8017005a 0x5c28b8052805b 0x2c0444051805a 0x10d421685f90b02) (w 0x2b9c27f80830002 0xb601680510dd2 0xb601680010061 0x68a018c0190b79))) (q (q (w 0x740168731009e 0xa60d48028803b 0x175c13d87af0959 0x169401680d70886) (w 0xb4069802904b2 0xb406c8031003a 0x7601685270062 0x2402014c5270059)) (q (w 0x132018c19302b6 0x1af2026c0d30886 0x6400086bb0ffa 0x13400b4001803a) (w 0x3cc014802d0002 0x60168527003a 0x2842de4017842e 0x200cc0011246)))))) (q (q (q (q (q (w 0xf9c2eb401d8306 0x740a880a9030a 0x2252014c001024a 0x2016c777084a) (w 0x146c0f0404d9246 0x2424339827b0ec6 0x13e12c861d0be2 0x1de2028c3f51471)) (q (w 0x6bc000402d805a 0x166092800080a7 0x2030c0a90001 0x8940004069844e) (w 0x1fe052800080f3 0x2041c2290001 0x8bc0004085845a 0x22e11880008113))) (q (q (w 0x502048c017034d 0x5140004093802e 0x25e1258000812b 0x204dc017101d) (w 0x210400040a1908e 0x29e27c8000814b 0x2054c0170ce1 0x58400040b382b2)) (q (w 0x3264b48000818f 0x2502067c1ad0001 0x1f9c00040d1802e 0x35e272800081ab) (w 0x2051c0170145 0xc1400040db90a6 0x3860b5800081bf 0x2073c8b90001)))) (q (q (q (w 0x5cc00040ed836a 0x4060bc800081f3 0x2083c17b0001 0x143c0004109930e) (w 0x46e0d88000822b 0x2091c1870001 0xfbc00041258a26 0x4a64c48000824f)) (q (w 0x209bc18f0001 0x524000413b911a 0x32e06580008283 0x2055c0ab0001) (w 0x268400041458a5e 0x4b609680008293 0x20a7c3d50001 0x5c0ab400189aa))) (q (q (w 0x5e00b804882af 0x62024c1470205 0x10b419a811d004a 0x4a406380488033) (w 0x17ec472808f004a 0x660788018818f 0x1b62094c89907b9 0x10b419a85bd018e)) (q (w 0xa4229810f0dd2 0x46a00cc0470032 0x2142014c20f0222 0x20c11985bd056a) (w 0x20443fa801901e2 0x11e07d824c8033 0xc3a045c7f50115 0x5c43aa40c7942e))))) (q (q (q (q (w 0x1564b78054821f 0x16609c805910bd 0x1d7a088c7f50105 0x10d422085e90cd2) (w 0x3dc47241478dd2 0xeaa07bc42d066a 0x1e3c29c82e10f0a 0x1d7c03580710dae)) (q (w 0x2f42fd80bf0036 0x10b419a86e9028e 0x18ac26682590be2 0x24440ff401b86fa) (w 0xcd418f857f11e2 0x174412c85f1085a 0x43c21b8619086a 0x28a035c2590c3a))) (q (q (w 0x12c037832d0f2e 0x285c05f83e50cd6 0x4e4010811d004a 0x1dbc22488f91196) (w 0x10b419a87150eda 0x115409184370c32 0x18e40aa80a88043 0x232457687f711f2)) (q (w 0xc941d3839f0676 0x1bc3bf88e307f6 0x18ac17a83e500ba 0x12e04e809906fa) (w 0x42c464884f03c5 0x1e04187803b057e 0x23e418a83290df6 0xa0c08e81390efe)))) (q (q (q (w 0x12c01280bb0c9e 0x9642f8842d0b26 0x115409184370c16 0xee010809d0132) (w 0xafc18a80c70cc1 0x233c465877f12f2 0x17c42e2803b0e3a 0x48c21b861904b2)) (q (w 0x84056802108aa 0xb142c185648077 0xeb41d481bf0122 0xd6416888cb09ae) (w 0x3dc04c871d119e 0x133400d86110686 0xbd4010803b0dd2 0xdf431584370c32))) (q (q (w 0x254200dc4550246 0x211418a849f142e 0x1fcc36789ed021a 0x186412c85f10d9a) (w 0x6c22a8123086e 0x9408e401b8032 0x862168335017e 0x208201dc0f50245)) (q (w 0x1241d1817705e6 0x25c286807b08ca 0x246434d80b7016a 0x1e405784e309ce) (w 0x12e053808b0222 0x6c01d845301e2 0x24a00dc5290032 0x23640a985650ae2)))))))) (q (q (q (q (q (w 0x23e425987d5080a 0x1dbc01588f1003e 0xcd43a8876b0eda 0x96430e85f1085a) (w 0x249200fc4350ba2 0x1c618f806f9566 0x13b406884870025 0x1124009c155038e)) (q (w 0x2acc3ac8acd09e2 0x43c03583250eae 0x18fc30e84550246 0x1dfc21b860b04b2) (w 0x2b403cc09d07f6 0xbdc1c7409186f6 0x26404e83cf0722 0x1a141a1807311ca))) (q (q (w 0x1c407480910dd2 0x1dfc1fd832d055a 0x177c2f4807d003e 0x10d402a83350be2) (w 0x47c091842d04b2 0xac4538407188aa 0x1db401588f10172 0x182c2f887510dd6)) (q (w 0x10b43d380b1086e 0x24612c861d021e 0x244056808f0039 0x111c12c85f100fa) (w 0x15427f837b0246 0x1f629480190036 0x1f437485150001 0x1f600d801900aa)))) (q (q (q (w 0x30404780250259 0x121c05c4091817a 0xac259894711b2 0x1db43b7857f11e2) (w 0x17c427f87510dd6 0x96430e810f06f6 0xc94559861e8057 0xfec156831f0127)) (q (w 0x43c01587390efe 0x18fc30e85f109fe 0x13243a8402b84b2 0x1dfc1fd80928133) (w 0x18fc30e810f00d6 0xb941d6809904b2 0xac37485fb00e6 0x13fc02a842d066a))) (q (q (w 0x6c038811f00fa 0xe8a00dc5290032 0x1744cc81db138e 0x404881070dd2) (w 0x10dc3d383350c16 0x1c5c0918447085a 0x600d87770d92 0x9444b83df017d)) (q (w 0x4e4165811d002e 0x1de43ba802d0a22 0xac0a7834c8057 0x1dd4364852909fe) (w 0xcd43bc87690dde 0x10dc30c82590c7e 0x421687a70162 0x600d87170032))))) (q (q (q (q (w 0x1da00dc4550165 0x2ae4478402b8506 0xac09a40558eb2 0x285c15f81390626) (w 0x112401388cb11f2 0x9ea013c76d0ede 0x16ec3d084870dc2 0x2324082834108e2)) (q (w 0x83415f82830236 0xca4081830f0622 0x285c06d8315064a 0x2ae402781c91306) (w 0xa437d878d0f02 0x182c31f842d0f4e 0x187421b8619004e 0xae22a812304b2))) (q (q (w 0x285c06d80390205 0xca400940398052 0x18e444882cb058a 0xfec465877f11f2) (w 0x186430582590c7e 0x19ba009c449086e 0xe4009845d03c2 0x96430e82f506f6)) (q (w 0x8cc0478088809f 0x6641c380718272 0xd0c1fd88f90c72 0x13c266801305a2) (w 0x9c1be862b05ea 0x96430e84370c32 0x4e01584550246 0x13b43d088090d29)))) (q (q (q (w 0x18e44488983048a 0x1df41fd877f0966 0x9c01580130dee 0x1e9c30e863f0c32) (w 0x13fc2168259086e 0x36a009c4550246 0x83408d4027942e 0xa404a813f1542)) (q (w 0x400985288057 0x11bc00b40138032 0x182c0c9890304f6 0x443ba802d086e) (w 0x19b43bb87790eb6 0x48c00986c90072 0x46000852908aa 0x1ab402f80c30879))) (q (q (w 0x1d9418f8613051a 0x1bec3c6876f0eb2 0x17442f8842d066a 0x43c21a85e90bbe) (w 0x1e2009c2590c3a 0x2acc03780ad11b2 0x8f412c861d06f6 0x7c21b86190892)) (w 0x5e12c85f100aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486511186887767736366),(1,171),(2,1179664),(3,70730425570698803507068954),(4,136352528523311),(5,20267261987),(7,2028466291749516082574179912728582),(8,69521499701537985522458670),(9,4746653365566915457395700378902559),(10,8080619713538147213326),(11,38884584370724473658440479511996121119),(12,8486511200632468389934),(13,8671005662418377269294),(14,129205636644910),(15,4746653365566619899653058256551967),(16,8486322022500150796314),(17,940939010611021051510731014170),(19,113811064496174),(20,136901479964718),(21,1121496924005982254),(23,3800421135786149535761),(24,93469159071790),(26,129206509101102),(29,1925166),(30,87420906364974),(31,123159195443359),(32,8634112174271495790734),(33,846825948315620877330314846295),(35,106665312944284),(36,810742502336348206),(37,41376968012267552886996918265009029166),(38,100066967896179),(40,208922041212957),(41,12148170866),(42,12987561790064921755745),(43,16644890818),(44,8265123243001819955246),(48,14698127515),(49,914293953456300074),(50,529893348768790964247219265566),(52,12013887643),(53,70729760942913371991433243),(55,8634112167667781189674),(56,97860628865051),(61,14161666199),(63,10671595675),(65,12617924778),(66,12617859226),(67,1115169304274302409716920557152235135409668102),(69,13020512410),(70,7416487435122425118868),(74,11611234350),(75,12684992669),(77,10537361498),(79,69521278376587316397596698),(80,10671579226),(82,124258908299378),(83,136904365744242),(85,8523359626942741372974),(94,157232243359766),(95,157232243359758),(97,856757880895007686586643243027),(98,13020618809),(100,13020659866),(101,14429708334),(103,824252201572737178),(106,103366375325810),(107,136903292002418),(111,1589436),(112,846769099258085422),(114,35),(115,100616723710066),(117,1121514517802959006),(118,846776797584769139),(119,1589415),(120,1589419),(121,16644890819),(122,227),(124,129205233991726),(125,1589421),(126,1589429),(128,129204562903086),(132,120410617757855),(135,202323964764257),(136,13020659882),(137,127004935774254),(138,1499250),(139,127005875298350),(140,113813011087375),(141,136901547188390),(142,1035927981263011886),(143,8265123243000947548190),(144,235),(145,15772434478),(146,136904835522726),(147,14021155919491226230882),(148,9150602994486676570226),(149,1925314),(150,129202952192046),(151,96768433111086),(152,1013423176526716943),(153,833264898251276334),(155,15772180526),(157,120408470012063),(158,1040455772025577518),(160,123709756686493),(161,97318390079534),(162,129208119345198),(164,824252201505603735),(165,13020282926),(166,8523413693780991590447),(168,106664440447022),(171,7342497225312352008637223834566662),(173,87420771352592),(174,932332544376094766),(177,1044962122311065646),(178,67707742032711722394656849),(180,129207784317098),(182,1121523315976249390),(192,8486434619096227373102),(203,1040424433326628910),(220,14831853648),(228,6510313552),(230,103915862761628),(232,12322888955435275247623),(233,136355885252797),(242,123709488128120),(243,7505070978810781986970028349177906),(265,1116994424628740273),(277,1013396787844857884),(292,48384350765078),(300,413),(301,8523377664983972364403),(302,4243233072146943696927),(314,67707889381460141044064282),(317,491568),(319,491576),(322,481935193277063238),(329,491567),(333,252227969492402190),(336,126457663258823),(337,13356496664934795034666),(365,1121523314097201198),(385,1504245711217672206),(408,113648177664763682817474590),(410,3547423),(415,517967839459205205),(422,4427732046878396088354),(423,113262718074895),(443,15637020720),(446,420),(457,8634058098081557733406),(462,118761685803158),(481,12765664863547799822362),(483,17377065107396725235215872413134773559489896203139951542550534),(484,1288079526508879883),(488,9187514500331140137155),(496,1558295504352788506),(498,2080555022),(513,481935193209544730),(521,50032745373715),(534,432),(535,416),(536,1117016414861123641),(538,428),(539,424),(540,960673812940915499691307376719),(544,2080587798),(549,450385803542257678),(550,194621209362531),(553,15705358563),(554,15436898419),(555,15705333875),(570,463918595676708878),(571,14429708342),(609,13355960682153648021583),(624,134155586912370),(625,134155586650226),(627,124258908258418),(645,7181303856),(652,126037084249176273226006554),(658,463901001410535438),(661,1751918947952836614),(668,1841990940500246534),(673,3514655),(679,96768164479022),(684,2914918868503522131982),(686,2028456387322359838346022978994186),(703,6510280783),(704,3547439),(716,1040455773166624921),(717,96768432914478),(721,101),(724,792726998207307791),(730,202317388120111),(734,1294366),(740,968391028141899890),(744,3514703),(747,1277980),(751,3514711),(756,3514715),(757,83566574952471),(758,2031736),(759,1917034),(764,3514721),(777,1585320401255915597),(778,3416427),(780,3481963),(781,936862535503831086),(786,47834259308566),(787,17044175241230),(789,3449203),(797,3948067152569081397327),(806,1548336),(809,4243215057748501389391),(810,481935743771099215),(812,517964540790104090),(857,78620920307743),(866,12322906976431257542670),(872,1013396231512383511),(876,1490998),(881,14351814606019314769930),(883,1687630),(884,1753174),(886,1785946),(905,47832447049754),(914,7785504828),(921,43433863667738),(927,1116992773750390814),(930,193520556793935),(941,8634112177563386011744),(947,8301998703555718029335),(973,12322888965331752706122),(979,3547457),(980,16617195862012035563948715911994892294),(1004,13577857567431432994846),(1006,6979977264),(1014,123159127916625),(1018,1589427),(1032,1835104),(1034,927848736225615887),(1041,14765744323),(1044,1441265691621843000),(1046,819742001720664094),(1053,3416445),(1064,13020627127),(1074,3481969),(1075,123159933321309),(1086,981897974974750798),(1087,58829979639850),(1097,113810124955694),(1101,202317320814640),(1106,7600878292671192621082),(1119,1013417130757177430),(1144,193520556802127),(1156,128652524994609),(1158,1504280895992488006),(1160,1630431714076123171),(1164,1017933376915914866),(1167,8043744285425212391538),(1208,1013428126947156118),(1240,14429905055),(1254,123155772080189),(1265,127008760971335),(1278,6510313560),(1291,113809185431598),(1318,8265123242997524987979),(1360,98967590625448),(1373,932356186828316687),(1382,14020579451587936239676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577999 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5c3ab806b013d 0xf0a00bc11f003e 0x1bc0cc8acd00e2 0xb63a781e710fa) (w 0x104c488800d0a55 0xf2447886c50872 0xc7c2bf82c7050a 0x1864315810f005a)) (q (w 0x187431f85d10bd2 0x4c00f83350be2 0x10d421b837d002e 0x6408f842d04b2) (w 0x3622a81230022 0xb1c22481d102ad 0x150c2e886190792 0x1d4c21a8413086e))) (q (q (w 0x1ddc3b48779149a 0x48c008800d0d92 0x408a801908aa 0x36078804c8003) (w 0x463fa80f10275 0x8cc1a640138002 0x224c0968040802f 0x1c9402a40198196)) (q (w 0x8cc3fa84e309d2 0x9642f8800d0192 0x4c00c801d08a6 0x18c30d401f8002) (w 0x196418a876d0ede 0x4e406586e90392 0x1a443389190302 0x32c01a84530302)))) (q (q (q (w 0x7c03f808f0026 0x219c1e1402d8002 0xd603f808f0142 0x219c0e4816513f9) (w 0x7c03f80130196 0x1ba200fc02d0002 0x7c3b480cb04ea 0x4c00c807f011e)) (q (w 0x1a4018402d8002 0x23c217851904f6 0x1aa40168867048e 0x1da4000801900fe) (w 0xf1a00cc013003e 0x19c03682ad067e 0x19542e885e900ea 0x10d43ad8625050a))) (q (q (w 0x6c1a186530ef2 0x1da437787750e2e 0x6e3bb8753051a 0x7404280170ef1) (w 0x6c02c86ef0eea 0x13fc00080cb0dd2 0x4c00f80190a52 0x1c4e68022802f)) (q (w 0x5c047807f10ce 0x10d412c85e90c7e 0x7c3b4801900b2 0x332003c0010026) (w 0x46c0ad80f10292 0x9fc13d81f30326 0x4c11980c88027 0x4e00380010a52))))) (q (q (q (q (w 0x10d42f480350dd1 0x59c0a840178196 0x83400b80d5123e 0x32c009885101e2) (w 0x14a400380110052 0x3c404540018002 0x460e984e2800f 0x4e0c2864d0191)) (q (w 0x5e22a816902a1 0x8436684830fb1 0x5440c282590c3a 0x3c400b808f0bda) (w 0x2fc39f4017800e 0x10d40128a170a86 0x3c4003808f023a 0x22943b384408033))) (q (q (w 0x6a00ec6e90037 0x114c09486e9011e 0x1c00b80190256 0x91c13f401b8002) (w 0x1b4c4168697003f 0x6e00380610036 0xf82010c6d10881 0x8436186c70726)) (q (w 0x139c057833b0db2 0x1a404784350bd2 0x4ac00d801708a6 0x8600080070032) (w 0x166a008c0110105 0x16c150808d0426 0x1724008805301ba 0x9436c85eb12e2)))) (q (q (q (w 0x422080bf00ba 0x1c04784350a86 0x4ac22980190042 0x13a41984011802e) (w 0xe4c1f0833b09c2 0x5c00886c30d8e 0x18cc21a85e908a6 0x1c047801b04b2)) (q (w 0x8aa008c0190256 0x1b0c36380650806 0x7436686d30d9e 0x64095801b0022) (w 0x149c0008007011e 0x7c2eb40118002 0x4400080d30862 0x94a000c0010a4e))) (q (q (w 0x3c40418233018a 0x1fd4000842d0f4e 0x199c43f866a8003 0x4633981271212) (w 0x20200bc0570001 0x3b200cc25b0b32 0x1ba200dc061008e 0x1b640a585bd0d66)) (q (w 0x4ac22b80010032 0x3f4078800d0036 0x6e07e801a8033 0xd3c16389e30ab1) (w 0x1b9c07785bd0bde 0x7604780010136 0x6401d8457015e 0x36078800d0036)))))) (q (q (q (q (q (w 0x660138a170091 0x93403080f50095 0x6e00b87f50106 0x6c071809701bd) (w 0x51400b85270032 0x3c40038001001a 0x6e07a801c8033 0x52a00ec24d0221)) (q (w 0x740a88143008a 0x1c00081450036 0x1e006801901e2 0x5c00380f5014d) (w 0x33c0e64007801a 0x58a006c10101f2 0x4bc0068457024a 0x4cc01580e70052))) (q (q (w 0x5c08b811b041a 0x16f2006c0070002 0x7cc006808f0536 0xac0978185004a) (w 0x5c08d820d0266 0x1e0008007022e 0x2aa006c07b02b9 0x400380cb01f6)) (q (w 0x224c009854e8033 0x4e0008113000e 0x614151890d0a9d 0x10dc13d85d10c32) (w 0x1fb409c8233086a 0x111c14180c90026 0x5b416d81970226 0x51400b85271542)))) (q (q (q (w 0x25400380010032 0x1c01e814a8027 0x18fc0c980108037 0x6c21b861904b2) (w 0x111c006823304f6 0x3fc05380d701c2 0x51400b81390026 0x22c00380010032)) (q (w 0x3c407e801c8003 0x1c000807f01f6 0x116c22e85b48003 0x1604005844a800f) (w 0x96430e8007085a 0x8cc0788082800f 0x63fa80010526 0x2042005c31506ed))) (q (q (w 0x3637686e70e8a 0x2008c2690001 0x99c000401384ca 0x4400a873c802f) (w 0x1ccc36040158002 0x4400083f3011e 0x660008735002e 0x409e80eb01e5)) (q (w 0x1cda00dc01301ea 0x4f4387801b0e26 0x1b041f9808f0032 0x5c07a80130002) (w 0x205400340198022 0x922003c0010d82 0x15743d4865506ce 0x27418e8319051e))))) (q (q (q (q (w 0xb1c31386c50606 0x150c06185d100e6 0x39421a85e90bbe 0x974226401d8b46) (w 0xdc0ab85390c06 0x1854061801d0066 0x10bc2a185df0bd2 0x1d1c3878737086a)) (q (w 0x1c09b813d0036 0x1cd436080190e76 0x4c072800108d2 0x364002401981ea) (w 0x3200fc73d0037 0x3608484350bf2 0x8600b80110032 0x1b142d481851135))) (q (q (w 0x8406c80050646 0x10d421b85d110ca 0x42439d81210e8e 0xc00087350032) (w 0x1cea00cc011002e 0x1cf418f80150d8a 0x6e441140158002 0x21a010c0010e7a)) (q (w 0x2f420984390dc6 0x15fc0e4861300d6 0x8439d82c70c76 0x17e400a8033006e) (w 0xc7c21a85430ba2 0x643a187350e7a 0x1c09b87470d82 0x5600085a301ca)))) (q (q (q (w 0x50441180510d41 0x4400081370e8e 0x17ac1e9839c8043 0x7439b83e500ba) (w 0x22fc000401d8002 0x18ec00786248047 0xdc0118073051a 0x1d1c0ea801d0066)) (q (w 0x20ec010873b026e 0x3942d186c1085e 0x130c052400f8002 0x8439d800f0e1e) (w 0x5421786151076 0x1cd400381370e8e 0x3d400080190e86 0x4400680078022))) (q (q (w 0xf44004400d802e 0x400c800d0e6e 0x24017801a8013 0x1d0c00680070e6a) (w 0x6a004c0010032 0x11dc39b813108ea 0x1d0c39a800d0012 0x2600080070032)) (q (w 0x17443cd8323003d 0x1cdc21a82c70c76 0x2409b80cb0e8e 0x1d0c00381090e76) (w 0x5c00087350032 0x112c36040078022 0x46407285a30002 0x2600b8013000e))))))) (q (q (q (w 0x36000803f000d 0x62c2928abb0fb9 0x79406c8483000a 0x11dc0a68743001a) (w 0x1c00487371362 0x3d400080170026 0x360068008801f 0x62c23d800b0615)) (q (w 0x3400480d9000a 0x3d40098007002e 0x46c02181ee8017 0x1c3c08a882903e6) (w 0x41400587430a4a 0x1e9c21a85df02ea 0x424007842d0b02 0x2406c80050316))) (q (q (w 0x40038017001a 0x1c08c80110006 0x1a000c0170026 0xe00b80130626) (w 0x5c00380130615 0x2e09085ee8013 0xc0038001142d 0xe18a80088003)) (q (w 0x60c980010009 0x4001850b0015 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h80 h95 h96 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577999 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1406 32),(R u62 Z2337 62),Z3773⟩,⟨(R (R Z559 u67 67) u73 73),(R u98 (R Z1745 u66 66) 98),Z2647,Z3923⟩,⟨(R u82 Z910 82),(R Z1983 u55 55),Z3085,Z4013⟩,⟨(R (R Z1180 u95 95) u119 119),Z2175,Z3543,Z4143⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1471 u31 31) u61 61),(R u63 Z2385 63),Z3829⟩,⟨Z637,(R Z1795 u67 67),(R (R Z2722 u55 55) u61 61),Z3948⟩,⟨(R u18 Z971 18),Z2020,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4052⟩,⟨Z1248,(R Z2220 u123 123),Z3596,Z1248⟩⟩,⟨⟨Z336,(R u62 Z1510 62),(R u128 (R u80 Z2477 80) 128),Z3874⟩,⟨(R (R Z749 u16 16) u31 31),Z1854,(R u56 Z2875 56),Z3968⟩,⟨Z1044,Z2070,Z3335,Z4090⟩,⟨(R u18 Z1299 18),Z2242,Z3651,(R u18 Z1299 18)⟩⟩,⟨⟨Z517,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3901⟩,⟨(R u80 Z821 80),(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),Z3991⟩,⟨(R u82 Z1107 82),(R u34 Z2119 34),Z3489,Z4116⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3725,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1413 32),(R u62 Z2343 62),Z3787⟩,⟨(R Z588 u16 16),Z1754,Z2655,Z3929⟩,⟨Z935,Z1997,(R (R Z3094 u59 59) u64 64),Z4032⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2183,Z3564,Z4149⟩⟩,⟨⟨Z305,(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3835⟩,⟨Z654,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3952⟩,⟨(R u18 Z985 18),(R u56 Z2028 56),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4056⟩,⟨Z1259,Z2224,Z3616,Z1259⟩⟩,⟨⟨(R u1 Z411 1),Z1532,Z2499,Z3880⟩,⟨(R u80 Z755 80),Z1867,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3972⟩,⟨Z1058,Z2086,Z3385,Z4098⟩,⟨Z1311,Z2250,Z3668,Z1311⟩⟩,⟨⟨Z524,(R u98 (R u65 Z1694 65) 98),Z2594,Z3907⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1922 34),Z2965,Z3996⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),Z3496,Z4124⟩,⟨(R Z1388 u95 95),Z2320,Z3739,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1430,(R u62 Z2349 62),Z3800⟩,⟨Z621,Z1765,Z2671,Z3935⟩,⟨Z948,(R (R Z2009 u111 111) u119 119),(R u128 Z3114 128),Z4038⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2196 u59 59),Z3578,Z4156⟩⟩,⟨⟨Z314,(R (R Z1499 u95 95) u125 125),(R u63 Z2401 63),Z3854⟩,⟨Z671,(R u34 Z1813 34),Z2753,Z3956⟩,⟨(R u82 Z1000 82),Z2041,Z3321,Z4063⟩,⟨Z1274,Z2230,Z3620,Z1274⟩⟩,⟨⟨(R u1 Z423 1),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2525,Z3884⟩,⟨(R u80 Z805 80),Z1877,Z2921,Z3978⟩,⟨(R Z1075 u69 69),Z2093,Z3456,Z4104⟩,⟨(R u82 Z1329 82),Z2255,Z3686,(R u82 Z1329 82)⟩⟩,⟨⟨Z530,(R u98 Z1730 98),(R (R Z2619 u55 55) u59 59),Z3912⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),(R u62 Z2977 62),Z4000⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3510,Z4130⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2327 u125 125),Z3758,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1453,Z2359,Z3806⟩,⟨Z631,Z1778,(R Z2699 u120 120),Z3941⟩,⟨(R Z964 u67 67),(R u56 Z2014 56),(R u62 Z3195 62),Z4042⟩,⟨Z1235,Z2211,Z3589,Z1235⟩⟩,⟨⟨Z320,(R u32 Z1503 32),Z2446,Z3864⟩,⟨Z724,(R u98 Z1829 98),(R u62 (R u56 Z2768 56) 62),Z3962⟩,⟨Z1023,(R Z2063 u120 120),Z3327,Z4083⟩,⟨Z1288,Z2236,Z3639,Z1288⟩⟩,⟨⟨Z498,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨(R u80 Z812 80),Z1892,(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨(R u18 Z1087 18),(R Z2114 u73 73),Z3464,Z4109⟩,⟨Z1344,Z2265,Z3706,Z1344⟩⟩,⟨⟨Z544,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R u82 Z901 82),Z1965,Z2995,Z4006⟩,⟨Z1161,Z2166,Z3536,Z4136⟩,⟨(R u32 Z1400 32),Z2331,Z3762,(R u32 Z1400 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1407 32),(R u62 Z2339 62),Z3774⟩,⟨(R (R Z562 u67 67) u73 73),Z1746,(R u56 Z2652 56),Z3924⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1984 u55 55),Z3091,Z4014⟩,⟨(R (R Z1181 u95 95) u119 119),Z2177,Z3553,Z4144⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1473 u31 31) u61 61),(R u63 Z2388 63),Z3830⟩,⟨Z643,(R Z1796 u67 67),(R (R Z2724 u55 55) u61 61),Z3949⟩,⟨(R u18 Z972 18),(R u56 Z2021 56),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4053⟩,⟨Z1251,(R (R Z2221 u111 111) u123 123),Z3613,Z1251⟩⟩,⟨⟨Z346,(R u62 (R u32 Z1513 32) 62),(R u128 (R u80 Z2480 80) 128),Z3875⟩,⟨(R Z750 u31 31),Z1855,(R u56 Z2878 56),Z3969⟩,⟨Z1046,Z2076,Z3337,Z4092⟩,⟨(R u18 Z1303 18),Z2243,Z3661,(R u18 Z1303 18)⟩⟩,⟨⟨Z518,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨(R (R u80 Z827 80) u96 96),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z3992⟩,⟨(R u82 Z1108 82),(R u34 Z2122 34),Z3491,Z4118⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3726,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1418,Z2344,Z3789⟩,⟨(R Z590 u16 16),Z1756,Z2656,Z3930⟩,⟨Z937,(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),Z4034⟩,⟨(R u56 Z1192 56),(R Z2191 u59 59),Z3572,Z4150⟩⟩,⟨⟨Z308,(R (R Z1496 u95 95) u125 125),(R u63 Z2396 63),Z3837⟩,⟨Z660,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨Z995,(R u56 Z2030 56),Z3317,Z4057⟩,⟨Z1260,Z2226,Z3617,Z1260⟩⟩,⟨⟨(R u1 Z417 1),Z1534,Z2511,Z3881⟩,⟨Z761,Z1872,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3973⟩,⟨Z1064,Z2088,Z3424,Z4099⟩,⟨(R u82 Z1316 82),Z2252,Z3670,(R u82 Z1316 82)⟩⟩,⟨⟨Z525,(R u98 (R u65 Z1695 65) 98),Z2598,Z3908⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),(R u62 Z2966 62),Z3997⟩,⟨Z1129,(R u34 Z2134 34),Z3498,Z4125⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3749,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1442 u96 96),Z2351,Z3801⟩,⟨Z622,Z1768,Z2681,Z3937⟩,⟨Z950,(R (R Z2010 u111 111) u119 119),(R u128 Z3115 128),Z4039⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2198,Z3579,Z4159⟩⟩,⟨⟨Z315,Z1500,(R u63 Z2402 63),Z3858⟩,⟨(R Z694 u16 16),(R u98 Z1826 98),(R u62 (R u56 Z2755 56) 62),Z3958⟩,⟨(R u82 Z1007 82),Z2042,Z3323,Z4079⟩,⟨(R Z1282 u73 73),Z2231,Z3632,(R Z1282 u73 73)⟩⟩,⟨⟨(R u1 Z424 1),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z2537,Z3885⟩,⟨(R u80 Z807 80),Z1880,Z2922,Z3979⟩,⟨(R u18 Z1077 18),Z2096,Z3460,Z4105⟩,⟨(R u82 Z1332 82),Z2256,Z3688,(R u82 Z1332 82)⟩⟩,⟨⟨Z531,(R u98 Z1731 98),(R (R Z2620 u55 55) u59 59),Z3913⟩,⟨(R u82 (R u65 Z864 65) 82),Z1955,(R u62 Z2978 62),Z4003⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),Z3517,Z4131⟩,⟨Z1394,(R (R Z2328 u111 111) u125 125),Z3759,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1455,Z2362,Z3823⟩,⟨Z632,Z1780,Z2700,Z3942⟩,⟨(R Z966 u67 67),Z2016,(R u62 Z3197 62),Z4044⟩,⟨Z1236,(R (R Z2217 u111 111) u123 123),Z3591,Z1236⟩⟩,⟨⟨Z323,(R u62 (R u32 Z1504 32) 62),(R (R Z2458 u16 16) u64 64),Z3866⟩,⟨Z735,(R u98 Z1836 98),(R (R Z2801 u120 120) u126 126),Z3964⟩,⟨Z1032,Z2064,Z3328,Z4084⟩,⟨(R u18 Z1290 18),Z2239,Z3641,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1659,(R u34 (R u18 Z2557 18) 34),Z3897⟩,⟨(R u80 Z814 80),(R Z1900 u69 69),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨(R u18 Z1089 18),(R Z2115 u73 73),Z3465,Z4111⟩,⟨Z1349,Z2276,Z3718,Z1349⟩⟩,⟨⟨Z545,(R u98 Z1737 98),(R Z2643 u119 119),Z3919⟩,⟨(R u82 Z902 82),Z1971,(R Z3016 u126 126),Z4007⟩,⟨Z1167,Z2170,Z3538,Z4139⟩,⟨(R u32 Z1401 32),(R u62 Z2332 62),Z3763,(R u32 Z1401 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R u32 Z1411 32),(R u62 Z2341 62),Z3784⟩,⟨(R (R Z564 u67 67) u73 73),Z1751,(R u56 Z2653 56),Z3927⟩,⟨Z917,Z1985,(R (R Z3092 u59 59) u64 64),Z4017⟩,⟨Z1182,Z2179,Z3559,Z4147⟩⟩,⟨⟨Z300,Z1479,(R u63 Z2390 63),Z3832⟩,⟨Z647,Z1799,(R (R Z2726 u55 55) u61 61),Z3950⟩,⟨(R u18 Z981 18),(R u56 Z2025 56),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4054⟩,⟨Z1254,(R (R Z2222 u111 111) u123 123),Z3614,Z1254⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u62 (R u32 Z1515 32) 62),(R u128 (R u80 Z2481 80) 128),Z3876⟩,⟨(R u80 Z751 80),Z1860,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3970⟩,⟨Z1051,Z2077,Z3339,Z4093⟩,⟨(R u18 Z1305 18),Z2247,Z3663,(R u18 Z1305 18)⟩⟩,⟨⟨Z519,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2586 82) 98),Z3905⟩,⟨Z830,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),Z3993⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3493,Z4119⟩,⟨Z1370,(R Z2300 u61 61),Z3733,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1424,(R u62 Z2345 62),Z3792⟩,⟨Z615,Z1763,(R u56 Z2664 56),Z3931⟩,⟨Z940,(R Z2006 u111 111),(R u128 Z3109 128),Z4036⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2193 u59 59),Z3574,Z4153⟩⟩,⟨⟨Z309,(R (R Z1497 u95 95) u125 125),(R u63 Z2398 63),Z3848⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3954⟩,⟨(R u82 Z997 82),(R u56 Z2031 56),Z3318,Z4059⟩,⟨Z1262,Z2228,Z3618,Z1262⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1552 u96 96) u126 126),Z2512,Z3882⟩,⟨(R (R Z776 u95 95) u111 111),Z1874,Z2912,Z3975⟩,⟨(R Z1070 u69 69),Z2089,Z3437,Z4100⟩,⟨(R u82 Z1319 82),Z2253,Z3680,(R u82 Z1319 82)⟩⟩,⟨⟨Z528,(R u34 Z1719 34),(R (R Z2615 u55 55) u59 59),Z3909⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),(R u62 Z2971 62),Z3998⟩,⟨Z1132,(R u98 Z2145 98),Z3500,Z4127⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3752,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z158,(R Z1446 u96 96),Z2356,Z3803⟩,⟨Z628,Z1769,Z2682,Z3938⟩,⟨Z952,Z2011,(R Z3121 u123 123),Z4040⟩,⟨Z1211,Z2200,Z3582,Z4160⟩⟩,⟨⟨Z317,(R u32 Z1501 32),Z2404,Z3860⟩,⟨Z705,(R u98 Z1827 98),(R u62 Z2762 62),Z3959⟩,⟨(R u82 Z1009 82),Z2044,Z3324,Z4080⟩,⟨(R Z1285 u73 73),Z2233,Z3633,(R Z1285 u73 73)⟩⟩,⟨⟨(R u1 Z426 1),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2538,Z3886⟩,⟨(R u80 Z808 80),Z1881,Z2932,Z3982⟩,⟨(R u18 Z1081 18),Z2102,Z3462,Z4106⟩,⟨Z1341,Z2258,Z3697,Z1341⟩⟩,⟨⟨Z532,(R u98 Z1732 98),Z2630,Z3915⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z2989,Z4004⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),Z3521,Z4133⟩,⟨(R u32 Z1395 32),Z2329,Z3760,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1469 u31 31) u61 61),Z2364,Z3826⟩,⟨Z633,Z1789,Z2719,Z3944⟩,⟨(R Z967 u67 67),(R u56 Z2017 56),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4045⟩,⟨Z1239,(R Z2218 u111 111),Z3594,Z1239⟩⟩,⟨⟨Z334,(R u62 Z1507 62),(R (R Z2459 u16 16) u64 64),Z3868⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1839 98),(R (R Z2805 u120 120) u126 126),Z3965⟩,⟨Z1038,Z2065,Z3331,Z4086⟩,⟨(R u18 Z1293 18),Z2240,Z3642,(R u18 Z1293 18)⟩⟩,⟨⟨Z512,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3898⟩,⟨(R u80 Z816 80),(R Z1901 u69 69),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨(R u18 Z1094 18),(R Z2116 u73 73),Z3467,Z4112⟩,⟨(R (R Z1363 u31 31) u59 59),Z2281,Z3719,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z548,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3920⟩,⟨(R u82 Z903 82),(R Z1979 u55 55),(R Z3017 u126 126),Z4008⟩,⟨(R (R Z1177 u95 95) u119 119),Z2171,Z3540,Z4141⟩,⟨Z1403,Z2333,Z3764,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u32 Z1412 32),Z2342,Z3786⟩,⟨Z565,Z1752,(R u56 Z2654 56),Z3928⟩,⟨Z926,Z1991,(R (R Z3093 u59 59) u64 64),Z4021⟩,⟨(R u32 Z1190 32),Z2181,Z3560,Z4148⟩⟩,⟨⟨Z302,Z1490,(R u63 Z2392 63),Z3833⟩,⟨Z648,(R u34 Z1800 34),Z2745,Z3951⟩,⟨(R u18 Z982 18),(R u56 Z2027 56),(R u128 (R u127 Z3296 127) 128),Z4055⟩,⟨Z1256,Z2223,Z3615,Z1256⟩⟩,⟨⟨(R u1 Z408 1),(R u62 (R u32 Z1516 32) 62),Z2488,Z3879⟩,⟨(R u80 Z752 80),Z1866,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3971⟩,⟨Z1053,Z2080,Z3341,Z4094⟩,⟨(R u18 Z1306 18),Z2249,Z3665,(R u18 Z1306 18)⟩⟩,⟨⟨Z522,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2587 82) 98),Z3906⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),Z3994⟩,⟨(R u82 Z1113 82),(R u34 Z2128 34),Z3495,Z4122⟩,⟨Z1381,(R Z2302 u61 61),Z3735,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1429,(R u62 Z2348 62),Z3794⟩,⟨Z618,Z1764,(R u56 Z2665 56),Z3934⟩,⟨Z941,(R (R Z2008 u111 111) u119 119),(R u128 Z3110 128),Z4037⟩,⟨(R u32 Z1199 32),(R Z2195 u59 59),Z3575,Z4155⟩⟩,⟨⟨Z310,(R Z1498 u125 125),(R u63 Z2399 63),Z3849⟩,⟨(R (R Z666 u69 69) u73 73),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨(R u82 Z998 82),Z2039,Z3319,Z4060⟩,⟨Z1268,Z2229,Z3619,Z1268⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1617 32),Z2513,Z3883⟩,⟨(R u80 Z804 80),Z1875,Z2920,Z3976⟩,⟨(R Z1074 u69 69),Z2091,Z3445,Z4103⟩,⟨(R u82 Z1323 82),Z2254,Z3684,(R u82 Z1323 82)⟩⟩,⟨⟨Z529,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3910⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),(R u62 Z2972 62),Z3999⟩,⟨Z1135,(R u98 Z2148 98),Z3505,Z4128⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3756,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1447,Z2357,Z3805⟩,⟨Z630,Z1777,(R Z2696 u120 120),Z3940⟩,⟨Z961,Z2013,(R u62 Z3194 62),Z4041⟩,⟨Z1214,Z2205,Z3587,Z4165⟩⟩,⟨⟨Z318,(R u32 Z1502 32),Z2435,Z3861⟩,⟨Z707,(R u98 Z1828 98),(R u62 (R u56 Z2767 56) 62),Z3961⟩,⟨(R u82 Z1011 82),Z2046,Z3325,Z4082⟩,⟨(R Z1286 u73 73),Z2235,Z3635,(R Z1286 u73 73)⟩⟩,⟨⟨Z471,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2539,Z3895⟩,⟨(R u80 Z810 80),Z1886,(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u18 Z1083 18),(R Z2112 u73 73),Z3463,Z4108⟩,⟨Z1343,Z2259,Z3699,Z1343⟩⟩,⟨⟨Z536,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3916⟩,⟨(R u18 (R Z900 u2 2) 18),Z1962,Z2994,Z4005⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3524,Z4135⟩,⟨(R u32 Z1399 32),Z2330,Z3761,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1470 u31 31) u61 61),(R Z2381 u126 126),Z3828⟩,⟨Z634,(R Z1794 u67 67),(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨Z970,(R u56 Z2019 56),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4048⟩,⟨Z1247,(R (R Z2219 u111 111) u123 123),Z3595,Z1247⟩⟩,⟨⟨Z335,(R u62 Z1509 62),(R (R Z2460 u16 16) u64 64),Z3873⟩,⟨(R (R Z748 u16 16) u31 31),Z1852,(R u56 Z2872 56),Z3967⟩,⟨Z1043,Z2067,Z3333,Z4089⟩,⟨(R u18 Z1297 18),Z2241,Z3644,(R u18 Z1297 18)⟩⟩,⟨⟨Z513,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3899⟩,⟨(R u80 Z818 80),(R Z1903 u69 69),Z2958,Z3990⟩,⟨(R u82 Z1103 82),Z2117,Z3488,Z4114⟩,⟨(R (R Z1364 u31 31) u59 59),Z2285,Z3722,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z557,(R u98 Z1740 98),(R (R Z2646 u119 119) u123 123),Z3921⟩,⟨(R u82 Z907 82),(R Z1982 u55 55),Z3071,Z4012⟩,⟨(R (R Z1179 u95 95) u119 119),Z2174,Z3542,Z4142⟩,⟨Z1404,(R u62 Z2335 62),Z3765,Z1404⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
