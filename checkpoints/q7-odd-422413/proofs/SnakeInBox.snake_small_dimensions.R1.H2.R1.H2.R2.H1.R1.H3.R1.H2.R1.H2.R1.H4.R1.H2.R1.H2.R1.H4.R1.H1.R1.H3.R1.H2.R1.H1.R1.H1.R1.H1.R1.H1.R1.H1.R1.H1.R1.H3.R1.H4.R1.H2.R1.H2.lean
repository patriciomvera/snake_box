import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 90119) (lf 12953460881) (lf 53332287234073) (lf 3277107)) (node (lf 7674566190327676371080) (lf 1531963) (lf 1612345848116068390) (lf 3539303)) (node (lf 1946378259) (lf 6912925767) (lf 1657386792527724592) (lf 100066027552796)) (node (lf 126455515504774) (lf 6510223433) (lf 8389369917) (lf 14362001475))) (node (node (lf 13355786375) (lf 133053390676114) (lf 14967087259) (lf 3473729)) (node (lf 14161191059) (lf 102816283967642) (lf 132506789404873) (lf 3309941)) (node (lf 51131384569883) (lf 7047159881) (lf 7718199347) (lf 14362001443)) (node (lf 1433771) (lf 12470512451469814947906) (lf 3162371) (lf 16107044960))) (node (node (lf 1138699) (lf 101717107957911) (lf 68725987057741) (lf 3440975)) (node (lf 3691175955) (lf 12953559197) (lf 15235375275) (lf 3416479)) (node (lf 2342938) (lf 1486229663507824650) (lf 112434528969722038816768052) (lf 136351119769646)) (node (lf 1941693) (lf 7852433429) (lf 3490065) (lf 136355683172466))) (node (node (lf 10537279629) (lf 66524279136297) (lf 193520556802136) (lf 3318163)) (node (lf 10330573028832560988180) (lf 106115490054304) (lf 139104396091597) (lf 138548129792016)) (node (lf 1368103) (lf 13758980237) (lf 1693419987324829752) (lf 12483035194)) (node (lf 1450033) (lf 1540278906820018198) (lf 3309861) (lf 1450033)))) (node (node (node (lf 1204359) (lf 1466419) (lf 119311441764505) (lf 3424567)) (node (lf 7674638256168252833928) (lf 3959840811) (lf 131407143526567) (lf 3244397)) (node (lf 3959644171) (lf 127008023060679) (lf 1085498367919587536) (lf 117658213859356)) (node (lf 7046766631) (lf 62128917192781) (lf 139104664527069) (lf 16241279043))) (node (node (lf 11208417415) (lf 3825639445) (lf 14967005387) (lf 3178821)) (node (lf 12013756563) (lf 68723839311931) (lf 131957033582792) (lf 3424633)) (node (lf 10478164998020038606860) (lf 14564270279) (lf 134706483716275) (lf 16643981347)) (node (lf 102816082649227) (lf 16309215443) (lf 3293443) (lf 15435874405))) (node (node (lf 5033385995) (lf 101167352135846) (lf 16980353237) (lf 3162451)) (node (lf 5838921751) (lf 1581121) (lf 129757540335786) (lf 9663963152)) (node (lf 106113677893785) (lf 1679437) (lf 139104664576213) (lf 12214362166)) (node (lf 1360113478899417126) (lf 14832836821) (lf 3522841) (lf 1360113478899417126))) (node (node (lf 79174434898054) (lf 35737953443865) (lf 1859683) (lf 3490145)) (node (lf 101715631349911) (lf 614467) (lf 1974511) (lf 102264782405656)) (node (lf 30239724199943) (lf 15906611405) (lf 136905574121656) (lf 133053390143546)) (node (lf 62126769446959) (lf 999917878962176150) (lf 3309863) (lf 62126769446959)))) (node (node (node (lf 1543577607) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3211577)) (node (lf 1812127763) (lf 103916399648939) (lf 1071983720075411622) (lf 3375473)) (node (lf 102814874558603) (lf 117661167575174) (lf 1085498367650955440) (lf 131951865233436)) (node (lf 7046897705) (lf 132505178579089) (lf 139104597410012) (lf 14362124374))) (node (node (lf 9740205152083657170950) (lf 1499191) (lf 122060556353738) (lf 3293509)) (node (lf 117108525703317) (lf 68723839311901) (lf 16040960203) (lf 3539321)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 134156727894194) (lf 105564793733166)) (node (lf 1450155) (lf 1089988771796639890) (lf 3482023) (lf 16912449637))) (node (node (lf 13624270987) (lf 1515577) (lf 16980353181) (lf 3359063)) (node (lf 118207768879239) (lf 175926223011888) (lf 1639371844329701452) (lf 105562780467216)) (node (lf 105563922071704) (lf 7315529805) (lf 138554908754132) (lf 126456051843126)) (node (lf 166029410254886) (lf 16443416725) (lf 3408159) (lf 166029410254886))) (node (node (lf 1187857) (lf 106115288719513) (lf 827491) (lf 3228003)) (node (lf 101715631349897) (lf 11953940565911115726914) (lf 1958063) (lf 10201333784)) (node (lf 88859811084653856798556166) (lf 5436432455) (lf 1024059) (lf 117660629778496)) (node (lf 62126769446929) (lf 53332287348821) (lf 3359023) (lf 62126769446929)))) (node (node (node (lf 4764917767) (lf 133603213598867) (lf 1117012018962432152) (lf 3350935)) (node (lf 5570453523) (lf 103366643826858) (lf 108807456308923179341512744) (lf 3506545)) (node (lf 12550627467) (lf 5436416071) (lf 7852679251) (lf 11677319203)) (node (lf 1342097980609806346) (lf 131955422757008) (lf 1139544861982818492) (lf 136353804124246))) (node (node (lf 110511187435657) (lf 1396146674501828630) (lf 122059885199514) (lf 3162443)) (node (lf 1677910023) (lf 139101174472891) (lf 15906463915) (lf 3309947)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 68727597867123) (lf 11677769774)) (node (lf 1548465) (lf 6241853525) (lf 3178761) (lf 138553901154406))) (node (node (lf 7453250302387237781643) (lf 35737953558569) (lf 1827031) (lf 3539287)) (node (lf 819738705199775878) (lf 106115557105825) (lf 1974509) (lf 126453501706256)) (node (lf 417827) (lf 7315496973) (lf 66527500640313) (lf 138550679928886)) (node (lf 8781442908838841073806) (lf 48934106488855) (lf 3522847) (lf 8781442908838841073806))) (node (node (lf 114908697059465) (lf 105565532897432) (lf 1892455) (lf 3359079)) (node (lf 7969822186296669536392) (lf 14228750536) (lf 62129454063665) (lf 136349643374616)) (node (lf 127005338427527) (lf 22414966854) (lf 8389566557) (lf 131954281152576)) (node (lf 16174686383) (lf 66526426882073) (lf 3506479) (lf 16174686383))))) (node (node (node (node (lf 155659) (lf 16174817457) (lf 66526963769369) (lf 3326259)) (node (lf 7674638247921714299016) (lf 4094124083) (lf 1612345298024710182) (lf 3211625)) (node (lf 1946378251) (lf 5839052807) (lf 1657386792259289136) (lf 102265050841116)) (node (lf 126456052375686) (lf 7584096337) (lf 68727329366109) (lf 786499))) (node (node (lf 10134610055) (lf 3825639475) (lf 14832787659) (lf 3506497)) (node (lf 10403111059) (lf 1548349) (lf 136904835915977) (lf 3342709)) (node (lf 51131384569877) (lf 5973286921) (lf 63228563054643) (lf 786467)) (node (lf 12550758539) (lf 12470512450370236071954) (lf 3187075) (lf 16241279072))) (node (node (lf 1812045835) (lf 101717107859607) (lf 53332555702301) (lf 3457359)) (node (lf 5838659603) (lf 16980123837) (lf 130857723248842) (lf 3383707)) (node (lf 2342934) (lf 1679563) (lf 112434676543674628493180980) (lf 138550143057966)) (node (lf 1941645) (lf 14564368595) (lf 3522833) (lf 138554706460786))) (node (node (lf 13758603405) (lf 66524279136281) (lf 193520556802128) (lf 3375457)) (node (lf 10330573028832560988168) (lf 106115489988768) (lf 16980517101) (lf 85772107743256)) (node (lf 30239724216359) (lf 14832771277) (lf 136905641238745) (lf 12483076154)) (node (lf 35737416622121) (lf 119311441748167) (lf 3326245) (lf 35737416622121)))) (node (node (node (lf 1204363) (lf 32439284441139) (lf 136903762043081) (lf 3473719)) (node (lf 1204243) (lf 3959840795) (lf 1071984270166999238) (lf 3309933)) (node (lf 10404224881745549475850) (lf 118210990497927) (lf 1085498367919587504) (lf 10469769244)) (node (lf 3825606697) (lf 53331750395921) (lf 139104664527037) (lf 16643981379))) (node (node (lf 13355901063) (lf 7852204085) (lf 14967005339) (lf 3195205)) (node (lf 14161240211) (lf 68723570860061) (lf 136355080093896) (lf 3449251)) (node (lf 88521223397525) (lf 15638012103) (lf 134706483585203) (lf 16912449571)) (node (lf 12550791339) (lf 14430134419) (lf 3326211) (lf 16107044965))) (node (node (lf 5033517067) (lf 101167352135830) (lf 14832803997) (lf 3277139)) (node (lf 100615582834835) (lf 35738222010417) (lf 130857051963562) (lf 95667175669776)) (node (lf 106113677893777) (lf 5436448843) (lf 139104933028053) (lf 117659958689846)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3244315) (lf 1360113478899417126))) (node (node (lf 95667176464522) (lf 66524816023593) (lf 13060808269526108487714) (lf 3514795)) (node (lf 119307817394327) (lf 680003) (lf 16175194343) (lf 105563317338136)) (node (lf 56628540203047) (lf 14832738445) (lf 136905573990584) (lf 136351925076026)) (node (lf 62125695688721) (lf 999917878962077846) (lf 3326247) (lf 62125695688721)))) (node (node (node (lf 2617319431) (lf 102816619585683) (lf 136903761928345) (lf 3359035)) (node (lf 3422740499) (lf 103916399648923) (lf 1908841) (lf 3441009)) (node (lf 10537361547) (lf 126457260597382) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 7046766601) (lf 132505178546321) (lf 139104597409980) (lf 126458199326806))) (node (node (lf 84122371432583) (lf 31339772796951) (lf 122060556353690) (lf 3342661)) (node (lf 116558702747794) (lf 11658900734477227950108) (lf 16040960171) (lf 3187075)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 134156727763122) (lf 11677491246)) (node (lf 1548459) (lf 1744981) (lf 3514795) (lf 131956831289446))) (node (node (lf 11476885643) (lf 35737953558581) (lf 139103053717661) (lf 3424599)) (node (lf 118209782161559) (lf 175926222979120) (lf 1639378441399468108) (lf 117657408552976)) (node (lf 105563922071696) (lf 5436448781) (lf 138555110105300) (lf 131953610063926)) (node (lf 96218744414351) (lf 9003002018649834406036) (lf 3440927) (lf 96218744414351))) (node (node (lf 1225023082331250700) (lf 136902151184567) (lf 860261) (lf 3260771)) (node (lf 6789122479188201341064) (lf 1679561) (lf 16040911023) (lf 126454038577176)) (node (lf 88859811120682653817520134) (lf 183623811153990) (lf 942139) (lf 12885688384)) (node (lf 11216124826914795094032) (lf 53332287348809) (lf 3408175) (lf 11216124826914795094032)))) (node (node (node (lf 4765048839) (lf 102266796662930) (lf 1117012018828214424) (lf 3375425)) (node (lf 82814444134824463330082835) (lf 103366643826842) (lf 108807751456828358694338600) (lf 3539313)) (node (lf 837755303000948874) (lf 5973286983) (lf 7852679219) (lf 12214255651)) (node (lf 1342104577679573002) (lf 131955422724240) (lf 1139544861982818492) (lf 138552827412566))) (node (node (lf 83572548509830) (lf 1396146674501730326) (lf 1810525) (lf 3244363)) (node (lf 3691192343) (lf 12685107357) (lf 16040878283) (lf 3342715)) (node (lf 8117414157133615890572) (lf 8560262142083443769480) (lf 66528306159669) (lf 126455514972206)) (node (lf 1450125) (lf 5973385237) (lf 3293449) (lf 133057014022256))) (node (node (lf 9731940491) (lf 35737953558553) (lf 53332555800657) (lf 3211609)) (node (lf 963853893275631750) (lf 106115288670369) (lf 16980484301) (lf 131951059927056)) (node (lf 811043) (lf 14027432139) (lf 1693419988130267224) (lf 105565599039546)) (node (lf 1071953480082866318) (lf 1540279456911474758) (lf 3178789) (lf 1071953480082866318))) (node (node (lf 114909770817679) (lf 136352328261814) (lf 57731273252903) (lf 3424615)) (node (lf 7969822190145161576584) (lf 1630279) (lf 1657386792527921232) (lf 138548666662936)) (node (lf 127005875298439) (lf 1712209) (lf 8389566525) (lf 133053792796736)) (node (lf 106114751783057) (lf 66526963769429) (lf 3522863) (lf 106114751783057))))) (node (node (node (node (lf 9518817198302440800262) (lf 16174686353) (lf 103972048106303450790821912) (lf 3359031)) (node (lf 7674638256168252850316) (lf 4094124075) (lf 128108608643271) (lf 3309929)) (node (lf 3959660571) (lf 6912794631) (lf 132507057856689) (lf 105563585773596)) (node (lf 3825541159) (lf 6510223377) (lf 68727329235005) (lf 15435874371))) (node (node (lf 11208351879) (lf 7852171315) (lf 14832787611) (lf 3522881)) (node (lf 12013723795) (lf 35738222026805) (lf 136905372803273) (lf 3252619)) (node (lf 51131384569869) (lf 7047028745) (lf 13651113095330339110962) (lf 16107044899)) (node (lf 1532075) (lf 14430150867) (lf 3227907) (lf 16643981408))) (node (node (lf 2885787659) (lf 100617327796375) (lf 68725987057693) (lf 3490127)) (node (lf 3691175943) (lf 139101174472861) (lf 130857723248810) (lf 83572547584016)) (node (lf 19193348118) (lf 13758980235) (lf 139104933028083) (lf 102266795671606)) (node (lf 1062952877965000844) (lf 14832804051) (lf 3391763) (lf 138555109113976))) (node (node (lf 96216999387275) (lf 35737953542169) (lf 193520556769360) (lf 3440993)) (node (lf 84122774184073) (lf 106115221553312) (lf 16175177933) (lf 95667712540696)) (node (lf 56628003282983) (lf 15906513101) (lf 136905641238713) (lf 126456320278586)) (node (lf 62125695688745) (lf 999917878962176198) (lf 3162407) (lf 62125695688745)))) (node (node (node (lf 9799024774) (lf 32439284424723) (lf 119311441666201) (lf 3506487)) (node (lf 1812111379) (lf 3959775259) (lf 1071984270166999206) (lf 3342701)) (node (lf 102814874558611) (lf 127007083520135) (lf 8892402629997261095088) (lf 10469810204)) (node (lf 7046832169) (lf 62128917192777) (lf 139104664395965) (lf 16912449603))) (node (node (lf 13356032135) (lf 7852236853) (lf 14966939803) (lf 3227973)) (node (lf 14161436819) (lf 35738221977629) (lf 136355549880520) (lf 3473785)) (node (lf 121506840682651) (lf 13490512009) (lf 133605898215603) (lf 100067235512366)) (node (lf 11745452171) (lf 133605092909203) (lf 3350935) (lf 16241279077))) (node (node (lf 10403045515) (lf 101167352037526) (lf 16980353229) (lf 3293523)) (node (lf 118207768879251) (lf 1441187618913452080) (lf 1941613) (lf 100065222246416)) (node (lf 106113677861009) (lf 6241755211) (lf 138555110105330) (lf 12214599734)) (node (lf 166029477404714) (lf 14564368533) (lf 3391773) (lf 166029477404714))) (node (node (lf 95667176464518) (lf 66524816023577) (lf 16309346531) (lf 3539297)) (node (lf 101715631349909) (lf 811075) (lf 16175194287) (lf 10201096216)) (node (lf 56628003266567) (lf 15906480269) (lf 136904768684216) (lf 138550948364346)) (node (lf 35737416572945) (lf 999917328870719638) (lf 3162411) (lf 35737416572945)))) (node (node (node (lf 4764803079) (lf 133603213631667) (lf 977398781112287384) (lf 3391803)) (node (lf 5570224147) (lf 103916399583387) (lf 66528037642343) (lf 3457393)) (node (lf 12550643867) (lf 126458200121478) (lf 1990771) (lf 136349911810076)) (node (lf 1400875) (lf 131955422757064) (lf 139104597278908) (lf 131955757547606))) (node (node (lf 110510650499207) (lf 31339772698647) (lf 122060556288154) (lf 3162439)) (node (lf 1237015) (lf 12953559227) (lf 15906660555) (lf 3219847)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 133605831098546) (lf 117659421818926)) (node (lf 1400973) (lf 6241820755) (lf 3547567) (lf 133056342933606))) (node (node (lf 13624369291) (lf 31339772813337) (lf 139103053652125) (lf 3473751)) (node (lf 118209782145171) (lf 106115557171377) (lf 16980517101) (lf 9664462864)) (node (lf 319523) (lf 7315628109) (lf 2039929) (lf 133053121708086)) (node (lf 792729753094504590) (lf 1761367) (lf 3473695) (lf 792729753094504590))) (node (node (lf 1225023082331250696) (lf 136901614297241) (lf 893029) (lf 3309923)) (node (lf 7969714099905612644488) (lf 1745097) (lf 1974385) (lf 131951596797976)) (node (lf 100617059360903) (lf 22415016010) (lf 207816020082746) (lf 12885729344)) (node (lf 12953460911) (lf 66526963769431) (lf 3440943) (lf 12953460911)))) (node (node (node (lf 9597689991) (lf 133053390700723) (lf 14967087315) (lf 3408193)) (node (lf 10134659219) (lf 103366643761306) (lf 108807751488355205353373736) (lf 3359091)) (node (lf 1286173) (lf 7047094345) (lf 64329148424243) (lf 12482723875)) (node (lf 12550791339) (lf 1728595) (lf 1958111) (lf 827488))) (node (node (lf 109960827576454) (lf 1396146124410372118) (lf 68725987057749) (lf 3342667)) (node (lf 5838675991) (lf 16980091067) (lf 16040878251) (lf 3375485)) (node (lf 19193348118) (lf 1663051) (lf 68727597867093) (lf 131953073193006)) (node (lf 1941681) (lf 7852499029) (lf 3326217) (lf 136355548954736))) (node (node (lf 10537246859) (lf 66524816023607) (lf 1585320401323098192) (lf 3244381)) (node (lf 963870385950048390) (lf 869298094524989600) (lf 2072813) (lf 133050571571216)) (node (lf 434217) (lf 14832738507) (lf 1693419988130267192) (lf 12482797626)) (node (lf 1071953480082833550) (lf 1540279456911474710) (lf 3195173) (lf 1071953480082833550))) (node (node (lf 114909770817673) (lf 136351858475160) (lf 1612345848116297798) (lf 3457383)) (node (lf 7969822190145161560200) (lf 5839069255) (lf 1657386792527921200) (lf 10469269532)) (node (lf 100067236438150) (lf 6510223437) (lf 8389501021) (lf 136352327729216)) (node (lf 132504104607919) (lf 53332287332377) (lf 3211569) (lf 132504104607919))))) (node (node (node (node (lf 1138823) (lf 132504104607889) (lf 136903762043093) (lf 3408183)) (node (lf 7674638256168252850312) (lf 4094124059) (lf 128108608643239) (lf 3342697)) (node (lf 3959644179) (lf 98531217821732469624815622) (lf 132506789224625) (lf 10469531676)) (node (lf 2751782921) (lf 7583965201) (lf 14020088509751603462204) (lf 16107044931))) (node (node (lf 13355835527) (lf 4094107701) (lf 14832722075) (lf 3547567)) (node (lf 14161207443) (lf 35738222026781) (lf 136355549880550) (lf 3375481)) (node (lf 10478164998020038606868) (lf 14027399367) (lf 134706483716307) (lf 16241279011)) (node (lf 1400971) (lf 16309199059) (lf 3285391) (lf 16912449632))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 12839492372788570325020) (lf 3539279)) (node (lf 5838659591) (lf 16980091037) (lf 130857723052202) (lf 85771570872336)) (node (lf 88521223381137) (lf 1663115) (lf 136905641320661) (lf 105565330604086)) (node (lf 1433647) (lf 16443416787) (lf 3424537) (lf 1433647))) (node (node (lf 96216999387271) (lf 66524816023605) (lf 1585320401323098192) (lf 3473761)) (node (lf 101715094462613) (lf 581699) (lf 16980484301) (lf 100065759117336)) (node (lf 56628540153895) (lf 14027432077) (lf 136905574121688) (lf 131953878499386)) (node (lf 35737416622097) (lf 8191327264458147414166) (lf 3211559) (lf 35737416622097)))) (node (node (node (lf 1105927) (lf 63225878470707) (lf 136903762043033) (lf 3522871)) (node (lf 3422724115) (lf 11584825526706189451290) (lf 1071984270166769830) (lf 3285391)) (node (lf 10537361555) (lf 127008023044231) (lf 1085498367919390896) (lf 126454307012636)) (node (lf 3825541129) (lf 62128917192721) (lf 139104127525053) (lf 14362083414))) (node (node (lf 7305658333200028598407) (lf 7852171285) (lf 14161633435) (lf 3260741)) (node (lf 86321931657363) (lf 68723839311925) (lf 16040960227) (lf 3506553)) (node (lf 121508719763613) (lf 14564335817) (lf 134156727894226) (lf 102266258800686)) (node (lf 12550758539) (lf 16309182611) (lf 3449251) (lf 16643981413))) (node (node (lf 11476787339) (lf 100617260679318) (lf 14832738461) (lf 3342675)) (node (lf 100615582834823) (lf 175926223011896) (lf 68727060930637) (lf 102264245534736)) (node (lf 88521156264080) (lf 6241787981) (lf 136355885498580) (lf 12214640694)) (node (lf 166029477404710) (lf 16443482325) (lf 3359007) (lf 166029477404710))) (node (node (lf 95667109314694) (lf 94300641405253634983526424) (lf 16242229475) (lf 3162467)) (node (lf 101715094446217) (lf 696397) (lf 1958119) (lf 117657945423896)) (node (lf 88858040197222780681601030) (lf 8707854109071898132620) (lf 1024115) (lf 12885450816)) (node (lf 62126769446953) (lf 1777753) (lf 3309867) (lf 62126769446953)))) (node (node (node (lf 2617434119) (lf 133602945163411) (lf 1117012018962530456) (lf 3277117)) (node (lf 5570256915) (lf 102816351084699) (lf 62129454243881) (lf 3482023)) (node (lf 12550627475) (lf 1646665) (lf 7852679267) (lf 138548935098396)) (node (lf 32438747488267) (lf 114912656949392) (lf 139104060407996) (lf 133055269191766))) (node (node (lf 110511187370119) (lf 1396146674501828646) (lf 120960373571738) (lf 3211591)) (node (lf 1677910035) (lf 106115557187741) (lf 15906660523) (lf 3277179)) (node (lf 8117414157133615939724) (lf 14564270217) (lf 2007157) (lf 11677728814)) (node (lf 1941675) (lf 7852433491) (lf 3383707) (lf 136354877866086))) (node (node (lf 13624500363) (lf 66524279136309) (lf 1135028616360984732) (lf 3490135)) (node (lf 118209782145159) (lf 106115557171361) (lf 16175177933) (lf 9664503824)) (node (lf 352291) (lf 6241755149) (lf 66528306077753) (lf 136351656640566)) (node (lf 1071953480082866342) (lf 48934106587159) (lf 3490079) (lf 1071953480082866342))) (node (node (lf 88520417992841) (lf 136902151184537) (lf 958565) (lf 3342691)) (node (lf 7969822190145161576596) (lf 1745101) (lf 62129722499121) (lf 133051108442136)) (node (lf 127005875364007) (lf 22415016006) (lf 2072701) (lf 126456722931776)) (node (lf 11879702673) (lf 53332287348761) (lf 3457327) (lf 11879702673)))) (node (node (node (lf 11208302727) (lf 133053122240658) (lf 14967087307) (lf 3440961)) (node (lf 12013707411) (lf 846779546229620890) (lf 136905372803303) (lf 3277173)) (node (lf 51129237069837) (lf 5436416009) (lf 7718330419) (lf 12885426211)) (node (lf 11745452171) (lf 63227757764691) (lf 1949918) (lf 15435874400))) (node (node (lf 109961364447366) (lf 101717107957927) (lf 53332555767837) (lf 3359055)) (node (lf 47832447000599) (lf 139100906021021) (lf 16040681643) (lf 3391869)) (node (lf 19193348118) (lf 5167996939) (lf 68727597867061) (lf 133052584837166)) (node (lf 1548429) (lf 6241820693) (lf 3457297) (lf 138554572243056))) (node (node (lf 13758472331) (lf 31339772715033) (lf 1585320401323098192) (lf 3293533)) (node (lf 1253401) (lf 106115490054320) (lf 1941709) (lf 136349106503696)) (node (lf 1315106070263562274) (lf 15906480331) (lf 1693419988130136120) (lf 117660227125306)) (node (lf 1071952929991475342) (lf 1540279456911376406) (lf 3260709) (lf 1071952929991475342))) (node (node (lf 6493974569610265067656) (lf 136352328261784) (lf 1612345848116297766) (lf 3506535)) (node (lf 1269787) (lf 6912811079) (lf 13577312604388730732592) (lf 95667980976156)) (node (lf 126456052433063) (lf 7583965261) (lf 8389500989) (lf 138551351017536)) (node (lf 132503030849681) (lf 66526963769417) (lf 3162419) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1e36a81eb0e6d 0x1cc23e4c47509a5 0x1b423e5c1eb03e2 0x1f2e3e586cb03d2) (w 0x11f23e6c38306e5 0x11fa3e7c2e705da 0xbe23e8c15502b6 0x7c436f47d3865e)) (q (w 0x1f5e36186788fab 0x173a3ecc4830c36 0x1f7630d87db8d86 0x19ec3efc6ab0be9) (w 0x1e7c24a87a48fc3 0x1f9620186f28fc7 0x1bd23f3c6c30c35 0x1fa63de87a10806))) (q (q (w 0x174a312c5b50c49 0x1e7a3f5c67b0d56 0x188a3f2c7b70fca 0x1fb62eb82d30b66) (w 0x1aa23f7c0ff0535 0x1fce30f87f18d56 0x1fde16987f58aba 0x1a4e35486ab0d25)) (q (w 0x1ac23fcc32f0835 0x1fee2ec855f0b6a 0xbe23fec46d0915 0x1b0c2f847ff881a) (w 0x200e35586649003 0x201e23288058d52 0x12542ad48098abe 0x20363ed86629017)))) (q (q (q (w 0x1b0c353480f8286 0x204e36186629023 0x202c23e87d70d4d 0x1b0c3094815892a) (w 0x205e2d8867c8c27 0x18123f3c7e70be1 0x94412548199022 0x20761ad87d29037)) (q (w 0xbe240fc6c30d21 0x85c125482186de 0x20142af48238196 0x209e2da85d8904b) (w 0x1a9434448298282 0x134e17884d30c5a 0x77a2e0c66b0b81 0x65414e482b8356))) (q (q (w 0x5040e680ff105b 0x20be2db85cf0be2 0x932418c2150495 0x130a419c0cf02ea) (w 0x3fc14e48358a4e 0x20e60f482d2906f 0x20ee2fb86970ba9 0x92a41ec2a70e21)) (q (w 0x3441f5483f8196 0x11942ac85029083 0x186c331869105a6 0x211610c800c9087) (w 0x8da2ffc6b30bfd 0x207c33c484784ba 0x212e02884c69093 0x20ec0a0484d83b6))))) (q (q (q (q (w 0xa1c428c1d1109f 0xa8c3f74853850a 0x175416781410fdf 0x17dc2db85b10c36) (w 0x2ec0a145b78be2 0x6cc0db85928be3 0x215e0a4877290ab 0x14ca42cc4d50a11)) (q (w 0x1354261485b8a8a 0x217e3ee814290bb 0x19ac334486185a2 0x118c432c62310c7) (w 0x21a634b864290cf 0x17e4322c66b0c89 0x21b62d7860890d7 0x1852437c80d08c5))) (q (q (w 0x219c16846158d82 0xbc42d6863290e3 0x6f417148738bc6 0x1ffa43ac2c30b2e) (w 0xea41f244098812 0x21de43282d08fff 0x73c2fbc5b10bed 0x1b0c30248798c42)) (q (w 0x21f63f9855e90f7 0x183243fc87b0c35 0x175c11d88818b66 0x221635586529107) (w 0x22261ef88878ba6 0x1a9c445c6c30ca1 0x173e40f85ce911b 0x1a6a447c86d0ba5)))) (q (q (q (w 0x8f2448c5030b6a 0x372449c5d71102 0x16d42fd48958146 0x225e44286408b6b) (w 0x1e6244cc37707be 0x226e3b8874b04ba 0xbe244ec177049d 0xfd43ab489f889a)) (q (w 0x198a450c74d0e96 0x1b0435f48a39116 0x22962d985d68d7f 0x1d343b9825d0f49) (w 0x184435a85dc914f 0x222409e461182be 0x73c2d985f8827b 0x169c30045b38bae))) (q (q (w 0xbc22d3c5df0422 0x16b42f145d78c52 0x1340ef45ad82be 0x2a411f800d0bc7) (w 0x22a60ce829d0532 0xa72455c5450ad5 0x6c414c48ad8232 0xa6a457c2b505be)) (q (w 0x200433148b18572 0x22d61d583e89167 0x131a45bc1ab03ad 0x7f416f48b98356) (w 0x22f628186f49177 0xb4245fc46d0989 0x1b0c31f48c190f2 0xddc462c6631187)))))) (q (q (q (q (q (w 0x1ee424f87be918f 0x232e33d84809193 0x1752466c5450acd 0x16bc46548cf90d2) (w 0x1e5424f87929197 0x234e270850e91a3 0xb8a3efc7df0c11 0x50a46ac2c30406)) (q (w 0x1aac32048d79112 0x5dc279848e91b3 0x23760bb81de91b7 0x237e15482a70e2d) (w 0x23863b282a70e1d 0x238e38982a70ed1 0x50a472c4950901 0x184413748e78fda))) (q (q (w 0xa72308c7af04df 0x178e2ce81a90bc6 0x4ca44cc8990ee1 0x20ec0a148e9889e) (w 0xcc425548eb839e 0x1c3a476c50f0a16 0x92a477c765020a 0x1442478c0cb0426)) (q (w 0x1a52479c32f066a 0xfd43a048f58b62 0x70426348f78e6a 0x79c16948f98366) (w 0xcf41ce843891f7 0x1a76361869c91fb 0xb3a233c80508cd 0x1f7c0e848ff8c36)))) (q (q (q (w 0x240e35985a09203 0x24160af80050bb6 0x157a483c4930ab9 0x1f9c16849098806) (w 0x1684002490b839a 0x20642b045a18b46 0x97437c45a38476 0x974398490d84b6)) (q (w 0x20b2488c72d121f 0x98c2af49138546 0x24261318908922b 0x120a233c40308ce) (w 0x16c4305491782d6 0x13c02884ca9233 0x247612e82d29237 0x131248fc4950ac1))) (q (q (w 0x207c31f492189aa 0x1882491c503103f 0x14dc2c845b18b62 0x16c62d88694924b) (w 0x1a5629b82a30b29 0x227a493c4d50b21 0x24a6218889f8892 0x24ae08b83ab0871)) (q (w 0x21fe167887f0471 0x24b620480cd07cd 0x1652497c4250539 0x10ca498c43b0a6e) (w 0x6e40ed4933822e 0x246433e49358366 0x24de2a785909233 0x165a49cc3c70761))))) (q (q (q (q (w 0x142249dc2a3099a 0x182411b493d8942 0x8da2d7c2090b5e 0xf3c2cb460982d6) (w 0x19263598648927f 0x18e24a0c49308f9 0x78428046398d66 0x1cf40f386da9287)) (q (w 0x251e0e381e9128b 0x1df24a2c7cb1289 0xea421c494984c6 0x2536355867a9297) (w 0xfb2155c2ab0e09 0xbe24a7c029005a 0x204431f49518792 0x254e25585089023))) (q (q (w 0x159a3efc7df0395 0xfe42af49558aa2 0x256643d869092af 0x246624089190475) (w 0x10e24adc4a90acd 0x17dc0e6495d868e 0x17ee44885fa92bf 0x8e2448c181049d)) (q (w 0x240c314496190da 0x154a481c2f1000a 0xb0409849638b1a 0x9f4170496580ba) (w 0x25a610a824e92cf 0xa724b5c2150541 0x21cc0af496d856a 0xb940dc82e090e7)))) (q (q (q (w 0x25c6151859692df 0x11824b9c3cb0b21 0xe3c232487790ee 0x25de335869892eb) (w 0x10d24bcc3a907d1 0x21024bdc44d0686 0xf3c29748418812 0x25fe1fb846092fb)) (q (w 0x26061f6832907d1 0x146c2d3c5a702bd 0xea43dd4983844a 0x13bc45f49858ae6) (w 0x4fc44383dc917f 0x164425a852e930f 0x262e40684609313 0x10c407f843b027e))) (q (q (w 0x26361d484591296 0x263e21c835d0865 0x14d24c8c0bd027d 0xc9c2474993842a) (w 0x11b429749958662 0x26660e08590932f 0x266e11c888f0285 0x153a4cec2b1059d)) (q (w 0x21f4167499f8a56 0x124c29b855a90fb 0x14424d0c48b0a5e 0x26962ce89a3893e) (w 0xf7c4d3c8a308c9 0x26ae0a482e09353 0x7844d6c4930a21 0x26be13682d30ac2))))))) (q (q (q (q (q (q (w 0x5044d8c80d08c9 0x4fa4dac3851367 0x201c2b049b7820a 0x2222403c4950806) (w 0x26e64c880bd07ee 0x130a4ddc3a505f1 0x25dc33449bd89b6 0x151c26c84ac92ef)) (q (w 0x27061a384ca937f 0x86a4e1c46d0b3a 0x11b44e18535035e 0x23141b949c58016) (w 0x220432b49c788ca 0xa8c14e48818472 0x223e44782389393 0x13644ad49cb827e))) (q (q (w 0x15a41288238939b 0x183433f847d0926 0x273e1ef86570cd6 0x1b924e8c2090e5a) (w 0xc044e88411017e 0x27341f784070e6a 0x151c297853308d2 0x11824e8c73b0e5a)) (q (w 0xf7c401c6531006 0x23dc4eac0c913a7 0x1cd439b843b0602 0x1cec4e88459086e) (w 0x50a4e8c72d138a 0x27661ee89d7910e 0x27324edc9b1027d 0x13ea4eec547080e)))) (q (q (q (w 0x2fc4e749df8706 0x27341f784110dca 0x1cec2a385330412 0x32409e49cf8e5a) (w 0x1cd447b80ff13c3 0x1cd418089cf0e6e 0x132c234872d08b2 0x1cec2ce89d100a6)) (q (w 0x265c4ee49c5938a 0x6bc4b549cf8a8e 0x27760d389c293a3 0x1d0a4f1c38108c9) (w 0x10dc22489e58ae2 0x27444f4c72f13cf 0x26e437249eb938a 0x151c4e684110e6e))) (q (q (w 0x277439d830101fe 0x11f40c4816e93db 0x195c335867f0906 0x17a432783a307b6) (w 0x16a42d586610c32 0x1ccc06380c3000a 0x3fc020813d0e32 0x1cdc47b87350602)) (q (w 0x11a411883b30a2a 0x1cec2ce80530996 0x1cd44f589ed13ba 0x6261a389c508b2) (w 0x211429a84b70541 0x15c439749c593d2 0x15243a1811713bb 0x344e280a90a66))))) (q (q (q (q (w 0x21144ee49c58312 0x14bc2a487430a6a 0x6260c489c5096a 0x1cdc21b80ff1371) (w 0xf2437287350602 0x151c4e789cd0822 0xadc4d549c58e76 0x11844bb84fa939b)) (q (w 0xa624eec383139f 0x85425b89e991f2 0x18cc17849eb9326 0x27924f6c37d0c67) (w 0x70c09d49e58a92 0x1b2c058814711f2 0x10844dc89b50dca 0x16744f380ff0236))) (q (q (w 0x27ac3978009000e 0x1cd4180859d0e5a 0x27ae07f813e93cf 0x10da4f7c43b08c1) (w 0x198c2e989ef13d6 0x194432986c30d56 0x23dc4f380c907be 0x116439b87350602)) (q (w 0x194e39d8189138a 0x14bc4c989e50e5d 0x111415b86fe938b 0x1af42af85871222) (w 0xa8c32886c30d4e 0x86c064829d07be 0xc0447b89c50e5a 0x116421687350e6e)))) (q (q (q (w 0x151c2a487410e86 0x12e429785350a6e 0x133439d8653096a 0x1232328c1890012) (w 0x14bc4df848b005a 0x16740c4865108da 0x194623484ca8313 0x8e423088130c09)) (q (w 0x14bc257859e8c0b 0x13ec424847c895f 0x195a329c4950706 0xc4c1f246bd8cd6) (w 0x19b4312899c9093 0x183e313860e937f 0x27161f2802b07d1 0x12ba4dfc9bf08c1))) (q (q (w 0x12be0c48431079e 0x12bc4f2c4b10b3d 0x207c27d41898312 0x8f2257c3830f9a) (w 0xfbc2b649e78c1e 0x271442449ef8926 0xb4015824c9093 0x27ce1c1850093e3)) (q (w 0x118a4fac3ef08c1 0xa40c049f78706 0xbe24fcc2490496 0x6260c489fb89be) (w 0x6260c483a713f5 0x18a24fec0c9027d 0x18a6178866f0d66 0xf724ffc49508f9)))))) (q (q (q (q (q (w 0x93a500c665110a 0xbc2501c4910056 0x13bc2cf462d8c5a 0x281e1c1845c940b) (w 0x2826246802d0621 0x12b42454a0b8916 0x283e24f8566941b 0x932508c3a705f1)) (q (w 0x15142c84a1384e6 0xfb405a898c942b 0x285e42483ef0626 0x2d405d89690e59) (w 0x15c44a7872f131a 0x1b9442483ef142e 0x227c3a18849081e 0x1cdc17c83430862))) (q (q (w 0x285e13a824c931b 0x27aa4c6c4591319 0x10ec1c180c910de 0xbe44c783430862) (w 0x1cdc39687350e7a 0x227c50a4a19931a 0x92a50ec7431437 0x26e43728275019e)) (q (w 0x46408b8215001a 0x3fc39a85710e5e 0x1cd418082f9131e 0x1cdc50c873b131a) (w 0x11724c6c189143a 0x1cba50cc3df1146 0x131c2b88a1f834a 0x16740c482f90686)))) (q (q (q (w 0x26360c48a1d131a 0xbfc318c63105e1 0x11a42f0847d0cc2 0x14fc0c5852f02be) (w 0x158428185370a7a 0x1abc33f86991016 0x125422e86690cd6 0xd0c218453d8706)) (q (w 0xfbc29e843b0cd3 0x1c6439987371092 0xbe41a4873b0e72 0x28764c687410e7a) (w 0x932510c5530a5d 0x23dc29e4a23929e 0xd0c218843b0e6e 0x1ce438c8733143a))) (q (q (w 0x1cf417c83490e76 0x249250ec98d0e82 0x1a9c22e880b0876 0xd0c49449258cc6) (w 0xbe450e8743144b 0xffc1fd84d2943b 0x1ccc348892509f6 0x24963a184950e72)) (q (w 0x1174513c8050ab5 0x165c2c9843b0a6e 0x24942c1845c9453 0x205433c86c30cc6) (w 0xc041c1847d0ca6 0x1cdc26188f708d2 0x167422c87350686 0x26343a08495143a))))) (q (q (q (q (w 0xd2439d81890e7a 0x13a42cf492585f2 0xfa406686e4931b 0x50a50ec3ef0806) (w 0x176631380b50bb2 0xdd4515c8c508c5 0x143a517c385145b 0x17540a04a318362)) (q (w 0xddc321c6430d2e 0x10dc51ac0ff1467 0xc04518837b06c6 0x131c2cf84590e6a) (w 0x1192518c4e90686 0x28c44924a37918e 0x249639d818905f2 0x256c518c3c90861))) (q (q (w 0x10e251cc4e90976 0x112450a4a3b8232 0x14bc51c859e947b 0x1cc251cc9250a8e) (w 0x2f44d44a3f8586 0x1044521c6e51483 0x1cf44ad838307de 0x2502522c73b0602)) (q (w 0xdec33585090cfe 0x2f41ef89a90cae 0x195e1f784110dca 0x1cb4335c0c90471) (w 0x8242b8872f042a 0x11f433e86970c16 0x159c2b5849304a2 0x1cdc1808a450cae)))) (q (q (q (w 0x28f422c87430e6a 0x14cc2348a390b3a 0x1cec0c485470a5e 0x263439e4657924a) (w 0x28e627489528cfb 0x20463e688111015 0x13a44a9837b138d 0x23dc18088110e7a)) (q (w 0x10c419e88490e6a 0x1cec32b87410312 0x24941e783cb0a6e 0x133c4e74a3d8e6e) (w 0x291e25d8430948b 0x24941e4852f0b3e 0x23dc5034a49947a 0x198c218843b0e6e))) (q (q (w 0xc0423e86790d86 0x212439e8735092a 0x1d0439d84e90976 0x28f429784690cae) (w 0x11242c84a079492 0x281e503859e947b 0x292639d89ff0e79 0x125429e83831489)) (q (w 0x194c2c188148a7b 0x19ea29ec3010a7a 0x29243e6867b91b2 0x28f43a148158e7a) (w 0x1c64399873d0a7a 0x1cec29784690e72 0x29162c8874291b3 0x119433cc8130cf1)))))))) (q (q (q (q (q (q (q (w 0x1cec285849308fa 0xdec1cb8813840a 0x1cdc47b88d912a6 0x1d0439d82f70602) (w 0x14bc23487350b3a 0x6244928657140e 0x11a419e84c291b3 0x14f6180853d1022)) (q (w 0x292e261833d138d 0x11a44094a4d8b3a 0x254c1bd8397149a 0x1ccc180853d0e7a) (w 0x167439d87390e32 0x15243a1873711ee 0x281c39a88d90a6e 0x62449282f70e82))) (q (q (w 0x14f650384590cae 0x142a32bc2b70535 0x1f32409c1e10926 0x124c2ad48d98602) (w 0x24963a08a0b11ee 0x2714503c0a50019 0x1a9c492845907d2 0xcf43e6863f0d86)) (q (w 0x15c50682fb0e7a 0x1b0e1bd84648c7f 0x1aac0d886650a1e 0x116447b89250d52) (w 0xf2c2a3863f0b3e 0x14d429785370e6e 0x62423684c3117e 0xbe231fc53d09de)))) (q (q (q (w 0x130c31f86a98686 0x14f4277818908da 0x18fe24f85088a7b 0x21f2492c88d07b5) (w 0x96c1694a4d84da 0x92c0148248949f 0x294e139856a94a3 0x252a52ac09f0165)) (q (w 0xb244a2494b88b2 0x258e1e78962928b 0x12620ccc1570331 0x11dc2a1449988e6) (w 0xc1e17383068a87 0x66a1a0c2e90681 0x11cc24d419b82ae 0x1276239849c8937))) (q (q (w 0x8422a0c4770a81 0x5540b7421182b2 0x134623a84d082df 0xe821d1c2eb0745) (w 0x5540b943a185d6 0x5c60aa817082e7 0x18420adc15b08d5 0x11dc4c1446b8e52)) (q (w 0x16a62d480048c23 0x122d5c5ab0009 0x171404d40058b4a 0x16962ed815e8137) (w 0x57a2e2c5dd02bd 0x17840af45db8bbe 0x177631582f082bf 0x15d2178c62f05e1))))) (q (q (q (q (w 0x1ae42ba45df8d6e 0x15d635d85748bc3 0x26a2e6c6c10b99 0x1aac2e3409b8d82) (w 0x16fe34b85be8b8f 0x17222e1c6270b85 0x1acc33745c98c4e 0x18ae35986348c4f)) (q (w 0x17b22f2c6b30bc9 0x1ad42e245ed8d66 0x177635a85dc8b8b 0x12317c6a50ce1) (w 0x1a9431640058d4a 0x18d634786728c5b 0xbc22edc68f0bb5 0x19842dd42f18d1e))) (q (q (w 0x1936330864c8b77 0x16a232fc6610cbd 0x198431845a98cc2 0x16f630c85bc8c63) (w 0x180a2f5c6190bd5 0x18642d546038c32 0x11c4176815a8b57 0x18661e3899e82b7)) (q (w 0x202a308c1590c21 0xa9c1674661924a 0x19c61b4850e8cdf 0x19ce00480a71121) (w 0x1402347c62505a1 0xf7234bc2d10b62 0x1582352c55f111a 0x8e2355c5d30fe2)))) (q (q (q (w 0xf144be46b38c1e 0x14c41e385348d6b 0x1ae632183788d6f 0x16aa35dc4eb0b3d) (w 0x1b060a180c70186 0xb8a446c547141d 0x23d428049258582 0x260e2a9853292fb)) (q (w 0x15824cfc5ab0ced 0x78424982d30fe6 0x50a3f9c50f0a12 0x5842474a57904e) (w 0x190e321837494b3 0x5ec0064a5b870e 0x297e15c859694bb 0xfb24c3c0bd130d))) (q (q (w 0xbec1b94a61861e 0x299631282ce94c7 0x250a352c0bf0d49 0x13342614943899a) (w 0x29a61e3859494cf 0x132a531ca6307c9 0x2fc1ee4a6b836e 0x29be26684fa94db)) (q (w 0x1a92538c0250019 0x18c434246a584c6 0xb3c34a855e94e7 0x222c31286a70d2b) (w 0x18c43454a758cb2 0x1a0c24c4a7789a2 0xc0409e4a798b8a 0x29f6051800c94f7)))))) (q (q (q (q (q (w 0x3253fc3e9138a 0x10c421980a300aa 0xe94540c3e9138a 0x1fc430d89ae9507) (w 0x324d7c5d30fb6 0x24b64968a8581a2 0x2672543c4dd0b21 0x152c2c84a8984a2)) (q (w 0xe7419e84309517 0x2a3e26c850a951b 0x16c616985b10a05 0x2912548c30108f9) (w 0x19ca522c5370a72 0x9c1f64673815a 0x2a5624985089527 0x126254bc86308c9))) (q (q (w 0xb3c3984a998322 0x114c22a82f89537 0x2a7e43189f6953b 0x122a4b9c3c912e5) (w 0xc242758aa18942 0x2a9610382e29547 0x1422551c46d1545 0x142a553c32b064e)) (q (w 0x1ff2554c50f0662 0x2aae24987fd89de 0x2882556c2070a21 0x11b42614aaf88da) (w 0x150a559c4ef1563 0x2ad62ad85610456 0x1b9255bc7fd0e75 0x8141cb4ab9817a)))) (q (q (q (w 0xbdc27485090a16 0x156c249893705ea 0x2aee3a085910a6e 0xf6c1ef80950745) (w 0x62425087fc812b 0x2afe0d988be957b 0xbc2560c4d50b2e 0xe74325853d062e)) (q (w 0x1ccc39c83db012a 0xe9c29e4ac38e7e 0xc340064ac585f2 0x143c10286ca958f) (w 0x1194564c37b070a 0x135455d86af10c6 0x2b2e47b843b0e86 0x2a662ad8a990abd))) (q (q (w 0x1422566c4b5086d 0x160c2ad46c38d86 0x1974223458389f6 0x102453f465d8c5a) (w 0x10c421983470686 0xd0c2614acf88b2 0xf2c5414ad189ae 0x116426a8927126e)) (q (w 0x2b4e10382e49507 0x119256ac3610101 0x13a442c4ad78706 0x298256cc49310b3) (w 0xd542694a6181ae 0x1312269c49509f6 0x13542cb8adb8366 0x1ce4269873d09d2))))) (q (q (q (q (w 0x1d0c21d87410e66 0x2a0256ec47908de 0x1a1a540c4590752 0xd0c56246878b5a) (w 0x2af42508ab115bf 0x200c1ed4abd8ffa 0x249a401c2fb073a 0x44c22b4ae18a6e)) (q (w 0x11644c64ae39296 0xb3c432846095cb 0x2ba6532866c95cf 0x2bae55782f50a79) (w 0xc243fe833507c9 0xbd45714aed8a7a 0xea429e834705e6 0x24b649683e695c7))) (q (q (w 0xf945678309113d 0x34c4bc4acf88b2 0x2bc6414866c95df 0x10ec21980ff1365) (w 0x2bd64788a5c95e7 0x1cbc4aec11912b9 0x2bd42474af78ae6 0x157c2ad82510926)) (q (w 0x124c52c884695f3 0x24442af85610a36 0xd1c21a4a598e5a 0x13bc52c4afb8232) (w 0x14644054a598e62 0x199444587f107b6 0x205c5244afd8cc6 0xf6c33086550a2e)))) (q (q (q (w 0x2bf422e8af3073a 0xc044c6873d0706 0x1cd43a08a050e76 0x2b22330c73f11ee) (w 0x2b2a564c4d50b3a 0x2b2e39f856f0b3a 0x107c579c1a5098d 0x19943f88abb15ff)) (q (w 0x13545648acb08ba 0x1cbc2b7874311ee 0x19842ce873f0ae6 0x1d0c26e8a449577) (w 0xd1c21b4a458ade 0x291457c4ac98232 0xa72565c5730e5e 0x27ac2cb84370972))) (q (q (w 0x1cb452c80c90572 0x2b242b787431596 0xdda52cc5730e5e 0x230c3f88a5905f6) (w 0x198c33288270c1e 0xe0c21d84650cda 0x94457a824c9597 0x32428c872d0abe)) (q (w 0xbec50c83db016a 0x15cc3978ac914b2 0x222c336860f104e 0x117433287f10cc6) (w 0x124c25b848a94b3 0x13342c784fb053a 0x131c2b98a1e95eb 0x1cbc2b7874315ea))))))) (q (q (q (q (q (q (w 0x3e250fc73f0ae6 0x157c128824b14aa 0x2d406485190e5a 0xca41968a1907b6) (w 0x107c2108a1f05f6 0x2964224889f08a2 0x199444588f50fe2 0x2b2c22e86630cce)) (q (w 0x1d0c47b87350e82 0x19842ce873f0ade 0xcb655d873d0706 0x2f450fc80f08c9) (w 0x8242924a598706 0x6bc26582a108d2 0xbec3968a4515f2 0x1fc41ee83db0192))) (q (q (w 0x198c332888b0d3a 0x1074214842b08ca 0x2964372832d073a 0x1d0455d873d0706) (w 0x15cc39788f70e6a 0xcb6330859d0e7e 0x130c17a841f126d 0xe0c39e84d512a6)) (q (w 0x1496237859d06f6 0x119234ec4d51495 0x149434e873d15fa 0xcb439d846f0602) (w 0x1cd43a086610b3a 0x1cfc2b7874311ee 0x149619e8374865b 0x2b1a330c51907b9)))) (q (q (q (w 0x2ac42658189035e 0x2b1234ec4ef08da 0x1a741a18347158e 0x2bac2b883af0e5e) (w 0x13bc55e8ac10e86 0x11b45358ab08d3b 0x1242522c4ef12a7 0x34525c17b061a)) (q (w 0x2aee277846d042e 0x1fc43e682fb1341 0x119433186651186 0x13bc0548437067a) (w 0x2b0623685350706 0x270c1a38053086d 0x14d4560821b1576 0x2aaa4e1c46d0a7a))) (q (q (w 0x23d41ed84fb05f6 0x119433186671116 0xe742148ab1099a 0x13bc50289c31557) (w 0x5844f349c38706 0x3244d084910d62 0x824422872d061a 0x14f429a89931592)) (q (w 0x281455584ef08da 0x1cf41c184ef1386 0x23dc39a87410d3a 0x108c522430d865a) (w 0xcac246469d95d6 0x107c2cf49a18922 0x13bc29785891562 0x277439e49c388da))))) (q (q (q (q (w 0x1ff455e84cd0926 0x270c21188031562 0x13bc186843b0d3a 0xc3619688f70e6a) (w 0x1a76398891114e9 0x1172401c2b90539 0x9241c18251104a 0x14cc244873d0a6e)) (q (w 0x167c10a89930d76 0x14cc2c6829a8913 0x27765008460904b 0x1cf44c485371021) (w 0x204619e859f09d2 0x204421849898e76 0x6e455448118e76 0xe0c39e84d50b2e))) (q (q (w 0x280607f814093cf 0xcf43368437104e 0x2aae4f389c708ca 0x1d0c29e88110b3a) (w 0x1cec180872f0ae2 0x262417a85529023 0x1d0410a85330a7a 0x26244f0872c9313)) (q (w 0xc04219843101fe 0xcb418688110e76 0x26263a0873511ee 0x14f417a8aab0aa5) (w 0x1cec18082150a66 0x23dc196830d1022 0x26242ce87410e6a 0x12d454a847c9557)))) (q (q (q (w 0x14f417a8a2108d2 0x2ac626a8596952b 0x2a5434e8abb8572 0x23641b9873d06f6) (w 0x205c4f58437067a 0x196432a882710d2 0x2aac39680c907be 0x1d0440889890b3a)) (q (w 0x1cec180832d11ee 0xdda34ec735061a 0x231c22e48119186 0x2a5618089898706) (w 0x258c555c1150535 0xbcc17a853308ae 0x15c4397853d042a 0x2a5433e4abd8e86))) (q (q (w 0xc3439d843b0cfb 0x2b0634e873511ee 0x1cc2563c2a710ed 0x2aa40f08ac70406) (w 0x2162563c4e909aa 0x275439649419282 0x10ec47b8735157a 0x1cb406483de93ab)) (q (w 0x209433182151116 0x1bfc563872f08c2 0x10844ea889f08a2 0x10ec54a873d1582) (w 0xc0419688f70d3a 0x1a7639a830d0e76 0xa8426085530a61 0x1182412c215086a)))))) (q (q (q (q (q (w 0x45437f89d5888a 0x157c2bd82ce9583 0x196431287311222 0x2aa2565c88b0d4e) (w 0x1b2c565820709b2 0x2b1439e838509d2 0xcf41a188d906e6 0xe9c3a08435104a)) (q (w 0x2b0432a8869065a 0x19943a185710e5e 0x1a741ce83db110a 0x1cd4186873b0602) (w 0x124c361482591ee 0x11a425b8a4908fa 0x8542a982a10a62 0x1b0e2ce873b0e82))) (q (q (w 0x1b2c48884931559 0xdec1c2855f0ab6 0x199423084650af2 0x1d0444586a7110a) (w 0x160c54a46cb8b3a 0x1b2c39e8383092a 0x1cbc56088250d86 0xe9c3a087430ae2)) (q (w 0x195447a8817065a 0x222c35388850cca 0x23dc34e839d07b6 0x1cd4186873b0602) (w 0x1cf427489e68b07 0xcf456288d906e6 0x1b0e180843512f6 0x13a426a8835124d)))) (q (q (q (w 0x20961c183768d97 0x10bc36588358e7a 0xf6c32a88690d86 0x1b0e39d8301073a) (w 0x12542348a6709f5 0x1b2c39e8a490706 0x1b0c2ce84290e76 0x205c19687410b06)) (q (w 0xe741ed865511ea 0x1cec18088f70d3a 0x19f2196c735061a 0x1a74196843b083a) (w 0x23dc39a830d0e76 0xbec05a83ec861b 0x3fc19e89c713b6 0xcb622c84330862))) (q (q (w 0x160e27d8a970d31 0x12541c18937099a 0x28143a0873d0e76 0x1cf41c1832d074a) (w 0x15bc3a184591506 0x118a33ec30d0e7e 0x230c333869115ba 0xf9c17d837310d2)) (q (w 0xcf439d800d01a2 0x10cc2188acf022e 0x2bec541873d0706 0xfaa34ec74308b2) (w 0x87c15046c3861e 0x23de18583ea8d97 0x15bc3a184db05f2 0x1cbc57d800d07de))))) (q (q (q (q (w 0x24dc39f84590ae6 0xeac1d2800d01a2 0xfec20186e50d3a 0x2bec33e83ef07fe) (w 0x15bc2b987430e5e 0xc3422c87410e7e 0x1cf41c189da8cfb 0xcd41f68859016a)) (q (w 0x1d0c29e8329065e 0x1a7607f83ef0ae2 0x1d0c3ed86631581 0x1cf405a8859027e) (w 0xcbc19a838307da 0xfbc29e832d0652 0xea421980ff1502 0x10cc34e872f08b2))) (q (q (w 0x116433e83a91502 0x2a9c1f2432d861a 0x2b1c26a83ef0cfb 0x1a762b8874309d2) (w 0x1a8c3e482ef1569 0x62c11585ad0d1a 0x1fc4281880b0ac2 0x273c333866511ea)) (q (w 0x4fa115c49508ba 0x2d408282ef90de 0xe0c11583ef07d2 0x1cec37f869d0e7a) (w 0xea44e1889f08a2 0x15cc2b8873f0e86 0x10ec22c87190e72 0xcbc19a88588d1b)))) (q (q (q (w 0x1bfe572830c8d3b 0x179415c890f02dd 0x62c18285a51452 0x1584524847f099a) (w 0x145c29d850309f6 0x281439d880b092a 0x15bc3a187190e72 0x23d43f8873d0706)) (q (w 0x198c33386650fae 0x1cf41c1853b88ba 0xc2c50e800c921f 0xfbc20186e5125a) (w 0x243e22c8af7121e 0xe0c39f843b0a75 0x82411c453b8e7a 0x210400649118c1e))) (q (q (w 0x13ec26684c9035e 0x281439d846f092a 0x10ec231866711ea 0x125453784c8925b) (w 0x3439d846f035e 0x23d4496830b0612 0x100c37284630cce 0x243c1d584230a76)) (q (w 0x113437f873d0706 0x1cfc2b78743113e 0x1a34397843b08b2 0x14ee3a0830d065a) (w 0x1bfe18588450541 0xf9419783350a11 0x252c26084b50dfe 0xbd45108457022a))))))))) (q (q (q (q (q (q (q (q (w 0x14f42748ae305e6 0x19f2487c3a908b2 0x19f627484d50d3a 0x85439682630471) (w 0x19f444f492d8412 0x243e1d48459121e 0x10343728263100d 0xcf440a82fb07ca)) (q (w 0x115c23481151296 0xbcc17a873b1442 0x2af4396853d15da 0xe0c1d484590e82) (w 0x122439648158e7a 0x14dc40584670e76 0x183c3f8892d0a66 0x1174372866d0cca))) (q (q (w 0xfb41f7840d016a 0x119e1c1843b07ca 0xe0c38c87390455 0x252a115c73d0e76) (w 0x3408c8489868e 0xc2c184822b143a 0x20542bb889f08ce 0x14541d4890f0e7a)) (q (w 0x10ec346872f0a76 0xc343a08459065a 0x6bc088829c8457 0x10d405583b0861b) (w 0x119e18083da865b 0xa7229dc1a50995 0x205615a868d834a 0x133e1bf84cf09f5)))) (q (q (q (w 0x922487c33d0869 0x128442c492d842a 0x3f404e80b29387 0x8ac39b409d81f6) (w 0x279e22284628457 0xbe250ec251059d 0x130a514c44f0896 0x18e42eb4a4994d6)) (q (w 0x29be180837694d7 0x129442c4a838706 0x2a561bd83830e7a 0xb7a55eca730935) (w 0x81c2874ac184e6 0x122c016817c958f 0x8841274acb891a 0x2b761f7856a959f))) (q (q (w 0xbe2575c58f0539 0x101c17c4aed894a 0xfbc23244078816 0x2be606b86c295ef) (w 0x2bf624583291415 0x2c06209841105f1 0x2552581c27705c9 0x255624f8a0f079e)) (q (w 0x1f4e1e483630fa5 0x283e19e842314c5 0x10c2531c5510ad5 0x23e42cb432d865a) (w 0x9dc2b64b0589ba 0xc840c68abc960f 0x10ca584c4fb0a02 0xb142cb4b0b821e))))) (q (q (q (q (w 0x26f61a189bc961b 0x2c3e26e82bd0b2d 0x2c462778aff1409 0x2c42589c4591409) (w 0x227c25185670b12 0x1322588c22b161e 0x25ec26d8597052a 0x11642cf4b158686)) (q (w 0xa74054821e962f 0x1cba58dc2991633 0x15bc3a18573161e 0x13ec39e4b1d8e7e) (w 0x132258fc493094a 0x159c2c48b21834a 0x2c44537873a9647 0x2a5423186631186))) (q (q (w 0x2c9621d822b113e 0x8ac58f84cd1641 0x1cd422c8a0f1646 0x199c46188f5164a) (w 0x227c54a84630cc6 0x2c442378b1d0876 0x1d0c2b9872f0e6e 0x283e115873f0ade)) (q (w 0x2c464de859d1629 0x167c58ac4ef08dd 0x2bd457f4b1d9622 0x27ac39d84ef140a) (w 0x290441388f50602 0x1cd43368667017a 0x102c22e873d0dca 0x2a5434e83290826)))) (q (q (q (w 0xfbc587843b113e 0x15cc3a1872f141e 0x1cfc11587370ade 0x283e109824e93d7) (w 0x1a3254ac37b1349 0xb1c2cb4af58576 0xf8c29e4aff89ba 0x11b4277832915fa)) (q (w 0xdec28743e38ffa 0x2c8e19583e4963f 0x69414c4b258a7a 0x2c92594c215164f) (w 0x2912592c3a908b2 0x14d256fc4a315be 0x62450d4b2b875e 0x144e1028512965b))) (q (q (w 0x4fa597c97708c5 0xd7c2184b318176 0x113450a4b3386d2 0x11645998406966b) (w 0x85414d4b338752 0x1164591889e966f 0x14f2591ca810752 0x27ac11583a90816)) (q (w 0x130c27488349673 0x21a440b847d08d2 0x1cec18083db0caa 0x2b141ce83431566) (w 0x124c19a853d0312 0x1cd44f583ef0e6e 0x104c52148359672 0xdda521c3ef0a7a)))))) (q (q (q (q (q (w 0xf6c32a8b3b90d2 0x1cdc1c18a43073a 0xf8c39d830107de 0x1cd44f5822b106a) (w 0x104c55c4a439672 0xf6c1ef839d0a7a 0x13642844ab987de 0x199457b837b167b)) (q (w 0x1cf42748ab9110a 0xf8c39d83011486 0x1cd44f587370456 0x28521f1c8351672) (w 0x2ccc59a483589ba 0xd8c2874a43880e 0xbec1808ab69573 0x2b0a57bc377156f))) (q (q (w 0x145455b8af708b6 0x18a6314815a95ef 0x2534348847d099e 0xfc41bb86411186) (w 0x1cec180898907e6 0x1ccc39c838315be 0x1cd424987430a2a 0xd0c57944cf964a)) (q (w 0x12942748ac50312 0x13ec40886908313 0x133c39d857d0602 0x62439e8adf0706) (w 0x1cbc2498b250e6a 0x1bfa0c4c7430ae2 0x21144a585350982 0x271429e83e514fe)))) (q (q (q (w 0x2a041d4845915c6 0x14f647c829c899f 0x133c39a8ab71049 0x6243a185710e5e) (w 0x8ac4f583e30e6e 0x1bfe39b83831456 0xa7a39dc4e91679 0x142c29481b9146a)) (q (w 0xdec26c81a5098a 0x1cf427485670e76 0x133c39a8ab70dfe 0x6243a185710e5e) (w 0x8ac4f5873707c6 0x1bfe1c18b3a899f 0x944129892d0e59 0x120c16781610b5a))) (q (q (w 0x2c240ad8731092e 0x1a4433a8b0709f6 0x18cc31886e5129a 0xfcc1fb86411186) (w 0x188432a8ac315ee 0x1ccc39c83830dfe 0x1cbc28a85550e32 0x10f42be85810ae2)) (q (w 0x2a0439a8ab70882 0x6243a184cf0876 0x27ac115873707c6 0x1bfe4d38ac2892f) (w 0x191c58386251535 0x1bfc1fb83770dca 0x15b4128873b06f6 0x1cd455b84970e7a))))) (q (q (q (q (w 0x160421e84411502 0x1d0c0c484cf0876 0x1cdc11589eb0a2a 0x2cbc27d418987c6) (w 0xb3c51f4497899a 0x133431285930546 0x94422e89cf0cda 0xa8c43382ce899f)) (q (w 0x125c2c944fb84a2 0x1b9413b873109f6 0x2c8c39a84cf07ee 0x124c2b587370706) (w 0x27ac1f185450ace 0x164a24bc22b0312 0x129459644cf89c6 0x27ac1f185450ace))) (q (q (w 0x28521f1c22b0312 0xe9c44f82f909c2 0x125c1f1873c89f7 0x28540e0859487c7) (w 0x6242a283e30876 0xb7a0c4c22b13d6 0x8544fc422b856a 0x56c31385a487c7)) (q (w 0xbd42a5895a892f 0x1bfe24f81808dcb 0x143a38cc4dd0b25 0x1ce626c872f840a) (w 0x2b2a39dc3f714d9 0xbe239ec56d04ea 0x1b023a1c89f1516 0x50a360c1410206)))) (q (q (q (w 0x20142304811816a 0x26260f785ac900b 0x50a28ec51d0471 0x52c17049a78192) (w 0x27ae13982e0939f 0x28d631886a10a81 0xb8a51fc35d12a1 0x4644e84a6d8402)) (q (w 0xeb406a83e894ff 0x2a6e2a3852e9517 0xbe255bc3a70a5d 0x25ce26a869d12e6) (w 0x1a82561c2190541 0xfd423246a18c62 0x2b7e1d78b0a958b 0x24da513ca2708c9))) (q (q (w 0x157249bc2f709c2 0x25dc2814ae3845a 0x2bde29c887c95e7 0x2c262c887d30acd) (w 0xec2585c0bb1335 0x158c2844b23815a 0x1542592c4e10b22 0x2cbe2b48b2d8796)) (q (w 0x11fa599caf308c9 0x124c2814b3588d2 0x28362368a0c9673 0x2cee01480a70019) (w 0xa7259ec1af0539 0x11144df4b3f8352 0xac42228876937f 0x2d0e13687569683))))))) (q (q (q (q (q (q (w 0xa825a2c66d08c5 0x14c0064b478356 0x2d2e23684ca9693 0x76a5a6c5710e89) (w 0x2b9a5a7c065035a 0x7325a8c40304da 0x13442c347e78fce 0x18c4345815f0a7e)) (q (w 0x4242d544d187f6 0xabc167468b820e 0x78c2d24b5384ce 0x234e1c888d296ab) (w 0x16b25abc1e302bd 0x45414e4b5984d6 0xf2c1e1852e96b7 0x2d760d5829c8787))) (q (q (w 0xf0a5afc46f0995 0x7e40ed4b6188da 0x10d4055843096c7 0x2d9e05e88d696cb) (w 0x10625b4c8c506e9 0x2ad220bc41705ea 0x80449244198d42 0x2ad610c829a8d43)) (q (w 0x2dae00688451655 0x2db614e80a90531 0x11825b7c1b90a1d 0x8543d14b718cc6) (w 0x2dce2b8856f0ec2 0x96c453840f0de1 0x2dde44f843296eb 0x16d45bcc161039d)))) (q (q (q (w 0xf9459d83ea96f7 0x124c0b085a296fb 0x23b25bfc48b0922 0x17ec0e74b8183f2) (w 0x2e0e1ad83968bf7 0x2e1617c83c90865 0x14d25c3c2450541 0xca41894b898436)) (q (w 0x2e2e1f683e90627 0xea429a4b8d8756 0x2e461d48b88971f 0x9325c2c98f1709) (w 0xa6c3af4b9382ee 0x12425cac2a30552 0x2dd43a64b9782fa 0x2e660b581ce96eb))) (q (q (w 0xbe25cdc4510e11 0x6045674b9d8612 0x2e860f586ce973f 0x8aa527c1e9149d) (w 0xcac1f54ba38406 0x21ec11b4ba5866a 0x10bc1f64ba78c36 0x28c625d8a309753)) (q (w 0xc4a5d5c58d0aa1 0xc4e1f683e9004e 0xd0c21a83690991 0x940138490975b) (w 0xfa41848b84975f 0xf1421a4b8587da 0x241251dca3b0762 0xf141d84bb1832e))))) (q (q (q (q (w 0x2ed60b5879e9767 0x2ede17c83a716ed 0xbd42248a6916ed 0x2ee624f848c94d3) (w 0x14224d6c37b1359 0xa442644bbb894a 0x2ef62c885930846 0x10d2497c58f125d)) (q (w 0x167a5dfc4cb0b3a 0x2efa5e0c4b10852 0x24be49785950526 0xa442cf841d0b29) (w 0x2ef45e0892f0966 0x14c429780ad0436 0xd7c265492f8a8a 0xe0c281435f898a))) (q (q (w 0x2efe1c38502977b 0x1d322c1c3830b05 0x2da42324bb5976a 0x3244304b698706) (w 0x1dcc3c782b103d2 0x1e843a687a70e16 0x2f1606483dc9787 0x1c2a5e3c3350951)) (q (w 0x137c5904bc98562 0x2b410d82f90686 0x2f2e43483789643 0xc041ed8bcd8caa) (w 0xdd25e8c3ef179f 0xe0c11b860b10d2 0x1cd43ca878f02d6 0x2f461288bd10e96)))) (q (q (q (w 0x1bcc05f88810e75 0x1cee3c9879f0ea2 0x10a42cf84f117a2 0x9441ce8209067a) (w 0x1826304818897a3 0x18243a988250e99 0x196432a860f10d2 0x2f4e1f7830107b6)) (q (w 0x18241c18a970c19 0x2f4c3a587950f1e 0x2f4429d84f10e76 0x8241d48b210826) (w 0x9441e183ef073a 0x2b45e385690436 0x1c42304c5310a5e 0x1e9a39dc767020a))) (q (q (w 0x2c863b08a978ae2 0x2814277842912a5 0x86a304c6090a5e 0x263427484290a76) (w 0x14c429780ad0c12 0x13a426c84c48a77 0x2f46064899a8c13 0x132c2628bc10a5d)) (q (w 0x14bc056821b034a 0xea42974bc18a62 0x1d1c064877097a7 0x209c1678bd58286) (w 0xe0c1ba4bd78c4a 0x2f6e5eb864717b3 0x1ecc5eec30106f1 0x191c5ed879517bf)))))) (q (q (q (q (q (w 0xaec0c48bc317ae 0x10bc40a829d0546 0x86c0d28251067a 0x2f443a94bc3815a) (w 0x277c414869a97af 0x1d345e8878e97b7 0x2f6c5eb879497c3 0xa7407f825117c2)) (q (w 0x2f0c26484cd0382 0x2f0427884ef17a6 0x86c24981a50c12 0x24bc29d856b0ace) (w 0x14c429780ad0412 0x2f060e0829c8a77 0x232c3204bc3898a 0x17ba465c30111b2))) (q (q (w 0x1345384bd78b52 0x2db4538c1db03ae 0x2f860ce8bdb853a 0x2f8e2c983cf0a9d) (w 0x6f42624be58b2e 0x2fa627881d697cf 0x2fae0ba80cf049d 0x1ade29886b70aa5)) (q (w 0x118a5f6c4ed03ad 0x20142af4bef870a 0xa840d9829a900b 0xc464d0831097e3) (w 0x1dc25f9c46d0921 0x12325fac7770602 0x2f8c5874bf788da 0x12425f1c2bd09ba)))) (q (q (q (w 0x1f5c23f4bf985f6 0x2ff6462846497f7 0x2c6a5ffc21f0531 0x24fc2a74c01857a) (w 0x300e0d081de927f 0x138c5c0c4ed1701 0x301e26e84c4980b 0xa72604c4f10342)) (q (w 0x1532605c19d126a 0x1354285454d927e 0x30361d68b8a927f 0x123a607c38508c9) (w 0x15142c94c1189de 0x20ae278882a9827 0x286260ac1ab0995 0x271406c4a1987ee))) (q (q (w 0x5e40ee4c1787d2 0x2e9c1664c19975e 0x8c01481dc974f 0x924503859d1837) (w 0x227c2cb4c1d849a 0x30862788be0983f 0x1822611c1c1037a 0x85c2378c258342)) (q (w 0x15a45e3856a984f 0xbd4254856c9853 0x30a661485510796 0x30ae19180130061) (w 0xe661cc82f30735 0x13f21cdc2f7072d 0x30be0f48c2d892a 0xdca618c52908dd))))) (q (q (q (q (w 0x2d6a1b9c3db112e 0xae416f4897857e 0xb4449d85009867 0x19b4333862511ea) (w 0x54018493b88ca 0x1d423283770646 0x13ac49e4015870a 0x127c275850a927b)) (q (w 0x30de274850e986b 0x131a61cc4e30372 0x2aa261dc50f0362 0x15408d4c3d89d2) (w 0x31061c982f8987f 0x1ff2621c1150865 0x2e12622c3350652 0xd1c0064b8588b2))) (q (q (w 0x21ae43581ce988f 0x165a352c3f90d49 0x128c17c4c498876 0x3136139822a9897) (w 0x166e54e82c70b35 0x15b2627c3310959 0xfe43784c5184e6 0xfdc3d24c5387ea)) (q (w 0x1bba62acc530df2 0x88262bc78f0806 0x1e6262cc52b015a 0x20a62dcc5518ae) (w 0xcac4244c5d8672 0x13c42cf4c5f87ca 0x1bdc1fb87a298c3 0x319616182de98c7)))) (q (q (q (w 0x13c0eb4c6783ea 0x924052822098d3 0xfd43be4c6b849a 0x21360d6884c98db) (w 0x15b20eecc6903b9 0x316a634c3e50656 0x167a637c3ef0ada 0x10ec2194c7189e6)) (q (w 0xb9c17e8abc98e7 0xadc1704abd88e6 0x136c2cb4c7584ee 0x31e61c1875298ef) (w 0x21c263dc1050e01 0xf3c5d54871854e 0x1ffe22c87fe9757 0x22e2568c4e915a1))) (q (q (w 0x13ac31f48b989e2 0x314e6298c568c7f 0x31d20c3c1871855 0x152451e4c2b8292) (w 0x24fe274893e947b 0x21325bac2c916e9 0x102c634484d89e2 0x28d623b8a3498af)) (q (w 0x2af2520c3f71481 0x1c0364abd8602 0x1134588406b80d6 0x28362778a0c80db) (w 0xdda588c44d1639 0x2a4a58ec301070a 0x2408d4a938046 0x13cc46e4c69800e)))))))) (q (q (q (q (q (q (q (w 0x1ff42368a0891bb 0x6e00d816e9413 0x1b1a0b7c3850dc1 0xc042404c75870a) (w 0x31fe18087b898fb 0x3206276817711d9 0x32641c0230499 0x29c20cfc217033e)) (q (w 0x26842564c8580a6 0xbec46d44ad891a 0x32260d081d6990f 0x322e3dc84950f89) (w 0x126a646c1b1117d 0xe1c36a449b8d0e 0x1ed424a87c08d0f 0xc461888490991f))) (q (q (w 0x2fb2648c0a301b1 0x13645c04c938342 0x325e1018c4c992b 0x2f9264cc0a30535) (w 0x6dc14c4c9b89aa 0x327e0fa822a993b 0x185a650c3870db9 0x12542ae46178bb6)) (q (w 0x329626688b89947 0x16aa653c3a91389 0x16aa654c1030202 0x45421a40b98172) (w 0x32b615a82e09957 0x77a657c2bb0539 0x2c542644cb180ce 0x85414c4b15898e)))) (q (q (q (w 0x32d605182a09967 0xa41254cb78496 0x254265cc215125a 0x25461f483ed0652) (w 0x2f8a65dc493177d 0x32f615a81a51966 0xa6265fc3290835 0x15aa660c2090546)) (q (w 0x2c52661c54b0792 0x109c58a4cc586d2 0x332606780f8998f 0x15b2641c0251905) (w 0x1542665c331065e 0x84c65b4ccd842a 0x333e27884ca996f 0x922668c0d50495))) (q (q (w 0xe746394cd382ee 0x335e260843699ab 0x314266cc37b06ed 0x45c5384b2f965e) (w 0x33764fa856c99b7 0x337e2b48b2d0ad9 0x98c1fc80bf0b45 0x14c02b894a8b47)) (q (w 0xd5c0c7887280af 0x1cc03a82d308c6 0xfc42df861b0cc6 0x26d42ea87db07e6) (w 0x21ca670c3850282 0xd5c0c7832307e2 0x1d4169846508c6 0x16fc30d866300e6))))) (q (q (q (q (w 0x2db2191c5d50fb6 0x13841cb4ce3833a 0x307a672c50b0a22 0x13862a582f909c2) (w 0x53a3f0c7e1039d 0xb7a673c24d019e 0x13a44904ce98406 0x33b61618ce899d7)) (q (w 0x1272677c5450ad1 0xe4417c449d94e6 0x33c62758aca94e7 0x164a679c2b90531) (w 0x159449f4cf58572 0x32405d86ee99ef 0x33b467b859299f3 0x33de26a82c30406))) (q (q (w 0x1d7a48cc16b1231 0x1d2a67dc6e9017a 0x33e667c86e7017a 0x33f60b580bb0de5) (w 0x23aa459c8b30399 0x5ac3db4cff82d6 0x25442194d018eae 0x340e22c83a9131e)) (q (w 0x341619583350ffd 0x341e193832f0ffd 0xb42684c80f13ed 0x342e3b986d503ce) (w 0x2cc2686c0c90475 0x3244494d0f820a 0x301e0d28c069a23 0x301a689c2bd1651)))) (q (q (q (w 0xcf43284d1588de 0x345e1808bdd0906 0x131a68cc1e905a1 0x96c1674d1b8686) (w 0x244106823c9a3b 0x347e1398248841b 0x1e8a542c0cd1509 0x183c6864d218ae6)) (q (w 0x34962b787a29a47 0x79c4734d278f4e 0x1164064878e9a53 0x180e30186a29a57) (w 0x1e6c38484510b29 0xccc03c803c9a5b 0x251c3e587789a5f 0x251e0fd82e28f97))) (q (q (w 0x34c614c823f03ad 0x2b1a699c2150a65 0x18c2563c4e909aa 0x9b41674d35887a) (w 0x34e615785ac9a6f 0x2ef631088f51779 0x118a24bc573092d 0x34f61c48d3b89a6)) (q (w 0x34fe1fd83ff0c66 0x56c33a8d3d0c61 0x15741fd83ff0a2e 0x1fc447a88630ac2) (w 0xb3c30f86210c46 0x145e13382a5092a 0x8b42a189890d45 0xb3c2b0855d07f6)))))) (q (q (q (q (q (w 0x110421e86329a7b 0x278e1ff89e29a83 0x93269ac4411a69 0x12b26a1c17b019e) (w 0x4640064d4582ee 0x20e41528b589a8f 0x16b25acc1e905a2 0x4fa6a4c26104ae)) (q (w 0x15f42314d4b816a 0x218c31088f50a02 0x6bc4564d4d8c46 0x353e1d78932915b) (w 0x11fa6a8c0cf01ed 0x6e24a89ff0036 0x6c2b085eb1a7d 0x1f5c3f888f510c6))) (q (q (w 0x186c30f86210c46 0x179400d4d53892a 0xa9435385a50fae 0x7a46a982cf1a7a) (w 0x119269ec49503de 0x1f5c43186911a7e 0x16942f2801b0cfe 0x7a469e82671312)) (q (w 0x11143844d3d83de 0x11841be84d09a7f 0x278c30e86bf08c6 0x1682268c62310c6) (w 0x127c2b44d538212 0x355e2b8875e9aab 0x346a6acc1050e11 0x7c45df4d1b89ae)))) (q (q (q (w 0x35760b0823c9ab7 0x24926afc4ed0b3d 0x1682492c1f50292 0x223417c4d61818a) (w 0x26941c883931602 0x2696163879a911b 0x140423184cd1891 0x188431188f510c6)) (q (w 0x16541b48b009893 0x358e2a2856b1826 0x226c483c537120d 0x28542c8850b0f32) (w 0x359e6ab89a49acb 0x165a6b4c38f0f1d 0x355c3cd8d6b89ba 0x35be1fd86329adb))) (q (q (w 0x1e6c6b384511ad9 0x1f6c0a04d679aae 0x4146b9c61b1ae3 0x78415382d11aeb) (w 0x1d7c6b387090ee2 0x355c4cc879a9aef 0xe0c69d87929333 0x188c47a8863117e)) (q (w 0x6cc1ff83fb0c42 0x1e6444d887d059e 0x1e0429b85450b16 0xa9c6ab879b0f22) (w 0x1e3c3b8875f0e12 0x34ee1c188708b17 0x13546bccaa9113d 0x14ca6bdc4ed1562))))) (q (q (q (q (w 0x35ac2cf8d7d883a 0xb3c54f86229aff 0x1e3c6bf85451136 0x1c241538d6b0876) (w 0x60a6bfc4f10ee2 0x2ae44934d81804a 0x15142b58b0109aa 0xb3a55cc2511136)) (q (w 0x13b455c8d839ae6 0x4141538d570f36 0x2ae63b8875f0e12 0x940c18d7d18e1) (w 0x26640d9893503ae 0x2ae43ca858b09e2 0x1e522c5cd771ace 0x35dc2c58d7b1afe))) (q (q (w 0x355c3cd875f1ace 0x1f6c145813e8b17 0x174c14189609333 0x2ae61438961827e) (w 0x35de3ed861b1a39 0xa9c0828d7f9662 0x162c3778d670e12 0x162e3b8874b0ebe)) (q (w 0x30d26b3c5730f2d 0x359c3af4d8589aa 0x35aa6c4c58b1b0f 0x5024d2c79b134a) (w 0x36363848d8b820a 0xb4430d87db134a 0x1e524d2c1e10ee2 0x1e3c25c8bd91aca)))) (q (q (q (w 0x2a421b833d03ae 0x13c40b0821b015a 0x21ec46187f1108e 0x226c167861b0c3e) (w 0x8243b8874b0f32 0x16526b2cd570f36 0x361c6b28545058e 0x355c6c489a50f36)) (q (w 0x226c6c149a58ebe 0x359c41a81050ee2 0x355c3cd89a50e12 0x70c09c49a58ebe) (w 0x2e24054809f0387 0x16542cb852918b2 0xa8c1538709043a 0x1e6c3af8d89134a))) (q (q (w 0x1e5a10ec7711aae 0x1d7c104820f0b16 0x3145eb458b8e96 0x1144db81990182) (w 0x184c2e6828f0252 0x41430d861d0fb6 0x15ac2268b00808b 0x94444d8d670a8a)) (q (w 0x1c240228771059e 0x1d2c390878108a2 0x2e6a022c43b038e 0x1163b88045054e) (w 0x114438482a710fd 0x1143778cf904b6 0x1d2c3af858b043a 0x1163b88d570f36))))))) (q (q (q (q (q (q (w 0x159a0ccc5450b29 0x12944798aa90b12 0x209c2288d8c843b 0xb7a2c5c4630cda) (w 0xe0c403461384fa 0x209c6878b9a8c3b 0x1bbc62d84610cda 0x26963c7843b0e96)) (q (w 0x1e6a5cdcaa9183d 0x1146b68bd78586 0x209c6c54d0f9aae 0x118c492866d0e12) (w 0x1e3c1c7843b134a 0x7ec36981fd0f2a 0x35b657884629acb 0x1b4c6bd8795071e))) (q (q (w 0x41416182e3029a 0x10ec4d289250e12 0x1e6c0228d0f1aca 0x26963c7875f1aae) (w 0x2f5e0228d5717ad 0x7ec369838f0b15 0x1e3c67b87950876 0x4141c182ee8b17)) (q (w 0x9dc67c84510e12 0x1e3c2c58bd705be 0x269467b87950ebe 0x1e6c687843b008a) (w 0x137460940459aae 0x26962b987970b17 0x1d7c5ebc5710f35 0x355e0ad84829a1f)))) (q (q (q (w 0xbe26b2c4a30ad9 0x23ce28788f306d2 0x11b4646850519e1 0x35ee11a81428a0b) (w 0x360e1308163046d 0x354a6c4c16b03a1 0x3046b04d53820e 0x36360ad847e9ac3)) (q (w 0x21ec42382891b11 0x5ac167861b1002 0x1d2c3b887991136 0x11442887349b1f) (w 0x5ac428c28b0512 0x1d7c02287350e96 0x24fc2528a1a9b23 0x7840f4879509aa))) (q (q (w 0x2c0426d8a1a9b27 0x22ac3778d958826 0x364c5d3825104b6 0x363c2b987971b22) (w 0x1cd43a5875f02d6 0x2e9e3b88d0f008a 0x1d2c42388510ebd 0x1e64167861b10f6)) (q (w 0x2ada428c7711136 0x5844d082f90a92 0x11b44de8851156f 0x1d7c2b9879709de) (w 0x21465d387931a1e 0x1e5c6c7c46d125d 0x2e9c3c988510ae6 0x150a428cd0f0ebe))))) (q (q (q (q (w 0x25644234ba7877a 0x211a4acc16b185e 0x11b44d081610fbe 0x7a44ac879309de) (w 0x135426d879505f2 0x16542cb8549099a 0xa0c142879708a2 0x1cd43a587990ae6)) (q (w 0x1c241518d0f008a 0x1dc43af8851054e 0x34b42a287968fbf 0xa8c15387df0ae6) (w 0x15dc3af877110a2 0x265449e47df9a1e 0x28f4539485189d6 0x23b24acc50f1552))) (q (q (w 0x29ce26a899589d2 0x12040ad8019133d 0x1a7c2a1401988fe 0x15840ad83fb0c6a) (w 0x24fa4cfc47f0aba 0x124c24a87950406 0x1fc44a6899e9a5b 0x36442fa8d889b23)) (q (w 0x82c0b587990aee 0x17e445281448417 0xa2c0b581d11b23 0x34b4144820b0466) (w 0x343c3c787df0ae6 0x1e643af80450e6a 0x30400c420b8e96 0x1d2c0b587210f02)))) (q (q (q (w 0x16a26c9c0450e6a 0xa346c983050136 0x19341d081d1032e 0x56c1fd822f0cea) (w 0x12042ae8561133e 0x17dc40b86a708fe 0x8dc305860710f6 0x1e3c2bb87210f02)) (q (w 0x11439a874b02d6 0x1e643af85731a5a 0x26e1058d0f0fbe 0x8f410681090031) (w 0x1854436894d051e 0x1e046c485f30bea 0x73a00cc16b0e42 0x358411e420d83c2))) (q (q (w 0x56c23f86810c1e 0x65c6a485a50cee 0x26c12b82610032 0x1e040b58d2d0416) (w 0x1cd43a587210f22 0x1e643ef8d0f008a 0x1cd200cc75f0ae6 0x124c565409b83a2)) (q (w 0x26c2fa87f10aba 0x82e3c9846d09de 0x8cc6c880450135 0xa2429885370416) (w 0x1143a582090516 0x15cc3cb879308da 0x95c2d2409b8ebe 0x183c0a282371ac2)))))) (q (q (q (q (q (w 0x7945ec8647104e 0x2d2c490833d0f2a 0x7440ca8197051a 0x1c843c88781039e) (w 0x1e5c23684ef0f1e 0x354c2d241978ae6 0x1c843c88781051e 0x95c06280c11762)) (q (w 0x21b46c18237047a 0x65c2f985f50c2a 0x1c843c887810136 0x1e6468787350e96) (w 0x1143af80190f26 0x13bc23689bd156e 0x15cc3cb80190f26 0x269200ccd0f0ebe))) (q (q (w 0x1d7c00c809b8586 0x363200cc7df1a1e 0x86a0cbc5151a5a 0x15242ca420b815a) (w 0x267a117c89f05f2 0x21ec40b86a715c6 0x742119c2370c16 0x19dc0cb86810b6a)) (q (w 0x5ac69682331a92 0x15dc3a587210f22 0x268411741978f2e 0x11b44de885302c2) (w 0x1cd40cb879309de 0x1f7c3c78d0f008a 0x6414282830546 0x663af85730f2e)))) (q (q (q (w 0x1f7c00c809b0f31 0x30da00ccd0f0ebe 0x20ec0e6404589aa 0x65e26c88be8137) (w 0x1012117c1a1098d 0x131a119c5dd0cb6 0x2bb2182c1b1037a 0xe86287851109ca)) (q (w 0xe84202c3911881 0x20045bc824c89cb 0xb44430861b016a 0x77460d8a068be7) (w 0x181e0bb8b930492 0x7e40d08c8117d9 0x3072326c01909aa 0x19343ca41dd83ba))) (q (q (w 0x10ec543464d9a1e 0x188c43184630cb7 0x166c38482a7059e 0x143c554856506f6) (w 0x9440fc84e30a16 0x2b443a1459b8ebe 0xfbc455846f0fbf 0x41412580b513b6)) (q (w 0xb1c0068709184e 0xdec60e8c1f02ea 0x181c022884d1552 0x1d7c4c684d503f2) (w 0x19343ca859b0032 0x166e68787710f1e 0x3222326c46d1acd 0x32c006485382ee))))) (q (q (q (q (w 0x125c2f3801a933f 0xb4c13582670b8a 0x140c3eb869b0c4a 0x1c843c883831086) (w 0x125400c82310ebe 0x19dc28b89888037 0x15cc1c18d3d02b6 0x1e443c087930036)) (q (w 0x64118875f0e42 0x19346a2401b8f32 0x1cd43c7875f0036 0x1dc42bb84f50032) (w 0x6e39a859b1a1e 0x684263841f1429 0xe0c624449789ba 0x75c0f081b905a6))) (q (q (w 0x131424b846f02ee 0x167c12884dd0342 0x2f1c67745178032 0x1d7c6b385e79156) (w 0xcd454e464d89ea 0x19de4558cef0332 0x167a326c5170c99 0x19340bb8c6b092e)) (q (w 0x6c00c878f0a2e 0x343c3b887350b36 0x1c241c288708037 0x165c369843b08a2) (w 0x1d7c0f081b9040a 0x343c26a87710f1e 0x125e68784d511da 0x24f228bc1b31935)))) (q (w 0x6cc60f459b8726 0x323445f864d9552 0x1d7c24b8d6709aa 0x2ef416844979a1e) (w 0x1dc40f4878f0546 0x1c2254ec4950036 0x165c21d84511a76 0xab78f1e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(10,7140235206648326674794322409488401),(12,117660227911766),(13,8781614054971603075118),(34,139104395854000),(43,133605092581515),(53,11678122127),(54,139103389196475),(74,103375628089503363965288518),(77,157783140196394),(78,65289816507427531120648328),(92,123615100178949695544115210),(158,396364600662245398),(173,23757471843),(175,1819509228529057826),(183,1134986279256858705),(184,10847144907794660253702),(185,10847144912192706764806),(195,1188999232510689289),(196,1425454),(203,133606837903530),(204,1139547611231649980),(205,163831125205002),(207,8965941876972687024262),(225,8744747586220979339412),(238,71939314343690258917744806),(261,116010960470195),(262,166038134448166),(264,11289920815357093109778),(270,76473745654672369569570992),(277,106115422945456),(279,130857723052207),(281,2434136767347830231678982132613144),(311,297135834677153679077911314456),(341,7084252354570109820987),(375,436899746758737942),(376,14794739153262386675778),(386,15973564593),(387,12027736550504451858438),(390,103366643654795),(392,8781690634858845749382),(393,8486502191235264069775),(401,390660774542793824806364689483518691262481),(406,8929224051753341321418),(416,181424519471114),(431,130857051988138),(441,3247018815225808371782),(460,16107839632),(461,117112015749264),(464,9187564047073665482928),(465,1522279351851835410),(481,133605831155925),(497,8966153550553824026798),(514,132505379938449),(515,136903762043084),(516,119311441690777),(523,136354006220952),(524,511805285337479959051515661745160391819330),(563,1540287703315832914),(565,74957828291419568188227608),(580,133605092442251),(587,74962293218724908780437590),(588,13282160193960348811304),(589,297137347494842340577020018722),(590,2434166482744992868098160277864488),(598,9150666055327894225062),(599,4169450606599229489222),(615,139104597450940),(616,436943330768368017234863737490384722657314),(617,500916249596007452038377671161135122415682),(624,9335174032310597648572),(626,9187564047073665220753),(637,9335174031211086110920),(642,8966203114338846646446),(649,1085497268139327633),(651,1139547061408899243),(654,93696068076206599713513494),(658,22416023632),(669,1121530463943147702),(670,1071967774539333786),(672,13724918087124272185396),(673,13724936101522781667380),(678,1117027414004564156),(698,224308694499386),(705,508966138500882520),(709,139104933011644),(717,1085497268072161425),(720,14351864145614343323654),(721,4464580488031405129753),(722,1747451634491129890),(723,282280554242613596177530372114),(724,14942159955973048975366),(725,15089733908562725388294),(726,1842027226665910306),(727,1896113853172211750),(728,4169432579004432842800),(729,157783140196390),(730,3547439),(731,1364693503376367672),(733,3318025),(734,3350793),(735,3481873),(736,3514641),(737,3547409),(738,1769969632627982370),(739,3449113),(740,3547417),(742,3416349),(743,3023135),(747,14315123807345938333762),(748,3547287),(749,1805998429646946338),(750,14499591248083033849922),(751,219910647988282),(752,222109671243834),(753,8228094636420488282251),(754,3186983),(755,9335174031211019157688),(757,3350823),(758,3186987),(760,19193585689),(761,6789226013595078623279),(763,3481903),(765,4169432579003291918374),(767,3186995),(769,3055923),(770,29319845722911877269700630),(771,8781690611767021273263),(772,16175087786),(775,3547447),(776,526953045662433298),(777,9150454358654328373400),(778,3416379),(779,1427696060947824674),(780,136355885244595),(782,4464621029226963206169),(786,3547457),(787,3187043),(788,34458075653734221088358466),(789,3187015),(790,14647165200672710262850),(791,3252579),(792,14942313105852063088706),(793,15052993570294320398402),(794,3285347),(796,3187019),(799,1121528814205984976),(801,5369315354),(802,3514703),(804,3187027),(806,9335137999664952246443),(808,130855441088611),(809,36574175493948582075834438),(811,869297544366366874),(813,16980541533),(814,307039356319737415769300418588),(815,3318109),(816,12618099930801560543254),(820,122060556353741),(821,1396163716999209010),(823,1441187618846343197),(824,8892402621749313249456),(825,1035943925054292115),(827,9335174031207529119901),(828,2941281),(829,2941263),(830,9335137990867450216649),(835,79172421288017),(837,15089733922307694616582),(838,12617998490),(839,238048629981232),(841,3088753),(842,931027632943218496799532130360),(843,4169450593402942357552),(846,139104395927753),(848,106113610784913),(850,4464634531228745654297),(852,14228742344),(853,1292599620488855608),(857,1950089428668399638),(858,133605831188693),(859,1135043461848514738),(860,4966629402),(861,16175128798),(862,3514711),(863,3416445),(864,15090724729621026455581),(865,8523395679932774531207),(869,8929066404872709161106),(882,9335174029561080512725),(895,9187564044322335940742),(908,16980541628),(919,1085498367919390865),(924,132507124760721),(925,1080966175620202523),(926,616566079210716153310124294297),(929,1139547610761756872),(995,783705507583754289),(996,200119438647372),(997,8855301942176215605295),(998,1504264404458881094),(999,196819561537603),(1000,196819561537571),(1001,14832836817),(1002,9150233644884560453681),(1003,3383655),(1004,1445712111812001830),(1005,3383583),(1006,2629919),(1007,9335174030111239061704),(1008,197365558796326),(1009,1117019159009239136),(1010,1117019161626460249),(1011,176474837868586),(1012,1117024659184681049),(1013,2941215),(1014,157784281120816),(1015,102816283074587),(1016,3449209),(1017,596759038729620380977033912376),(1018,1445722008624889912),(1019,4464634540573453647920),(1020,1117012018828288152),(1021,1292599621294161976),(1022,133606233923782),(1023,133605160050886),(1024,3383599),(1025,1139516821147566234),(1026,4464634536726975152184),(1027,36574175471427284195803161),(1028,4464634536726706651192),(1029,13872496542763753201752),(1030,2892063),(1031,2891798),(1032,2343063),(1033,1085498367918546993),(1034,12953542810),(1035,3481959),(1036,3088695),(1037,100617260548153),(1038,119311240405195),(1039,3023183),(1040,71334740879533037279838348),(1041,1094475876802961555),(1042,183626025934918),(1043,3547423),(1044,3547162),(1045,102816082608270),(1046,103366643630123),(1047,1860090012746776623),(1048,1094477526137757846),(1049,828762948495417479),(1050,139104933011676),(1051,103366643761179),(1052,1441214007528063023),(1053,2482463),(1054,8855139778499468304443),(1055,828762948696744083),(1056,8191322754810400415879),(1057,124523824041332732282282032),(1058,1094477525801844870),(1059,11437526296992653131814),(1060,8486502191785355919560),(1061,1071986465095934091),(1062,129754184671371),(1063,2482202),(1064,1085497268072161446),(1065,1071983717189550255),(1066,16980541611),(1067,725165861937872960),(1068,139104396050640),(1069,1139547611231568050),(1070,1139543212849643722),(1071,2629654),(1072,35738154827798),(1073,3514721),(1074,2892097),(1075,176478126571600),(1076,3481935),(1077,184171419263014),(1078,3449143),(1079,157786428899408),(1080,29319845686888028321480733),(1081,247613398103517356856889901090),(1082,139102986444960),(1083,3579082729848245289008),(1084,176474837868582),(1085,3383607),(1086,4464634531777360658488),(1087,2398346976349900914710),(1088,1544765462205054998),(1089,1292563883072208918),(1090,3449175),(1091,2810143),(1092,1292581477405999126),(1093,3383639),(1094,616567590700032063271412637841),(1095,1292563883072307222),(1096,8486326530506415587462),(1097,1292563332980850710),(1098,963870386218524806),(1099,139100771664029),(1100,64684615295467717686460438),(1101,9150548936445525671993),(1102,1040432131183337622),(1103,16980353224),(1104,1117010367546597430),(1105,2892119),(1106,3514655),(1107,1116998272918749241),(1108,71938023085116998112632966),(1109,1139547611231617208),(1110,12617998475),(1111,106115422945458),(1112,1139516821147631770),(1113,194067023913002),(1114,999917878961684627),(1115,1071959527463968934),(1116,129755929600175),(1117,1085473625686343855),(1118,111230030526305587991805976),(1119,133606502359210),(1120,292766964349526054),(1121,3383631),(1122,2892111),(1123,23690084422),(1124,9298280537558256320614),(1125,34155991790804699544371238),(1126,1139547611231748312),(1127,2744607),(1128,9187528005075795230806),(1129,9335137999662871871633),(1130,139104395731104),(1131,48384350666774),(1132,12322934004627232448586),(1133,1044962120432017583),(1134,1040432130981970062),(1135,1134992872366907451),(1136,8486340029205837258813),(1137,8929061886975671803965),(1138,13208413754460270542886),(1139,35737886392342),(1140,7563885732483294199948),(1141,26391433494550),(1142,9150670558927857172656),(1143,1035930179346415643),(1144,842274297670213779),(1145,72846562277375322411892912),(1146,3481969),(1147,8191327264457543041159),(1148,15973564605),(1149,1441187618644942865),(1150,122056126128203),(1151,226503757889592),(1152,170977212579878),(1153,2028448957264014187361744988487686),(1154,247607957051741242705001398278),(1155,1693488165703065656),(1156,13872496542762679066649),(1157,292766964349526058),(1158,1116976274834137143),(1159,122060555894859),(1160,1950157048700657686),(1161,102814672461867),(1162,13872496542762075086873),(1163,13208332681418425950255),(1164,31435871654542306642878486),(1165,130857051480203),(1166,1441218405574565936),(1167,13872496541113814548536),(1168,1139543212849643690),(1169,1508768004556062768),(1170,106114617417881),(1171,139104597450972),(1172,1139532765609935048),(1173,999917328333758611),(1174,1094477526137757862),(1175,1139547611231699126),(1176,139100838338653),(1177,999920077649698963),(1178,130854568714382),(1179,9335169527061703000269),(1180,1103514963975757970),(1181,626464154967882281909660164144),(1182,1085497268072218825),(1183,139104396050608),(1184,108208195993492474487914566),(1185,1657454966879428688),(1186,1080959577744744497),(1187,869298093920878737),(1188,9150449786876590481433),(1189,133605092835482),(1190,3449191),(1191,999917328870465671),(1192,8191349782456284315798),(1193,133606636576970),(1194,76171514204273961841959128),(1195,13872496542762007986201),(1196,76473524293743486061379729),(1197,9187577558973267247304),(1198,122059885076619),(1199,233649442512938),(1200,2250768520160596934678),(1201,136355885326525),(1202,7121163874714264961163),(1203,9150454358654328242328),(1204,1094477526070509718),(1205,1094477526070542490),(1206,106115422830746),(1207,12953518240),(1208,139104060407869),(1209,139104395927756),(1210,1585329197751664657),(1211,3023201),(1212,1094496769738989718),(1213,139103120760986),(1214,1914091971287842864),(1215,1585320401323089945),(1216,999917328870744214),(1217,9298276039462093471922),(1218,1080982122229792827),(1219,396364601467551769),(1220,123616834470152191827386402),(1221,157786428899416),(1222,1974494),(1223,122059885224090),(1224,157236001456153),(1225,1094498968359362743),(1226,1117025214578606256),(1227,134156727935186),(1228,227053110976534),(1229,30790016974870),(1230,1441220604597829661),(1231,824242854582894726),(1232,1071983720075436198),(1233,9187564047074940551344),(1234,9335174015264609714235),(1235,19193847863),(1236,3579064714900986707990),(1237,869298094524833945),(1238,1085498363892015185),(1239,710650429112027053534472577049),(1240,157786428866640),(1241,53332220182554),(1242,53332219740177),(1243,157234122432534),(1244,436896997308579865),(1245,118211661627592),(1246,139104194674893),(1247,4612122915974116999197),(1248,130857051701387),(1249,1139543212379734217),(1250,999917878962176135),(1251,436897547735875654),(1252,102815746965565),(1253,252231819058167830),(1254,869297544769020057),(1255,869298094524833937),(1256,1094477526070411403),(1257,3579082729849721765910),(1258,1585335794821431325),(1259,2809878),(1260,48384350765078),(1261,436897547735482390),(1262,3579082729849721864214),(1263,1657386792527921249),(1264,396364600662482970),(1265,193522167455817),(1266,15906619595),(1267,1585335794821365789),(1268,1071967774539399338),(1269,1121502422705299616),(1270,123314123386402266510065730),(1271,136901546549337),(1272,109413756493959),(1273,1657386792527863856),(1274,193528609906780),(1275,193521630584924),(1276,1035929081647349934),(1277,15906537672),(1278,157236001693722),(1279,13208413754460270772294),(1280,2343067),(1281,71939609680746622754275463),(1282,1892574),(1283,98416425255046),(1284,8966189604093008986312),(1285,8781695141208057888968),(1286,9150679567226287751366),(1287,842273746773524627),(1288,133604824416456),(1289,1121502422369616022),(1290,1139547611231781084),(1291,1121496923670519958),(1292,29319845718421472788291606),(1293,1139547611231781064),(1294,175934276116540),(1295,53332220182550),(1296,9298276039463033012434),(1297,67103316034420703403098247),(1298,1139532765609959624),(1299,4464634540575601393744),(1300,14832697501),(1301,184174707966032),(1302,53332488618058),(1303,53332488568849),(1304,8818566106408933826770),(1305,5369282586),(1306,297140974714950986839901093940),(1307,53332220182598),(1308,9150670557827942711496),(1309,599230082293228958457462407307),(1310,139104530301141),(1311,121510599155912),(1312,436896997980028953),(1313,1139547611231625431),(1314,16309346506),(1315,1076485120411271378),(1316,15973761226),(1317,8781690634857973473415),(1318,4464634531777360658457),(1319,11806425149669825175577),(1320,101167352135815),(1321,1121530462130938039),(1322,116560246309013),(1323,3547158),(1324,508960090113105945),(1325,62127373238289),(1326,1040432130444902538),(1327,1139540462862344379),(1328,8523395679382683443335),(1329,9298280542512233480376),(1330,238048629981240),(1331,130857051963501),(1332,1139532765811146906),(1333,12212194982943049449538),(1334,106115489857681),(1335,183625354764368),(1336,8781442908838840983698),(1337,1139547061341700272),(1338,103674724075314193145274424),(1339,33853944789823832900304962),(1340,277330306866276256178634031138),(1341,463919145969467414),(1342,85222285721734),(1343,133603213631627),(1344,133605428494551),(1345,1504264404861722711),(1346,118207768879242),(1347,16980541660),(1348,1441253593973268509),(1349,8966117537701804040339),(1350,122060555313227),(1351,132507124957360),(1352,1612345848116297815),(1353,999917328870269063),(1354,9187564043226112720977),(1355,16912220219),(1356,931039717331005828323848421448),(1357,1121529913046376658),(1358,4827743382041324752155223956185174),(1359,235852828254300),(1360,8892402627248079315142),(1361,1094507216106086601),(1362,1085473625686147217),(1363,1085498367919333575),(1364,1085498367919333552),(1365,103366643826845),(1366,8892402627796627103889),(1367,9298276039463368556754),(1368,139104395952316),(1369,133606502359242),(1370,1094478076094660755),(1371,5132034002106883150856823855603760),(1372,274752016621166614),(1373,1139543211641413819),(1374,36271648796553706417479720),(1375,133606502359229),(1376,1121502422705299632),(1377,1094477525197996179),(1378,1585333595798167632),(1379,1139543210836107409),(1380,120960373448843),(1381,8781695141208057626798),(1382,1067477921022230682),(1383,8929061901822569136274),(1384,16175087821),(1385,1085473625417711761),(1386,62871706699349633019265160),(1387,193521630584920),(1388,139104395853929),(1389,130857723248829),(1390,136905573728345),(1391,1094496770006950035),(1392,139104395952245),(1394,1974487),(1395,3579082729848245289016),(1396,194068164870200),(1397,9335119975917305544858),(1399,8966117537701804040345),(1400,2891802),(1401,1589832797848731696),(1402,12550643866),(1403,37783396492985339442855992),(1404,8523395679932774801543),(1405,122060556165259),(1406,8781695141208057913558),(1407,16980344989),(1408,136903761952921),(1409,1121502421899804825),(1410,139104194625738),(1411,1121523865061171353),(1412,9335174031760506552529),(1413,30790016974873),(1414,1139540462862344349),(1415,16980345019),(1416,1139543761531543739),(1417,1892567),(1418,133056746307754),(1419,1949911),(1420,8929070911221921112234),(1421,1089974476467519658),(1422,1504258906900848657),(1423,1085498367919128657),(1424,16912957536),(1425,1089988771796639923),(1426,626472924403076050965243756749),(1427,12617998514),(1428,133603280773303),(1429,133605830836371),(1430,138554908754137),(1431,76171514204269011489194167),(1432,157233853972505),(1433,4169432588351825379376),(1434,1612413468148555814),(1435,1094478076094898330),(1436,1657452763560935472),(1437,116009685147786),(1438,103366643630219),(1439,846779546028163211),(1440,4612122915974116933661),(1441,9150404751430072582169),(1442,237501021913168),(1443,102816284008602),(1444,94018647244934),(1445,1094505566838538410),(1446,102266796220470),(1447,1071953480082661515),(1448,4464548965583463874585),(1449,1441220608355999797),(1450,117269494144196338226946082),(1451,122105197422654854925770786),(1452,8296297846092851304669252933771298),(1453,103366643761309),(1454,103366643802266),(1455,1090001967144059050),(1456,133606166700245),(1457,1085498363825438862),(1458,122060556288147),(1459,48384350666777),(1460,62128917250122),(1461,1094498966815457414),(1462,103366643761299),(1463,1085498367919390909),(1464,226505905635416),(1465,100617327452256),(1466,8006855301971831169081),(1467,1139532765609918618),(1468,166037463367727),(1469,238055474987055),(1470,8191327264457341853834),(1471,4827785482278861670450123736801302),(1472,1117025214578606255),(1473,114912589840528),(1474,1040449725516693654),(1475,6899906535768877908119),(1476,8966135548799832473746),(1477,8486502191235264069766),(1478,8486502191231237513350),(1479,133605831139506),(1480,8966135551548611543186),(1481,1040432681274695830),(1482,64684099083895969310842941),(1483,71939609680754869359984774),(1484,1360143716006101039),(1485,9335137999664952344752),(1486,1040449725651321031),(1487,599232499111764944048062873734),(1488,6862837375892594237487),(1489,132504104689848),(1490,1049460773398061206),(1491,13724936101522781741108),(1492,8191322754260644618390),(1493,134706416558269),(1494,1017935575335125146),(1495,1071983720074961031),(1497,1089992620221554834),(1498,1035927976296177703),(1499,9335146998065966678170),(1500,9187564047074940698790),(1501,9187564047075276095689),(1503,1657386792259026961),(1504,130304678641818),(1505,1071980968678867098),(1506,1540279456911474743),(1508,702630267789516861),(1509,28521873478),(1510,23018946630),(1511,463919145969926218),(1512,47832514355250),(1513,134156727894231),(1514,1288147154058526784),(1515,138552827101243),(1516,183626025934922),(1517,8781496958631842013354),(1518,183625354764362),(1519,12323506031599903498314),(1520,1071960077957988527),(1521,139104865894587),(1522,1139547061408858300),(1523,130857051758762),(1524,96768768688294),(1525,824256600088977543),(1526,1085464278964977830),(1527,193520556802065),(1528,12550815898),(1529,1094505566838505638),(1530,1035945574924869696),(1531,1094505566905884838),(1532,1071983720075149383),(1533,1860043827621675046),(1534,184174707933264),(1535,8929070911221921038482),(1536,1139543759182545066),(1537,130853629116558),(1538,1139547061341700271),(1539,139104194674875),(1540,16980394159),(1541,1071959527396688014),(1542,73450730043779953600913542),(1543,193520556769297),(1544,127558852591782),(1545,1139547611231781052),(1546,1071980969685639343),(1547,67103352950441142543122578),(1548,8781690634856295686279),(1551,139104060244156),(1552,103366643810479),(1553,15906332847),(1554,16175087791),(1556,9298280542513844240568),(1557,1121502422637977753),(1558,13577348635934797389872),(1559,111225640025577860217970735),(1560,134705611301043),(1561,1139516821147680944),(1562,1121528814205984944),(1564,139104395854013),(1565,1085498367919390922),(1566,132506990485680),(1567,914332989407846546),(1569,999920077649698973),(1570,133606166700233),(1571,13624295558),(1572,97025631923314147166126128),(1573,1121524415823773900),(1574,1121502422638190768),(1575,136355549880529),(1576,1121523865061171383),(1577,117657945710681),(1578,136349643120727),(1579,9187478466036227449016),(1580,134704335896755),(1581,136353804386393),(1582,70427603743407104456769676),(1583,8597218688323234226386),(1584,1818799),(1585,1089954680358510679),(1586,139101174431920),(1587,139101174431919),(1588,102265051635847),(1589,1089973376754573478),(1590,9150449805020680085568),(1591,1044952773643403353),(1592,15503966383),(1593,122059884806237),(1594,702640713217220636),(1595,139102986543292),(1596,1080963972637270070),(1597,819740898048262171),(1598,1612345848116207654),(1599,1135033558256771143),(1600,74962293209700666021634215),(1601,101167351849095),(1602,8781442908837834277003),(1603,1044962119425318983),(1604,130853696299174),(1605,9298276032309361516649),(1606,133606502359217),(1607,9150675058121249792105),(1608,819740354534367366),(1609,132502963740838),(1610,136355616964783),(1611,1121528811319943351),(1612,846779546229465235),(1613,1139547061408899260),(1614,130304745889970),(1615,106115422945455),(1616,1089950282312196177),(1617,13872496542763753201720),(1618,111063225196653),(1619,1094496769738989703),(1620,15089733908563463725062),(1621,999920077112828061),(1622,106115422945440),(1623,102815746990234),(1624,8781438402490166026375),(1625,1094478076094898346),(1626,842270998262898835),(1627,842274297670353043),(1628,1094477526137757831),(1629,1657452763560673297),(1630,1139547058120122551),(1631,1117012018828206232),(1632,102815746203699),(1633,1139547609755197624),(1634,1089992619617501354),(1635,1090000867028189339),(1636,65288783485251954930679943),(1637,136903225057464),(1638,9298262511619103187123),(1639,124258371362986),(1640,968375087236792467),(1641,1040432681274720431),(1642,122056126210131),(1643,1022438075786420378),(1644,22416072774),(1645,8781492448984833540251),(1646,12987629351754437238876),(1647,1135044011537268920),(1648,16617317556464519133319463504135274513),(1649,103366643802259),(1650,76473450493253091390259344),(1651,55617339958289979032076423),(1652,132504104698040),(1653,139104396001450),(1654,139104395731128),(1655,1139547611231748280),(1656,8892375605650314936494),(1657,1139516821147631786),(1658,1139544861982597307),(1659,139104932995265),(1660,117659959230487),(1661,963872585039691799),(1662,8486186851289478258711),(1663,463901001410535446),(1664,9150620988537844391975),(1665,133605092442262),(1666,133606300901577),(1667,133605092892873),(1668,62128917282838),(1669,11806780977473848311855),(1670,1396163716999208998),(1671,138552827920470),(1672,1292580925502537766),(1673,139104529899703),(1674,1139543762605490363),(1675,108211184352500725832146982),(1676,1441214007528095791),(1677,132507124736170),(1678,1441187618913443865),(1679,1121502422369714342),(1680,16241131579),(1681,1950106471165780006),(1682,16241369184),(1683,16913416288),(1684,292764765258956817),(1685,122601989398551),(1687,114908562792582),(1688,589316285113278448538756702378),(1689,1099011913835569335),(1690,122408351372412926619615298),(1691,1441218405574606873),(1692,123617277192009961460531234),(1695,7895909093815544946774),(1696,123315045737123898500644930),(1697,1040432681274515591),(1699,102814740267142),(1701,19194372122),(1702,11843372707403870634032),(1703,1094496770007195795),(1704,65288783485255803557019783),(1705,14351864159359312551942),(1706,1121530463808970936),(1707,13209463093723203682342),(1708,963856087936098331),(1709,1657386792259166225),(1710,1396207697397170198),(1711,16175055023),(1712,14351864157160289263626),(1713,9335174031207529119897),(1714,1121523315305423032),(1715,133055268962363),(1716,963832448436281361),(1717,16980345020),(1718,53332488618010),(1719,1010195645752699359689353789506),(1720,3383322),(1721,2629658),(1722,21542428701),(1723,1292568831210217497),(1724,9335137999664952615088),(1725,157233988427815),(1726,1099011914708263090),(1727,292766964819116057),(1728,126456052375695),(1730,1139547611097522352),(1731,133055269781590),(1732,1360143716006092842),(1733,19193618461),(1735,1139547611231740086),(1738,1139547611231625369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb44571c2850399 0x1a6c31285b515db 0x2a7455b84cd185e 0x1e643c9875f03d2) (w 0x6c3b88d0f0f2a 0x5842404a9d892e 0xe241c68d6e956f 0x186c421846116b2)) (q (w 0x17e4400843b10c6 0x6540d981cb0b2e 0x137425688bf02c2 0x1c843c8878108da) (w 0x1e540f487990ebe 0x1d7c24b8a9d1ace 0x6c68787710f1e 0x12841c985108713))) (q (q (w 0x118c1bd8c38871b 0x10ec168862310c6 0x13546098a150546 0x1d0a24bc75f1ace) (w 0x11455486d30722 0x135424b81e103ce 0x10ec4fb44978f1e 0x2a763cb84dd142a)) (q (w 0x188c43187950ae6 0x1e3c3af82a305a2 0x6c24b879503d2 0x6e1c487711a1e) (w 0x1d7a24bc6771acd 0x343c1c4801b134a 0x128c209856c8037 0x1894576438984ea)))) (q (q (q (w 0x210c28188010d36 0x13bc3c98799092a 0xe0c278873503d2 0x2a724d2c4e90f2a) (w 0xb44311857310c6 0x94424b4a9d8ebe 0xa9c624870905a6 0xe0c4d28a9d0546)) (q (w 0x13a439a879503d2 0x1dc43c7875f09e2 0x93200dc01b1a1e 0x50c24bc161016a) (w 0x152c258832c934b 0x2a760288304865b 0x2bb63bd88470ea9 0x2d663bf81e70399))) (q (q (w 0x1d645d8c25d059d 0x79c43b4bbd8efe 0x306e12e8700978f 0x1aaa60ec1ab195d) (w 0x198c6074c278926 0x30de4d38c2f8fb6 0x57a61cc1151839 0xb3c620c25304b2)) (q (w 0x16b40f683229a5b 0x350469a8d2d055e 0x1f6c331861b08c6 0x30e40a941ed934e) (w 0x24760f3891c9873 0x244e16889130399 0x119433686250b6a 0x4543a381e7070a))))) (q (q (q (q (w 0x9644394d2d986e 0x7b4473838b04a6 0x1df43e281e70192 0x22843c587af0e52) (w 0x34b41fa83f307e2 0x54c1ea8c390312 0x50407f8c1c8717 0x6540b081c89873)) (q (w 0x3fc05a829d049a 0xb440a081430546 0x72631285b5104e 0x303a617cc2f1871) (w 0x6240f381c90cda 0x6945a54c2f985e 0x1ddc2b7833d0ef6 0x198c4618b1d06ea))) (q (q (w 0x30be617838508ca 0x32ba61cc17503b9 0x30e400681a90222 0x19b40b784649a5b) (w 0x34b40c481e70392 0x30be4788c2f0efe 0x34ee08a81b1195d 0x15bc3bd4c2f985e)) (q (w 0xf642c088609a7b 0x19b41c2846306ee 0x6240f381c90c8e 0x1df43e28d3b1a5a) (w 0xe2c4788c2f07ea 0x1614230438b82a6 0x198c2c2c55f059e 0x174c3ed87f10c36)))) (q (q (q (w 0x186c3538584985f 0x1616306887b10c6 0x974696cc2f134d 0x1b4437086cd1a8b) (w 0x20c436e4d4987ea 0x209c0a1856f016a 0x15bc36e48318cda 0x143c0db8cae9b07)) (q (w 0x11941bd83830db6 0x54c69d81151062 0x1b8436f83f51a92 0xaec14d438b8716) (w 0x34ee08a8cae9063 0xaec65781b50271 0xe2c0768153022a 0x4e6032800c81db))) (q (q (w 0x27f42308121059d 0x21ec45288630c36 0x15bc3aa438b8c1a 0x97400681171586) (w 0x2bdc4228aec8c1b 0xa7415082a30412 0x32be08b800c95db 0x584306858515da)) (q (w 0x76c0eb806700ca 0x16161fa81f7033a 0x13e40f085110f7d 0x186c2b082d30926) (w 0x174c3ed837b0fe2 0x269a306c13f13b6 0x352630d8aed8fb6 0x3fc14d82a3177a)))))) (q (q (q (q (q (w 0xe2c11c82090c1a 0x1d6438b825d0192 0x16161fa85850717 0x19b4306c827134d) (w 0x1d5c6c8c4611b1b 0x3e26c9c7c5088a 0x1dc0068a07013e 0x2fc4605806700ca)) (q (w 0x161438a8d9307de 0x21ca6cbc0ed028e 0x365c07f812906a6 0x1f6c2e6866308c6) (w 0x96412989a70ba2 0x1d5c39487af0f16 0xfcc3e282b1088a 0x161438a8d9307e2))) (q (q (w 0x2672439c0ed028e 0x1d5c4398d939a92 0x51c2c287c50e2a 0x11146c8487381da) (w 0x1c143a383f51b23 0x16a26cbc77f0efa 0x50406380c30206 0x57c6ccc8270286)) (q (w 0x11840f182670cda 0x11145a08d9b937e 0x1d3c38d87490e02 0x172c0854d9d87ea) (w 0x30bc0a1410b800a 0xfd46a28d9c8b97 0x3fc1048bf09a8b 0x35141c54d9d8472)))) (q (q (q (w 0x15bc2a0438b87ea 0x18c435183510b0e 0x9641298b570b5a 0xb44231899d0a83) (w 0x1f6c35f861b0cc6 0xfcc1f889a70ba2 0x1d5c22282b11b22 0x1ebc39487c50e2a)) (q (w 0x21cc0c4838b0f16 0x1a8e07681471b2e 0x742439c1f703b5 0x36460a1883b9076) (w 0x58405a8d9f832a 0x3686124824b0542 0x326d1c56f0e25 0x2fc26d2c1191972))) (q (q (w 0x6dc14e4da7842a 0x23e26d5c1c11b53 0x36b60d7829d068e 0x5ec0d2846f1785) (w 0x36b400680cf049a 0x231a6d7c8f11b4e 0x231e17e89e30702 0x93414b817b16bd)) (q (w 0x3465c80cf0496 0x23c46d78119085a 0x36be2b787c096bf 0x1a8a6d8c2151a79) (w 0xa8c34646a396be 0x8543898af71b67 0x9ec50089bf17e2 0x2bde1fa8251185e))))) (q (q (q (q (w 0x14e43bd842b1a65 0x19943f8855f0a6e 0x11146d8846117e2 0x94457b87051b2e) (w 0x36cc1674af787ea 0x36c63368625185f 0x8146d9cdab0a1d 0xdec1c187bf1b6b)) (q (w 0x36c63bf8db108ca 0x144424986ab0281 0xdec1c187bf040a 0x36c407f8af108ca) (w 0x1aae12883f515ee 0x36bc10a8a0117e1 0x267430d87db04f6 0x1aac3be87c50e2a))) (q (q (w 0x3b40a386a304a2 0x1a8e1048bd081db 0xa8c57bcd49059d 0x4545e882090536) (w 0x35263b9874d114e 0x352408a8b731061 0x20c60a980ed0f4e 0x1f6c43d8d9d13f9)) (q (w 0x229c064899d0c36 0x1e9c3b9870b0e9a 0x1e9c5b98bf09b3b 0x92c0678d469b63) (w 0x10b44f44db791e2 0x2dcc6ddc1a51b73 0x20c40a38d9d1b62 0x1b32076c0ed0f4e)))) (q (q (q (w 0xbac1f04831870a 0xd4453b4dbd85ce 0xd462c3846309ee 0x27f227bc11515e9) (w 0xaca53bc0c9111e 0x151c52a42b38c2e 0xd7a30bc56b01f2 0x137c263435f88da)) (q (w 0x132a6e0cb011b7f 0xa5c6e0856b0a52 0x3706054821f085a 0x3b26e1c25316ad) (w 0x11d41a84dc59b82 0xc0448b44758b0e 0x37166e28dba8b0f 0x27dc1f788c90ad9))) (q (q (w 0x7a40c44dc788c2 0x18c42f04dc9833a 0xa646e487109b97 0x151c0f082a309ca) (w 0x14cc4ce82d3059e 0x29dc3ed82090c36 0x35cc4ce4dc993fa 0x37246e7c7011b9b)) (q (w 0x2c9a6e4c0ff0856 0x1f6c30d82cf0546 0x45c6e7821f13fa 0x1ee26e4c0ff1b92) (w 0x7a40b587bf186a 0xa640ce81b70312 0xb4c16781e10546 0x824436861b1a1a))))))) (q (q (q (q (q (q (w 0x27f453b85d30fb6 0x37141288dc90eb2 0x13dc0a980ff01da 0x1754165895e9b8b) (w 0x6240a1899b12bf 0xa8c14e81950356 0xd4651a83509b9f 0x11841c0837d07e2)) (q (w 0x186c33182d108c6 0x28d62e887db0d7e 0x21fc6e8c253134e 0x324383870d1b9e) (w 0x11d26e9cbf10412 0xfcc1f8856b0a6e 0x36f4168846107de 0x1afc442861b0cc6))) (q (q (w 0x11d62e885d30fb6 0x2f0a6eac1c10989 0x11d44d34dd7834a 0x374e6e98dd98562) (w 0x376e06485550a2a 0x376c2b78dd90e25 0x6ac6584dd98192 0x1c3c44687109963)) (q (w 0x32c40c4816b03d2 0x8f4168816103c2 0x174c3ed886d0c36 0x82410c800d134e) (w 0x1c4c0648bf11b5a 0x3764222856f0b02 0x3b427b81531b8a 0x376e23a81429bb3)))) (q (q (q (w 0x10dc295852d0a75 0x2d430b8b010686 0x86400680331bb6 0xac42228bf11b5a) (w 0x14ae2b787550e02 0x54c6e280ed1bb2 0x186c6174dd989ee 0x824064823910f6)) (q (w 0xe0c39c8752985f 0x188c431846306f6 0x1c042228ddd933a 0x944617cbf1185e) (w 0x371427b81531bb2 0x377e580856a9bb3 0x23e426283430a52 0x37865f8829d0382))) (q (q (w 0xa8c14d82091b9d 0x7040dc8c349bc7 0x266c4af89a69bcb 0x3246e7495f8192) (w 0x5ac0f94dcf8412 0x198c11e8dc713ee 0x17f42e987db10da 0x1ec42e289a710c2)) (q (w 0x96412980c90e56 0x2fc41048dcf10fe 0x26a2038c0710192 0x7ce17e83f30702) (w 0x8246e78c4110fd 0x32439587b117e2 0x17f61a18b0085fb 0x110c0f9863105f9))))) (q (q (q (q (w 0x1ec43c68071087e 0x2fc217ec0c90e2e 0x54c17e82510d46 0x13dc6e28dd90eb2) (w 0xcc6644c4181da 0x15ac66683d1001a 0x742664c27511e2 0x27ea6e2c161008e)) (q (w 0x332458a84130822 0x324fdc215052e 0x27ec1258dc7819e 0x23c40a98119085a) (w 0x17f447c49fb84ea 0x36b40d28cc9053a 0x17f64fd8bf102a6 0x36fa4fdc20509c9))) (q (q (w 0x373e1a18cc9834a 0x3b427b85fd1881 0xe146c684628bfb 0x221456e83de9883) (w 0x174c1288bf50a52 0x4fc53b8b4b0996 0xf5407f8297085a 0x378256ec2090192)) (q (w 0x9445e84dd9834a 0x82456e8dd91bcf 0x2fd448b818895bb 0x11b44a681ab0eee) (w 0x14d42e989e908d2 0x3fc216842b027e 0x15bc3bd8add17e2 0x3b41ea87470192)))) (q (q (q (w 0x369a56ec5fd0efe 0x37ae65c8de99a8e 0x9d4478856f0ef6 0x3b42fe877f15ba) (w 0x2b760f388608bfb 0xa840eb82091ab9 0x7840c4886d0356 0x269c4308add0ba6)) (q (w 0x34ac0a981151bc6 0x17f43a687730daa 0xc043138d569bc7 0x94c3cf8b5502d6) (w 0x186c3d0899d111a 0x1f6c0f081e9129a 0x1e744d388610ba6 0x1e8c06482b10e46))) (q (q (w 0x37840fb8cda9aaf 0xac4104887f04a2 0x15bc3d187730e16 0xa826f6c7a70356) (w 0x6240d58ded1b72 0x1c2c064856f1aae 0x3b43a68de3028e 0x36e62fe87a70ee6)) (q (w 0x378e2d485ef0335 0x2dcc5f88da50f45 0x23c42fe87a70ade 0x3b66dc80ed04ea) (w 0x17f66aa85290919 0x1b7a6dcc3f508c1 0x2fbe5f7846107ea 0x37be38a8c751589)))))) (q (q (q (q (q (w 0x11143e2816f1589 0x1b6a5f7cbef1bde 0x1b626f8c3850706 0x2c1c6f8849f070a) (w 0x37ce231846107de 0xddc5fcc46d17f1 0x111463a87130e1e 0x8f40b0816b1be6)) (q (w 0x1f6c43688690cc6 0x3244d385d30baa 0x37d607f88149be7 0x37de33688270282) (w 0x1c04418844508c6 0x6226f9c2091be6 0x9dc2b78df3193e 0x5c40f588c89be7))) (q (q (w 0xbec1818015091e 0xddc0b081850f72 0x21a4331823d14de 0x16f42f5886d0b7e) (w 0x18cc2e985d50fb6 0x269c5e8843f0886 0x5bc0648c4103e6 0x1ec438b87590dc2)) (q (w 0x37c1048df30f1a 0x9dc0a68149115e 0x1b346fa89b4802b 0x16f61ea89a71142) (w 0x16f22f5c9a70eb1 0x545f7866d104e 0x25b200ac14d0292 0x28042dec22b0362)))) (q (q (q (w 0x118c6f9c66d104e 0x1c4c36e8385088a 0x30a26fac2150ade 0x2b240068ce702f6) (w 0xfbc5298c971272 0x37d40b78df308ca 0x5340a483d5042a 0x3b400a827111e2)) (q (w 0x3b400a8271115e 0x26d407f85bc9853 0x1f0436e8c9787ea 0x1f126f9c2150ade) (w 0x325e6f986e1192e 0x92c05a880f17dd 0x5340a48c29192e 0x30a6076801504e2))) (q (q (w 0x22da2fec49f0bf9 0x1f1c65d48b783ea 0x17f423687a1091a 0x1b5439b816b0f3e) (w 0x34940b088b702c2 0x22ec1488bec8bfb 0x17f411e48b783fa 0x174c2ea886d11ea)) (q (w 0x1d3406487a7134e 0xf4429745fd8412 0xfbc1ce80f9155e 0xac01083df07c2) (w 0x11b4188849105f6 0x22dc3d048bb87aa 0x5ac53781890d0e 0x22ec69248b782c2))))) (q (q (q (q (w 0x8f40b088b70f3e 0x1754436888510d2 0x1e9c2fe89a70ba6 0x379c104874d0192) (w 0x19422fec74d0412 0x744241833d032a 0x19460b5830117ba 0x53461485fd115d)) (q (w 0xb5c59348b781da 0x30a40a685fd116e 0x2dcc3d342d781da 0x36dc0d782a0916f) (w 0x23c412580cf001a 0x30a416b88b704e2 0x4b434640ed81da 0x3b40a982d7825e))) (q (q (w 0xfd412e86049177 0x1dfc3ac87c50192 0x6ac5e088b88c0b 0x108421d8dd2955f) (w 0x30a6064856f0aaa 0x10846148dd90ef5 0x23cc3a94c298ade 0xf243e981e103d2)) (q (w 0x2d40c486171216 0x37846ed81950356 0x8646d6800d0066 0x1d1c38087550562) (w 0x108421d856f1852 0x185e07688bb028e 0x185c3bf80710eb1 0x3b445d84210876)))) (q (q (q (w 0x35142c2818880e3 0x15bc6e845859b2e 0x1d5c15880c910fe 0x16143c587af0e2a) (w 0x51c0388d970c0a 0x824076843b1176 0x16162108bf080e3 0x1c02038c0ed00e2)) (q (w 0x181635187471bba 0x51c3028bd10eb1 0x3b421d82091176 0x3b42c2807104a2) (w 0x18161e78ccc80e3 0x115a16bc2d701d9 0x9d42b583c91992 0xb5c20f80710c0a))) (q (q (w 0x2d7c038460581da 0x22ee6d787c48c2f 0x85430b88f38d56 0x181416b815300e2) (w 0x16f2038c0ed0b0a 0x1c400a82710842 0x26c4d3401581da 0x6540d5873703ce)) (q (w 0x51c096829d0daa 0x3b400a8773025e 0x37b46ab873680e3 0x1e9c0a9870b0ade) (w 0x1c400a80c90ee6 0x1c45b9874c80e3 0x3672038c0150f4e 0x36c2097c0151a92)))))))) (q (q (q (q (q (q (q (w 0x54038812f0842 0x1c6076858501da 0xa6a097c8b70bf9 0x534210812f056a) (w 0x56076801500e2 0x15a41e483350829 0x332c62e40718ad6 0x4be67c814281db)) (q (w 0xb5e4868b430dcd 0x161648689490dd5 0x17f600a84f702a1 0x1bda302c1a50c11) (w 0x9945ab46178ade 0x34d4486c861059e 0x2f440749498b02 0x2d7e05e81429687))) (q (q (w 0x165a614c6170df5 0x7a43a94c5d836e 0x157c4988460992f 0x187c31187f110c6) (w 0x72412888fa9263 0x1ef265dc1e70c4a 0xaf464e4cc989aa 0x14dc21d8804993b)) (q (w 0x1e82692c5930b2e 0xafc62e4d4583d2 0x31760a9889708a2 0x6dc54384210539) (w 0x6dc58c4d49857a 0x167426e80149633 0x374615e8c129b6f 0x45c6e9c2bd0d19)))) (q (q (q (w 0x546db8dd1043e 0x23d44f94db78b3a 0x37460f482d10c42 0x36dc2ce8c9d0029) (w 0x165c210829a9bb3 0x15146be8a149bbb 0xddc1ec8464942b 0xaf46ee4d7d8286)) (q (w 0x167400a8db71bb2 0x7a41c1893a9b6f 0x36a615e8da89bb3 0x654459c8b308c5) (w 0x37862cb829d0876 0x1126f3c1e71215 0x6c45cd4ded86f6 0x167415e8da9053a))) (q (q (w 0x37d615e8ab09be7 0x2f1a6f9cdf30842 0x9743664bc78546 0x12e421b4df98dbe) (w 0xa6c2cb86190973 0x114415f81150b2a 0x269c3ab4619912e 0x25f64be85d49bf7)) (q (w 0x1ef46fd81e90706 0x27f412e87fa9bfb 0x37fe1fa8dd90ea6 0xb3c30d87db13f9) (w 0x37643a94e0184ba 0x16541518e011bb3 0x3fc2108dff0a6e 0x312441c4dff87ea))))) (q (q (q (q (w 0x2f42700c1e90706 0x20040e64e0384ba 0x1d4c0f483831086 0xa6c0ca82091c06) (w 0x97457b4e05853a 0xa8c2c78dd915ef 0x37f41fa8dff1c0a 0x8142884dd9899a)) (q (w 0x1584232849306f6 0x187c31187f110c6 0xfd42ce825d059e 0x376626a8dd89bfb) (w 0x10ec4b84e078312 0x3240f48d0910c2 0x24ea4b8c7570f7a 0x7a41c188770876))) (q (q (w 0x38141518af70ea6 0x24ee4b883f51bfe 0x227c11e859b1a01 0x1d5c6ee85970412) (w 0x3242e9886d057a 0x37f24b8c7571bf6 0xfd412e8d250546 0x734409855a9a4b)) (q (w 0x19940ca85b50fe2 0x14dc230829d0cda 0x165c2c9843b0842 0xfd4409c2bd0b3a) (w 0x624703893b12e2 0x10640ae84989bf7 0x1a0c54c85190a86 0xdf417885dd0d3e)))) (q (q (q (w 0x11841da83010706 0x198c5e283df08ca 0x174c3ed87f1110a 0x3244d388c707ea) (w 0x1dd43b7877d0e8e 0x37720aec5771bf6 0xb3c1518dfb89aa 0x7a43ed87a10c36)) (q (w 0x266c47389a70412 0x1dcc3a688a70192 0x36dc30c815302ba 0x5760c4859d002a) (w 0x6642cb89390971 0x114415f81150b2a 0x7a44f944b9912e 0x27cc0e4869a93e7))) (q (q (w 0x68c5034db783d2 0xbe401c80f9019e 0xa7405982751602 0x3774210844d079e) (w 0x131a6fec5970b26 0x27bc2324e05868e 0x188c47a88630a06 0x7a41c182d10c42)) (q (w 0x38162ce8e0493df 0x37f2704c8ad0019 0xaf413a88f109ba 0x9d447884b902a6) (w 0x167400a83d502ba 0x8546d48be49bfb 0x382e15e8da98536 0x2c3a706c4dd17c9)))))) (q (q (q (q (q (w 0xaf46d4cda90842 0x167400a815d1bfa 0x37f608a815282bb 0x383e4f9897713ed) (w 0x25de4fb897713bd 0x277e1c18af313ed 0xd42579c2b110c1 0xeec11483530702)) (q (w 0xb44167846308c2 0x198c2b781270252 0x1f6c2e686bf0c36 0xac422281410ba2) (w 0x1e3c3b8879b0e12 0x51c22c87810f22 0x15540ae80ff1bfa 0x8a60a98af50253))) (q (q (w 0x29521a8c1e913bd 0x1764336435387a2 0xdec03e846301f2 0x1f4397879480fb) (w 0x15ac249835306a2 0x1f60a3859d0ada 0x7840f484e50f29 0x1f41f784111682)) (q (w 0x1dc43cd8709088a 0x2fc46d584590f1e 0x16740948229028e 0x22ca03ec18902ba) (w 0x4a60c48df10f96 0x1e522ecc4590f1d 0x27dc07f837b1b6a 0x1f6c431814108c6)))) (q (q (q (w 0x11144ce861b0c46 0x16743b8879b0e12 0x1c4415887be8e5f 0x27dc43288389167) (w 0x176422c872e90cb 0x1f41288229028e 0x35ec0e7407d82ba 0x18942da882711f6)) (q (w 0xc6c119422983ce 0xc6e2b787968467 0x16aa57ac63116ad 0x16046a08de70096) (w 0x3141ba89e308c6 0x34a4323866d0182 0x1e6444d8229070a 0x1dc43a5879b0da6))) (q (q (w 0x1e043c887210f1e 0xdf448140c188b2 0x118c0808103018a 0x1f6c43181410286) (w 0x186c31183fb07fe 0x1c244ce8445137e 0x1d2c3cd87991136 0x1e043c887210ee2)) (q (w 0x1c3437e8af49af7 0x176422c8d7a9b6b 0x57403e80c1028e 0x30662e807d8312) (w 0x2d161c282291689 0xb4413582670565 0x54a62ec62511f6 0x20bc30d4dfd8c32))))) (q (q (q (q (w 0x8d42da81ce905f 0xe0c2318d090cda 0x504266897c846b 0x8d421d81210b2e) (w 0xe0c7008c4905a2 0x123c3c9423583d2 0x5840b582fb0926 0x23d40e783770a06)) (q (w 0x186c31088011186 0x7a411a82a305a2 0x1c246f987950706 0x31262ce87710e96) (w 0x38062ec814708b2 0x138c1028d791be9 0x20bc1694df58b3a 0x35be1be8d6e905f))) (q (q (w 0x278c23184611952 0x188c3ed88630282 0x16745cd4e118c36 0x784709c4d51737) (w 0x1d2c11a8795105e 0xd541a04e158312 0x385e4f98bd913ee 0x3866221843f0c65)) (q (w 0x35be2318d6f08c1 0x278c0628ca91c32 0x1f6c43181430282 0xa8c167861b0c46) (w 0x1e6444d87091c2a 0x1c843c787710e96 0x30270ac7810f22 0x5740c4807d1c02)))) (q (q (q (w 0x30621d846280fb 0x23c43cd8deb0635 0x10846f04deb84ea 0x7a415184cd0b2e) (w 0x1e541c189ef1b6e 0x1e3c3b88deb1be6 0x1f413a815d0312 0x34e46f34db788b2)) (q (w 0x20bc14e826b032a 0x118c6a082bb03ce 0x45465d866d13c6 0xe1439087910f02) (w 0x1b4c3b881530f1e 0x19b45bd824c9bc3 0x37846fe879a96f7 0x6246db879900fa))) (q (q (w 0x11b40c04de182ba 0x38444b486b7001e 0xac457982d1016a 0x3682579c215088a) (w 0x267412888f11b4a 0x2bcc0f481e309a2 0x11142b78797042a 0x1e443c0879b0562)) (q (w 0x13460c487990e42 0x16b433689e31add 0x20bc128826b0392 0x73a0e4c2a3055a) (w 0x186c7088801002e 0x7260e482d110c2 0x1e52579c34700b1 0x7246b7c1e91bea))))))) (q (q (q (q (q (q (w 0x1c2439087910f02 0x38626d2c189028e 0x1f6c2d6866313c6 0x484417814104d6) (w 0x38626f3c2a3055a 0x24408180170b56 0x218c0a081cf13c6 0x186c31187db1002)) (q (w 0x379e6f382d110c2 0x18c43ed866313c5 0xab40908b570282 0x379a6f5c43f0886) (w 0x1c242688da51ade 0x1dc43cc8de1028e 0x1e043c887210f1e 0x36dc0ae818900fa))) (q (q (w 0x5760f38c5c80fb 0x2b7203ec45900f9 0x1d841548c5d8192 0x35be3d3874d0daa) (w 0x3241c281f303d9 0x1d743b186cf0eda 0x2b720f6c7450e3a 0x17dc3708b59050a)) (q (w 0x3244d385d50ae2 0x36962b8875896b3 0x6c6b781ed16b2 0x79c5718adc83db) (w 0x19446c786d896b3 0x17dc4348b590dba 0x174c2ea8573129a 0x35be2ce80c9134e)))) (q (q (q (w 0x54c6dbc45115fd 0x378603e818903da 0x29ba6f9c7e10901 0x2a226fec16b10d6) (w 0x50c3ed84750c36 0x1c0c06484450562 0x2822544c7450eda 0x194446487b9071a)) (q (w 0x25342fb88690f7e 0x17540f081e90f86 0x21842b885730ba6 0xe362ce80c9134e) (w 0x2a265448da511be 0x1d9470c849f19b9 0x58c0b582510b5a 0x1d7438e88eb11ce))) (q (q (w 0x2a543b24cdd8ec6 0x343470c816b08c6 0x7840f182cb0b5a 0xab411a876719ba) (w 0x1d8c3ae871d0546 0x174c43680c903e6 0x8d64d387db0cc6 0x118423183f113d9)) (q (w 0x78c12985ad1c32 0x198c11a8861059e 0x269c0f987db0c36 0x1d743b187030192) (w 0x257a11ac7450e3a 0x1942141c2850506 0x174c4a68a958b3a 0x269c2ea88690bee))))) (q (q (q (q (w 0x22ac1c88b0099bb 0x1ecc3da8e01808a 0x363c6c287ba9c23 0x94466e8e119c22) (w 0x218416781e103d2 0x15cc3ed861b0506 0x29ba66ec0c9134e 0x15cc708804506f6)) (q (w 0x7840f482510ea6 0x186c1688e11859e 0x5042ea87db10d2 0x337438082a7020a) (w 0x51c0c48a89046a 0x3374153838c9c37 0x386c3a687610e16 0x6c6f081470312))) (q (q (w 0xa0c5d8438d80fa 0x17dc30d8b590dbe 0x3244d385d50fb6 0x2f1404c861096b3) (w 0x78c3f888850abe 0x269c4738bd10ba6 0x3243b583f504ba 0x1f1430d8bbc8c23)) (q (w 0x237c4d385710fb6 0x25643e04bc58c22 0x97470dc7bd1992 0x186c0f081e9059e) (w 0x15cc14187db10c2 0x16743088bc5134e 0x266447f4bc58192 0x229c3b08bd11572)))) (q (q (q (w 0x386247fc0c9178a 0x9ac1338ab98b5a 0x186c33182cf08c2 0x41446381410fb6) (w 0x1d5c4508701054e 0x1c6c3a4874d0e8a 0x23fe00d88ff0e9e 0x6241c68de1028e)) (q (w 0x19443bb438d80fa 0x17dc4348bc59b1e 0x17543bf877b129a 0x269c2b885730ba6) (w 0x30da6f0c7470b3a 0x6246f0877d07ea 0x6c368875b0e8e 0x30de03e838d0ee6))) (q (q (w 0x15cc3bf8bc50ef5 0x174c4a6859d0ae2 0x27f42ea88690bee 0x1de25e2c747020a) (w 0xc041c18a9915c2 0x10ec21f86310d0a 0x276c230834f0632 0x1df46cb83f513c2)) (q (w 0x3243b78775178a 0x1f6c33185d30fe2 0x1d1c382810513fa 0x1dcc3ad8c37028e) (w 0x1f400d8189071a 0x27bc2c083508633 0x14a456882f8871b 0x1d9c24f84a513f2)))))) (q (q (q (q (q (w 0x15ac2498547071a 0x15bc3b481890ada 0x3ac5bd8464871b 0x36dc3b64b7b87de) (w 0x9d40a98b7b071a 0x1b3c18c838503ce 0x378a5bdc07d0312 0x209c0e88141008e)) (q (w 0x30c33681610b6a 0x376c230824d018e 0xac41c683ef01d6 0x1d7438e8275088a) (w 0x1b044f6438d8312 0xf64452864506ee 0xfcc0e788eb0bf2 0x13943b349ed87e2))) (q (q (w 0x5844f681e103d2 0x15ac455854b18d6 0x9d40c4859d07de 0x27b63b1875d0e3a) (w 0x119423083811c31 0x2f1645288630d82 0x73c156818504dd 0x17e431182d105a6)) (q (w 0x1d940b08c7c986f 0x22ac249849f18d6 0x1d926cbc2750ada 0x3554249852f166a) (w 0x13ee2a28cef09f6 0x24fc490849f08dd 0x5840e8819509f6 0x365c0758413049a)))) (q (q (q (w 0x30dc0f081e90ece 0x27b45e285f90cfe 0x37c2ce838d0eda 0x1c7413a85550462) (w 0x51c38187630eba 0x1f400d8b7b0312 0xb1c27040eb8632 0x9d42b6856b094a)) (q (w 0x13861438ce0871b 0x1e343d8872b0dc2 0x17cc27dc2a9054a 0x15c43704b3584ea) (w 0x2cd659a81e716f7 0x28226cbc8df0be5 0x13642874ddb8712 0x37862ce8a6f06f6))) (q (q (w 0x37843dc88c91bb5 0x4140a085d510d2 0x15cc38b87bf0f86 0x365c0f081e90ae2) (w 0x9d42ce8b35028e 0x1eb42704b358312 0x66436e87270f12 0x17cc2b982a3054a)) (q (w 0x33942b18a8689c3 0x7844a2838d0826 0x16740a9845109c2 0x3ac59a818904ea) (w 0xe3603e801b0632 0x15cc1518d6311c5 0x286a270c2750be6 0x339645584d50826))))) (q (q (q (q (w 0xfbc331865b08c1 0x50445585450fb6 0x9d432dc73b0f76 0x10ec5928dde9ac7) (w 0xfbc232846106f6 0x9d42ce88ab0a8a 0xdec53787b4964b 0x2c9426a8045186a)) (q (w 0x17543ed88690cc6 0x4146728712964b 0x15cc6b18b250282 0x51c27081e103d2) (w 0x6c0c48b35071a 0x3ac18c827500fa 0xe361638ab081d7 0x15cc15186770f45))) (q (q (w 0x1b540a981e70be6 0x15cc70087a2964b 0x17cc0f081e90f42 0x2c940a3870b054e) (w 0x9d40c485710f4e 0x1f407587610632 0x186c1468d7081d7 0x125a592c2d11216)) (q (w 0x23ec0e7814304a2 0x19b431285b5104e 0x51c367838508ca 0x366a24bcb410e06) (w 0x1b3c0a38703088a 0x1d7438e849703ce 0x19b224bc3f50ec6 0xe1408e846502ba)))) (q (q (q (w 0x1d8c38e86cf02a6 0x2cd6407846082bb 0x16b41268e19016a 0xab4128826b02c2) (w 0x339616882d3039e 0xc0466cc8c319b1 0x124c24c86630a22 0x17142b084610d06)) (q (w 0x167415682cb1bd6 0xfd45e286af118e 0x12660f181e903c2 0x1abe2308d990cd9) (w 0x99c5ab85ad1c32 0x78c3b38499059e 0x188c2fc8ce503d2 0x5740a38703178a))) (q (q (w 0x1d8c1fa88c7092e 0x6c3b5871d0eba 0x125e27d8b2482bb 0x13ee2ea85f715c5) (w 0x13ec571c2870281 0x125e6db849689f7 0x14dc249837b144d 0x1144493893f008a)) (q (w 0x1b7c1fa85710dc2 0x125c0f081e7128a 0x3ac0ae801b02a6 0x125e03e81890632) (w 0x24fa27dc4fb1649 0xfd41438141184e 0xa9c16587150e22 0x2c960f481e111be))))))))) (q (q (q (q (q (q (q (q (w 0x1aa24acc4d512b1 0x33242638aa9147a 0x1f142b981950f82 0x11ac1118571051e) (w 0x1f6c30a861b059e 0x1ef408281410ba2 0x1182235c59d0e2a 0xb3c33182671572)) (q (w 0x2f140a086230fb6 0x1cac38b88c7020a 0x2ae61fa878d0f62 0x252613c0450e21) (w 0x2d5c324863105ce 0x11cc2ad4d6396aa 0x4141474d7188ee 0x35c46b1815702b2))) (q (q (w 0xd3c4638c27087e 0x1184232826706f6 0x221430d8663059e 0x174c3ed86150fe2) (w 0xfd40f481e10ba2 0x11941338ae8851f 0x309c6a9837b16aa 0x414383870d0dfa)) (q (w 0xa3c0a18141018e 0xfd42b885731572 0x7a40f18b2508d6 0x125c0a384fb03c2) (w 0x6c0c480df02ba 0x3ac18c823100fa 0x57642781cc81d7 0x15cc3d389590f45)))) (q (q (q (w 0x79c3d086d50ae2 0x1d8427d81e103d2 0x1f40c4859d01d6 0xa3e51e82f881d7) (w 0x1dec235cd951155 0x9d42b885730efe 0x1f4075875b0632 0x5845fc87768633)) (q (w 0x230c0e88b1d06ee 0x19b4331877b0b6a 0x26d4232828d0ae6 0x125e1fa859d070a) (w 0x106430acad90ef1 0x110c21f837b0706 0x1fc4331846108ca 0x15cc2e987db0efe))) (q (q (w 0x1c1408281410ae2 0x231c24b86d1028e 0x62418c877d07ea 0x1dcc3b787750036) (w 0x1f603e80eb0eb6 0x131c0228aa91705 0x932075c59d09aa 0xb4c18cc16104a2)) (q (w 0x17dc30d8419839e 0x1f224bc5d50fb6 0x127c2b6407d88b2 0x9be3a7826e8dfb) (w 0x1692427c1e70be5 0x32720c7c5a1031e 0x81402245a19632 0x2b660d28b1a9573))))) (q (q (q (q (w 0x2ce42b64ae99b1e 0x165a22dc3ef08b6 0x21f22d0c1990b42 0x2cf258cc5810af2) (w 0x20e44594b39857a 0x16746eb4bf9859e 0x3cc1e68a54984f 0x16746d640f381f6)) (q (w 0xddc1198464879b 0x1d5c62e86de8467 0x504023810a94ab 0x31c061861b0fb6) (w 0x3176485886105a2 0xb2c2c0857b1009 0x42c0248bdc9aa7 0x5040a181730122))) (q (q (w 0x16d441388c303a2 0x1794230866d0cc6 0x358e5ab8b551a6a 0x3656133853f10f9) (w 0x2d5c2b78d351469 0x94c3d787290f8a 0x186c6de82cf04ba 0x21842e987db110a)) (q (w 0x28d606489a703e6 0x66c33680471051 0x358c69a85ed08c2 0x21126b1cb5716aa) (w 0x2cd2186c29b061a 0x2d5c6b18d35018e 0x360e6c186e09ac7 0x6141378b450d8d)))) (q (q (q (w 0x89c0ab82b10b02 0x20bc0e682d1039e 0x1114158847484df 0x366636686c70192) (w 0x79c16882a304dd 0x17542fb85551b32 0xb42137c7db0c36 0x79c47d8323044e)) (q (w 0x5bc3c6872b0f62 0xc8e3ed861b0dc2 0x9bc19182bd0b41 0x366607f84210282) (w 0x79c2318863186d 0x1c043668831088a 0x9bc4d3874f0e36 0x494231426f8aaa))) (q (q (w 0x1c04366883100e6 0x17e44af85c110c6 0x36ca092c1cd1216 0x1684226821d072e) (w 0x7840f389450dc2 0xa741048195024a 0x8760c4859d0536 0x3241cbc2bd0eb1)) (q (w 0x1b826cdc2a310c2 0x8746cd81e7057a 0x8760c4826f1b32 0xa7410481950249) (w 0x37c10e41258536 0x16841588322843b 0xb3c47d82a30d8e 0x10840a087db0c36)))))) (q (q (q (q (q (w 0x1114433426f81fe 0x1a8c3808831133a 0x2f443664d9997e2 0xa6c417820903ce) (w 0x186c57686cc9baf 0xa8c6cd82cf03ce 0x9441378d991bae 0x8ca10ec189043a)) (q (w 0x191c3368443087e 0x1c241c28229168a 0x1e043c886d30e96 0x13dc0c480df043a) (w 0x37046dd421d8aaa 0x111438942298b3a 0x10f41298db48467 0x36f416784450882))) (q (q (w 0x1f6c442861b08ea 0x269c0f988610ba6 0x107c47c426f8192 0xa8c137859d0a56) (w 0xbf43ac426f8d1a 0x8a4137868d057a 0x8a610e84f70312 0xa643dc81b71869)) (q (w 0x2f44686820902d6 0x16846e488b30eb2 0xb4c41c82a303c2 0x1f6c436861b059e) (w 0x3fc21081410ba6 0x1674617426f8b3a 0x1f6c4d3839685fb 0x1a3415182cf0c36)))) (q (q (q (w 0x8a4128826f05fa 0x8a610e84f70312 0x118c1dd83810a81 0x198c09382d108c2) (w 0x1f6c2e686bf0c36 0x111415881410ba2 0x50c0b48892824f 0x2fc46b085a90412)) (q (w 0x49c07f81010206 0x964129815f0b4a 0x1c24624879b0e5e 0x1e043c887210e96) (w 0x6242aa821d0452 0x37642cb410189ee 0x2ec452a41278312 0x57c151812682bf))) (q (q (w 0x198c5f7861b0842 0x62407f81410fb6 0x1b3445089b4824f 0x1f12093c0ff024e) (w 0xe2c51a87150562 0x34944b841698b3a 0x6240b48e071276 0x381c0f0850e82d3)) (q (w 0xe2c6ff8de706f6 0x22843ab846108ca 0x1d3c38d87490e02 0x1f6c331812702d2) (w 0x6242ce80ff0282 0x1b7a093c10109ee 0x251436486d70932 0x244c0af8def03ce))))) (q (q (q (q (w 0x17dc30d86631b7a 0x174c2ea87db110a 0x57e0c480c9134e 0x79c0928de7178d) (w 0x1c0436688a10eae 0x57c3a7871b0e92 0x204c49d41258312 0x22843ab838b1c0e)) (q (w 0x1674093812502d2 0x49608084f70312 0x4040928e151af5 0x7c079410189ee) (w 0x3ce0678a51049a 0xf32092c2b1109d 0x2e0c28741279a8e 0x49c006415f9552))) (q (q (w 0x9d4079812791e2 0x5a603e84f70202 0x3210ec8f11a8d 0x3cc10e42299b5a) (w 0x1c544ce87c4843b 0x2fbc10e82510d56 0x1f6c331861b0b3a 0x36a2137c0ff0282)) (q (w 0x87412882cf0546 0x5043ed861b04de 0x8a210ec07d01fe 0x1f42ce88f101e6) (w 0x13dc0808169043a 0x19b465d8d828453 0x2fc410a88f317de 0x8740c4859d0452)))) (q (q (q (w 0x8a627b810102d2 0x8a2137cbc50c45 0x13dc0b4821d1c16 0xc6c3cd41698202) (w 0x368410a8b39043b 0x23c4079800d0232 0x379c0e4422984ea 0xbf61f780fa8393)) (q (w 0x79c3ca8df50da5 0x1e6426881c903d2 0x1e4439087090452 0x13dc08081690f02) (w 0x712080c18900fa 0x15c43b341698546 0x8c06e41c98f7e 0x2c02114c0fb0102))) (q (q (w 0x8c0de80fb06de 0xe2e01980810112 0x116c2c085070f7d 0x8c03f81e105a2) (w 0x11941f7856d01f6 0xcc1c5837b08c6 0x13942c087be8717 0x4ec1bd80b108c6)) (q (w 0xb3c0f082a30112 0xe2c128883905a6 0x1842ce800d0066 0xbe4252856c8277) (w 0x1f409d438b9602 0x175447a842d0842 0x5043ed86630c36 0x7b4089810f01fe))))))) (q (q (q (q (q (q (w 0x325a09dc1890202 0x189441382d1134e 0x8c17e8464872f 0xcc044807f06f6) (w 0xe4028882085fb 0x3ea1ddc089010a 0xd6c1f7805900f2 0xdec665839508ca)) (q (w 0xbf406e800d0776 0x6cc05883970cda 0x4cc15181c10372 0x8a202cc061026e) (w 0x28a458080391996 0x2c42724079889e 0x4dc09980590372 0x166030859d00f2))) (q (q (w 0x6e451480ed0ad9 0x23a409881331602 0x2400580af00de 0x35f202cc06100b2) (w 0xdec3ed88c310c6 0xb3c044861b0c46 0x4cc15181b901de 0x1e61288061026e)) (q (w 0x112c43289fb0391 0x16412880790876 0x7b409d81890b3a 0x40400d818900fa) (w 0xf407e40599b6e 0x2c041c582f50162 0x1e6054883e807b 0xe2c01e80b11aa1)))) (q (q (q (w 0x4ca01ec2751602 0x3ea06ec44b0162 0xe2419c89f9048a 0x15b42b5854b05f2) (w 0x31da076c2751602 0x31aa077c2c708aa 0xb1c07780ed0cee 0x33c24b40ef84ea)) (q (w 0x44c0878141001a 0x33c07d40fd81fe 0x17417c800d0672 0x4ce09a81370162) (w 0x4a41a882850ecd 0x2bc09941298312 0x3f4094843b026a 0x1f2c24985f30546))) (q (q (w 0x9d4580803d0ada 0x15c4367403d8312 0x5040f383230253 0x1b3a099c0ff01fa) (w 0xa8c427813596f6 0x18c09b413b8312 0x62401e8133089e 0x1fa01ec2750276)) (q (w 0x340f080331906 0x184089810f01fa 0x320c425806e81fb 0x22404081bd0362) (w 0x167417c80391996 0x722099c06104ea 0xa8c0dc89ef09ca 0x374099844f026e))))) (q (q (q (q (w 0x62413a859d01fa 0x164077803d00c2 0xf6080801b00fa 0x6c0c48a8903d9) (w 0x26d41ec8a3280b3 0x20c4153810515ba 0x3766b787010d9a 0x21a430d8e11186d)) (q (w 0x5042ea87db114a 0x1c6c38082a7020a 0x8d406e8cdd0e9e 0x6c0c480df00b2) (w 0x16601e85550202 0x1db436781250e05 0x237c4278b7a81bb 0x31aa06ec18901ba))) (q (q (w 0x15b42b586ff0a8e 0x9d42ce84e50822 0x3f62b7876881df 0x17cc3b381e101dd) (w 0x1db438182b113de 0x1efa092c2750312 0x27bc0f0857101de 0x37409288df1b2e)) (q (w 0x118a06ec2750312 0xab44318ce10242 0x79c1c2884f186e 0x1d743b186cf0e06) (w 0x31aa077c2310e3a 0x2aa461a8a1b0302 0x49613a859d09c6 0x3bc27081e1128a)))) (q (q (q (w 0x9d42aa818901be 0x7a4092876681df 0x27b45e28c3703c2 0x1c743ae87630e06) (w 0x3bc118855501be 0x7a432d40ef8312 0x13840f08573024a 0x9d407980dd01de)) (q (w 0x62403e803d00b2 0x1d1201ec1010036 0xa0c5de40598c22 0x1f6c2b8861b0f8a) (w 0x62402c8da5134e 0x167470d40dd8036 0x3766db80dc81df 0x13ec5ac81e70d99))) (q (q (w 0x62406e88ff00b2 0x24c416940598036 0x209c408841881bb 0x118433686250b6a) (w 0x4965a08c5d0b02 0x1aba099c3f51aa5 0x78c6b18b57088a 0x8c409281331b2a)) (q (w 0xaca092c8c707ea 0x4ce31285b519ca 0xe0c2cb84d50ecd 0x19b423084650876) (w 0x374133826b0266 0x1d8c3ae871d0546 0x9bc16840dd8eda 0x231c1fa80dd18ba)))))) (q (q (q (q (q (w 0x1c743ae8763024a 0x1c0c2288ab081bb 0x1d7438e82a30932 0x7a43b3876d0ec6) (w 0x9346e285a88267 0x50c05a80c70186 0x4ee2da88270282 0x18c424983bd0ab5)) (q (w 0x11941bd837d0a22 0x4ec33686b108c2 0x1674128826716ae 0x7b60f088c707ea) (w 0x218c2b089ad08c9 0xb3c30f86230fe2 0x1d9c09981ed83da 0x49406e81e103d2))) (q (q (w 0x1d743b1876b07ea 0x62206ec59d0e3a 0x15cc077412589f6 0x7a40f085710f8a) (w 0x4940c481e70dbe 0x1972077c18901ba 0x1182099c37d077a 0x1fc4331855f174e)) (q (w 0xa1c0a085d30fb6 0x1ec42ed869f0ae6 0x502114c3f50e56 0xa1c29b82358ff6) (w 0xb2c11484510b2a 0xa8c59282a50552 0x1efa114c1e307ea 0x1cac3d8878d03da)))) (q (q (q (w 0x7a40f083f50b3a 0xf6c1808a9883db 0x386422383b5077a 0x1ac4232846106fa) (w 0x4ec34186590cda 0x2d5c2e285ad0cbe 0x7a41fa825104ce 0x118209dc8c703c6)) (q (w 0x218c5e284650266 0x4ec167887d0c46 0x1c9a099c8c707ea 0x1674364872512b2) (w 0x1e1c6f689c68277 0x289a137c2e705d2 0x11dc23987ab1bda 0x7b409d826f0266))) (q (q (w 0x79c11485730ae2 0xfd409281e103d2 0xf402c80dd01de 0xf60c481010036) (w 0x1660ab815503a1 0x234a06ecdc3059d 0xa340a040ef8b3a 0xf2080c4971216)) (q (w 0x167439c403d88b2 0x123425b8c34824b 0x5840b5879f093e 0x7840f4823d0f42) (w 0x174c3d2886110da 0x3244d38e0312be 0x4ce0ca82090b3a 0x84c3d384b90c31))))) (q (q (q (q (w 0xa74099874d16e6 0x4543c781890536 0x1e7c44688a68267 0x186c3d08651059e) (w 0x7a44a685f710d2 0x17543ed86d503c2 0x269c56e88610ba6 0x4ee2ce874d0192)) (q (w 0x4ce01e82bb0265 0x45c0ca819917fd 0x7b648981cd0842 0x7840f48e130f41) (w 0x37ec3d041ed83da 0x229c70188390412 0x17dc0c481ed0f4a 0x269c3ed861b0baa))) (q (q (w 0x342a0f6c03d0e9a 0x1e9c2b782b11aae 0x1f6c30d81ed1b3a 0x1c2c0c4874d134e) (w 0x46459c41ed807a 0x23c4079800d0453 0x1c2c15887a704ea 0x23c40798e0884df)) (q (w 0x7a4417825101e7 0x85464d42a58f42 0xaa464e8ddc8553 0xac43d3826f054a) (w 0x3fc6d8426f8e16 0x1e8436a81411bea 0x186c0f481e70fb6 0x3cc12882cf105e)))) (q (q (q (w 0xf403e81ed04de 0x15bc6ab40f38312 0x7b415e87a683db 0x1b5430d82cf114e) (w 0x3244d38add0fb6 0x27a20f6c2a30e9a 0x36c42168293052a 0x3cc0f682bd0b3a)) (q (w 0x1e3c0c481330e16 0x240411e40f3807a 0x7b62ce8d168267 0x15cc3d182830275) (w 0x2aa4147413b8e9a 0x3512077c0ef09aa 0x17dc2cb81cd09aa 0x50438585d508a2))) (q (q (w 0xa8c1438285054e 0x2182137c5710f4e 0x1b52080c101016a 0x7a40f387a101de) (w 0x402077c59d03c2 0x15c43d380ef04de 0x1d8409d85730f46 0xf40c4878f01e6)) (q (w 0x3be666856a807b 0x20201ec4590079 0x230c53740f386d6 0x4ee2bc855e8203) (w 0x1582137c16b18f9 0x2d52141c25d07ea 0xcc460f428f8c4e 0xa9649f804509aa)))))))) (q (q (q (q (q (w 0x1c52154c68f0d01 0x11442cb42b39836 0x140c08086908597 0xe0c191c49505fb) (w 0xdae2ce8ada86a3 0x82e297820b0a61 0x301a1c5c2bd15d1 0x2f643bc43978b3a)) (q (w 0x16742658921067a 0x15cc1cb875a876b 0x2a521ddc92f0ef6 0x19542da8869102e) (w 0x94469143bd8cb2 0x11bc2c388ab0d02 0xfd43be83bb08d2 0x2fd41de83df07de))) (q (q (w 0xf543bb816b0ee6 0x1dc21ddc7470192 0xeee1dd83cd88b2 0x654434881703d9) (w 0x5ac11e81330c16 0x191453741ed8192 0x161c178867f06fa 0x14d41d184690c96)) (q (w 0xe740f682090132 0xf7c1f083f307e2 0x1dc41de80c917ea 0x1dfc2b7877b08b2) (w 0x1dcc3b787750776 0xf43a387770e62 0x143c10286d083db 0xbc62ce837b070a)))) (q (q (q (w 0x7c0b0820d010d 0x16745cb8491175e 0xbec1bd83850da2 0x836398837906ea) (w 0x117419e843b086d 0x82411e43a386ea 0x2bf439e43bb8532 0xe5c3bf43bd8b3a)) (q (w 0x111e2b9856f0eb6 0x15c417c8dcf0eb5 0x363c29d877f0a8e 0xef425184470ef6) (w 0xf40f6859d08b2 0x1d6c1c5877e877b 0x11b43bd85730ade 0xe2e01e81ed077a))) (q (q (w 0xdec1c186150ab5 0x198c1ee84650a32 0x174c3ed87f1110a 0x1dc406483f5134e) (w 0x2e6a1dec77d08b2 0x11b426a836b191a 0x11644d387708897 0x112c3bc83831362)) (q (w 0x1dec22c877107ea 0x1dcc3be8747077a 0x132c14b83a2877b 0xe7419e83710a6a) (w 0x198c1ee83df041a 0x1f6c44285f710d2 0x11b42ce85d30baa 0x2f52106c4590ee2))))) (q (q (q (q (w 0x3241fa820d08b2 0x1dec3ad84590ee2 0xef43bf856f0ae2 0x1dcc03e838b0efa) (w 0x7b60f6803d0e8e 0xf43bd803d088d 0x2f8c3bf420d88de 0x1dec2b9856f0eb6)) (q (w 0x32e44788de88717 0xe8e3bf85710eb6 0x7b401e827508d6 0xd1c42e8778877b) (w 0x32c44c800d0706 0x111e2ce80b5019e 0x21a40e881950769 0xccc07d43b58bee))) (q (q (w 0x1de4249869d10b2 0x1524405855b05f2 0xf6c1ce852f0a6e 0x5841da86ad0caa) (w 0x16744de8447049a 0xfd43bb830107aa 0x205c4a08778876b 0x226432a837b0706)) (q (w 0x1ddc18083d507be 0xe0c0228778888f 0x73c53781e106f6 0x1a0433f85b50c8a) (w 0x2d412681610906 0xc041da8469088e 0xe8e1d183f50eee 0xdac1dac41f0b2d)))) (q (q (w 0x1de2223c59d0986 0x205c53789ff05e2 0x131a225c30110d2 0x14dc42a8591083e) (w 0x11a422586ad0abe 0x15c43bf84dd088e 0x112e1fa87770b3a 0x69447c842d0541)) (q (w 0x112c3ad82151652 0x1f42ce83a304a2 0x8341de877d0ee6 0xf3401e873103da) (w 0x20d807a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(10,76171108290306255799656535),(12,117660227911766),(13,117660630597718),(30,1004408281698082881),(34,139104395854000),(43,133605092581515),(44,20267261987),(53,11678122127),(54,139103389196475),(56,9187577548526832779416),(60,828762947153240211),(62,1004408281698148505),(74,103375628089503363965288518),(77,157783140196394),(78,65289816507427531120648328),(92,123615100178949695544115210),(96,193528878342224),(110,8194885791725961331992154069131298),(117,9335137991414588457104),(118,626472923037769266239108284569),(119,623997043402050974995499638963),(121,66800826302568819349110920),(126,133053390233658),(128,227056064061520),(133,163425615864559321056148537350),(146,132506118127761),(147,8228090131172130234502),(148,102264246083600),(151,157244525559960),(153,2029367053930761338902),(154,138550948528144),(156,788210208870621318),(157,13872514559909699452984),(158,396364600662245398),(173,23757471843),(174,26391433527322),(175,8892402629995314675856),(180,1062946280492335165),(183,1134986279256858705),(184,10847144907794660253702),(185,10847144912192706764806),(195,1188999232510689289),(196,1425454),(199,2028404385679464256615426952339462),(203,133606837903530),(204,1139547611231649980),(205,163831125205002),(207,8965941876972687024262),(225,8744747586220979339412),(228,138554572750960),(238,71939314343690258917744806),(246,1004408282235125913),(249,53332153016342),(261,1099011914909302966),(262,1035950522728038553),(264,11289920815357093109778),(270,138554707198038),(276,16980074635),(277,106115422945456),(279,130857723052207),(281,8928926761944420720733),(282,544999332492279834),(311,13208337187767973240879),(321,113643491624268673533354039),(327,107295856132375647535620130),(338,139104395690160),(340,197366699753520),(341,7084252354570109820987),(345,9150404801458388541468),(357,139104060145821),(363,1116992773347090489),(375,436899746758737942),(376,72846488499392475214520384),(382,4169432591650293153840),(386,15973564593),(387,12027736550504451858438),(390,8965964399367662289030),(392,8781690634858845749382),(393,8486502191235264069775),(396,100615380738087),(397,133055269281878),(401,4464621029226292314160),(406,5132066197919072488653884682371286),(416,181424519471114),(424,4464621029226963460144),(425,134702188167317),(431,1094505566838562986),(437,129757540507837),(441,3247018815225808371782),(452,1121523314298642585),(453,136355683762240),(454,139104395952285),(459,139103389343931),(460,16107839632),(461,117112015749264),(464,9187564047073665482928),(474,1139540463063752892),(477,93698687838172068329078806),(481,133605831155925),(486,122608432103488),(497,8966153550553824026798),(514,132505379938449),(515,136903762043084),(516,119311441690777),(523,136354006220952),(524,96725208226832054089023535),(547,139104060457183),(557,911199131335221672207444549680),(563,1540287703315832914),(580,133605092442251),(589,297137347494842340577020018722),(590,2434166482744992868098160277864488),(598,9150666055327894225062),(599,4169450606599229489222),(615,139104597450940),(617,500916249596007452038377671161135122415682),(635,1532061),(637,35738087718959),(642,8966203114338846646446),(649,1085497268139327633),(651,1139547061408899243),(654,93696068076206599713513494),(658,22416023632),(669,1121530463943147702),(670,1071967774539333786),(673,13724936101522781667380),(678,1117027414004564156),(698,224308694499386),(705,508966138500882520),(706,1116998270905163831),(707,13208332681419566800943),(709,139104933011644),(717,1085497268072161425),(721,4464580488031405129753),(722,1747451634491129890),(723,282280554242613596177530372114),(724,14942159955973048975366),(725,15089733908562725388294),(726,1842027226665910306),(727,1896113853172211750),(728,4169432579004432842800),(729,157783140196390),(730,3547439),(731,1364693503376367672),(733,3318025),(734,106115422945434),(735,3481873),(736,3514641),(737,3547409),(739,3449113),(740,3547417),(741,37783396411920546150154262),(743,3023135),(747,14315123807345938333762),(748,14966063190),(749,1805998429646946338),(750,14499591248083033849922),(751,219910647988282),(752,222109671243834),(753,8228094636420488282251),(754,3186983),(755,9335174031211019157688),(757,1288168044107890775),(758,3186987),(760,19193585689),(763,3481903),(765,4169432579003291918374),(766,76171108290309006323621975),(767,3186995),(769,3055923),(770,16175087803),(771,8781690611767021273263),(772,16175087786),(774,29058850871),(775,3547447),(777,9150454358654328373400),(779,133051108532248),(782,4464621029226963206169),(786,3547457),(788,34458075653734221088358466),(789,3187015),(790,14647165200672710262850),(791,3252579),(792,14942313105852063088706),(793,15052993570294320398402),(794,3285347),(796,3187019),(799,1121528814205984976),(801,5369315354),(802,3514703),(804,3187027),(806,9335137999664952246443),(809,36574175493948582075834438),(811,869297544366366874),(816,12618099930801560543254),(820,122060556353741),(821,1396163716999209010),(823,1441187618846343197),(824,8892402621749313249456),(825,1035943925054292115),(828,2941281),(829,2941263),(830,9335137990867450216649),(835,79172421288017),(837,15089733922307694616582),(841,3088753),(842,931027632943218496799532130360),(843,4169450593402942357552),(846,139104395927753),(848,106113610784913),(849,98412129615927),(850,4464634531228745654297),(852,14228742344),(857,1950089428668399638),(858,133605831188693),(859,1135043461848514738),(860,4966629402),(861,16175128798),(862,3514711),(864,15090724729621026455581),(865,8523395679932774531207),(869,8929066404872709161106),(882,9335174029561080512725),(894,1121528813870317752),(908,16980541628),(925,1080966175620202523),(929,1139547610761756872),(995,783705507583754289),(996,200119438647372),(997,8855301942176215605295),(998,1504264404458881094),(999,196819561537603),(1000,196819561537571),(1001,14832836817),(1002,9150233644884560453681),(1003,3383655),(1004,1445712111812001830),(1005,3383583),(1006,2629919),(1007,9335174030111239061704),(1008,197365558796326),(1009,1117019159009239136),(1010,1117019161626460249),(1011,176474837868586),(1012,1117024659184681049),(1013,2941215),(1014,157784281120816),(1015,102816283074587),(1016,3449209),(1017,596759038729620380977033912376),(1018,1445722008624889912),(1019,4464634540573453647920),(1020,1117012018828288152),(1022,133606233923782),(1023,133605160050886),(1024,3383599),(1025,1139516821147566234),(1026,4464634536726975152184),(1027,36574175471427284195803161),(1028,4464634536726706651192),(1029,13872496542763753201752),(1030,2892063),(1031,2891798),(1032,2343063),(1034,12953542810),(1035,3481959),(1036,3088695),(1037,100617260548153),(1038,119311240405195),(1039,3023183),(1041,1094475876802961555),(1042,183626025934918),(1043,3547423),(1044,3547162),(1045,102816082608270),(1046,103366643630123),(1049,828762948495417479),(1050,139104933011676),(1051,103366643761179),(1052,1441214007528063023),(1053,157783073046566),(1054,8855139778499468304443),(1056,8191322754810400415879),(1057,124523824041332732282282032),(1058,1094477525801844870),(1059,11437526296992653131814),(1060,8486502191785355919560),(1062,129754184671371),(1064,1085497268072161446),(1065,1071983717189550255),(1066,16980541611),(1067,725165861937872960),(1068,139104396050640),(1069,1139547611231568050),(1070,1139543212849643722),(1071,2629654),(1072,35738154827798),(1073,3514721),(1074,4169401060404111015983),(1075,176478126571600),(1076,3481935),(1077,184171419263014),(1078,3449143),(1079,157786428899408),(1080,29319845686888028321480733),(1081,1071952929991303310),(1082,139102986444960),(1083,3579082729848245289008),(1084,176474837868582),(1085,3383607),(1086,4464634531777360658488),(1087,2398346976349900914710),(1088,1544765462205054998),(1089,1292563883072208918),(1090,3449175),(1091,2810143),(1092,1292581477405999126),(1093,3383639),(1095,1292563883072307222),(1096,8486326530506415587462),(1097,1292563332980850710),(1098,963870386218524806),(1099,139100771664029),(1101,9150548936445525671993),(1102,1040432131183337622),(1103,16980353224),(1104,1117010367546597430),(1105,2892119),(1106,3514655),(1107,1116998272918749241),(1108,71938023085116998112632966),(1109,1139547611231617208),(1110,12617998475),(1111,106115422945458),(1112,1139516821147631770),(1113,9298239962829606625341),(1114,999917878961684627),(1115,138550747488352),(1116,129755929600175),(1117,138555110080632),(1118,111230030526305587991805976),(1119,133606502359210),(1120,292766964349526054),(1121,3383631),(1122,2892111),(1124,9298280537558256320614),(1125,34155991790804699544371238),(1126,1139547611231748312),(1127,2744607),(1128,9187528005075795230806),(1130,139104395731104),(1131,48384350666774),(1132,12322934004627232448586),(1133,1044962120432017583),(1134,1040432130981970062),(1135,1134992872366907451),(1136,8486340029205837258813),(1137,8929061886975671803965),(1138,13208413754460270542886),(1139,35737886392342),(1141,26391433494550),(1142,9150670558927857172656),(1143,1035930179346415643),(1144,842274297670213779),(1146,3481969),(1147,8191327264457543041159),(1148,15973564605),(1149,1441187618644942865),(1150,122056126128203),(1153,2028448957264014187361744988487686),(1154,247607957051741242705001398278),(1155,1693488165703065656),(1156,13872496542762679066649),(1157,292766964349526058),(1158,8194885791725961331987755015806998),(1159,122060555894859),(1160,1950157048700657686),(1162,13872496542762075086873),(1163,13208332681418425950255),(1164,31435871654542306642878486),(1165,130857051480203),(1166,11806461178466844139537),(1167,13872496541113814548536),(1169,1508768004556062768),(1170,106114617417881),(1171,139104597450972),(1172,1139532765609935048),(1173,999917328333758611),(1174,1094477526137757862),(1175,1139547611231699126),(1177,999920077649698963),(1178,130854568714382),(1179,9335169527061703000269),(1180,1103514963975757970),(1182,1085497268072218825),(1183,139104396050608),(1185,1657454966879428688),(1186,1080959577744744497),(1187,869298093920878737),(1188,3568289389565677743199059641352936864568516630),(1189,133605092835482),(1190,3449191),(1191,999917328870465671),(1192,8191349782456284315798),(1193,133606636576970),(1194,76171514204273961841959128),(1195,13872496542762007986201),(1197,9187577558973267247304),(1198,122059885076619),(1200,2250768520160596934678),(1201,136355885326525),(1202,7121163874714264961163),(1203,9150454358654328242328),(1204,1094477526070509718),(1205,1094477526070542490),(1206,106115422830746),(1207,12953518240),(1209,139104395927756),(1210,1585329197751664657),(1211,508966138500882524),(1212,1094496769738989718),(1213,139103120760986),(1214,1292595222710714416),(1215,1585320401323089945),(1216,999917328870744214),(1217,9298276039462093471922),(1218,1080982122229792827),(1219,396364601467551769),(1220,123616834470152191827386402),(1221,157786428899416),(1222,1974494),(1223,122059885224090),(1224,157236001456153),(1225,1094498968359362743),(1226,1117025214578606256),(1227,134156727935186),(1228,227053110976534),(1229,30790016974870),(1230,1441220604597829661),(1231,824242854582894726),(1232,1071983720075436198),(1233,9187564047074940551344),(1234,157242512302119),(1235,19193847863),(1236,3579064714900986707990),(1237,869298094524833945),(1239,710650429112027053534472577049),(1240,157786428866640),(1241,53332220182554),(1242,53332219740177),(1243,157234122432534),(1244,436896997308579865),(1245,118211661627592),(1246,139104194674893),(1247,4612122915974116999197),(1248,130857051701387),(1249,1139543212379734217),(1250,999917878962176135),(1251,436897547735875654),(1252,102815746965565),(1253,252231819058167830),(1254,869297544769020057),(1255,869298094524833937),(1256,1094477526070411403),(1257,3579082729849721765910),(1258,1585335794821431325),(1259,2809878),(1260,48384350765078),(1261,436897547735482390),(1262,3579082729849721864214),(1263,508963939007823920),(1264,396364600662482970),(1265,193522167455817),(1266,15906619595),(1267,1585335794821365789),(1269,1121502422705299616),(1272,109413756493959),(1273,13577312604388260847663),(1274,193528609906780),(1275,193521630584924),(1276,1035929081647349934),(1277,1121528814340046993),(1278,157236001693722),(1279,13208413754460270772294),(1280,2343067),(1281,71939609680746622754275463),(1282,1892574),(1283,98416425255046),(1284,8966189604093008986312),(1285,8781695141208057888968),(1286,9150679567226287751366),(1287,842273746773524627),(1288,133604824416456),(1289,1121502422369616022),(1290,9335174031210750664882),(1291,1121496923670519958),(1292,29319845718421472788291606),(1294,175934276116540),(1295,53332220182550),(1296,9298276039463033012434),(1297,67103316034420703403098247),(1298,1139532765609959624),(1299,4464634540575601393744),(1300,14832697501),(1301,184174707966032),(1302,53332488618058),(1303,53332488568849),(1304,8818566106408933826770),(1305,5369282586),(1307,53332220182598),(1308,9150670557827942711496),(1309,599230082293228958457462407307),(1310,139104530301141),(1311,121510599155912),(1312,436896997980028953),(1313,1139547611231625431),(1314,16309346506),(1315,1076485120411271378),(1316,15973761226),(1317,8781690634857973473415),(1318,4464634531777360658457),(1319,11806425149669825175577),(1320,101167352135815),(1321,1121530462130938039),(1323,3547158),(1324,508960090113105945),(1325,62127373238289),(1326,1040432130444902538),(1327,1139540462862344379),(1328,8523395679382683443335),(1329,9298280542512233480376),(1330,238048629981240),(1331,130857051963501),(1332,1139532765811146906),(1333,12212194982943049449538),(1334,106115489857681),(1335,183625354764368),(1336,8781442908838840983698),(1337,1139547061341700272),(1338,103674724075314193145274424),(1339,391843957598208026),(1340,277330306866276256178634031138),(1341,463919145969467414),(1342,85222285721734),(1343,133603213631627),(1344,133605428494551),(1345,1504264404861722711),(1346,118207768879242),(1347,16980541660),(1349,8966117537701804040339),(1350,122060555313227),(1351,132507124957360),(1352,1612345848116297815),(1353,999917328870269063),(1355,16912220219),(1356,931039717331005828323848421448),(1357,1121529913046376658),(1358,130853763145867),(1359,235852828254300),(1360,8892402627248079315142),(1361,1094507216106086601),(1362,1085473625686147217),(1363,1085498367919333575),(1364,1085498367919333552),(1365,103366643826845),(1366,8892402627796627103889),(1367,111063225196698),(1369,133606502359242),(1370,1094478076094660755),(1371,1612380482799722566),(1372,139104395853969),(1373,1139543211641413819),(1374,36271648796553706417479720),(1375,133606502359229),(1376,1121502422705299632),(1377,1094477525197996179),(1378,1585333595798167632),(1379,1139543210836107409),(1380,120960373448843),(1381,8781695141208057626798),(1382,1067477921022230682),(1383,8929061901822569136274),(1384,16175087821),(1385,1085473625417711761),(1386,62871706699349633019265160),(1387,193521630584920),(1388,133053524959414),(1391,1094496770006950035),(1392,139104395952245),(1393,19193634875),(1394,1974487),(1395,3579082729848245289016),(1397,9335119975917305544858),(1399,8966117537701804040345),(1400,2891802),(1401,765696608578928779),(1402,16617053857906804223007045228454862882),(1403,544983388030206007),(1404,8523395679932774801543),(1405,122060556165259),(1407,16980344989),(1408,136903761952921),(1409,1121502421899804825),(1410,139104194625738),(1411,1121523865061171353),(1412,9335174031760506552529),(1413,30790016974873),(1414,1139540462862344349),(1415,16980345019),(1416,1139543761531543739),(1417,1892567),(1418,133056746307754),(1419,1949911),(1420,4612231005115496538168),(1421,1089974476467519658),(1422,1504258906900848657),(1423,1085498367919128657),(1424,16912957536),(1425,1089988771796639923),(1427,12617998514),(1428,133603280773303),(1429,133605830836371),(1430,138554908754137),(1431,76171514204269011489194167),(1432,157233853972505),(1433,4169432588351825379376),(1434,53332488683542),(1435,1094478076094898330),(1436,139100771532939),(1437,116009685147786),(1438,103366643630219),(1439,846779546028163211),(1441,23690141721),(1443,102816284008602),(1444,94018647244934),(1445,1094505566838538410),(1446,102266796220470),(1447,1071953480082661515),(1448,4464548965583463874585),(1449,1441220608355999797),(1450,117269494144196338226946082),(1451,122105197422654854925770786),(1453,103366643761309),(1454,103366643802266),(1455,19193847833),(1456,133606166700245),(1457,1085498363825438862),(1458,122060556288147),(1459,48384350666777),(1460,62128917250122),(1461,1094498966815457414),(1462,103366643761299),(1463,1085498367919390909),(1464,226505905635416),(1465,100617327452256),(1466,8006855301971831169081),(1467,1139532765609918618),(1468,166037463367727),(1469,138548129259536),(1470,8191327264457341853834),(1471,4827785482278861670450123736801302),(1472,1117025214578606255),(1473,114912589840528),(1474,1040449725516693654),(1475,6899906535768877908119),(1476,8966135548799832473746),(1477,8486502191235264069766),(1478,8486502191231237513350),(1479,133605831139506),(1480,8966135551548611543186),(1481,1040432681274695830),(1482,64684099083895969310842941),(1483,71939609680754869359984774),(1484,1360143716006101039),(1486,1040449725651321031),(1487,599232499111764944048062873734),(1488,6862837375892594237487),(1489,132504104689848),(1490,1049460773398061206),(1492,8191322754260644618390),(1493,134706416558269),(1494,1017935575335125146),(1495,1071983720074961031),(1496,1441218405574606903),(1497,1089992620221554834),(1498,1035927976296177703),(1499,9335146998065966678170),(1500,9187564047074940698790),(1501,9187564047075276095689),(1503,1657386792259026961),(1504,130304678641818),(1505,1071980968678867098),(1508,702630267789516861),(1509,28521873478),(1510,23018946630),(1511,463919145969926218),(1512,47832514355250),(1513,134156727894231),(1515,138552827101243),(1516,183626025934922),(1517,8781496958631842013354),(1518,183625354764362),(1519,12323506031599903498314),(1520,1071960077957988527),(1521,139104865894587),(1522,1139547061408858300),(1523,130857051758762),(1524,96768768688294),(1525,824256600088977543),(1526,1085464278964977830),(1527,106394770402078996147478615),(1528,12550815898),(1529,1094505566838505638),(1530,1035945574924869696),(1531,1094505566905884838),(1532,96723363809133160428929071),(1533,1860043827621675046),(1534,184174707933264),(1536,1139543759182545066),(1537,130853629116558),(1538,1139547061341700271),(1539,139104194674875),(1540,16980394159),(1541,1071959527396688014),(1542,73450730043779953600913542),(1543,193520556769297),(1544,127558852591782),(1545,1139547611231781052),(1546,1071980969685639343),(1547,67103352950441142543122578),(1548,8781690634856295686279),(1550,102816082534554),(1552,103366643810479),(1553,15906332847),(1554,16175087791),(1555,124259780747418),(1556,138554706690072),(1557,1121502422637977753),(1558,13577348635934797389872),(1560,134705611301043),(1561,1139516821147680944),(1562,1121528814205984944),(1563,71116131911253092294913902682617126936),(1564,71939314343690258917744775),(1565,1085498367919390922),(1566,132506990485680),(1567,914332989407846546),(1568,436899747228737553),(1569,999920077649698973),(1570,133606166700233),(1571,13624295558),(1573,1121524415823773900),(1574,1121502422638190768),(1575,136355549880529),(1576,1121523865061171383),(1577,117657945710681),(1578,136349643120727),(1579,9187478466036227449016),(1580,134704335896755),(1581,136353804386393),(1583,8597218688323234226386),(1584,1818799),(1585,1089954680358510679),(1586,139101174431920),(1587,139101174431919),(1588,102265051635847),(1589,1089973376754573478),(1590,9150449805020680085568),(1591,1044952773643403353),(1592,15503966383),(1593,122059884806237),(1594,702640713217220636),(1596,1080963972637270070),(1597,819740898048262171),(1599,1135033558256771143),(1600,74962293209700666021634215),(1601,101167351849095),(1602,8781442908837834277003),(1603,1044962119425318983),(1604,130853696299174),(1605,9298276032309361516649),(1607,9150675058121249792105),(1608,819740354534367366),(1609,132502963740838),(1610,136355616964783),(1612,846779546229465235),(1613,1139547061408899260),(1615,106115422945455),(1616,1089950282312196177),(1617,13872496542763753201720),(1618,111063225196653),(1619,1094496769738989703),(1620,15089733908563463725062),(1621,999920077112828061),(1622,106115422945440),(1623,102814740201606),(1624,8781492448434473541767),(1625,1094478076094898346),(1626,842270998262898835),(1627,842274297670353043),(1628,1094477526137757831),(1630,1139547058120122551),(1631,1117012018828206232),(1632,102815746203699),(1633,1139547609755197624),(1634,1089992619617501354),(1635,1090000867028189339),(1636,1139547061072363632),(1638,9298262511619103187123),(1639,124258371362986),(1640,968375087236792467),(1641,1040432681274720431),(1642,122056126210131),(1643,1022438075786420378),(1644,27717673030),(1645,8781492448984833540251),(1647,1135044011537268920),(1649,103366643802259),(1651,55617339958289979032076423),(1652,132504104698040),(1653,139104396001450),(1654,139104395731128),(1655,1139547611231748280),(1656,8892375605650314936494),(1657,1139516821147631786),(1658,1139544861982597307),(1659,139104932995265),(1660,117659959230487),(1661,963872585039691799),(1662,8486186851289478258711),(1663,463901001410535446),(1664,9150620988537844391975),(1665,133605092442262),(1666,133606300901577),(1667,133605092892873),(1668,62128917282838),(1670,1396163716999208998),(1671,138552827920470),(1672,1292580925502537766),(1673,139104529899703),(1674,1139543762605490363),(1676,1441214007528095791),(1677,132507124736170),(1678,1441187618913443865),(1679,1121502422369714342),(1680,16241131579),(1683,16913416288),(1684,292764765258956817),(1685,122601989398551),(1686,309521583406453126157295878199),(1687,114908562792582),(1688,589316285113278448538756702378),(1689,1099011913835569335),(1690,122408351372412926619615298),(1691,1441218405574606873),(1692,123617277192009961460531234),(1693,12550750365),(1694,133053792886848),(1695,7895909093815544946774),(1696,123315045737123898500644930),(1697,1040432681274515591),(1699,102814740267142),(1700,1139544862049951931),(1701,19194372122),(1702,11843372707403870634032),(1703,1094496770007195795),(1706,1121530463808970936),(1708,963856087936098331),(1709,1657386792259166225),(1710,1396207697397170198),(1711,16175055023),(1712,14351864157160289263626),(1714,1121523315305423032),(1715,133055268962363),(1716,963832448436281361),(1717,16980345020),(1718,53332488618010),(1720,206716307021912),(1721,2629658),(1722,21542428701),(1723,1292568831210217497),(1724,9335137999664952615088),(1727,292766964819116057),(1728,126456052375695),(1730,1139547611097522352),(1731,133055269781590),(1732,1360143716006092842),(1733,19193618461),(1734,23690141751),(1735,1139547611231740086),(1736,25841342136342),(1737,4612077867332855586845),(1743,94011398602774),(1745,133051376967708),(1747,133603213631642),(1748,9335169516612785496247),(1749,15906332826),(1751,136355683213432),(1753,8892402614601078145178),(1755,2072733),(1756,1585333595798208599),(1758,188022327369750),(1759,130855642677418),(1763,824242854582960266),(1765,307043587818360484003345612858),(1766,562985691307548698),(1768,4169450602748791193647),(1769,16980074650),(1770,130857051857066),(1778,136905372786877),(1780,1094477526070345862),(1783,106394622413788640529014812),(1784,131951059804241),(1785,3837386676579334479910),(1787,23691010235),(1788,9150404794861318774800),(1790,3800421136335905357871),(1794,129757338747019),(1798,139104865894588),(1799,4169450602750603173935),(1801,1139543211842699440),(1803,7464798344888952921596390418014218),(1804,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92450383471609 0x9d46a1859d049a 0x2c121d1c389113e 0x227c1d180ed0686) (w 0x1dfa076c3890b3a 0x10ac61343a39a7a 0x15c43ad43bd9326 0x11b41dec3bd0857)) (q (w 0xf4076877f0746 0x1f60f6820d00fa 0xe0c3bc84e305e1 0xf403e838a81db) (w 0xbc62b9875a80fb 0xe2e23684dd088d 0xf41c583bd0efd 0x83403e846d03da))) (q (q (w 0x1f61618c9a807b 0x1d943b38ca30ed5 0x8360a68ad283db 0x34221c5cba10ecd) (w 0x1e543cd8709088a 0x1c2a1d1c0b501a6 0x1ee21dec1491b16 0x1d643e18dfd0a0a)) (q (w 0x2dec1c285710ae6 0x3102225c1e10312 0x11646874455888a 0x11ae4b7803c88bb) (w 0x80c07581b305bd 0x13640af88f888eb 0x53416c815f8b3a 0x1c0c22a876c88ef)))) (q (q (q (w 0x112c22ac7450d9e 0xf40a4814d0032 0x11d423b82df08b2 0x112e01e846b029a) (w 0x11de3808d8d1bdd 0x35aa246cc650079 0x198c23184918876 0xb640a68df10fb6)) (q (w 0x50463d874485b3 0xb660a482d9134e 0xf416c84590031 0xb66235844b091a) (w 0x23e4082833d14b5 0x2dec2b887bf0e2e 0x116400c84550b3a 0xfd455e8502891b))) (q (q (w 0x276c51988f502c6 0x10fc22185d511d6 0x17ac0648c41020a 0x2dec3ac87bf0e2e) (w 0x6422a8df10ae2 0x123416f81e108b2 0x5340a4844b05b2 0xb6601e818908d6)) (q (w 0x112e3b08475152d 0x1334608849309fd 0x5ac17d84c70f3e 0x28cc19e819502c2) (w 0x1a1c52d81cd039e 0x17dc22587a10f8e 0xef408285d511ea 0x1d343b0870b0daa))))) (q (q (q (q (w 0x11ac0a4814d05b2 0xb6601e81890b3a 0x53416d864d01d5 0x3ae2ce84d511aa) (w 0x112e2b985710f85 0x3f622580fd0ed9 0x6cc30488ed08da 0x53410382e309b2)) (q (w 0xb8a235c2770b3a 0x112c22a447582be 0x2aa44768b831566 0x116426c80190a1e) (w 0x11ac2ce84750292 0xf416c80eb04ee 0x1d82225c03d0406 0x112c590446b8ae2))) (q (q (w 0x3ae01e82d901d6 0x1fc1ad80390729 0xbd44c14085810a 0x30441ca846f0852) (w 0x86c0448c4f06b6 0x24012801d004e 0xdac042805100de 0xb0c0e081bf11f2)) (q (w 0x3ac2ce814d05c6 0x21601e82d904ee 0x64578810508ed 0x19943f881ed08b2) (w 0x140a0f6cdf108c6 0x1f8c1de836b8b9e 0x1d843d087c70d0e 0x14dc2a6846d03da)))) (q (q (q (w 0x111c2cb85930876 0xb0c171814909ba 0xb6413b80eb04a2 0x296a0f6c085007a) (w 0x1efc3708717020a 0x116400c84550ae2 0x23e419e84479642 0x2d32225c59d0582)) (q (w 0x19b441385eb134e 0x2c8422c801917de 0x7b422582e30292 0xb6413b80eb010a) (w 0x10b409b4085807a 0x6ec16a82db083e 0x21401e82d9060a 0x107c43a41ed8b3a))) (q (q (w 0xc1419e81ed088e 0x3ac04282db0402 0x21601e859d05b2 0x10b458d8b4b11d9) (w 0x167440a81a509b2 0x80c1158277056a 0xc12075c085007a 0xad416f8815085a)) (q (w 0x21401e859d03db 0x1e4c17d865285ab 0xbc3ca87990f1e 0x3a4078801500d6) (w 0x11a400684cd029a 0x132c26382e302fe 0x46458783051696 0x2db422c8421085a)))))) (q (q (q (q (q (w 0xad440a81a51636 0xf42ce82d504ee 0x27da00ac0eb010a 0x6e40af402f888a) (w 0xf400a8271041a 0x92c528899e810b 0x9346738a0681d3 0x1b3c08286c681d7)) (q (w 0xdd2078c73b03d6 0x58432180f110d6 0x381419e80e901d6 0x37c40e081b311f2) (w 0x5340a480850b3a 0x9c40c481b905ca 0xb0c590803d002a 0x35643af4085807a))) (q (q (w 0x218c0a08bef02bf 0x214674417f914a 0x83601e801504e2 0x19140a68df106e9) (w 0xb541de876085ab 0x5840e785f9114a 0x381419e80e901d6 0x8340d881bd060a)) (q (w 0x26ac16f814d03c2 0x16740c4808505c2 0x7b401e801504e2 0xf400a82710b3a) (w 0xf615a8a6c802b 0x29b2042c0710b29 0x8040a740eb8296 0xe0c08289b283db)))) (q (q (q (w 0x83637186f50dd2 0x1eea16ac15f0281 0xb7a16cc7670ae6 0x7b416f42db8402) (w 0x71c00a82c305c2 0x111e18087b2877b 0x265a225ca5916ce 0x255c3dd87b30a6e)) (q (w 0x1fc42b9839d0602 0x1cec2e989871372 0x29645af87bd0ece 0x11560e38015041a) (w 0x36a422a82031c25 0x71c00a8c5b04a2 0x11561de82730586 0xe0c2cb84e30f29))) (q (q (w 0x198c23084650876 0x32f40af81410fb6 0x9cc62d82c308aa 0x11640e38015077a) (w 0x1156201876a877b 0x73a1decdb70779 0x11d62da8827134a 0x19b44138b5f0799)) (q (w 0x11941fb83cc88ef 0x5437580ed08ee 0x1dda076c3bd038e 0x3ac36243bd892a) (w 0x1bec20187c4879b 0x115622a86e888ef 0x1ba2246cb5f0df5 0x209c24685711686))))) (q (q (q (q (w 0x3ac36f44978cda 0x3ac09d816e8933 0xf345af85d30fe2 0x119412883850932) (w 0x9cc22e849708c2 0x316a09dc1c7002a 0x116416a43cd88b2 0x116469f879a85ab)) (q (w 0x19b441382d488bb 0x125c24cc45d08c2 0x12e60e38015079a 0x1114261cb5f0dc5) (w 0x12360e38015091a 0x1efa268c4450e29 0x15c43814125824a 0xdec1c18125088a))) (q (q (w 0x11942308bef09c3 0x4ec272c4990972 0x9cc0e38015079a 0x78423a866c8277) (w 0xe1422c86d289ff 0x4a61c281288a0b 0x11940b782e10296 0x52c0e38015079a)) (q (w 0x11643ca452b85c2 0x1194231845b0406 0x78423a85050d36 0x1194094816e88b7) (w 0x124c6f888bc8253 0x4a41fb8c6f0406 0x71c00a84750d36 0x14ac22d83d503c2)))) (q (q (q (w 0xb7c170814b09fe 0x111438841298276 0x11841068a590f7e 0x11d62b986f688b7) (w 0x4a40f644ff8dd2 0x5409d82e105be 0x37c42324129838e 0x53c08a85bc8277)) (q (w 0x4a416d81c7002a 0xfdc3cd41ed85c2 0x16746d942db8df6 0x14145f781150406) (w 0x11941bd82730276 0x134626887c48277 0x124c2bc8aad0f7d 0x1fc426885610abe))) (q (q (w 0x11741c1848d0ba6 0x11841bd813b01d6 0x542ce83cd08ca 0x9cc1288129038e) (w 0x3ae0948df703da 0x12642328b1f08b5 0x4a60e380150b3a 0xbe371802f0de9)) (q (w 0xfdc3ca845d13ed 0x368a017c2db005e 0x118c17c84450a8e 0x143c554837b0722) (w 0x167422c82db005e 0xfbc52981c7002a 0x54172814f0252 0x414374402f838e))))))) (q (q (q (q (q (q (w 0xb540a08b5f0dc6 0x54017866d104e 0x7040dc82c1038e 0x1384230402f81d6) (w 0x5425c83cd08ca 0x6e4172814f038e 0x71c00a802f0582 0xbe07582b501d6)) (q (w 0x71c00a83cd09c9 0xbc13982b50582 0xa340e8402f81d6 0x118c1c187e881d7) (w 0xfdc379412988c2 0x7b6215877e8277 0x1dfa16ac0ed005e 0x262c5af43918ae2))) (q (q (w 0x1bac22c877107ee 0x4da22dc1c7002a 0x1dc414e85fd036a 0x1c1422c82bb022a) (w 0x1dfc2ce843b088a 0xb54076802f08b6 0x3b605a8d08805f 0x264a0dacdf1143d)) (q (w 0x19cc0518ac3097a 0xb0c0cc42d581b6 0x281222dc54500e2 0x2d9a246c2c9005e) (w 0x263422544998602 0xb2401783f7091a 0x6f4165814e8897 0xb2e17082df0402)))) (q (q (q (w 0xb2a25cc2b51651 0xb2a25ec2b904e6 0x33dc03e44e18572 0xb24017898c80fb) (w 0xa6c5348b2289cb 0x141608a84511886 0x198c01f8c570251 0x4fc1bd87db0106)) (q (w 0x1345c580b505de 0x46c634820100b6 0x3fc21d812d029e 0x288a01fc4390862) (w 0xfc1a3800d01ae 0x2e2a01fc3a912de 0x16e12683ed005a 0x10ec09f880d0251))) (q (q (w 0x4a621c843101fe 0x10c2295c3c31441 0x14cc25d8553079e 0x291c1e145418d6e) (w 0x31a4185841b1452 0x340c1f683e91716 0x167c50285410482 0xfc687441b8752)) (q (w 0x263450289f9042e 0xb2401780df0896 0x9cc20d403f838e 0xb24017803f1a1e) (w 0xb7a01fc44b01be 0x69c26481c1037a 0x150616089ce8837 0xfa2d0c14b0d41))))) (q (q (q (q (w 0xe1436e403f8972 0x1dac2b887c48b7b 0x1efc2b787ba8b8b 0x2b3c0168b9e8b9b) (w 0xfc07e45cf8ce6 0x17ae1c18a1e8ba3 0x80411545f38f2a 0xe0c6fb84648bfb)) (q (w 0x13942e8803f0b9a 0xbd419a8a628ba3 0x18461398b2f0952 0x11da30ac3830b99) (w 0x139424686111b5e 0x1744201803f01be 0x17461d4805a807f 0x4a42198055140d))) (q (q (w 0x2d441a83a913f2 0x1184308c43b01ae 0x17cc0a187db0cc6 0x2d4164802f038e) (w 0x189e16182ca8c33 0xea45c784bb0251 0x90405a80df0be6 0x112c06f861904e6)) (q (w 0xb24017859f09ca 0x1c622f9c48d007e 0x26143b346198586 0xfc06f86268c97) (w 0xfa465f83ec8c4f 0x1e5430e87988c9b 0x227c57f46518f26 0xfb4681832918d2)))) (q (q (q (w 0x194e1d48b8b07d2 0xfc2f982c9005e 0x189c12882730ca2 0x17ce22584e5091a) (w 0x316c308c6111a11 0xbc0e388ab0fd2 0x189e05a83ef0592 0x1fa416184911a11)) (q (w 0x124605a862704e6 0xfbc45585d118b5 0x9cc3298c5a8c4f 0x123424886518c4e) (w 0x37c164802f0be6 0x27e2248c4e5007e 0x17ce0e380d50442 0x92c02d86730441))) (q (q (w 0x71c164802f0be6 0x13742a686188be7 0x17cc139854d8586 0x2411046539b0e) (w 0x886635818113f2 0x124401f844b0ca5 0x124625c844b891a 0x112c06f84bd17c5)) (q (w 0x2d2201fc491007e 0xa6c14c824b0146 0x112e10a8cb9056a 0x26aa248c2731979) (w 0x15c437d46538582 0x197601f865b8dd2 0x584078c0f1039d 0x16d4413824d0282)))))) (q (q (q (q (q (w 0x11940da866d016a 0x19de6f886530cbf 0x1543318c7308c5 0x281c0a1841b0fb6) (w 0xce407c80b5019e 0x12a462c8c3106a6 0x194c2b58df113f2 0x263433b83ef18a2)) (q (w 0x19740e382c9005e 0x804581441b891a 0xfc20d865b029a 0xe3c0f585028837) (w 0xd443dc4677892a 0xd462b887bf0f8a 0x197a329c6530cb9 0x197e32984e51be2))) (q (q (w 0x1b4c3c986990ced 0x9340c08ca702fe 0x7242e283f50746 0x1234164802f038e) (w 0x139420d865d07de 0x5fe07e865f0ca6 0x19741d1c14d12dd 0x9c432d417f82fe)) (q (w 0x36dc0bfc03f02fe 0x22ac1f7820c8837 0x139420d803f02fe 0x189c05a86108ca7) (w 0x71c502820d18b6 0x106c0bf82c9005e 0x194c01f84e50dea 0x11d601f86e908ea)))) (q (q (q (w 0x165c328843b01d9 0xbc50284dd041a 0x139437a841b0592 0x15340bf803f0586) (w 0x3b60bf847504e6 0x20d2106c2710bcd 0x33bc10684a3113e 0xfbc3ff420d84e2)) (q (w 0x29bc23282fb0f32 0x1f6c434866306ee 0x1edc1c181410baa 0x1c5408287bd140a) (w 0x106c4c6820d0ed6 0x5fc164802f01da 0x18461fa8bfc88eb 0x3aa0dac3a30369))) (q (q (w 0x11943368af10b6a 0x3ac1d18df081d7 0x6d405a824d02c2 0x3ae27280ed04e2) (w 0x27dc2ea88f509a5 0x1e4c1c18af10282 0x57c3ca87810f22 0x3ac1fd83ff07ea)) (q (w 0x139423a841b0aee 0x1742075c17f091a 0x29ba0afc27101a6 0xe8e1c181b58c22) (w 0x3ac3b387650ebe 0x3b4164802f02be 0x3ae24684e508ea 0x57e3dd8a830f69))))) (q (q (q (q (w 0x15cc3b38a830ec9 0x3c40a0415f82be 0x9340b0896f029a 0x16d44138143016a) (w 0x57c6c340f184e2 0x1f424680f10c8e 0x5fc20d80ed01d6 0x3b407582710be6)) (q (w 0x33b410640eb891a 0x12e430b40ed84e2 0xfe075803f0df6 0x9c424681c707c5) (w 0x2572078c0eb007e 0x2de20afcafb1766 0x342ea8ce70bee 0x2c5407f80550282))) (q (q (w 0x20542fe81e1037a 0x27344b7822b034a 0xfc13880f111e2 0x15bc3cd403f81d6) (w 0x297c663880281e3 0x30cc22581bd0362 0xfc24880eb007e 0x111463a403f81d6)) (q (w 0xfdc3ca40eb82de 0xfdc3af417f8dea 0xfdc384420d8dd2 0x28c41e1441b8dc6) (w 0x112e1d48ca70c9a 0x329a00ec01d1a5d 0x71c3e5447588b2 0x12462778b4a891b)))) (q (q (q (w 0x2822272c59d1871 0x29464c45d189de 0x17f627986068be7 0x57a0eec59d03b9) (w 0x11cc24d415f8016 0x141615f85048937 0x32c2303c4270539 0x57c07e461189e2)) (q (w 0xe6e17a839a82bf 0x112e1d4844b1715 0x1a1c3cf87e305f9 0xbf60e387c7140a) (w 0x195a30bc03f1a4d 0x12e43b04627822a 0xfc30b87a70ae2 0x194e18087648ca3))) (q (q (w 0x200a282c505029d 0x7340a0819501fe 0x13f434d85b5104e 0x1e845f287e3099a) (w 0x9c46198ba303c2 0x194415c803f0a0a 0x194624c86f08a0b 0x1e7c282814d18b6)) (q (w 0x141601f878f140a 0x141432bc5730ec1 0x1b3a282c03f0f46 0x197e36e865d8ae6) (w 0x1e7a33bc5730dd1 0x2d9c3784683940a 0x28ca346c78f18b6 0x215c343870b020a)))))))) (q (q (q (q (q (q (q (w 0xc043b0868d029a 0x263434187a10972 0x141401f82c90f1e 0x18b41cf83da8a0b) (w 0x1f242b6868907de 0x140419283590926 0x1a4403a8073177e 0x190446185c3110a)) (q (w 0x1a1c1808a6f0c8e 0x71c36a87c70d06 0x1e3c3ce878304e6 0x33dc3d085770f46) (w 0xd6601f85050c2e 0x5342b984bd0ec1 0x14143d1861706b2 0x28144fc4359807e))) (q (q (w 0x26da1cfc273042a 0xe7c23544bd817a 0x14141ac81c70f4e 0x3b422d439f807e) (w 0x14141398359073e 0xd664348a6e81db 0x185a1cfc2b716b5 0xb0c4f5445b8a9a)) (q (w 0x116e076861708b6 0x29ba282c1b11965 0xfc5904683870e 0x3b417185050d1b) (w 0x36f43c0445b88b6 0x116c15a868c8a0b 0x1e8410082fc88b7 0x3b401f82e30f1e)))) (q (q (q (w 0x116c46a845b0586 0x1a4c40540ed81da 0x84c00642fd985a 0x1d7c1fa876088b7) (w 0x1a3e63081888d1b 0x1a4e37a84bd0e21 0x11bc34cc4f10989 0x1e5434987668d3f)) (q (w 0x1e9c1fa879a8d27 0x1aae52b86b08d43 0x1f12356c56f0f7d 0x185c0c446af8ade) (w 0x1ecc0f586d88c2f 0x318425c86168d7f 0x62401f87608d93 0x1b263648c610ae2))) (q (q (w 0x31840c4803f0f4d 0x11dc3d346c98d92 0xb040fa82de88ef 0x1c661d484308dff) (w 0x12e436482b91c19 0x1cbe69087608973 0x12e625c8189007e 0xea402d80d30595)) (q (w 0x12e40c486c901da 0x50c05a844a80b7 0x14dc2ae86b1104e 0x1e843d287e30c32) (w 0xfc02d825104e2 0x12e42cf818901da 0x16e36482c30d92 0x1ed4076c5730ec9))))) (q (q (q (q (w 0x12e62b987668597 0x1ef43ca83f50f41 0x1ce62b9876a8d93 0x359c346473d8f82) (w 0x1e36397873d07ea 0x16a346c68d0ed5 0x29b202dc98d18c2 0x281402d47c78586)) (q (w 0x1f2e1098cd080b7 0x1fee1d483470251 0x1932409c1130911 0x85c06a85330796) (w 0x22d2410c3ad1516 0x57c006482f81aa 0x24cc21d8d0882bf 0x29e2e680b5014e))) (q (q (w 0x17e4418c86315ad 0x91c0b081d1107f 0x45c1508195014e 0x57c0c482130b9a) (w 0xef42b040a798b6 0x199431287f11072 0x173430a84650cda 0x3f405382510312)) (q (w 0x28ea053cc5b00b6 0x351c006815f868e 0x84c08b8b46848f 0x3f40538247077b) (w 0x91e0c08968814f 0x29c2cf84f105aa 0x72424b8ad6814f 0x316c053805b0036)))) (q (q (q (w 0x6bc5e08b14814f 0x224216ac119068e 0x3224bc21301aa 0x29c24b82d585aa) (w 0x20846f4461598c2 0x4a230ac0a70c2a 0x342258347016a 0x3f458b83a91042)) (q (w 0x283a053c615014e 0xb54094c0cb0302 0x21da16acc61014e 0x37a2225c57b0af2) (w 0xb542cf84f10252 0xb5607e8129814e 0x21da30ac3a91715 0x1d9417e857f0afa))) (q (q (w 0x6a17ec5710896 0x16c069835186a2 0x16c1a8444b8eda 0xbf43b6844b0c2a) (w 0x16c0c481ed03d2 0x318409480a705aa 0x6a0f6c1290392 0x7b41f783f515de)) (q (w 0x16c053812905aa 0x4a602a8cce814f 0x50a0f6c2bd0539 0x7a41c188430fb6) (w 0xbf6266859885ab 0x32ba1a8c8310c45 0xa8c485444b8232 0x1856150829b032a)))))) (q (q (q (q (q (w 0x57e4e8800b02bd 0x29a410c45b0535 0xaf441048319672 0x20c622580a71062) (w 0x2d437584030bd5 0x2d40c4805b05aa 0xe7421d89dc85ab 0xd1c421c439086a)) (q (w 0xb54069801b07ea 0xb56418805b016a 0x12540f483831665 0x1c140828af09097) (w 0x10d421d845108c2 0x15cc3bd484f868e 0xfd400d8d0310af 0x277a427c75b109e))) (q (q (w 0x12541a384350876 0x21da435c18903d2 0x21de21d845111c2 0x10d4446c33d16d1) (w 0x1ed244cc1e910ee 0x6c1f483a90ae6 0x1d9444c83ef07ea 0x16c16a884f10d6)) (q (w 0xb564188189014e 0x6c37580d31169 0x213e1f783f50806 0x15cc21c83af0ef5) (w 0x1d6c4278b69067a 0xb54418805b001a 0x21ae4258188909f 0xfd400d882f0019)))) (q (q (q (w 0x21ae02d886b07de 0xfbc1fa8a8b0035 0x1ed41d7843310ee 0x21ac3b2800d0ae6) (w 0xb5441880a700b6 0xb560c4884f03d2 0x1baa427c3831365 0xfd4201801b15de)) (q (w 0x15cc3bd884f07de 0x6a435c75b01fe 0x22661f783f507d2 0x624418884b10d5) (w 0xb4245ac2d500b6 0x22d447088bd9ae6 0x21ac08981e901fe 0xb5402d81891062))) (q (q (w 0x34c3fd84fe916b 0xea42e748c7816a 0x6c46383e907d6 0x22d41f783f50806) (w 0x2d922e7c05b1062 0x212c0068877111a 0x32425c18903d2 0x212c53e88990156)) (q (w 0x20c416a886b0b9e 0x119a16ac05b014e 0x11842e7c6631116 0x6c364839d0876) (w 0xd1c4a58439086a 0x1d9c02d85730f76 0x212e16a87b31062 0x11841be843f15e9))))) (q (q (q (q (w 0x1e1c39288bd08ca 0x1f6c33182a70f56 0x192c5c5486b8282 0x99c43586c9118e) (w 0x198c1678d3713c6 0xa9c0a087db0c36 0x212c07f81130e22 0x1d9c02d87790312)) (q (w 0x6a425c83105aa 0x1ae406583011a06 0xa9c39d8b510dea 0xcf421d84510e22) (w 0x1eec1d784390866 0x1d9c02d87790ae6 0x206c43e40cb801a 0x14cc3888537054e))) (q (q (w 0x22642b987bb021e 0x32c05480a30156 0x1de4053884b001a 0x1ecc418876700b6) (w 0x6b44e040a785aa 0x29a0d6c4f10197 0x84c15040a798c2 0x114421942d58356)) (q (w 0x1f6618087d89037 0x2caa418c4510e29 0x13c45a7484b842e 0x7a436f874110d7) (w 0xe0c43881e103e2 0x10d421d84510e2a 0x1dac2b883470f8a 0x18520afc77d02be)))) (q (q (q (w 0x84c16a874103d2 0x16c3be815f001a 0x2362438c0a70f7a 0x10ec19e89f7118a) (w 0x1cf41d784330872 0x1e640af800d10e2 0x16c05387b70f7a 0x7a4630874082bf)) (q (w 0x27dc336862505a2 0x2cf41518afb0876 0x21c4244873c90e3 0x125e16a84968913) (w 0x35424b8d030e79 0x1ef40af8489001a 0x57e02d80a70efa 0x191461b44898896))) (q (q (w 0x120a24bc1e914de 0x11a40b081e10552 0x13c466781df03b6 0xc0452084970e82) (w 0x1ca411887990706 0x1fea154c7b70f5e 0xbcc4a880b501a6 0xaa41d489290862)) (q (w 0x14c0898715054e 0x1df43de8055009a 0x1f6416742a980b6 0x92c127825102c2) (w 0x1edc02d877d0f32 0x1c5423482a71716 0x28c055810f0a6a 0x1f14154800d0152))))))) (q (q (q (q (q (q (w 0x12243b5873d0ae2 0x16c053877d02be 0x320afc98d014f 0x145c67542a785aa) (w 0x12260d98cea8553 0x35e224bcb3f1041 0x15c432945178b1e 0x1114382458f98fe)) (q (w 0x10ec21846538efe 0x2ac29a473d873a 0xf2442440ab8152 0x1f6606a8d028e83) (w 0x1fee0d284df1629 0x2e32438c1a90541 0x7a443c487781aa 0xeac499488d9072))) (q (q (w 0x14dc151887c9133 0x6ec04348b58b2e 0x2e743ff40878102 0x231e19383e4918b) (w 0x2c5207ac0b301e9 0x16143a348d38366 0x9c01183ea91ab 0x23a61318b7e91c3)) (q (w 0x35b2479c0150b3d 0xd8c33848ff870a 0x24061ae83050ce3 0x2102489c0bb1a11) (w 0x220c09f49218616 0x24ce26a8c3c9263 0xb3247bc0d711ed 0x219434742cd83d2)))) (q (q (q (w 0x1ace4cc86b29277 0x251a4a0c66d0cc6 0x20f43bc49478296 0x1bd412d8752907b) (w 0x444086800c92b3 0x7841518bda821b 0xf143a04111859e 0x1d4c4fb874c878b)) (q (w 0x1ecc0b587528e83 0x25c654f85f892bf 0x50a480c4e91201 0xe1c2fd48839106) (w 0x260e3bc86d1091a 0xb4a4c2c0bb1105 0x18bc34441118222 0x2612317c15b0f92))) (q (q (w 0x14c659468982d6 0x1f7468c47c9966e 0x262e1518860930f 0x77a162c2c5128d) (w 0x84c122800d0046 0x267e0f088ea928f 0x30ea4d2c16b0265 0x221c1f049ab89b2)) (q (w 0x270618083e0935b 0x273e3c98bd10ea1 0x27763a58cff0f25 0x277e1fe84010c65) (w 0x9440f085fd0311 0x27a61688d19059e 0xddc1bc837f0681 0x17940b980010606))))) (q (q (q (q (w 0x21a42d685a50c7a 0x239c2ea8185044e 0x2f45af88eb10c2 0x7dc644417383d2) (w 0x54403f45e589e6 0x27b61c7807493d7 0x12a24f7c8cf17b1 0x116443b49f9974a)) (q (w 0x2826278893490ef 0x50a507c4ed16c5 0x234481409b8136 0x440c7408d877e) (w 0x1d40a080910086 0x46113814300e6 0x11c00b81851209 0x5040e781cd0122))) (q (q (w 0x89c41385b50286 0xefe27589a2831f 0x24400b80470b55 0x50c0a081cf039a) (w 0x2dba00bc7db1002 0x6f41df490389c6 0x19cc5c549058c7e 0x64424d46738012)) (q (w 0xb4c0c782d08937 0xc640e7418f8c4a 0x18942da84188633 0x2c420280808833) (w 0xd9458a40e581ca 0x268e0058c8486cb 0x1f6c3f8861b0d29 0xd0c20346958ba6)))) (q (q (q (w 0x288e4c687ba9437 0x165a1a8c3511071 0xbe426d88d391a6 0x227c22c8431074a) (w 0x57407f84349463 0x133419e8b15032a 0x50414685749467 0x16d44138017039a)) (q (w 0x28cc280869b0d22 0x1a461ba87270f12 0xbf234dc383146d 0x23d416889f30546) (w 0x119433686670c4a 0x84217ec38303d2 0x34322a1c5430c06 0x732301c5d310da))) (q (q (w 0x25244bf4a3383d6 0x7cc3ed861b0cc6 0xbc37b8b5f017a 0x1e243d6873f002a) (w 0x1c4a4a4c7a30e4e 0x203c51ac9d51a76 0x1e8c37b8c63017a 0x6ac51a4a378356)) (q (w 0x2b2251ac57701fa 0x24e40068551079e 0x9d42b5883311e2 0x1e5c1f783f50f82) (w 0x11bc065455188b2 0x20cc4788b93001a 0x26743bd4a3b8b3a 0x1c4c51d825104e2)))))) (q (q (q (q (q (w 0x203c31280b51a76 0x28dc2a88a350cda 0x3f422c81ab0f2e 0x9d45f145518aee) (w 0x1dec0f08860946b 0xa7440185fd0546 0x2d4065811908de 0x20cc4788a3b001a)) (q (w 0x23c60d5859d146a 0x25fc221843f0c61 0x1bdc05e880f03e6 0x17843cb871311e2) (w 0x1e243d68459112e 0x6ac14085510f86 0x10862108dd28aa3 0x15443d145e1961e))) (q (q (w 0x1a640bb846e8aa3 0x16740d084dd03ae 0xed244bc55101fa 0x167426e83050372) (w 0x154407e8897076b 0x225e1098cb48aa3 0x9140eb8a9d03bd 0x4a2478c4f10352)) (q (w 0x5d422d412988de 0xdd251ac24d0496 0x228c1ef481f903e 0x28ee0178772946f) (w 0x280a086c10d0619 0x512186c59d02f6 0x2e0c47c4a03935a 0x29460108082948f)))) (q (q (q (w 0x11ba507c1a1141d 0xb5c46a4a539aca 0x295662f856691ab 0x2ddc19e80ff0c85) (w 0x2a341bc4a598862 0x1754442886907c2 0x298e4d380c90ba6 0x1f7a534c0ff0d71)) (q (w 0x19bc38547df89aa 0x2f82536c7730ec2 0x16c253ec4ed03f2 0xc9c24545b183d2) (w 0x2f41ee43279416 0x1674256448b87f2 0x21ce0d088729417 0x26421afc59d06bd))) (q (q (w 0x189441382cf0fde 0x268411f856c8fdf 0x37524c8c59d0946 0x75a544c59d0342) (w 0x1e3a283c507090e 0x644928735007e 0x222545c1150036 0x502546c795040a)) (q (w 0x13e423247ed8fda 0x186c331856105a6 0x13e62e987db0fe2 0x2a565458c1d0031) (w 0x3254ec25110c9 0x18409880af167a 0x51c54580190576 0x4c60308130953f))))) (q (q (q (q (w 0x51c54580190576 0x10ec6848794955b 0x2ab4030813701ca 0x6415d878f016a) (w 0x1dc2072c1471516 0x80407d8795153a 0x1fc21d87d3080a 0x2c403081370102)) (q (w 0xcc0728131028e 0x6415d878f153e 0x51c54a8a8b0e6a 0xaec0a3813080ff) (w 0xe0c54640818032 0x10143ca40e586f6 0x63c0f081e90112 0x1cd407284630cda))) (q (q (w 0x1c843c8803300ce 0x13c14e40338f02 0x16843b88033001a 0x2bc03081370876) (w 0x1fc54580810162 0x640a3878f0576 0x186c06e88608067 0x3d203fc1430fb6)) (q (w 0x2f6a040c2f5065e 0x2be0ce82b503ea 0x15b2058c0150829 0x379453e40dd84f2) (w 0x4c60e08abe81cb 0x2b2c1af85471895 0x281427781a50a76 0x22fa09bc01908da)))) (q (q (q (w 0x674538832f837a 0x4dc2798b5d19c6 0x20e2098c0190262 0xe5a09bc1e90fce) (w 0x54377435f88da 0x1adc1048b0b072f 0x1d2c502835f08da 0xe5a1afc0190262)) (q (w 0x1e643a5835f04c6 0x22fa098ca050262 0x4c41afc1ab1846 0x36040eb41318032) (w 0x10b45ae439783b6 0x642ce81b9060a 0x167400c81ab072e 0x2c0445547e78262))) (q (q (w 0x5040818d609517 0x1d2c3c0872113ba 0xcc38485a5151b 0x94c2fc86ef114a) (w 0x22340e7825b04b2 0x1c843c8877103d2 0x1cd43a5816b08f2 0x1e6c222891284b3)) (q (w 0x33e44ee81e11866 0x52c0a687090dde 0x6412c8cad0f1e 0x96639a874b08f2) (w 0x17ec0c983250061 0x17e42e0838f13da 0x16e43c781eb039e 0x73c2fc88a5151a))))))))) (q (q (q (q (q (q (q (q (w 0x277405d80c502d6 0x1cd412c86d303d6 0x420c9c74b08f2 0x1dc444688c11ad2) (w 0x33e40c98709139a 0x1c843c8801913ba 0x22942e084790f02 0x1b4c0f581cf0bf2)) (q (w 0x1cd43a5816b04b2 0x1e4c098831a8023 0x6c458d41938022 0x64c3cd8c330572) (w 0x443c980190262 0x33e412d88e68327 0x87a12cc74b0dde 0x28143c9431b815a))) (q (q (w 0x5412c40118022 0x64c3b881e90022 0xe3c23140118e6a 0x25d40c389ec8327) (w 0x2ec6b085b90f1e 0x34a4519888d008e 0x1d2c3c087210282 0x186c40087db03d2)) (q (w 0x188c43186210b7e 0x1cd400882511072 0x18f470b41878da6 0x73406280471952) (w 0x1e0439088e70282 0x230c40087db03d2 0x218c31088f50c36 0x1c243c788390c46)))) (q (q (q (w 0x1cd400882510e96 0x1f6c09781870066 0x1cd4023c8390c36 0xf2062c01104a2) (w 0x35a42fd412f829a 0x1e64369849503d6 0x220a0c3c277025e 0x5ac0c381cd99f2)) (q (w 0x1cd43a581310f26 0x3143b8801104a2 0x1dc415c8ad90032 0x2c6a062c019018a) (w 0x61e0d881bd1826 0x17ea0e6c1cd0e95 0x1e3c36981eb071e 0x16bc14c4259829a))) (q (q (w 0xb8c0f081cf0bea 0x96639a849504b2 0x9643c981311635 0x1e6400c82510e96) (w 0x640d2801104ee 0x1e4c098821c84b3 0x1d2c12c816b0263 0x4c212cc0c50e6a)) (q (w 0x1cd43a5816b018a 0x4c667c823a818b 0x94412c80c50399 0x183c09840c58022) (w 0x31415a80188263 0x3140238770818b 0x4639a801104a2 0x11e0d584f10221))))) (q (q (q (q (w 0x1d0a062c7e718c1 0x356a088c69914a6 0x31400841cd8926 0x318400c85e1043a) (w 0x6ac67540118022 0x6360c68a78818b 0x1dc444d87f51339 0x300400c42598aaa)) (q (w 0x78424987f6864b 0xc922d7c50f0a12 0x1bf2192c019034a 0x8722dccd55165a) (w 0x34e41674325864a 0x5435d89948bc3 0x29f41018ced04fa 0x33dc00c82b909c6))) (q (q (w 0x2023f3c0110f2a 0x2472040c33302a6 0x1014369878f10ce 0x165c2d7843b06f6) (w 0x1cd43cc889b09d2 0x29f460985370a92 0x1d2c15e84e3099e 0x6419280110f2a)) (q (w 0x18023f3c7e70ee2 0x24c108815b0c6a 0x5ac11b823b08fe 0x265c5688a108c03) (w 0x18223fac4a108da 0x5ac23f84690366 0x1f5c24987f50f26 0x1dc43cd899d0c36)))) (q (q (q (w 0x1bba3fac2bb0e12 0x1dc43fa825b11e6 0x1e543f383250e96 0x1fd60e380190022) (w 0x25342ae853f0c01 0x1fd229fc7f110da 0x1e3a3fac019056a 0x226c2b583ef13aa)) (q (w 0xe5a3fbc7e70f36 0x6ac008879503f2 0x219e00c87f50312 0x219c638846d1511) (w 0x13a43fa8189064a 0x1c223fac0110f2a 0x1e6415a82bb04b2 0x1e6c008801911a2))) (q (q (w 0x1fd429b84930fce 0x154c17a84aa90cf 0x219c23c87f50fce 0x23e41ad83a08957) (w 0x12942a382f90372 0xc9400887950956 0x443ca84e90fea 0x1fd6140853e8957)) (q (w 0x174c0e88a011059 0x1e4c0b587f50bea 0x29f439a80150d76 0x1e6c19285150e96) (w 0x124c00887950fce 0x9f412880190956 0x1fd63cc84ab05be 0x1894019891d0da5)))))) (q (q (q (q (q (w 0x157412c86b10e12 0x124c3f3879b0e96 0x65c3c940338ee2 0x65e28a861f0a7e) (w 0xb3c2bd86ab0ab9 0x1f9c3cd8cf910be 0x226c3b887990926 0xb3c0d2819684b3)) (q (w 0x1d2c12c80330af6 0x1f9c3cd83250502 0x124c00c80110f2a 0xce44d87710f32) (w 0x65e0c484ed17c1 0x443ca87f50066 0xb4a12cc4ab0032 0x1a042ff862516aa))) (q (q (w 0x8dc04986010422 0x2fea049c16b0476 0x694304861b08d2 0x56a29fc2af059e) (w 0x186c23f82d3051e 0x24c305887b102e 0xa0439087910a7e 0xd0c655409382d6)) (q (w 0x5438486710a7f 0x642b587f71602 0x218c008879509d2 0x14ec234847f0cfe) (w 0x1bbc164816b038e 0x2344049825104b6 0x1f9c3cd849304b2 0x443ca83250a2a)))) (q (q (q (w 0x712049c0190e96 0x69426c83a106ce 0x716274854705f2 0x1a0412882770261) (w 0x11a43b8847f05be 0xc940e2853b0126 0x129425584930032 0x23443a5816b0f2a)) (q (w 0x1e540cb801104b2 0x24e25580190022 0x5ac23487e108fd 0x7e439a81b10c12) (w 0x784249874b11a2 0x4c600887950126 0x443ca82030065 0x622019c1310126))) (q (q (w 0x1e54049803303f2 0x7e43ca40338022 0x11b467840938022 0x80c3ca41318f26) (w 0x4c43ca41978022 0x24c01983250022 0x3fc2d981408263 0x7840b581b1053e)) (q (w 0x71415188c0838b 0x640b5877103c2 0x1cd43a58131032e 0x27d43c740198126) (w 0x8dc3cc82510ada 0x17e44368863108e 0x23040e785810bea 0x4c40b580190412))))) (q (q (q (q (w 0x24c39a81970ee2 0x1f9c3cd874b03c2 0x13a454740198066 0x6401980110f2a) (w 0xfc41f986328023 0x1d5c48f87508033 0xedc28c80948067 0xb8a049c64f07b6)) (q (w 0x40433141318362 0x30fc219419788ca 0x4a400641c58862 0x125c0bb8b6d1966) (w 0x4a615e81ab02ea 0xa4c12582511b99 0x1de409487bf01fe 0x4a615d8711056a))) (q (q (w 0x6cc094896b0d3d 0x125a094c1770382 0x351a12cc12902ea 0xa640ba82590152) (w 0x75a094c129033a 0xb2627882598372 0x125a192c1a90252 0x1c27881df009a)) (q (w 0xc9609481a9064a 0x16c1b3c59d015d 0x28d21d0c1291426 0x20dc0a04325864a) (w 0x784169861b0fb6 0x4a412881d704b2 0x6ac1d08779064a 0xb2414c412989e2)))) (q (q (q (w 0x4a41218241033a 0x13450442438492 0xa841218175001a 0x1de2121c129112e) (w 0x75c0f081f510c2 0xa8c121824509e2 0x251a121c129016a 0xb2612281df009a)) (q (w 0x90c14c829d09e2 0x32094c1ab0252 0x3182121c0d501ae 0x13c40ed43258bc6) (w 0x1dac12e875a8743 0x72e0f481ca876f 0x7d40ce82b51a61 0x1e8a0cec59d193e))) (q (q (w 0x3464311886313ee 0xa1c48543f38876 0x7a427d449782ba 0x50414289868957) (w 0x14022aec1e9092e 0xd6c56a45b3903e 0x180621d89128beb 0x2482327c03701f1)) (q (w 0x63c336467185e6 0x239a34fc1e913ee 0x1cd612d86d38176 0x1a423a5c33d1949) (w 0x1e24393818f0c8e 0x96c58546918f5a 0x3e403b80f68f23 0x3de0ca815c80ef))))))) (q (q (q (q (q (q (w 0x1f8630a829901fe 0x3fc15189870281 0x18560f486150fc2 0x1a923f0c5371009) (w 0x4fa352c51b0a42 0x21e447d47e7901a 0x26b44d347f583ce 0x18a423e47f78192)) (q (w 0x205c1bb838106fa 0x224370462990d2 0x22da40fc1e103ce 0x22e2416c189007e) (w 0x17f602885fd037a 0x12a417a833501dd 0x904077c21519be 0x211e0fc8bec906f))) (q (q (w 0x91412085fd106e 0x13c460a45fd8352 0x320c122882a906f 0x1e3a42fc24108b6) (w 0x337a328c79f0ca2 0x85419a8c111a2a 0x9042ce802b048a 0x128c68a486788b6)) (q (w 0x219c2b5856d199a 0xbd4120859d042a 0x1e5c631849890cf 0x1b9243cc7b50dee) (w 0x26f432882f907de 0x12643ca48978f4e 0xfbc17e86f50f66 0x227c17c86e50a96)))) (q (q (q (w 0x31fc34d42fd937a 0xbf43df82db0f36 0xbf62ce8897005e 0x1bec2a5cc7f16cd) (w 0x225e3d382db0f36 0x15bc44b87df05f9 0x219c42f88790312 0x116c06b846f019e)) (q (w 0x227c58742fd842a 0x1cac0b986fa8fbf 0x15bc4a441738f62 0x8c42e6821d02e6) (w 0x6243ef8d27005e 0xbf423c8c11093e 0x91410a885f10ce 0x116c01580d7019e))) (q (q (w 0x167c27780ee805f 0xbc4c6802f0482 0x8761fb86c482e7 0x10d449c84b10b21) (w 0x12fc21c42fd8866 0x1c42c683b1053a 0x331a17ec2fd1986 0x1652258c0710b12)) (q (w 0xa5c2588597065a 0x167c0b982fd0526 0x33c1208213042a 0xbe22d802f01ae) (w 0x18220b9c35b06c9 0xbf62dc846f0346 0x1bf2196c4eb1771 0x2c54237834512e6))))) (q (q (q (q (w 0x8540d78ceb09aa 0x36a1a2c241005e 0xbf21b2c4071602 0xbc1208215068a) (w 0x5fe0bf87a085fb 0x62401782450649 0x17f446e80ee848b 0xbc0d482fd0482)) (q (w 0x9141498b3881df 0x3be0c480ef005e 0xb420d4c8ad005d 0x1dfa122c7791166) (w 0x331217ec7bf03d2 0x2eac2b5836506ba 0x116406d4325800e 0xc940038afb002a))) (q (q (w 0x3bc0e381a90522 0x8541098241005e 0x50c4678378805f 0x6a65e4877281df) (w 0x9066f886870f41 0x3812148c0ff1391 0x68e0d181191b56 0xc960ce82150c2d)) (q (w 0x138410a827317c5 0x676192819d002a 0x2c9a192c1ab0d31 0x2c5a0cec19d056a) (w 0x9443f043458b3a 0x9c41a28c5b18ce 0x164c2cb843b18ce 0xd9620e852e86bb)))) (q (q (q (w 0xd7626e82c306b9 0x209c3cc84bd1061 0x6743b584610cda 0x316c1ae843b0df2) (w 0xb0c26e8597068a 0x17121aecc6704e2 0x1a2258c35d033a 0x167442944e1909a)) (q (w 0x232a2c8c1f50b1b 0xcf43df87b91916 0x16e62b888f90f36 0x1d9c2e2c3010d35) (w 0x16e43b2875f0d1a 0x167416f81c111da 0x11640fa819d06ba 0x33ec18089d28b73))) (q (q (w 0x1ada2e6c7650ebe 0x15cc241855108d2 0x118433187d70602 0x17f45af86f28bfb) (w 0x17f6230866d104e 0x17f2304c59d1911 0x5842dc823f04e2 0x12c40fa83f50c12)) (q (w 0xd7422c8bd706ba 0x7740b085b88bfb 0x17f434685cd04e2 0x214c0ce845903ea) (w 0x10da0eec1f50b3a 0x14419d84df1422 0xe6401d89a3109a 0x2f7a01dc59d00d2)))))) (q (q (q (q (q (w 0xcee5b48693119e 0xe0c1b88b670de9 0x23e416f82511012 0x14cc29b833b067a) (w 0x11740068217075e 0x105c01d85a100ca 0x129c237843b079a 0x75c0ba8315192a)) (q (w 0x11640fa859d0342 0xd7425881dd0b22 0x704270403b833a 0x9c417282df029a) (w 0x6840eb81750076 0xb7a01dc1f50b3a 0xdc60fa82711512 0x32c0eb817500d1))) (q (q (w 0xec0fa859d0342 0x132c19e833a8197 0x116401d83f506e2 0xd7425881dd08ba) (w 0x5dc64a85a1033a 0x7d42ce81a103ae 0x77641486808077 0x77447283010bb1)) (q (w 0x1c2c3cf87a1020a 0x325401d87610f4a 0x6840eb816102ee 0x16840fa819d0b3a) (w 0x16740d081db0196 0x1ec523403b83ea 0x7042ce8aa90a1e 0x11745ec8bde80f7)))) (q (q (q (w 0x118c1c1817e8197 0xcf40a680cb08c2 0x213422c88f900d2 0x198c2ea886900f6) (w 0x139417286ff0fb6 0x24d41398c670382 0x2b040d981d702ee 0x1ee01d81f50b3a)) (q (w 0x32e3b68d8b0e2d 0x116467d814d09c1 0x7d417285710286 0x167449a80cb0382) (w 0x2b042728c670dfe 0x1ec0fa819d04e6 0x319c54b403b8076 0xec3b0827300f7))) (q (q (w 0x1ec3b0433b833a 0x2a5a03dc03b033a 0xd14629435d8586 0xd162e987f10ac2) (w 0x1e9a1b8cd8b0ec1 0xdc438585711b6e 0x1e943b087e3068a 0x1ec128827110a6)) (q (w 0xec0fa859d0f42 0x322201dc33b033a 0xec0fa859d1902 0xee01d84d90676) (w 0x1ee3b285710f71 0x1492138c3f513a9 0x2b042ea830510d2 0x53c34382c10286))))) (q (q (q (q (w 0x1e84139859d12de 0x1bc422c878f017a 0xb7a19dc03b002a 0x9cc19d820106ba) (w 0x2a5a19dc19d0ec2 0x6743b0833b19da 0xec0c4803f04e6 0x165c20f8a448677)) (q (w 0x15c43d382c309ba 0x1d8462d86510e5e 0xcec01f801508b2 0x6760ce803b0312) (w 0xdda1a2c46d0155 0xc7424d435d870e 0xc445d78c02863b 0xf7a1b8c17709e6))) (q (q (w 0xf361fb8399817e 0x25a220bc02f0499 0x3222ec02d0056 0x255c375449b8be6) (w 0x1fc430d82cf0efa 0x193a253c5d30fb6 0x336a258c2751602 0x5e44d044cb852a)) (q (w 0x105c12444e189e6 0x13964458660882f 0x23da292c30114c5 0x27aa2c8c2f9080e) (w 0xe9417c8921006a 0x5022d0c8e1138a 0x36a0f8c1f112fa 0x276206dc3af0752)))) (q (q (q (w 0x251446045b9817a 0x334c00a45cd8312 0xafe15f8aaa8bb3 0x1c622f9c459105d) (w 0x13bc5fb45fd88b2 0x185e22c88988c13 0x21da327c44d126d 0x13a468d46518012)) (q (w 0x126e3e4849a8d27 0xc9237ec4e91355 0xbd41e246ff9846 0x636239818c878b) (w 0x61a14bc2970591 0x13ac28341878372 0x7c61c381f08593 0xe82283c89f14b1))) (q (q (w 0x15540af43a18356 0x19ce06a86728e33 0x11d2258c0cf0961 0xc043fb475f881e) (w 0xf0404785428fbf 0x24540708239044a 0x17241fc80bf04c6 0x222c35386590c1e)) (q (w 0x8961fa8804811f 0x21c21e0c3f90b71 0x4ac05945438232 0x16e64f781428257) (w 0x16523f0c0c91381 0x98c40247e3857a 0x20be0ce898c9053 0x313402dc19d00b5)))))))) (q (q (q (q (q (q (w 0x179c6338220833b 0x2b022f3c05b04e6 0x3182426c05b0586 0xcec502403b8076) (w 0x297a19dc05b0bce 0x200c65981bd198e 0x213419d82b90362 0x16c5b98d1e8677)) (q (w 0xcec0c4803f0f4e 0x20b619d882c8bcf 0x23ac0f0819d08d5 0x584416824b016a) (w 0x62401f87a70bce 0xec19d805b04e6 0x163c23e403b905e 0xfdc4e3403f8fae))) (q (q (w 0x6765f381da80b7 0x9ce374826d0ed5 0x14d219dc1a1072d 0x1a21d6c3ad0432) (w 0x1d12235c0090016 0x9743de43b7876e 0x201a2f3c7530ef2 0x18743bc480784da)) (q (w 0x1dcc3bb877d0dd6 0x20be1e58552905b 0x1a1e1ba8bd90d0d 0x1db2426c1f710d5) (w 0xac646f87030562 0x2392429c25d10fd 0x1d4233dc3770cf6 0x15cc3aa485f8192)))) (q (q (q (w 0x198c56b48678e8a 0xd0c2268b0490d7 0x21de06485ea90e3 0x28c243cc3ef0e5e) (w 0x2266203840b0686 0xbdc34981a10161 0x22644c689730d3a 0x12ac0c442f781fa)) (q (w 0xec3bd87690aa2 0x28140cb82ca8d3b 0x1d5439783830d3a 0xbdc6c387bb10f2) (w 0xbde1f780fd1132 0xe0c5028a6f0595 0x234a34ec6631186 0x3f41a184db089a))) (q (q (w 0xfbc34e8ad690f3 0x1d9c43c84071b0e 0x3f443c872f12e6 0x3f234ec2f70ae6) (w 0x33ec2f548999b6e 0x3f44b98b010ece 0x116417b857307de 0x1674438869d0e5e)) (q (w 0xb6217bc0fd0d3a 0xdec1c2865f1572 0x17ac3ed866308ca 0x13fc1fb80bd16be) (w 0x11646c380fd002a 0xb143bd469d8e5e 0x4143128d1d0e26 0xb164ed866d050e))))) (q (q (q (q (w 0x2ae43dd838315ae 0x26c42f848718ae6 0x119244dc72f0b7a 0x226c438837b058a) (w 0x3f42b9855110ce 0x361c05e869d0e5e 0x287c39742c588b2 0x1d9c55c865e90e3)) (q (w 0xdec32fc383070a 0x3f405e82c510e2 0xb1639784591b0e 0x197e397865f01f9) (w 0x9d4088c4dd0221 0x21c41bd865e9137 0x16f455c87ba8cbf 0x6140b845bd8706))) (q (q (w 0x16a4335823d0bd2 0x41c18083030c1e 0x26a433681090516 0x1e24064846513b6) (w 0x16f2083c5730e4e 0x197c2b9810706f6 0x13fc44d88670192 0x21e417b80fd058a)) (q (w 0x71c39784591b0e 0x44407e41078d3a 0x1d9a088c87905ee 0x5c652b864717b2) (w 0x266c0b8828b1261 0x75c49f833d02c2 0x2a1c1da8b050aca 0x219c064811104a2)))) (q (q (q (w 0x41c1fb84ff1136 0x11646c3859d10f2 0x3f417b869d0e5e 0x2c52083c69d0342) (w 0x3f434e81a109ba 0xf72083c107083e 0x13743a141118a42 0x13fa0c2c87901fa)) (q (w 0x219c22f827507ee 0x232c461816b0cc6 0x108c1f28d8711b2 0x15ac58a843b067a) (w 0x41c17b8855150e 0xb161c180fd09ba 0x6fc2d085cd1305 0x3415181b90586))) (q (q (w 0x317c21183ab0b2e 0x219c0b588cb0022 0x2c5419e83470442 0x1cbc24982d91132) (w 0x30240c484dd0596 0x219a110c46f01fa 0x90c181c4ff1226 0x69c16c89f9150a)) (q (w 0x361c5158a6e88bf 0x6cc2cb843b08be 0x62416285650442 0xb2c60484dd0706) (w 0x614251832b08de 0xbdc07e84930e5e 0x61616c810710f2 0x1d6a110c0bf1431)))))) (q (q (q (q (q (w 0x238c1f942c590ca 0x15cc162432b8ef6 0x1cbc21d88990656 0xec5838302858b) (w 0xbdc2b68251058a 0x1cbc21d818505b2 0x6cc2cb81a10312 0x2812181c0fd09ba)) (q (w 0xb140e2432b820e 0x62416c81071132 0x241d8846f1812 0x1d0c17a832b062a) (w 0xec643c80fd09ba 0x10ec39783830441 0xb0c583859709fe 0xb6417b8d870762))) (q (q (w 0x219c07e84dd030a 0x2f2c305422185f6 0xeac1f480b50476 0xbec110830b001a) (w 0x21e43a1810705ee 0xc0c58a8347067a 0x30240c4816b09ba 0xb2c43380fd08de)) (q (w 0x34406e42218656 0xeac2cb800d0586 0xec61f583e50846 0xfce19e88d90e5d) (w 0x13fc13b88390ef5 0x8dc2c380bf0a3e 0x1894307894d0476 0x361c1f986470c82)))) (q (q (q (w 0x6240b582210762 0xcac23782cb1812 0xb6408382f710ce 0xc0c58a8347030a) (w 0x88612880fd09ba 0xb32195c8570eb5 0x3f416285970546 0x23dc00642c58656)) (q (w 0xb2c1f98d870be6 0xb1430d88c3140a 0x88401d8c610312 0x1d0c16c810705ee) (w 0xc0c58a834710f2 0x15b412880fd09ba 0x15b2083c18505ee 0x1894169818584a2))) (q (q (w 0x165c21d84630cda 0xdec0f0872f0372 0x1d0c2528bbb1552 0x33dc27484d50656) (w 0x3f417b8879020e 0x8865a68758820f 0xb1627482f513f5 0x41c2a3890105f1)) (q (w 0x6c01d80108597 0xb362c581068037 0x11843b084bd0e15 0x186c31187db10c6) (w 0xb66205801b07de 0x1de450285c50eed 0x94416c82cf14da 0xb66205801b07de))))) (q (q (q (q (w 0xb643758ae70de1 0xfbc20982c70586 0xa8c44f898d0876 0x1bc216cc2cd04a2) (w 0xbde37a86eb1276 0x11f427e837f0c5d 0x62418081e90b62 0x25fc3d0879f18c2)) (q (w 0x188c3eb88f510c6 0x1454167861b0c42 0x41c46684930aee 0x1ddc1fb85c48607) (w 0xbdc18187790ee6 0x944151898d0876 0x6c16682c30946 0xb64466889f1a0a))) (q (q (w 0x19e423e42f7820e 0x24bc2348bf513ee 0x10ec3bc87730eee 0xc0e08388cd0926) (w 0x1e1c3d984470c51 0x118c1f883830f56 0x2a443cf437f88c2 0x188c3eb886306fe)) (q (w 0xc0c167861b0c42 0x2334249843b0a2a 0x41c49784690036 0x263468282f704ea) (w 0x233425182510546 0x41c44f82d90586 0xcd445542c3859a 0x41c44f82c319de)))) (q (q (w 0x1bec2b8820c8587 0x25fc2308241028e 0xf7a166c01b08c6 0xb66331888b017a) (w 0x163c21d83f712fe 0x41c2518d050036 0xb0c59082c30cb6 0x63c03a86d085ef)) (w 0x1234231866d0b86 0x758482 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14647012050793696149510),(8,14362787926),(10,14966702233),(11,15238852613418789494818),(12,123314123386405015691821122),(13,14362820694),(14,14026924169),(23,1121499123834839191),(25,931005871429744064899861381174),(29,1581239),(30,106115422748817),(31,1022614643262699829323285413975),(34,139104395854000),(35,1441254696840339512),(43,133605092581515),(44,20267261987),(45,3579060207452665987097),(53,11678122127),(54,139103389196475),(56,9187577548526832779416),(58,39880734452748335346598212333381894152),(59,65288783350142316842197135),(60,828762947153240211),(61,138553901662310),(62,139104463233217),(63,1000285777286424603647468126230),(64,517519692027976959992907579536),(66,76473745668169972097417368),(67,936836693155233928),(70,16617236399593237087901235419493253126),(71,849264348114804446113095409689),(73,15054083459546891345990),(74,103375628089503363965288518),(77,26391433527318),(78,65289816507427531120648328),(83,74962256289212361784475745),(85,133605830647955),(87,130854837248175),(88,8228225255655572308142),(92,123615100178949695544115210),(96,193528878342224),(98,1139543212044017839),(101,1288168044376588412),(109,1094490718129545350),(110,9187523502581048852632),(114,1121528813870080175),(116,828762948696744074),(117,9297861653862831333457),(118,126456320385126),(119,4966629398),(120,138552827338838),(121,66800826302568819349110920),(122,534854175943384603354314457224),(123,94011465785370),(126,16913416378),(128,227056064061520),(131,16712089786),(133,163425615864559321056148537350),(134,1094478076094685318),(136,12618090908758831423510),(146,9298163430225458724976),(147,8228090131172130234502),(148,1080966727188471920),(149,954851642091675794),(151,106115422691473),(152,106115489947808),(153,2029367053930761338902),(154,138550948528144),(155,508942495779250218),(156,788210208870621318),(157,8486186877131357364311),(158,396364600662245398),(173,23757471843),(174,26391433527322),(175,9150621010532305518689),(180,1062946280492335165),(183,1134986279256858705),(184,8855274878242556166166),(185,133054934393002),(191,1080981568514555993),(194,136904768684089),(195,1139547607473242289),(196,1425454),(198,33853797224871843798065186),(199,130869909619371662828232738),(201,1585329197751697425),(203,463924093839401040),(204,1139547611231649980),(205,163831125205002),(206,1071980967873560718),(207,8965941876972687024262),(209,14966808715),(212,864776898751496253),(214,15168037003),(218,544992186270933072),(225,8744747586220979339412),(226,8191345276106266869906),(228,138554572750960),(229,11142342363015744405542),(230,1657452763560812561),(238,2940954),(246,139100771664026),(248,508966135883055121),(249,53332153016342),(261,1099011914909302966),(262,7896044216647773003834),(264,11289920815357093109778),(270,5608458770086332391440),(272,138550948839478),(274,4464634536726975143992),(276,16980074635),(277,106115422945456),(279,130857723052207),(281,8928926761944420720733),(282,544999332492279834),(288,16107307089),(289,118209782145162),(290,96723363809152957745594416),(291,73450729886136376067539078),(300,1071960626908446886),(311,13208337187767973240879),(312,12987070844371909402653),(313,9150422813657874776121),(321,113643491624268673533354039),(327,107295856132375647535620130),(328,102815746203675),(331,71937986173611153112129687),(338,139104395690160),(339,6899906538516784431238),(340,1139547061408899298),(341,7084252354570109820987),(344,1135009371148263485),(345,9150404801458388541468),(351,139100771729565),(353,1139547609822372026),(354,136905372541073),(356,72846377854976078946623658),(357,9187582063122046320826),(358,7140032174808633041987331695583324),(362,842273747377537171),(363,1116992773347090489),(364,1589819052812451865),(365,9298122867041077305433),(375,436899746758737942),(376,105565599457344),(379,75264229453669641578037400),(382,9298239982621621100591),(386,15973564593),(387,12027736550504451858438),(390,8523413698177427456135),(392,8781690634858845749382),(393,8486502191235264069775),(396,11142657661719575658543),(397,133055068422323),(398,36271648864106050285371426),(401,4464621029226292314160),(402,129757540212911),(403,8781695141208057888977),(405,133053793386560),(406,1121528813870399654),(407,133606166372522),(413,1071983167366627503),(416,181424519471114),(418,133606166192275),(424,4169401058205087760431),(425,134702188167317),(428,233653133828176),(430,183626025713681),(431,133606166454447),(434,1099011914909606109),(435,122608500039855),(437,1292595222442278960),(440,1040455773099319471),(441,3247018815225808371782),(452,1121523314298642585),(453,8855274904080005603375),(454,139104395952285),(456,138551350526011),(459,8781686107067412504746),(460,12617969311017995788313),(461,14295900304),(463,106115422830749),(464,102816149790862),(465,544997684231807063),(470,1094498968694907027),(474,16980369585),(475,9150449853955188408377),(477,93698687838172068329078806),(478,102816619552915),(479,1121528813870252208),(480,66526292623385),(481,133605831155925),(482,1035949974918717653),(486,12618009843414642122777),(497,8966153550553824026798),(514,132505379938449),(515,136903762043084),(516,119311441690777),(523,1121499123901980838),(524,15975704609032015052847),(525,7895909108658951888924),(528,139103188000955),(533,105565599539264),(547,1080990361923018823),(549,12550627462),(554,9150422813660022513722),(557,842273747645841542),(558,1094484123408851079),(563,1540287703315832914),(565,9866182799),(570,133605160050823),(571,1135043455740772441),(580,139104396001469),(581,1540297598853333017),(584,133606166577322),(587,292766414593712170),(588,56630755123225),(589,8965964399369407094918),(590,2434166482744992868098160277864488),(595,710652543034858720026270597176),(597,62126769528879),(598,9150666055327894225062),(599,4169450606599229489222),(600,75263159447916880306798727),(604,131953878524016),(606,1288077326143430681),(609,1288115265536188444),(613,8781501462231469383835),(615,139104597450940),(616,9298275991627162722397),(617,500916249596007452038377671161135122415682),(624,1040455772226838663),(626,15237537589268316872726),(635,1532061),(636,86744892178375571109584952),(637,35738087718959),(642,188030850195478),(643,1139532765609918544),(649,1085497268139327633),(651,9335137999663945719984),(654,93696068076206599713513494),(658,999920070468231223),(661,9298276039463033053394),(669,1121530463943147702),(670,1071967774539333786),(671,999920077314154653),(672,106115221397649),(673,102816284008587),(677,9298194909239536443417),(678,139104865894593),(680,1089993717652512882),(686,508942495980576794),(698,224308694499386),(705,508966138500882520),(706,1116998270905163831),(707,13208332681419566800943),(710,1040454121751445679),(711,1135033562417520711),(712,75263823593769874975285383),(717,1085497268072161425),(721,4464580488031405129753),(722,1747451634491129890),(723,282280554242613596177530372114),(724,14942159955973048975366),(725,15089733908562725388294),(726,1842027226665910306),(727,596759038729620380978912960568),(729,508966136890081328),(730,3547439),(731,1364693503376367672),(732,62128917135382),(733,3318025),(735,3481873),(736,3514641),(738,508963389251977303),(739,3449113),(740,3547417),(741,37783396411920546150154262),(743,1589827299216908370),(744,1094502268303753416),(747,14315123807345938333762),(748,8523400165938068603033),(749,1805998429646946338),(750,14499591248083033849922),(751,219910647988282),(752,1012731670813146649329471389730),(753,8228094636420488282251),(754,127005338419345),(755,9150666030035837517881),(757,62128917250070),(758,3186987),(760,19193585689),(761,118761685704851),(762,7564079388915934544008),(763,3481903),(765,4169432579003291918374),(766,133605428486346),(767,3186995),(768,995357646565859353),(769,1292580925569687590),(770,16175087803),(771,995407130697097386),(772,133606233923750),(774,29058850871),(775,3547447),(776,842269348726972551),(777,9150454358654328373400),(778,842270994436988975),(779,120960708993171),(780,16980541633),(782,4464621029226963206169),(786,3547457),(787,106115422896285),(789,3187015),(790,14647165200672710262850),(792,14942313105852063088706),(793,15052993570294320398402),(794,3285347),(796,3187019),(799,1121528814205984976),(801,5369315354),(802,3514703),(804,3187027),(805,1080982122230399088),(806,74961592138866218084008086),(807,1139547061408899277),(808,126458267099283),(809,9298023790046486437952),(811,12483190880),(813,138550948593688),(814,102264246001680),(816,12618099930801560543254),(820,122060556353741),(821,1396163716999209010),(823,1441187618846343197),(824,999917328266371207),(825,8486502191233452327059),(827,102264782872600),(828,2941281),(829,4464621029225822470182),(830,9335137990867450216649),(833,1504264404861640721),(835,183628106440778),(836,463901551636111385),(837,15089733922307694616582),(838,1117010367815032890),(839,1818670),(840,40213650112156814018516253871794683951),(841,16174915754),(842,86749762600709384699387960),(843,4169450593402942357552),(844,129757540114602),(845,62128917250118),(847,279804675603069025610187005986),(848,1135024762164027481),(849,98412129615927),(850,4464630027627306311705),(852,14228742344),(853,3088406),(854,138554572169328),(855,138555109081203),(857,15976740386917927280662),(858,133605831188693),(859,1135043461848514738),(860,4966629402),(861,16175128798),(862,3514711),(863,8855473062466562695215),(864,15090724729621026455581),(865,8523395679932774531207),(868,1117024663345430617),(869,8929066404872709161106),(873,292764765796040729),(882,9335174029561080512725),(894,16174940362),(895,15168135343),(908,8486502173637977514081),(922,35737819283481),(924,136351925076083),(925,1080966175620202523),(926,122059347435603),(928,1585399022444314678),(929,1139547610761756872),(933,102816082141259),(943,1121529912307687559),(966,1117025762857664601),(968,35737819299865),(995,139101174235281),(996,1094478076094898315),(997,968376736571383955),(998,1504264404458881094),(999,196819561537603),(1000,196819561537571),(1001,14832836817),(1002,9150233644884560453681),(1003,3383655),(1004,1094492919233200275),(1005,3383583),(1006,2629919),(1007,56630687973431),(1008,1540287703248683063),(1009,139104597278907),(1010,1117019161626460249),(1011,23689642006),(1012,1117024659184681049),(1013,2941215),(1014,35737886392346),(1015,130873119857255742324539417),(1016,3449209),(1017,596759038729620380977033912376),(1018,292764765259087889),(1019,47834259308599),(1020,1117012018828288152),(1021,133054665932987),(1022,133606233923782),(1023,133605160050886),(1024,3383599),(1025,1139516821147566234),(1026,4464634536726975152184),(1027,36574175471427284195876889),(1028,4464634536726706651192),(1029,13872496542763753201752),(1030,2892063),(1031,2891798),(1032,2343063),(1033,133605092466827),(1034,12953542810),(1035,3481959),(1036,3088695),(1037,1139532765609566362),(1038,119311240405195),(1039,5111682251538762150512594428239919),(1040,6936818045460759527558),(1041,1094475876802961555),(1042,183626025934918),(1043,3547423),(1044,36574286124867380446683161),(1045,102816082608270),(1046,74962256289195867029110840),(1047,138555110105305),(1048,1139547059998621724),(1049,828762948495417479),(1050,139104933011676),(1051,124258371461295),(1052,1441214007528063023),(1053,157783073046566),(1054,8855301932278463569979),(1055,166583595704408),(1056,8191322754810400415879),(1057,67102836166825372690341910),(1058,1094477525801844870),(1059,132502896591014),(1060,8486502191785355919560),(1061,133605830877331),(1062,11745239179),(1063,62128917250074),(1064,1085497268072161446),(1065,4464404832802530803734),(1066,16980541611),(1068,139104396050640),(1069,1139547611231568050),(1070,1139543212849643722),(1071,1035927976699158551),(1072,35738154827798),(1073,3514721),(1075,133053390700598),(1076,3481935),(1077,226506979418200),(1078,3449143),(1079,157786428899408),(1081,130853628944526),(1082,139102986444960),(1083,508960090113105975),(1084,16242024634),(1085,3383607),(1086,4464634531777360658488),(1087,2398346976349900914710),(1088,1544765462205054998),(1089,30790016876566),(1090,3449175),(1091,2810143),(1092,1292581477405999126),(1093,3383639),(1094,508942495779250214),(1095,1292563883072307222),(1096,8486326530506415587462),(1097,1292563332980850710),(1098,963870386218524806),(1099,1135033564297101436),(1100,16241868957),(1102,1040432131183337622),(1103,16980353224),(1104,1117010367546597430),(1105,2892119),(1107,1116998272918749241),(1108,71938023085116998112632966),(1111,106115422945458),(1112,1139516821147631770),(1114,626471715292707876371197075512),(1116,129755929600175),(1117,138555110080632),(1118,35738154827802),(1119,133606502359210),(1120,292766964349526054),(1121,3383631),(1122,8966158070098450612428),(1123,8191327264458147504329),(1124,9298280537558256320614),(1130,1116998272919207993),(1131,48384350666774),(1132,12322934004627232448586),(1133,1044962120432017583),(1134,1040432130981970062),(1136,999917878961627271),(1139,35737886392342),(1140,4827785482278861670450123669446678),(1141,26391433494550),(1142,9150670558927857172656),(1143,1035930179346415643),(1144,6899906540717217079435),(1145,15973335193),(1146,3481969),(1147,8191327264457543311495),(1148,15973564605),(1150,122056126128203),(1151,53332488175633),(1153,1139543212849496253),(1154,136905372786896),(1155,1693488165703065656),(1156,13872496542762679066649),(1157,292766964349526058),(1158,8194885791725961331987755015806998),(1159,122060555894859),(1160,1950157048700657686),(1161,508960090381279257),(1162,13872496542762075086873),(1163,13208332681418425950255),(1164,31435871654542306642878486),(1165,130857051480203),(1169,1508768004556062768),(1170,106114617417881),(1171,139104597450972),(1172,1139532765609935048),(1173,999917328333758611),(1174,1094477526137757862),(1175,1139547611231699126),(1176,252231818252861462),(1177,139104395796656),(1182,1085497268072218825),(1183,139104396050608),(1184,1589803107813351446),(1185,1657454966879428688),(1189,133605092835482),(1190,3449191),(1191,999917328870465671),(1192,8191349782456284315798),(1193,133606636576970),(1194,76171514204273961841959128),(1195,13872496542762007986201),(1196,8855256894083166642233),(1197,9187577558973267247304),(1198,122059885076619),(1199,8855473083357954695207),(1200,2250768520160596934678),(1201,136355885326525),(1202,7121163874714264961163),(1203,9150454358654328242328),(1204,1094477526070509718),(1205,1094477526070542490),(1206,106115422830746),(1208,166583595704412),(1209,139104395927756),(1211,508966138500882524),(1212,1094496769738989718),(1213,139103120760986),(1215,1585320401323089945),(1216,999917328870744214),(1218,30790016876569),(1220,123616834470152191827386402),(1221,103908211294230),(1222,1974494),(1223,122059885224090),(1224,616563963369134864528970277043),(1225,1094498968359362743),(1227,134156727935186),(1228,227053110976534),(1229,30790016974870),(1230,1441220604597829661),(1231,97309933486102),(1232,1071983720075436198),(1234,3800277004654618165270),(1235,19193847863),(1236,3579064714900986707990),(1239,710650429112027053534472577049),(1240,157786428866640),(1241,53332220182554),(1242,53332219740177),(1243,157234122432534),(1244,436896997308579865),(1245,118211661627592),(1246,139104194674893),(1247,4612122915974116999197),(1249,1139543212379734217),(1250,999917878962176135),(1251,436897547735875654),(1252,102815746965565),(1253,252231819058167830),(1255,8486466144289054720050),(1256,1094477526070411403),(1258,1585335794821431325),(1259,2809878),(1260,48384350765078),(1261,436897547735482390),(1263,123314123386405014953541657),(1264,396364600662482970),(1265,193522167455817),(1266,15906619595),(1267,1585335794821365789),(1268,11806956639300933394492),(1272,109413756493959),(1273,13577312604388260847663),(1275,193521630584924),(1277,1121528814340046993),(1278,157236001693722),(1279,13208413754460270772294),(1280,2343067),(1281,391858252255805462),(1282,1892574),(1283,98416425255046),(1285,9150666051479267958950),(1286,9150679567226287751366),(1287,16174669966),(1290,9335174031210750664882),(1291,1121496923670519958),(1293,136903762043083),(1294,175934276116540),(1295,53332220182550),(1296,9298276039463033012434),(1297,133055806062704),(1298,1139532765609959624),(1299,4464634540575601393744),(1300,14832697501),(1302,53332488618058),(1303,53332488568849),(1305,1360149213027319825),(1307,1589819052812451862),(1308,9150670557827942711496),(1309,1004408282301333551),(1310,139104530301141),(1311,121510599155912),(1312,436896997980028953),(1313,1139547611231625431),(1314,16309346506),(1316,15973761226),(1317,8781690634857973473415),(1318,4464634531777360658457),(1319,11806425149669825175577),(1320,62871485216815312027091079),(1322,75264635318068610969821394),(1325,62127373238289),(1326,1040432130444902538),(1327,1139540462862344379),(1328,8523395679382683443335),(1330,238048629981240),(1331,130857051963501),(1332,10402480198),(1333,12212194982943049449538),(1334,11806781000567619321912),(1335,183625354764368),(1336,8781442908838840983698),(1337,1139547061341700272),(1338,103674724075314193145274424),(1339,391843957598208026),(1341,463919145969467414),(1342,132503769145519),(1343,133603213631627),(1344,133605428494551),(1345,1504264404861722711),(1346,118207768879242),(1347,16980541660),(1348,124259780763823),(1349,9335174031208602861721),(1353,999917328870269063),(1356,931039717331005828323848421448),(1357,1121529913046376658),(1360,8892402627248079315142),(1361,1094507216106086601),(1362,1085473625686147217),(1363,1085498367919333575),(1364,1085498367919333552),(1367,111063225196698),(1369,133606502359242),(1370,1094478076094660755),(1371,1612380482799722566),(1372,139104395853969),(1373,1139543211641413819),(1377,1094477525197996179),(1378,1585333595798167632),(1379,1139543210836107409),(1382,1067477921022230682),(1383,8929061901822569136274),(1384,16175087821),(1387,193521630584920),(1391,1094496770006950035),(1392,139104395952245),(1393,19193634875),(1394,1974487),(1397,9335119975917305544858),(1400,2891802),(1401,765696608578928779),(1403,544983388030206007),(1404,8523395679932774801543),(1405,122060556165259),(1408,136903761952921),(1409,1121502421899804825),(1412,9335174031760506552529),(1414,1139540462862344349),(1415,16980345019),(1416,1139543761531543739),(1417,1892567),(1418,133056746307754),(1419,1949911),(1420,4612231005115496538168),(1421,1089974476467519658),(1422,1504258906900848657),(1424,16912957536),(1427,12617998514),(1428,133603280773303),(1432,157233853972505),(1434,53332488683542),(1435,1094478076094898330),(1437,116009685147786),(1443,102816284008602),(1448,4464548965583463874585),(1449,1441220608355999797),(1451,122105197422654854925770786),(1454,103366643802266),(1455,19193847833),(1456,133606166700245),(1458,122060556288147),(1459,48384350666777),(1460,62128917250122),(1461,1094498966815457414),(1464,226505905635416),(1466,8006855301971831169081),(1467,1139532765609918618),(1470,8191327264457341853834),(1471,4827785482278861670450123736801302),(1472,1117025214578606255),(1473,114912589840528),(1474,1040449725516693654),(1475,6899906535768877908119),(1476,8966135548799832473746),(1477,8486502191235264069766),(1479,133605831139506),(1480,8966135551548611543186),(1481,1040432681274695830),(1482,64684099083895969310842941),(1483,71939609680754869359984774),(1484,1360143716006101039),(1492,8191322754260644618390),(1494,1017935575335125146),(1496,1441218405574606903),(1498,1035927976296177703),(1499,9335146998065966678170),(1505,1071980968678867098),(1510,23018946630),(1511,463919145969926218),(1512,47832514355250),(1513,134156727894231),(1516,183626025934922),(1518,183625354764362),(1519,12323506031599903498314),(1520,1071960077957988527),(1521,139104865894587),(1524,96768768688294),(1525,824256600088977543),(1526,1085464278964977830),(1527,106394770402078996147478615),(1528,12550815898),(1529,1094505566838505638),(1530,1035945574924869696),(1532,96723363809133160428929071),(1536,1139543759182545066),(1537,130853629116558),(1538,1139547061341700271),(1539,139104194674875),(1540,16980394159),(1541,1071959527396688014),(1542,73450730043779953600913542),(1543,193520556769297),(1544,127558852591782),(1545,1139547611231781052),(1547,67103352950441142543122578),(1548,8781690634856295686279),(1552,103366643810479),(1554,16175087791),(1555,124259780747418),(1556,138554706690072),(1557,1121502422637977753),(1561,1139516821147680944),(1562,1121528814205984944),(1569,999920077649698973),(1570,133606166700233),(1571,13624295558),(1577,117657945710681),(1578,136349643120727),(1581,136353804386393),(1583,8597218688323234226386),(1584,1818799),(1585,1089954680358510679),(1588,102265051635847),(1590,9150449805020680085568),(1596,1080963972637270070),(1599,1135033558256771143),(1601,101167351849095),(1603,1044962119425318983),(1605,9298276032309361516649),(1607,9150675058121249792105),(1608,819740354534367366),(1609,132502963740838),(1610,136355616964783),(1613,1139547061408899260),(1616,1089950282312196177),(1618,111063225196653),(1620,15089733908563463725062),(1621,999920077112828061),(1623,102814740201606),(1625,1094478076094898346),(1627,842274297670353043),(1628,1094477526137757831),(1632,102815746203699),(1636,1139547061072363632),(1639,124258371362986),(1642,122056126210131),(1643,1022438075786420378),(1644,27717673030),(1653,139104396001450),(1657,1139516821147631786),(1658,1139544861982597307),(1660,117659959230487),(1661,963872585039691799),(1662,8486186851289478258711),(1663,463901001410535446),(1664,9150620988537844391975),(1665,133605092442262),(1666,133606300901577),(1667,133605092892873),(1668,62128917282838),(1670,1396163716999208998),(1672,1292580925502537766),(1673,139104529899703),(1676,1441214007528095791),(1685,122601989398551),(1686,309521583406453126157295878199),(1689,1099011913835569335),(1690,122408351372412926619615298),(1693,12550750365),(1696,123315045737123898500644930),(1700,1139544862049951931),(1701,19194372122),(1702,11843372707403870634032),(1703,1094496770007195795),(1710,1396207697397170198),(1711,16175055023),(1712,14351864157160289263626),(1720,206716307021912),(1722,21542428701),(1723,1292568831210217497),(1727,292766964819116057),(1730,1139547611097522352),(1732,1360143716006092842),(1733,19193618461),(1734,23690141751),(1735,1139547611231740086),(1736,25841342136342),(1737,4612077867332855586845),(1743,94011398602774),(1747,133603213631642),(1755,2072733),(1756,1585333595798208599),(1759,130855642677418),(1763,824242854582960266),(1765,307043587818360484003345612858),(1768,4169450602748791193647),(1769,16980074650),(1778,136905372786877),(1785,3837386676579334479910),(1788,9150404794861318774800),(1790,3800421136335905357871),(1799,4169450602750603173935),(1804,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c400683470991 0x3ec04480cf037a 0xc403a814700c2 0x5b442586750b76) (w 0x11a4238815b02ca 0x1f3c3e8847d0902 0xec06f83170a2a 0xb3440880fa8063)) (q (w 0x1a0433f882710c6 0x62422b8b210062 0xbcc4c6843b18c2 0xce419a849305ea) (w 0x6c198858f00f6 0x41c25182c31a0a 0x1d8c2d3403185ee 0x55c14680970446))) (q (q (w 0x7440a2823d07c2 0x16d4413860f0d7a 0x37cc340867f0316 0x3240b589190902) (w 0x1ec42b8876280eb 0x88403a868e812f 0x1ec00d858f0062 0x145424984a31a0a)) (q (w 0x1ea018c2c3020e 0x1d6234846d08fa 0x1ffa06fc3830ef1 0x1ff42c7801b0816) (w 0x6a0b2c10705f6 0x102c230865b05b2 0x2c842b683ef0826 0xb0c01881650876)))) (q (q (q (w 0x19b441380ca8063 0x28a42b881c913ee 0x2c844c680310876 0x340c00d40cb8586) (w 0x5044d380b501fe 0x41c01d82211a12 0x2c844fb866d104e 0x1d6c34f868e82db)) (q (w 0x1d7438e809702da 0x32c0e480979642 0x32e161898d0876 0xf241e7899712b5) (w 0x26340838457074e 0x7420b6c2c31452 0x6240b582370512 0x1dfc01d8c610442))) (q (q (w 0x18942da860f0cde 0x9442b889f70cda 0xd0c1b48ab300f6 0x1c5c59080cb02da) (w 0x72421d81071452 0x32e1618571131a 0x18941288ae3059d 0x5b64fb866d104e)) (q (w 0x9dc11089130cb5 0x7240b6877f0076 0x263421d8b210ae2 0xc616180cb0062) (w 0xbec2c787ff0035 0x72421d80968197 0xc61618031131a 0x50c06180c70215))))) (q (q (q (q (w 0x124231866d104e 0x25e47f8a2f070a 0x30c06380490215 0x230c0a0814306ea) (w 0x118c3368663104e 0x1b3c16287670706 0xbd422b811d012e 0x1c743ae8b2105e6)) (q (w 0x10ec01884590036 0x42e51b897e812f 0x2c417c8369045d 0x107c22c859d0792) (w 0x292208ec031012e 0x9d4125856b0a52 0x2d40648cfb0442 0x41c22c801b0b3a))) (q (q (w 0x1d433c89f682db 0xb2c24987671492 0x10ec083856b0ada 0x2c8404b841f0b3a) (w 0xe5a04bc11d0062 0x5413a81a1060a 0x83408542378b3a 0x8da085c01b0cb6)) (q (w 0x10ec04b810b12a6 0x2c8408384590b3a 0xc420f811d02da 0x25c4a9858e812f) (w 0x116400d859d083e 0x304a04bc1070062 0x1d9a085c4dd11f2 0x1674085411d8706)))) (q (q (q (w 0x41c04b803102db 0x5b204bc031083e 0x5b60838031083e 0x5bc1c182c50f7d) (w 0x15c432d84151482 0x265c2c78b21012e 0x41c22c801b083a 0x8361e4803102da)) (q (w 0x124c01fc03f16e1 0xfbc10682370ad2 0x107c22c801b0876 0x1ec1b284691642) (w 0xc420e8107132e 0xb6c01f420d82da 0x15ac2b382370926 0x265c234807b041a))) (q (q (w 0x116400d843b06ca 0x107404b8571020e 0x5b40188b21083e 0x28a425187fc807f) (w 0xf7c38b82fb0b1e 0x198c413888b136e 0xb6c05e84610cda 0x116400d843b0cb6)) (q (w 0x2c8404b8571020e 0xb2a04bc16d0062 0xdda106c03f094a 0xe0c03a867f0c8a) (w 0x124c10681c91492 0x254c2c782370ada 0x107c22c801b0b3a 0x41c0b680311642)))))) (q (q (q (q (q (w 0x171403d420d812e 0x158c16585d10392 0x25c106841307de 0x6c0b68b21007e) (w 0xc6083803108b2 0x198c445858f07b5 0x17c08d403f88ca 0xfc1bd836f00c6)) (q (w 0x137c0838a451642 0x10d4218839d16ca 0x6c1f783430062 0x36fa01fcb01081e) (w 0xfc2ce80b10342 0xd0c2088413081e 0x1d4568403f9602 0x2d9a02fc4930952))) (q (q (w 0x2d842c7865b07de 0x41c01f83d5082a 0x25e24c807a80c7 0xfc32d83ef0931) (w 0x41c0318c4500f6 0x18e1c18a40807f 0xfc00d8a1b0bf9 0x167a01fc031020e)) (q (w 0x5ac34740b18976 0xdc09580fa82db 0x16e02d865a806f 0x16a07dc33d06f1) (w 0xda02dcb21067a 0xde25880cf04ea 0xe0c09a82c50391 0x2c8402d812b870a)))) (q (q (q (w 0xc401f8a810036 0x128c0b2405b820e 0xfc540801b0b1e 0x16c0b2c1070062) (w 0x2e2417c800d006e 0x41c01f80b11536 0xc421983470686 0x196c4dc8b208163)) (q (w 0x32c07f8a810036 0x10cc05880ab08da 0x836083803f0062 0x2c410682751045) (w 0x5b4241420d820e 0x11a407d8641129a 0x2ac23680cb00f6 0x10cc058820d0442))) (q (q (w 0x2c60838031007e 0x190444280bd07c1 0xfc540801b01f6 0xbe40b2839d0062) (w 0xd0c08380b1074e 0x124c55b416d8cb6 0xe242b6824d00f6 0x882106c03f04ea)) (q (w 0xf8405a820d0192 0x3ec3208885129a 0xe9c17c816502da 0x2a0400d80b1073a) (w 0xd0c0838031007e 0x6c06480ee8163 0x59419e80311502 0x16a07dc03f020e))))) (q (q (q (q (w 0x15b407d822104ea 0x1a6202dc165007e 0x196c03a80150342 0x190452084cd129a) (w 0x7243e68383095e 0x59402d8493094a 0xc401f8a810036 0x2c4590833d020e)) (q (w 0x2f41fb83de80b7 0x9d433f865b0d7a 0x32c249821b08fa 0x15ac2b3809f00f6) (w 0xf4c234846d0a66 0x16c17c8a9b0a8e 0xd0c05884291642 0xc401f8a810036))) (q (q (w 0x17c17c405b820e 0x10dc40b849f074e 0xe0c07f86550392 0x2f452089b907be) (w 0x2a0400d83f700b6 0x2c840838031007e 0x18c0e4405f8cb6 0x6c590805f094a)) (q (w 0x41c018803f1502 0x15c438b405f8cb6 0x4ac52040638e06 0xc401f8a810036) (w 0x151c17c4075820e 0x13a4284856709ae 0x41c1bd83830392 0x17c03a8a41007e)))) (q (q (q (w 0xfc540801b1642 0x17e32d81070062 0x16c03aca450195 0x17e083803f00be) (w 0x16c083803f00e9 0x16c522810680eb 0x27e0648a0280f7 0xbcc01b80b18442)) (q (w 0x17c01f8a810036 0x10d407f8b6500ea 0x16c21883a7073a 0x2c201bc1070062) (w 0x12a42b680b184ea 0x2a0400d84e9006e 0x3fc03a805f007e 0x16c218839d086a))) (q (q (w 0x292403d81070062 0xfc2b5403780b6 0xc402d84310a4e 0xdc058c0b1020e) (w 0x41c01f8a810036 0x10d407f807500be 0xc402d8431073a 0xc402d8b65001a)) (q (w 0x88405a8a16806f 0x333c0c0809f1406 0x41c01f8a810036 0xe7407f807500be) (w 0x14c003807b0862 0x16c0188435006e 0xfc540801b0162 0x3fc03a805f020e))))))) (q (q (q (q (q (q (w 0xc421a8431073a 0x1e41cb403780b6 0x10dc0d0830514e2 0x11b411b856b0a4e) (w 0xdc2ce80151492 0x41c01f805b00be 0x41c01888350062 0xf6c180885e8063)) (q (w 0x173c56b403787ba 0x11941c08d40807f 0x13a4286405388c2 0x17e65c824680b7) (w 0xfbc1fa84750035 0x1e60f58dfc80eb 0xb4a03dc44713c1 0xb24262409f9a9a))) (q (q (w 0x2c62ce850b0a1e 0x32e38a8d8b0ed5 0x3ee00484591819 0xf72083c1310539) (w 0x4ae445887b0a3a 0x1fe69a858100fd 0x218c0c9811f00e5 0x268208fc38f0b82)) (q (w 0x11641848c4516fa 0x1d320b2c4ef08da 0xd642ea416d94ee 0x25ca0c0c143070a) (w 0x209c2f8420d8c9e 0x14e42af86b1046f 0x11941bd88590efe 0x158424980df0806)))) (q (q (q (w 0x8dc33686b108ca 0x23543a3877d0806 0x216406f42378dd6 0x23618f808c848f) (w 0x1de45fa84d50b35 0x27ea161cbd906f2 0x36e406f877d09d2 0xb0c461866308c6)) (q (w 0xb0e1ea8a2f0da2 0x66a162c4ef17e5 0x16942d385ed0006 0xfbc3ff87708597) (w 0x175443489b314de 0xea454942cd8282 0xcf437e42d988b2 0xb341bd80df17ba))) (q (q (w 0x1dc40a085d510d2 0x9c16282d90eee 0x2f3423342f7804a 0x18f400c83410607) (w 0x119c0188c6c8033 0xdf45378641110a 0x1d6c34581090032 0x1dd43fb874712d2)) (q (w 0x118200cc71f0ede 0x209c331814307ae 0x10ec1bc86471186 0xe7421c8433067a) (w 0x5430886d08613 0x1df437581810062 0xc5e1fa83f707ae 0x19c3688385032d))))) (q (q (q (q (w 0xc5c5b386eb002a 0xbdc07f80190612 0x1ddc3b88023001e 0x9c16282d917ea) (w 0x3200cc773004a 0x2d1a011c04d021e 0x1bc21582f7908a 0x206c3bf83098032)) (q (w 0x64011843900a2 0x57c4e88030862f 0x645fa87f70e8e 0x343b9847907aa) (w 0x8c18b839d075e 0xd2c53740238032 0x1ae42ea834110d2 0x16ac31e81051b16))) (q (q (w 0x41450180c3018e 0x30e382871f0ede 0x25ac18bc7f70e8d 0xe745fa80c30eb6) (w 0x10402780510872 0x106011847907aa 0x1dcc22482c3113d 0x10ec19e83090efe)) (q (w 0x341d784330872 0x1df2020c0190082 0xc421d87731b72 0x1f6c19e866316ca) (w 0x2fd43ad8d8b0d72 0x34382847907aa 0x3fc026800d022e 0x8e00c80230082)))) (q (q (q (w 0x7fc3ad80450721 0x1a41bd80df022e 0x134166800d00de 0x6418a877301fe) (w 0x1143bf404188f2 0x54368857103fe 0x1bac1bd838501be 0x1dcc08289b9059a)) (q (w 0x13e1ea847917ea 0x29bc249837b048d 0x56c4a6886908fa 0x1b0431a85d30baa) (w 0x1dbc3bf85750bbe 0xf5423c8bf50e3e 0x5403282f68187 0x25fc1c286eb0da2))) (q (q (w 0x1f6c434866314de 0x91e3b980190baa 0xb0e4d38da70e8d 0xb0c0618445048d) (w 0x1c14020804f0eb6 0x8c18a87730a2a 0x8e1ea84790032 0x643ad82bb0219)) (q (w 0x15c46db877e8083 0xe42011c0230082 0x74c3ad88bf09ba 0x14d4188806f0432) (w 0x11b448d800d075e 0xf54011877709de 0xd1468140238032 0x246c5c7800d014a)))))) (q (q (q (q (q (w 0x1dc400c84ef08da 0x28c18940418046 0x116400c804d001a 0x10401187710752) (w 0x1dcc20188048083 0xc429b877d11aa 0xbdc3ec86eb0a66 0x1bc0068a85140e)) (q (w 0x252c21980510876 0x11641d480411a06 0x6600c80230ee2 0x8e52484b70a79) (w 0x1062a28a8b00e1 0x13e5b08c4505f1 0xf6a037c1e7031d 0x2b143cf407187ea))) (q (q (w 0x5a2061c7930f6e 0x43616982cf03c2 0xf320b4cc531499 0xa7415841d385f6) (w 0x14ac4e241e78546 0xaee0bc84ac848f 0x14ca161c17b0959 0x2122166c21b12c6)) (q (w 0x4ec3cf42f7918e 0x1bc42d187a48277 0x2b943cb43098e9a 0x2052189c0c90623) (w 0x47c2fc43158152 0x47e0f58a3302ba 0x223a18fca050f69 0xcc605d8b3104c6)))) (q (q (q (w 0xc5601d8315043d 0x323c0f5816b0bf5 0x28143dd8ca10f6a 0x1b7401d875509d2) (w 0x1cfc09780150b3e 0xd660648796866b 0x1d540b5831311d5 0xb7c0f0831f0076)) (q (w 0x9dc39f8015056a 0x65414c4313866a 0xad418987bb023e 0x4bc38986dd0f46) (w 0xc5439f83351856 0x79411182ca823f 0x23ac6c8823d0476 0x174c43687ad0e4e))) (q (q (w 0x318c2f5412f8286 0x281422c87970f46 0x1bdc01d87550176 0x2ec097816b0f6a) (w 0x1bdc140803b0eaa 0x4be39f87bb023e 0x2d7a0f2cc630621 0x2b943368797104e)) (q (w 0x2aec3e1422388c2 0x794111843b088a 0x47c09786f70f46 0x47e18a86270e26) (w 0x47c07e80310a99 0x9b41a8873e823f 0x4be201811f0ef6 0x1f0c26a88b5124d))))) (q (q (q (q (w 0x1f0a0f2c43b1632 0x14dc151857b099e 0x1eec0f2880516a2 0x1bdc1368403025e) (w 0x1e5a097c11f0ef6 0x7962748b1716be 0x15fc111c5ad0ae9 0x346413482651c1e)) (q (w 0x7943dd82cb9072 0x11843368625104e 0x1dec39f87ad0e4e 0x7960188281023e) (w 0x1cfc3d687270595 0x1894511811f0ef6 0x1eea165c0310502 0xb2c336898d13ee))) (q (q (w 0x794631879708b2 0x79609787c10dee 0x7a421d85810d21 0xb2e39f811f0ef6) (w 0xb2c6e8857d0445 0x1eb4393826904ca 0x47c3bd80310502 0x1f0a111c3830e7e)) (q (w 0x1dec0f4809f161e 0x9a61c1873f023e 0x5843cb80bd11d5 0x944111841708b2) (w 0x1dec39f81e904d2 0x88e018843b023e 0xdec0b0899f077d 0xbec24f84651822)))) (q (q (q (w 0x1f6c5b387b50cc6 0xfdc05e8b5f0932 0x1eec2748b170f2e 0x1ed2111c73f0446) (w 0x5ac3e181e11b0a 0x220c0f9807f0e6a 0x1c9c22c879719f2 0x96c39f87ad0f12)) (q (w 0x1dec37b82230eaa 0x32ac119407f823e 0x30d449f84b50f86 0x5ac3da849f065a) (w 0x1b4a119c43b02c2 0x1cfc4c2823303c2 0x1f0408f877b04b6 0x88c3aa803100fe))) (q (q (w 0x1bdc09787c103ca 0xff42008dca80ff 0x27cc56b809f06aa 0x7a43d687890706) (w 0x218c39f811f0ef6 0x293c310862311ea 0x1d5412d807f0f76 0x79401882810446)) (q (w 0x1bdc39f812f0f82 0x1fe3d1811f0ef6 0x1a7c21d84450d21 0x1eb43c487270706) (w 0x7a403f80150f46 0x27e39f811f0ef6 0x191c21d890f17b1 0x226408a818f0d3e)))))))) (q (q (q (q (q (q (q (w 0x1e24393809f0e26 0x1fc00a87a30f5a 0x1cfc08f877b03d2 0x7840ca809a813f) (w 0xf7a08fc04519d6 0x1fa097c30107ea 0x27c3dd84e911e6 0xcf421d8a2c80ff)) (q (w 0x10c204fc4390866 0x1f6c19e86630182 0x27c07f81410c86 0x7964818c9a8183) (w 0x64419085590939 0x88e630807e8323 0xe62119c2630475 0x145c493426987f2))) (q (q (w 0xc4621385968597 0x23b460481b30591 0x13b449f8045054a 0x7e401884d500fe) (w 0x15c43e1828100fe 0xc4e13a824a8593 0x2b5a18ac2810061 0xd643aa431f8f1a)) (q (w 0xc8603f855108b2 0x1f6c3318031063d 0x1eec3d183d50282 0x1e5a164c7690592) (w 0x6ac164c2c908b2 0x2f643dd431f80fe 0x6e40e0833d0162 0x1bfc58d846f11f2)))) (q (q (q (w 0x1754434859d00fe 0x1fc2a88321027e 0xb26164831f0f46 0xd5c1a083f114d5) (w 0xdd423184650086 0x16fc434866300e6 0xe140a185d50fb6 0x1ce5ae80fc8087)) (q (w 0xcf405885b90f75 0x154419088f9072e 0x7040d981b90f46 0x1ca18fc07f0b3a) (w 0x1da408287131b6e 0x3fc2ce807f17c2 0x1f0a039c31f0592 0xa743b48571076a))) (q (q (w 0x3fc18f80730362 0x127c19340738592 0x1cc111407f920a 0x70e1e881c280e7) (w 0x88e0ba81770e31 0xd02164c2b91841 0x18e418383750002 0x134c2eb83770c56)) (q (w 0x118c4f183fb0886 0x230c47a886308ca 0xe0c30d86210c46 0x5dc0fc81d68003) (w 0x6e414c431f89e6 0xc86279817703ae 0x30441ba84931245 0xcf43688027070e))))) (q (q (q (q (w 0x6e418281f71152 0x13cc0eb81e11056 0x6ac18f877902ee 0x23c400640278076) (w 0x84c0138b931906 0x6ac19081771056 0x5dc18281d6804f 0x3446e805109e6)) (q (w 0x2c0fb8068863f 0x5dc46e81d7063e 0xcaa18fc1a109e6 0x227418f802b058a) (w 0xae01381770076 0x5dc0eb8c19033d 0x6c4197419f89e6 0xcac015846d033e))) (q (q (w 0x9e01d8731004e 0xbec015c2c500e5 0xb164978072833f 0x2a0218fcb8f00e5) (w 0x7d41644321809e 0xec0d28c008593 0x6c42a28612864f 0xcae15c803b10aa)) (q (w 0xec171818712cd 0x6f430941878572 0xae401d8a5f0332 0x89453b87568333) (w 0x164c104853702da 0x6f407f843b0532 0x21d4098825104ee 0x4417082e3020e)))) (q (q (q (w 0x8d2170c03b0572 0x2c9a0b6c16d07ea 0xae4008816d0412 0x1d320b6c03b04a2) (w 0x297c21d822517a2 0x200c45881b70412 0x944008816d01fe 0x14dc30c416d8076)) (q (w 0x1aec3de416d82da 0x34340ca8d011466 0x82443685f70532 0x50c4cd85d30baa) (w 0x5b43ab86df0192 0xae4008825104ee 0xb2401d8189002a 0x13220b6c2e1029a))) (q (q (w 0x297c2c986070a52 0x22bc61981b1037a 0x5b619382b902da 0x8040cc812d029d) (w 0xcac4b681871866 0x1862096c32702da 0x5b4096827d0a8a 0x1e82096c03b064e)) (q (w 0x1e7c3a686d500f2 0xeea03cc2410e6e 0x36442e9819510da 0xc220a7c16b0286) (w 0x2ed43cf87a1092a 0x17ac223416d8f4a 0xc041c289a8830f 0x34340c581ce8333)))))) (q (q (q (q (q (w 0x17dc2e9886d02c6 0x37f43db41638baa 0x14d4039418b8eae 0xe7423485230403) (w 0x9de42d8072846b 0x1ef41c38ca50d2d 0x7d40fc86df0efa 0x75c032805103c2)) (q (w 0x77e14e82a303be 0x60a164c8930285 0x13c40ef896b000e 0x19c3ea87bc8307) (w 0x7560f081d517da 0x6e45f480250741 0xa840c18845053a 0x77e0ba882a8307))) (q (q (w 0xe1c34b84cd0d31 0x1ef40ef80670dbe 0x5d43be884703aa 0x11bc151821f0076) (w 0x7565ae80090306 0x84c0c18c011175 0x11bc0d681d5001a 0x302a0c1cb470306)) (q (w 0x34444d341d589e2 0x1d5c18d8b850f32 0x5840128177140e 0x70402881d7117e) (w 0x60c27888f90372 0x6ac1508209053a 0xa4c53e405183aa 0x1d2c0f8418380a2)))) (q (q (q (w 0x1ef40fa877d14b6 0xa4c61080ff0306 0x3403386df00a2 0x60e028804d0152) (w 0x7840fa88bd0ef9 0x3fc278846b14e2 0x60c14c82a300a2 0x19c65741838356)) (q (w 0x136028804d0306 0x1ca028cac300e5 0x37c0cb40fb81f6 0x6422c8771141e) (w 0x9c3bb81890ee6 0x21cc0a941839476 0xbe419c8019013a 0x9d42b5856d0a8e))) (q (q (w 0xfd41fb877d0dd6 0x28ec0c4818307de 0x11643b987710b3a 0x1ddc1af803083bf) (w 0x1dc43a380c90302 0x21cc36841f188b2 0x7c62ce801903e2 0xfdc3be86eb002a)) (q (w 0x1dc40ef877307ea 0x784021421388b2 0x21cc4ed81db0da2 0x167450780df0342) (w 0x64021c7750ede 0xb8622c877103e6 0x11b4329837b023d 0x198c3bb846108ca))))) (q (q (q (q (w 0x1bac3ed87790932 0x62400a81430bd6 0x1d1c064821305c2 0x11643b8877303be) (w 0x135c5598776823f 0x17ac37587790932 0x11643b98771002a 0x641a181f30086)) (q (w 0x1dc40c187470192 0x10e22c8773023e 0x9d42b68a0f0951 0x641a181f112a6) (w 0x1bac00a82f30b3a 0xfbc1fa83f70efa 0x11643b887730086 0x5413c4043823e))) (q (q (w 0x6f42738be10082 0x167415e87e30b26 0x2c0a020c459025a 0x554099411f83f6) (w 0x1d92099c15702b2 0x324a0acc76713fe 0x21bc0a1418383f2 0x22fc03941df870a)) (q (w 0x84e1d4807283e3 0x1ca170c53100e5 0x14cc03942f38a5e 0xc6e23680728613) (w 0x1ca193c5150a9d 0x14a4039432b908a 0xcbe2968072865b 0x87a19ac52700e5)))) (q (q (q (w 0x1514039421f8a2a 0xd562a480728673 0x1ca1abc3a700e5 0x8540394359875e) (w 0xd7e2a38072842b 0x1ca10cc21900e5 0x252c0394217842e 0xdbe28a846e86cb)) (q (w 0x1ca1bfc99300e5 0x274403943879442 0xe3e4b480728713 0x1ca1c8caa300e5) (w 0x1ad403943998ffa 0xea651e8072874f 0x1ca1d7c51512a9 0x290c03943b18ffe))) (q (q (w 0xf2628a8b108777 0x1ca1e9c3e300e5 0xf0c03943d7941a 0xf8e56f80728787) (w 0x2b3a1f9cb9100e5 0x14ec03943f98a2a 0x104652280728807 0x1b2a209cbb700e5)) (q (w 0x2dac03944158a2a 0x107655a8072882f 0x1ca211c51517c5 0x174403944378d6e) (w 0x117e23a80728887 0x326a236cbd300e5 0x32e4039446f8a2a 0x11d6659807288e3))))))) (q (q (q (q (q (q (w 0x1ca241c92d00e5 0x2ca4039448d9826 0x127e6998072893b 0x1ca254cb8900e5) (w 0x341c039405780ae 0x12be6818072895b 0x1ca258c5151629 0x363c03944bb9a0a)) (q (w 0x12462488072899f 0x1ca269cd4f00e5 0x145458d44d7942a 0x82e105807289bf) (w 0x3f2273c99700e5 0x145403e40fd8a2a 0x13b6425807280fb 0x193a154c5150551))) (q (q (w 0x14543c644ff8a2a 0x145e28a87fa8a1b 0x1ca055c0ab00e5 0x1f2403945238bfa) (w 0x14a668980728a4f 0x1ca295c8c500e5 0x1824039452d92d6 0x14c659b80728a5f)) (q (w 0x1ca299cda700e5 0x14540b9449b8936 0x14d63af807282e7 0x1ca29cc5151851) (w 0x117403940db81b6 0x14ee28a8c0088bb 0x21e229eca9b00e5 0x20d403945458a2a)))) (q (q (q (w 0x42e08580728a8f 0x1ca2a4ca8100e5 0x1454433454d92a6 0x154628a88988a9f) (w 0x1ca03ac07500e5 0xeb403945599026 0x17e02f8072875b 0x1ca0b2c16500e5)) (q (w 0x13c0394345868a 0x6600c8072809f 0x792166c2cd00e5 0x29fc03941e58a2a) (w 0x15a64bc80728acb 0x832123c24700e5 0xb64039420d8a2a 0xc86190807285b3))) (q (q (w 0x1ca021c04300e5 0x37e436840418082 0x145641e876680e7 0x13f22bec8930289) (w 0x271a18ec501063a 0x11641e444fd8706 0x2d7c1fb89b08793 0x15244b983948a03)) (q (w 0xd6e29184ad06b6 0x1bfa1cac3430a45 0xadc083457f8636 0x12b428441078296) (w 0xe14039414b8976 0x1ce1fa8225144e 0x1cc3b988a70b5d 0x62a039c5090926))))) (q (q (q (q (w 0x1cc3d286df070a 0x13a455481e1127a 0x62e18d818a80e7 0x8942c281530139) (w 0x218c18d80c2813b 0x229c08686231bfa 0xccc0c5809d0ee6 0x44039837b0fa6)) (q (w 0x6242c985370296 0x6c40dc81bb04f6 0x784102820303f2 0xea411884e91552) (w 0x227c228843b09c6 0x24cc0d88cea80e7 0x29ca039c073113e 0x138c03985970372))) (q (q (w 0x1cc2cb81b303e2 0x2c2402d407389c6 0x11340dc8743094a 0x16e2a38339091a) (w 0x33aa039c4e300e6 0xe4c289409d86de 0xdbc30280308297 0xa4040415380e6)) (q (w 0x7e406e817d0012 0x18fc61a88510fa6 0x12940a5823102a6 0x1f422884e3113e) (w 0x6cc04e408180e6 0x138c04085971bca 0xdbc154408180e6 0x3760398081013b)))) (q (q (q (w 0x269c07c88d5094d 0x7463488950022 0x2c40ec8b7707ca 0xa8c03e823104f6) (w 0x83448182c7057a 0x6cc2628487090a 0xf1c1e885370a16 0xb2c55484ff05f2)) (q (w 0x6e406e84eb09c6 0x76039808108de 0x167c0a18015094d 0xb2c29b82a30192) (w 0x11bc0dc80dd09d6 0x1cc03e801d0102 0xf9200ec2310022 0x15cc1db40b188b2))) (q (q (w 0xf1c058801d0462 0x83424282cb05f2 0x13ac554850b098a 0xaf40dc81b301ba) (w 0x1f404084ff08de 0x2a8200ec4e300e6 0x1840444073954e 0x2841004061840a)) (q (w 0x1f61e883530166 0x202c234853708d9 0x14ac17d875113fe 0x29416640818762) (w 0x13341848cf50b26 0x125440585830a6e 0x10243a8803311aa 0x19f43a98081009e)))))) (q (q (q (q (q (w 0x1124226821312a2 0x1fc433187d7113e 0x1d5c21d84610cca 0x2061c181008067) (w 0xc7c05580a5095d 0x20a050c3f30113 0xe143a986cd040a 0x27942cb40838706)) (q (w 0x10cc18f82930a46 0x2ae10984590142 0x2ac3ac87e713a9 0x310c219870101fe) (w 0x84c22c83ed016a 0x2841d8874d07de 0x2c64ae800c8157 0x11644c7840708be))) (q (q (w 0x28418f82190426 0xfbc57884608167 0x3fc08c841708be 0x28410983870166) (w 0x352a06ec3a70876 0x11343368951104e 0xfbc3a680dd08c2 0x116408c841708be)) (q (w 0x37621d80a10426 0x116422f83ef0065 0xe9c05983870e9a 0x84c22c80b10426) (w 0xce050831f0432 0xce01980ff01b9 0x1d341b08083138d 0xfbc1e1881d05f2)))) (q (q (q (w 0xb6422f830b0042 0xcf408c82fb082e 0xcc29184330156 0xce10984590142) (w 0x198c4b989d50eb1 0x50c2f587db0ea6 0x310c38083ef016a 0xe543a6821308b2)) (q (w 0xbec35c408388be 0xcf404183ed0157 0x84c21980ff0a46 0x28e43a9408388b2) (w 0x101c4e3837b0706 0xc3c1a184b50e9a 0x11641f682fb0616 0x148c19e80330426))) (q (q (w 0x882059c45f07de 0xd0c56b875312e6 0x1d3422f83ef0a46 0x20c09f87db0cc6) (w 0x10cc07f80b3016a 0x1aa2041c4590426 0x15a418483290796 0x3405180a907da)) (q (w 0x148c21980550106 0x12ba041c21308b2 0x19b441384271022 0x10ec1f7874d08c2) (w 0x28041b240b38106 0x118433688270166 0x20c21d83ef0e9a 0x1d6442c87408167))))) (q (q (q (q (w 0x26dc3ed86630ae2 0x25742ac87450e02 0x20c21d80a3001a 0x317c2b480b508be) (w 0x2cc019831b05ee 0x3ba019c21308b2 0xcf41d880b505f6 0x11642b4803306ca)) (q (w 0xc445040338166 0xc043a6869b0107 0x13bc27487510ea6 0x20c0cb40b38022) (w 0x3761c180330022 0x3e63e6833d0821 0x230c331808315ad 0xcc06e875101f2))) (q (q (w 0x25444381408107 0x18cc2eb868b0c92 0x270c3ac4095818e 0x2541d9843d05f2) (w 0x278c232834f06f6 0x1d2438d874f1b72 0xc6c56880330022 0xea403982f8812b)) (q (w 0x1ce18d8ad109aa 0xe1c24982f50885 0x139c29b80730ab6 0x222c3f883db073a) (w 0x228404a86630cca 0x4418d807f0eae 0x135402d407f8066 0x1d1c27d872c80b7)))) (q (q (q (w 0x1b340f0820703fe 0x65c1bd8385008a 0x1d44110805b1142 0x1d14041875300fe) (w 0x1d3401980110166 0xb841ac821a80b7 0xe0c513853709ce 0x88426787570e9a)) (q (w 0x124c18d83d90ea6 0x4418087510732 0x1fe02d82fb0066 0x12a40048c25172d) (w 0x2b4425082f906ae 0x1d4418d839900fe 0x4402d82fb0602 0x88202dc0330166))) (q (q (w 0x44180875100e6 0x9a03fc0330166 0x87436a40839476 0xac4155877e812b) (w 0x37635087c48167 0x2ce05982b10eb5 0x1c06c814912c9 0x1ac57940f98076)) (q (w 0x7d402e81b10a82 0x3e4073814905ba 0xb0401d800701b2 0xc6c21b405d8226) (w 0x39e2038c1680d7 0xc2207cc0bf0465 0x23407141018a6e 0x2422046c34f01c2))))))))) (q (q (q (q (q (q (q (q (w 0x116463041138a6e 0x1e0406485048297 0x5f64b1830882a7 0x2ec40f082a30549) (w 0xc820c5c25d05a6 0x2b4423682f9079e 0x2f320d8c31b0722 0x1e2a0d9c2e905ce)) (q (w 0x19141bc41bb8062 0xb9c48b41d98cfe 0x13bc3c281d905da 0x3ba0ecc2e905ce) (w 0xba4173801519f2 0x7e40ec859e83f3 0x2c5a0fcc2310e66 0x76639981f903b2))) (q (q (w 0x1c617582e700e1 0x76622c8c6103b1 0xde4320888502a5 0x54e17381d905d2) (w 0x1bb43c580b50625 0x22141fb83f50a0a 0x1f341c1864106e6 0x1d2417582e905ce)) (q (w 0x1d2410a878102a6 0x6ea0ecc78302a6 0xb9c1c1837307ea 0x7643c182eb05d2) (w 0x29220ddc7870f02 0xc6c276800d068e 0x84c22c8a6109de 0x1c1a0ecc1530e92)))) (q (q (q (w 0x15942ac875d136e 0x11645c5800d016a 0x54c3a486510426 0x117c1f784fc83f3) (w 0x6ec3c182e905ce 0x7e40dd42038f0e 0x1e0c3e68647104e 0x80c173878705d2)) (q (w 0x29a20ddc1bb03b2 0xd920ecc2e905ce 0x1fca0ecc1d9068e 0x1bb41bd826d096a) (w 0x344e3878b048e 0xfbc20389730812 0x6c42a483430ca2 0x116417482e709d2))) (q (q (w 0x1dbc0dd81d90426 0x1e0c0a987490076 0x113c08d41b18a46 0x35c257838f12a2) (w 0x54c3a4800d129e 0x6c40ec821308b2 0x13b418d86508237 0x46e0a987490236)) (q (w 0x8ba0d8c98d0375 0x3ba0ecc59d09b2 0xb9c00a86ed017a 0x85c00641f985d2) (w 0x1bb413a83131066 0xf6c28283f7016a 0xb9c0ec83470366 0x1d240d881f905d6))))) (q (q (q (q (w 0x1e040dd878302a6 0x6cc03841b18236 0x1c63c1811b0f02 0x1c603881b10f15) (w 0x1c42b986ff0eb9 0x1e0208dc07106de 0x46c0d8c45903f2 0x6ce1de800c8237)) (q (w 0xba417380b501dd 0x10640f487868377 0xde4323898d03b3 0xba41738c610e66) (w 0x54c3a4803b0ede 0xde208dc1bb0236 0xb420ddc2e905ce 0x78431286b90522))) (q (q (w 0x6ac0dd81d70c8e 0x1dbc17482e702ee 0x1d7408d84ef0076 0x54c3a480710ae6) (w 0x191c05a81d880e3 0x6c41bc80ef0d76 0xb9c08d80710e66 0x1d2401d876f05d2)) (q (w 0x6b40d9407182a6 0x209432b40ef82ea 0xc04240867f0c8a 0x194439c801b092a) (w 0x5d4077800d0062 0x11e41b781ad02c2 0xfc28c8a268237 0x195c2868383092a)))) (q (q (q (w 0x52c00d80310e72 0xc0453482a682a7 0xe0c120878f00ce 0x133419e81e10b66) (w 0x20dc58b882b03ae 0x46c0a981ab064a 0xdbc27a84f1035a 0x534034411b88f2)) (q (w 0x7041a3817905c6 0x7c424881d703b6 0x540fa81a1072e 0x2e20a9c03b04fa) (w 0x143a05bc071016e 0x114c2cc40b9880a 0x1f7416741798796 0x4a43b341b1827e))) (q (q (w 0xb4414b89c88367 0x94430d8249049a 0x7840a087ed0fb6 0x71c01381ab03ae) (w 0xc920ddc4f102ee 0x13c40d581d7037a 0x46c0d940ef81de 0x1ae208dc0ed0ae6)) (q (w 0xcf40a5801b0602 0x3f4076811b10ba 0x3be278836f01de 0x213a0dec1770305) (w 0x6cc0a586570d1a 0x6ec01881bd0ae6 0x33423b40ef81de 0x6ee08b83ab170a)))))) (q (q (q (q (q (w 0xdda0ebc56f08ed 0x175431b8869060e 0x10041fe85f10bba 0x75c46487a70706) (w 0x11e43d883d50692 0x75e03885390ade 0x75c17c84a308ed 0x2cec3ac80d1091e)) (q (w 0xc3c57c86c3074a 0x1164006800f138a 0x75e2b783ef09de 0xd1c263802301f9) (w 0x3f40eb81af0232 0x244c3d3402389de 0xebc06686ad0a72 0x6ec5c2843b0eb2))) (q (q (w 0x45c30b83ab0be6 0xfbc2b780fd0046 0x1e9c30085388047 0x3f46cf84148377) (w 0x3340dd41d7816a 0x5ac35681d70c2e 0x3f41b786ff0312 0x15bc3ac80230f72)) (q (w 0xfbc22c83e88377 0x10ec4b881d083af 0x2eb421a81950f4e 0xfac18582f90686) (w 0xe9435683ef08b2 0x1bfc0c4816b03ae 0x8c3dc80fd06de 0xeac006856f0eb2)))) (q (q (q (w 0x29420ddc1bb03ae 0x1b841b683eb11c2 0x7840f584c902e6 0x17dc0e881cf032a) (w 0xfbc22c81410baa 0x8c3dc816b06de 0xc2c17c41738ade 0x5cc1f483eb074a)) (q (w 0x62435683ef08b2 0x3f4011836f0dfe 0x10bc05583e682e7 0xfbc22c8173067a) (w 0x61464540ab81fe 0x253423f88830926 0x5142be85d30a3e 0x45c00680ab016a))) (q (q (w 0x6240b581bb01fe 0xfbc07e86ad0dfe 0x1d6401187b906de 0x6ac20a40ab8ade) (w 0x2ae57280aa82e7 0x6bc0c2c1190829 0x2ae07e80ab0016 0xd1c14e81c10991)) (q (w 0xd0c28b41bb835e 0x23dc4e283a505f2 0xdbc22c81bb001a 0x2ac2f980fd0046) (w 0xbf43f641bb87de 0x27c417c825115a2 0x3bc1f583a50312 0x3406b88f7138a))))) (q (q (q (q (w 0x1dfc0dd80ff0232 0xdbc055803b0be6 0x3f422c83ef0046 0xc645fc40238ade) (w 0x263401d877f05fa 0x17543ed85f70c36 0x35c07781890282 0x45408b8119001a)) (q (w 0x15bc07e845901fe 0xa8401786ae8157 0x3429c81af04da 0xec3bf80d701a6) (w 0x9443e580ab0ade 0x263417e402f81fa 0x1dfc22c81e71182 0x9340d281610076))) (q (q (w 0x2ac2b78251005e 0x3f40d28d3b01fa 0xeac06a8b84805f 0x19c413f40d58ce6) (w 0xec1a1859105f2 0x6ee27b80fc81df 0x3f414e81c10961 0x75e07e81a5039f)) (q (w 0x242a0ecc1a501f9 0x5440cd8337103e 0xfb442085ef1376 0xbec1bd85a907d6) (w 0xde41ba80910206 0x1f6c46181410286 0x79c16781bf0c36 0xcf41a181d9053a)))) (q (q (q (w 0x15cc00780d703ae 0x1dfc07e872b08b2 0x1c5c01780ab0076 0xbe038856f0376) (w 0x73a0ddc0d50019 0xbc0dd81af068e 0x71c05580fd08b2 0x340ba8258805f)) (q (w 0xb545ae8aaf068e 0xbc0c484f10356 0x17c2017c0fd0156 0x263435640ab9aee) (w 0x8c22c87a716d2 0x24520ddc56f067a 0x73e2e9851b0fe2 0x6ec495802f0309))) (q (q (w 0x1e420c2c45901fa 0x137a055c0ab1982 0x14e4055877f056a 0x27141d282f90ce2) (w 0xbc3ac8185001a 0x3f40dd892b0ade 0x73c198418588b2 0x1abc20a80ff1662)) (q (w 0x61420484070a72 0x15bc01787590046 0x116407e81bb1256 0x3fc42787a6830b) (w 0x1a4c1b486ad086a 0x6ec258856f0046 0x36220c2c18508b2 0x2c5c27787b9107e))))))) (q (q (q (q (q (q (w 0x8c3d3898d0d5a 0x6240ca802f0eb2 0x3f42b784590356 0x5440434023830a) (w 0x12c2017c8410ff2 0x12c2043c4db0686 0x2ea4258415195d6 0x14ec26e824313e2)) (q (w 0x69408c802308b2 0x6ee25f859e830b 0x73e05a824d19f1 0xc6c297890705c1) (w 0x8e411d820902c2 0xf5a0ebc86d0fe2 0x158c20141d98d76 0xe64015817b03b2))) (q (q (w 0x1c361830f02ca 0xc2003c31b08b2 0xc140dc842d16ba 0x59600a859d0676) (w 0x804270832b0061 0xd0c214835f05f2 0xc6c2a68403035a 0x4ec3c9417b8b3a)) (q (w 0x7661da8b208277 0x167426a807311d9 0x30c19e854c83b7 0x1e8412086870d06) (w 0x2c8432b81d903b6 0x17543ed88690cc6 0x1b5401881050282 0x6c2ce87610e16)))) (q (q (q (w 0x6840ce40c388b2 0xc6c15d81ad00d2 0xfd44d940698b3a 0x32a0cec7b711de) (w 0x230c4138663158a 0x29bc0ce40cb8c8e 0x116400d80cb033b 0x30c00a80690482)) (q (w 0x1cec4da86da80d3 0x236c0e6802683b3 0xd744d382fb0a9e 0x209c47a81d90cba) (w 0x71c232866d0cce 0x6c120819d0a1a 0x5422c801b0196 0x9e03482410186))) (q (q (w 0x165c193839b1205 0x1674664892700e6 0x10ec268819d09ea 0x4141c288ff0196) (w 0x6c3b587150dbe 0x1a601380c308b2 0xbec03f81770055 0x1fc0de854e80ff)) (q (w 0x209c4d3819d06ee 0x119433188c30cda 0x30c013801507ea 0x1a622c801b00d2) (w 0x167432e80730269 0x1fc602813480ff 0x30c00a8069070a 0x33ea013c031004e))))) (q (q (q (q (w 0x1192034c1431b16 0x9b4536407f87ee 0x4044ab40c38ee6 0xcc41318209041e) (w 0xe74061803b0e9a 0x1f6c4ec86ab0c36 0x1c2c0a187a5020a 0xc462d807f0ec2)) (q (w 0x116400d8027017a 0x2c8432b80728187 0x1c2c0828a7b0f3e 0x90400d80bd0ec2) (w 0x316c2ce80c3070a 0x30e22c80270062 0x19b441380690985 0x1a622c80270036))) (q (q (w 0x1a40618c0f0de1 0x9c22c803118b6 0x4bc5708a9880d3 0xe041c1801b0dbe) (w 0x18c4342803113b6 0x118421d80eb087e 0xdf43f888850cc6 0x174c3ed82410702)) (q (w 0x41405e84bd13b6 0x1b1436786d70d8e 0x9c03486d5012a 0x1a603884590036) (w 0x124204ac14d023d 0xc2061ca05085a 0x11ac0ea40cb834a 0x109c25840eb82e6)))) (q (q (q (w 0x40658781a509ba 0x47e21d8db90f41 0x12e408c81af170d 0xc405387a082e7) (w 0x35c22c81730aca 0x1cec0d841738486 0x1ef42ac826d0a2a 0x6c20cec7790062)) (q (w 0xe24151825101fe 0x2d40ce85270906 0x1bd401d87790486 0x6bc0a840d381a6) (w 0x12e408c834715f6 0x28140b941518d5a 0x90c22c815101a6 0x2244109894e81a7))) (q (q (w 0x116410a8129071e 0x9320b9c0d31626 0xb41a1840904fe 0x26041f68b8b1252) (w 0xc40e4864b0ad2 0xec22c8b1302e6 0xcf435c417381a6 0x24a417d80ff033b)) (q (w 0x7364c083ed16ee 0x11640a880ef08b5 0x10d2077c1730972 0x7341d280ef0202) (w 0x116406986ad0972 0x102c13f40ef82e6 0xec44f88f70ce2 0x1ab4069824d01de)))))) (q (q (q (q (q (w 0x12e422c815108b6 0x6140f640ef82e6 0x116c077823f034a 0x12e422c81510d5a) (w 0x164401740ef82e6 0x74436d8195010e 0xe941f585b70fea 0x7c4a7802d004a)) (q (w 0x62422c803b0ef2 0x58435682bf0252 0x3bc1258251049e 0x7e06981730972) (w 0x7c006811701a9 0x5cc25c81510252 0xc3c015401f88b2 0x632003c0070052))) (q (q (w 0x1545e14025845a 0x6bc27784910636 0xae22389b88053 0x92c1288d750cdd) (w 0x2a4051803b0ef2 0x43c38881170ece 0xbe08b84b8805b 0x1e8202ac0a301f5)) (q (w 0x1e52043c0c9025e 0xc43de808701f6 0x3fc0a085d3110a 0x1d4c3d981170146) (w 0x12e41a2802f005a 0x20a43d0402d822e 0x10ec1f7840b0f7a 0x1e843f48804805f)))) (q (q (q (w 0x1ef4131843b0f7a 0xc2429b80310dea 0x10cc25780cd014a 0x722043c359005a) (w 0x2a61ac802d1036 0x1c444db880d1b71 0x10cc21d87a10152 0x1ef43b38359005a)) (q (w 0xc404387950192 0xc6c05340878ea6 0x240e482770f42 0xd64043821709da) (w 0x80426082a0810f 0x10e404380090656 0x21e005802d06b2 0x29e01680cb00a1))) (q (q (w 0x29c054c96319ad 0x804028841d0612 0xb400580090656 0x302400a40a786b2) (w 0x1d4c3de82630dea 0x19ac40c855e8197 0x85c19687530196 0x1b243de87950412)) (q (w 0x14dc04384590062 0x179a065c0a70392 0x1c440c486f5124a 0x26dc2c389150abe) (w 0x222c41388170d4e 0x32409786590caa 0x34e23487bd0462 0x94413680e90de9))))) (q (q (q (q (w 0x35601d87790016 0xa8c21d8acd0b2d 0x1de406a887d044a 0x1ecc06987530076) (w 0x14dc06582010636 0x1e843ca8359005a 0x1b243de81c90ece 0x21c22c80a70062)) (q (w 0x19ac2ab847c8197 0x196432a860f102e 0x1d4c06480d3025e 0x85c23487b3088e) (w 0xc2417984e70412 0xc43de86c90196 0x1e543d080a70ece 0x21e1ac808708b2))) (q (q (w 0x29e22c8bd10f29 0x5dc0fb846b1805 0x2e2a065c59d0b1a 0x6ec21c40d3970a) (w 0x1de206ac0ad005a 0x9443c881e105be 0x33e405386f50136 0x2c4108753002a)) (q (w 0xa740ca82090012 0xa7406a802d0312 0x116406940a7805a 0x2b4004800b140e) (w 0x2c5ae80a68017 0x2e016829b005a 0x2c04382bd0d59 0x12005c0870972)))) (q (q (q (w 0x1c4316400580e2 0x21e0388632805b 0x34d2053c0711951 0x1c46b040ad80e2) (w 0x3560388e1881a7 0x5a077c07113bd 0x1c434f401780e2 0x4a6038818e821f)) (q (w 0x642029c07100a5 0x1c4037415180e2 0x6038800080df 0x14b2038c0710119) (w 0x2c006408d822a 0xa82014c02902e7 0x6160b9844b00ae 0x263c40183c508ad))) (q (q (w 0x84c22580570866 0x6140b9821900ba 0x12ba014c4590052 0x3ca014c0290896) (w 0x5342fa852306c6 0x10243d089b50db6 0x8422f83ef05b2 0x8622c821307da)) (q (w 0xeec2ca83550c99 0x11843df843b0572 0xfbc109845913aa 0x198c3d0802908be) (w 0x8437a8b310fb6 0x86014803b0ea6 0xeec2ca81130f79 0x11843df843b0572)))))))) (q (q (q (q (q (w 0x1fc433187a113aa 0x4fc37a85d30fb6 0xfbc01080b501a2 0xec3a9871108be) (w 0x8608a80ff0052 0x14dc33689110611 0x1ef4131802f08c2 0x28fc07386f50f42)) (q (w 0xfbc05a80d10876 0x10e42578433131e 0x24010821308be 0x116401d87530052) (w 0xa621d8b348043 0x11642578433016a 0xbe22f83ef0426 0x198c070812308c1))) (q (q (w 0x2cc42e987db0b8e 0x15e12d80bb1afe 0x17610a80d7049d 0x179c4df8a250f7d) (w 0x1bd433885350812 0x3fc08a871100ae 0x1e840108779005e 0x1743a9845f07de)) (q (w 0x2c422c8213129e 0x2e005821308b2 0x28ea010c2810035 0x11642b4402f8076) (w 0x17601d808280af 0x542041c4f110e5 0x13c419d40b188e6 0x39e1fb849881c3)))) (q (q (q (w 0x1b32079c4f30575 0x44e3a9874d0326 0x65c1bd83830249 0xa0422c801b0f4e) (w 0x48c0b781968247 0x1e9c14084590036 0x50a091c4590d42 0xdec05e87c5135e)) (q (w 0xe0c3df8031024b 0xb6c01d877f0b3a 0x2f450f801b0df6 0xa0400d86fb05b6) (w 0x9d4419812682a3 0xc543b64127802a 0x5844754127824e 0x23241df848f03c2))) (q (q (w 0xdec17d83010f7e 0x14045b385eb112e 0x62400a86fb05b6 0x1d6406487a70b3a) (w 0x3943df41738f36 0x1bec16d854b10ee 0x183432c41858f36 0x63e06483df031b)) (q (w 0x9442b684870bc9 0x64604a877f008e 0x45c53889431171 0x64434380eb067a) (w 0x1f6c47a88690c36 0x269c2bf81ab0baa 0x5cc0c2859d0dfe 0x1efc1c1879b0eb2))))) (q (q (q (q (w 0x3960b980e50f4e 0x1a4c3318ad70f7d 0x1e6c4d381ab0fb6 0xfbc58087a708b2) (w 0x5cc0c2816501ca 0x1e9c22c87590062 0x1efc482889681cb 0x2f428085eb06f6)) (q (w 0x39409386fb05b6 0x3963d384590f36 0x14042f581250f7d 0x167400a86fb017a) (w 0x3ae3d380dd0f36 0x6ca093c80f00fd 0x5442808383024a 0x1dfc3cd859d0df6))) (q (q (w 0x321c04941258076 0x8b44c484931916 0x202416782d30ac2 0x1dfc3e2872b0f62) (w 0xa1c3b640938076 0x2d450389db0bc6 0x27a45c985d90546 0x24c128883302ee)) (q (w 0x198c44586650fe2 0xe0c56b866d0c4a 0x1dfc07581250f36 0x1e9c07280dd0076) (w 0x2043dc409388b2 0x1e6c56b86630126 0x1e9c22c80e501ba 0x2e040e08a7c8103)))) (q (q (q (w 0x1efc3e281230eda 0x1dfc07587b90102 0x6f422c80e50076 0x1dfc07580810f7e) (w 0x20622c80e50076 0x144424986ab0505 0x16741bd816f03fe 0x1e9c22c879b0192)) (q (w 0x3943e280810eb2 0x199409581d68127 0x3ae23288090cc6 0x1f143d3825d0126) (w 0x1d6406480e501ba 0x24e22c879b0102 0x1e6c3ac80c901d5 0x5340e08aa481d7))) (q (w 0x48e1bd816f0a1e 0x414128822b0ed9 0x1c5c09189db01d6 0x3243d3859d124a) (w 0x48e0fe879b0eb2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,794794986386243217567349653533),(2,1787947744971800582),(3,127008022519922),(5,1080982120619196528),(8,14362787926),(10,14966702233),(11,1860211499453505570),(12,105562713768000),(13,14362820694),(14,16980516919),(15,131955825238128),(16,14362001467),(17,16913195123),(18,289711822990003856170797113378),(19,1004404981955240080),(20,121502545149974),(21,72544035183608147294240793),(22,1787984033285242952),(23,122607827943471),(24,2039994),(25,118209714733110),(27,12618608874393092939858),(29,1581239),(30,106115422748817),(31,4169428084752198066258),(32,76473745668174919832617074),(33,1004408280489803840),(34,139104395854000),(35,1441254696840339512),(38,1116995523670302840),(39,127008157302898),(40,842266599142613106),(41,15054128499942016950360),(42,1035946122198278258),(43,118761685434482),(44,20267261987),(45,837769593899892759),(46,127008559784000),(47,69520134538887693346193522),(48,8892267480221964443784),(49,138550948626460),(52,122608030023824),(53,1135043461042815090),(54,139103389196475),(55,15975330763532491046929),(56,3122240456195116118808366857724225041658363910),(57,1139543212849684594),(58,6862796847897752903769),(59,65288783350142316842197135),(60,72544035498902456233623639),(61,72544035183603199492153370),(62,1103506163989913714),(63,1585320400987488281),(64,138553431875708),(65,11745239182),(66,76473745668169972097417368),(67,1837523629186318408),(68,124259243548786),(70,842273747042017394),(71,849264348114804446113095409689),(73,76171219006819287224516673),(74,1121502421832638609),(75,9298194943324396904473),(77,26391433527318),(78,1139547061341700211),(79,999914576332726352),(80,1017931725769457778),(83,1841990941238583302),(84,74962440743135703331070106),(85,842266593169170457),(86,14942425704640249831496),(87,130854837248175),(88,4132543599405718667321),(89,1135012671697158205),(91,1841990940970115082),(92,8892402629995918655633),(96,122059884339280),(97,127005002784882),(98,1139543212044017839),(101,1040454121751437459),(105,1751930493898776586),(106,15052993577442286829597),(109,950343094393421938),(110,1135043459901522009),(111,1080969470195408960),(112,126456052449455),(114,138555177033852),(115,56631359103001),(116,828762948696744074),(117,41875367633736641046610596665253036088),(118,126456320385126),(119,15052993577442018426905),(120,138552827338838),(121,9150666051479267565703),(122,534854175943384603354314457224),(123,94011465785370),(124,11437526309087280939033),(125,1035946121862733938),(126,16912957555),(128,139100771541107),(131,869297542957056145),(133,1139547610895958130),(134,11806979150154056605752),(135,34155844189827761848049698),(136,12618090908758831423510),(137,12987588791867315814454),(141,8855473085561743728755),(142,1080966171660525626),(143,12987588813306249216087),(145,2810221965602552186040013548419447277474488408),(147,436896997979660310),(148,15975330763532558262306),(150,139102583791803),(151,12618117938603604238358),(152,106115489947808),(153,30239724167190),(154,138550948528144),(155,508942495779250218),(156,788210208870621318),(157,1035945572240769113),(158,396364600662245398),(165,1761455),(167,6936818001473649893398),(169,9150657039879751802994),(172,886437612163849164542370693178),(173,23757471843),(174,26391433527322),(175,9150621010532305518689),(177,1292580925502513193),(178,1121522766019215513),(180,64683139704580399499280409),(182,614090803521047506708350033967),(184,8855274878242556166166),(188,9335115470120399896733),(189,9187519002829041033330),(190,9150580471538992431218),(191,1080981568514555993),(192,463924093771759633),(193,16174669990),(195,72544035116049205081726998),(196,1425454),(197,11807055750379109621815),(198,23019053111),(199,48384350666807),(203,463924093839401040),(204,3800466176732372844561),(205,163831125205002),(206,13623672858),(207,127004734013511),(209,14966808715),(212,864776898751496253),(214,15168037003),(216,292766964886224918),(217,1080964527627829306),(218,544992186270933072),(222,132506654793903),(225,74055451198996003905839258),(226,8191345276106266869906),(228,138554572750960),(229,11142342363015744405542),(231,963871486468358167),(233,12618469216075332902937),(234,102816082509966),(235,127247965455200005283831830),(238,2940954),(239,53332488142865),(242,9335169526511745761395),(248,129757875617906),(249,53332153016342),(256,124258908258418),(261,1099002566376079474),(264,11289920815357093109778),(265,14430134386),(266,102816619585650),(267,100617327632498),(271,100067571810419),(272,138550948839478),(273,8191178623677325320289),(274,4464634536726975143992),(276,16980074635),(277,106115422945456),(282,97863179329587),(283,74960485185570016083058752),(288,16107307089),(289,118209782145162),(290,96723363809152957745594416),(291,623996741539576004203577925746),(308,12618117929805699014681),(311,13208337187767973240879),(312,12987070844371909402653),(313,9150422813657874776121),(315,1139547609016713330),(321,113643491624268673533354039),(327,107295856132375647535620130),(340,1139547061341667443),(345,9150404801458388541468),(351,139100771729565),(353,74962256325246109491847303),(354,1139547610090487922),(356,30239925518358),(363,1116992773347090489),(365,9298122867041077305433),(375,436899746758737942),(376,105565599457344),(382,9298239982621621100591),(385,3800425643785635577926),(386,15973564593),(390,8523413698177427456135),(392,1139540461721452699),(393,1121496924475826326),(395,7084369427270908559424),(397,15504007282),(398,7464223873909382567510261274902562),(401,4464621029226292314160),(405,842271545871089778),(407,124808731189362),(408,544965794837250073),(410,134705409843314),(412,139104933027954),(416,181424519471114),(424,4169401058205087760431),(426,139104664330354),(428,14161174642),(429,1139531666433908850),(431,136905641074802),(434,118211057238130),(435,122608500039855),(437,1292595222442278960),(439,15436898419),(440,1040455773099319471),(447,1017928977057505394),(453,8855274904080005603375),(454,139104395952285),(463,106115422830749),(464,102816149790862),(465,544997684231807063),(468,139104060350578),(470,1017931725836279922),(474,16980369585),(475,9150449853955188408377),(477,1139547609486778482),(480,66526292623385),(484,1139528916983570547),(486,12618009843414642122777),(489,8486344548204064129138),(497,999920074092601458),(508,6863013045421294633075),(514,132505379938449),(515,136903762043084),(516,119311441690777),(521,9335052412577918435442),(523,1017916329385050226),(525,7895909108658951888924),(528,139103188000955),(529,139104865443955),(533,105565599539264),(547,1080990361923018823),(549,12550627462),(554,9150422813660022513722),(557,842273747645841542),(558,896319142465953906),(559,118761685311602),(563,1540287703315832914),(568,842274297670066290),(570,846779546565165170),(580,139104396001469),(581,1540297598853333017),(582,1139547610761625714),(587,292766414593712170),(588,56630755123225),(589,6936818045460558168178),(590,103366643867762),(591,1098993770350174322),(597,62126769528879),(599,118207835979890),(600,129755929460851),(613,8781501462231469383835),(615,1139547610426032242),(616,9298275991627162722397),(617,999920076105867378),(619,9335174027361587183730),(623,846779546498056307),(626,15237537589268316872726),(627,134155922456690),(630,124257096065138),(635,1532061),(636,86744892178375571109584952),(640,53332153073689),(643,1139532765609918544),(646,1117010367815245913),(654,93696068076206599713513494),(657,120960709116018),(658,999920070468231223),(660,139100771770482),(662,842273747041992818),(664,846779546565034098),(665,102816619380850),(668,138548666589208),(669,1139513522277138547),(670,1121520566325100658),(671,999920077314154653),(673,102816284008587),(674,13758840947),(675,139104932823154),(676,120960776331378),(679,102266796138550),(680,12483534963),(684,118208037216370),(686,508942495980576794),(690,102816619257970),(698,224308694499386),(702,247725469846421526),(703,127006143799410),(707,13208332681419566800943),(711,1135033562417520711),(712,75263823593769874975285383),(722,1747451634491129890),(723,282280554242613596177530372114),(726,1842027226665910306),(732,62128917135382),(738,508963389251977303),(740,3547417),(741,37783396411920546150154262),(749,1805998429646946338),(751,219910647988282),(752,1012731670813146649329471389730),(757,62128917250070),(758,3186987),(760,19193585689),(763,3481903),(765,4169432579003291918374),(767,3186995),(769,1292580925569687590),(770,16175087803),(771,995407130697097386),(774,29058850871),(775,3547447),(778,842270994436988975),(782,4464621029226963206169),(786,3547457),(787,106115422896285),(794,3285347),(801,5369315354),(808,126458267099283),(809,9298023790046486437952),(811,12483190880),(813,138550948593688),(816,12618099930801560543254),(820,122060556353741),(823,1441187618846343197),(825,8486502191233452327059),(827,102264782872600),(829,4464621029225822470182),(830,9335137990867450216649),(836,463901551636111385),(838,1117010367815032890),(839,1818670),(841,16174915754),(842,86749762600709384699387960),(845,62128917250118),(849,98412129615927),(850,4464630027627306311705),(853,3088406),(857,15976740386917927280662),(860,4966629402),(861,16175128798),(863,8855473062466562695215),(868,1117024663345430617),(882,9335174029561080512725),(895,15168135343),(908,8486502173637977514081),(924,136351925076083),(925,1080966175620202523),(926,122059347435603),(995,139101174235281),(1005,3383583),(1006,2629919),(1007,56630687973431),(1008,1540287703248683063),(1010,1117019161626460249),(1013,2941215),(1014,35737886392346),(1015,130873119857255742324539417),(1016,3449209),(1017,596759038729620380977033912376),(1019,47834259308599),(1024,3383599),(1027,36574175471427284195876889),(1028,4464634536726706651192),(1031,2891798),(1034,12953542810),(1037,1139532765609566362),(1042,183626025934918),(1043,3547423),(1044,36574286124867380446683161),(1046,74962256289195867029110840),(1047,138555110105305),(1048,1139547059998621724),(1052,1441214007528063023),(1053,157783073046566),(1057,67102836166825372690341910),(1062,11745239179),(1065,4464404832802530803734),(1070,1139543212849643722),(1072,35738154827798),(1073,3514721),(1076,3481935),(1077,226506979418200),(1078,3449143),(1083,508960090113105975),(1087,2398346976349900914710),(1088,1544765462205054998),(1089,30790016876566),(1090,3449175),(1092,1292581477405999126),(1093,3383639),(1094,508942495779250214),(1103,16980353224),(1104,1117010367546597430),(1105,2892119),(1107,1116998272918749241),(1121,3383631),(1130,1116998272919207993),(1131,48384350666774),(1132,12322934004627232448586),(1139,35737886392342),(1140,4827785482278861670450123669446678),(1141,26391433494550),(1143,1035930179346415643),(1146,3481969),(1148,15973564605),(1150,122056126128203),(1157,292766964349526058),(1158,8194885791725961331987755015806998),(1161,508960090381279257),(1162,13872496542762075086873),(1163,13208332681418425950255),(1170,106114617417881),(1171,139104597450972),(1172,1139532765609935048),(1176,252231818252861462),(1177,139104395796656),(1184,1589803107813351446),(1190,3449191),(1195,13872496542762007986201),(1196,8855256894083166642233),(1198,122059885076619),(1199,8855473083357954695207),(1200,2250768520160596934678),(1206,106115422830746),(1211,508966138500882524),(1213,139103120760986),(1215,1585320401323089945),(1216,999917328870744214),(1220,123616834470152191827386402),(1221,103908211294230),(1222,1974494),(1223,122059885224090),(1224,616563963369134864528970277043),(1228,227053110976534),(1229,30790016974870),(1230,1441220604597829661),(1234,3800277004654618165270),(1235,19193847863),(1240,157786428866640),(1241,53332220182554),(1246,139104194674893),(1247,4612122915974116999197),(1250,999917878962176135),(1253,252231819058167830),(1255,8486466144289054720050),(1258,1585335794821431325),(1259,2809878),(1260,48384350765078),(1261,436897547735482390),(1264,396364600662482970),(1265,193522167455817),(1267,1585335794821365789),(1275,193521630584924),(1277,1121528814340046993),(1278,157236001693722),(1282,1892574),(1283,98416425255046),(1285,9150666051479267958950),(1294,175934276116540),(1300,14832697501),(1308,9150670557827942711496),(1312,436896997980028953),(1316,15973761226),(1317,8781690634857973473415),(1322,75264635318068610969821394),(1326,1040432130444902538),(1330,238048629981240),(1331,130857051963501),(1335,183625354764368),(1338,103674724075314193145274424),(1345,1504264404861722711),(1346,118207768879242),(1347,16980541660),(1348,124259780763823),(1372,139104395853969),(1373,1139543211641413819),(1378,1585333595798167632),(1379,1139543210836107409),(1387,193521630584920),(1394,1974487),(1403,544983388030206007),(1408,136903761952921),(1414,1139540462862344349),(1415,16980345019),(1417,1892567),(1419,1949911),(1420,4612231005115496538168),(1422,1504258906900848657),(1424,16912957536),(1443,102816284008602),(1448,4464548965583463874585),(1449,1441220608355999797),(1451,122105197422654854925770786),(1455,19193847833),(1459,48384350666777),(1460,62128917250122),(1466,8006855301971831169081),(1467,1139532765609918618),(1471,4827785482278861670450123736801302),(1473,114912589840528),(1477,8486502191235264069766),(1482,64684099083895969310842941),(1484,1360143716006101039),(1496,1441218405574606903),(1498,1035927976296177703),(1511,463919145969926218),(1512,47832514355250),(1516,183626025934922),(1519,12323506031599903498314),(1525,824256600088977543),(1527,106394770402078996147478615),(1528,12550815898),(1530,1035945574924869696),(1539,139104194674875),(1540,16980394159),(1554,16175087791),(1555,124259780747418),(1557,1121502422637977753),(1571,13624295558),(1578,136349643120727),(1581,136353804386393),(1584,1818799),(1588,102265051635847),(1596,1080963972637270070),(1599,1135033558256771143),(1608,819740354534367366),(1610,136355616964783),(1621,999920077112828061),(1627,842274297670353043),(1642,122056126210131),(1644,27717673030),(1653,139104396001450),(1657,1139516821147631786),(1660,117659959230487),(1661,963872585039691799),(1662,8486186851289478258711),(1663,463901001410535446),(1664,9150620988537844391975),(1668,62128917282838),(1685,122601989398551),(1686,309521583406453126157295878199),(1700,1139544862049951931),(1710,1396207697397170198),(1711,16175055023),(1720,206716307021912),(1734,23690141751),(1736,25841342136342),(1737,4612077867332855586845),(1755,2072733),(1756,1585333595798208599),(1763,824242854582960266),(1769,16980074650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1584092c60d0d61 0x3ac1bd85110926 0x7f409186fb04c6 0x1e6c2ce80930efe) (w 0x39406e87c50f4e 0x24e040875908b2 0x27645e8852103ad 0x1bec2f882630ba6)) (q (w 0x1efa075c0c9002a 0x1e6c075809310ee 0x39406e87c50f4e 0x24e040875908b2) (w 0x24c3dc818d025d 0x1f1404087590192 0x11643cd87a701ca 0x24e10984328103))) (q (q (w 0x282038c26300e1 0x2044c640e5875a 0x1dfc10a86150f7e 0x132a075c76d0076) (w 0x6ac14c8b470372 0x854075818909e2 0x2042cf40eb8eda 0x11c424d824a8247)) (q (w 0xa04075412b842a 0x1e6c064818081d7 0x624278812282a3 0x1ec4537864700de) (w 0x1dfc3cd83850e56 0x1be0a887590076 0x48e12e851d0abd 0xde418088ef0281)))) (q (q (q (w 0xf7466a846082a3 0x186c311888b10c6 0x5ce1c180c082df 0x9a20c2c3f51361) (w 0x26ca0c6c6f5088e 0x20a4374419186f6 0x262a0c9c76b08aa 0x45408341af816a)) (q (w 0x6e62048056820f 0x6ee22c898105f1 0x3ea0e0c45907d9 0x18ec1a040cd819a) (w 0x218c03f4005800a 0x198c4ea40fb86f6 0xc40d284b0839b 0x316c19c8589083e))) (q (q (w 0x2c3c01841d988b2 0x1bc416d81d903b7 0x25da0ecc45918b6 0x128c0bf836f14ce) (w 0x167420f889f094a 0x2a1c21d85670926 0x316c37882db03b2 0x11d20f3c3ef08b2)) (q (w 0xaf42c98041036e 0x79c20f810a8083 0x167416d81d9150e 0x42e378845918b6) (w 0x14e20d1c1a308b5 0x316a0dbc10b0aee 0x12720ecc4590062 0x79e5f8842d11f2))))) (q (q (q (q (w 0x6dc0f6c2150b3a 0x34240bf41f583b2 0x16740ef86c513f6 0x7d467c8c5b0de2) (w 0x9e42b5835f08b2 0xfbc27b841b088a 0x316c0db81d903ea 0x77e378810b08b2)) (q (w 0x53c302831b0275 0xad40c48d0902fe 0x106c22281df015e 0x42c378859d09ee) (w 0x7640fa86e719f2 0x374a085c459036e 0x112c5f841018202 0x4040ec417f8346))) (q (q (w 0x68e2b780808203 0xce402041018202 0x440f6801a8083 0x404085845907ee) (w 0x9440d481b0836f 0x2fc423880ff022a 0xec10a817f0ee6 0x96c6c941a98102)) (q (w 0x30c0a7813a83bf 0x2bc4b682b50312 0x1c2c0d281df0ee6 0x2040d4874d09ee) (w 0x42c05e859d0082 0x4040ec81b70f1e 0x8d2020c45918b6 0x5ac2c3823d0412)))) (q (q (q (w 0xa434a81428203 0x108c3cd402984da 0x42e22c801b0ade 0x2b5c1bd81e50f79) (w 0x16743ed866300fe 0x20402087a516be 0x1394331413b8ade 0x255a0d4c97f044a)) (q (w 0x6de3f888850cc2 0x9b40db85d316bd 0x17409d81b78082 0x2d7c18088888277) (w 0x10ec53a41d98f6e 0x3b4139812f0352 0x15cc020865705e2 0x1040db81d881db))) (q (q (w 0x290406280de8353 0x1dcc0178bf50312 0xdbc0ec80ed0352 0xec22c80410276) (w 0x33ea062c56f0102 0x15cc04080c50846 0x31622c810b0ade 0x21b444281110471)) (q (w 0x2d7c09685d311aa 0x33e4008876b0eae 0x98c5e840ed8ae6 0x1dca088c54f0d4a) (w 0x44409681b7046e 0x33e42b7808101da 0x116402080c50022 0x3b61bd87f2818b)))))) (q (q (q (q (q (w 0x62c3f980fb0c45 0x7c207dc59d09aa 0x127a088c4dd034e 0x122c4ab8537073a) (w 0x8543f786590d62 0x17ac3de413b84da 0x1eda0d3c59d00e6 0x1e6405e81a701ce)) (q (w 0x31402081a788b2 0x6a42b880808353 0xa8c48641a98ed6 0x4540d585310312) (w 0xe0426880ad011a 0x186c331807f08c2 0x1ca43d78b5f0fb6 0x1e6405e803b0efa))) (q (q (w 0x6a40d3808108b2 0x105a03fc0c50082 0x159410a831b061a 0x642046c4590036) (w 0x135405b87f30206 0xafc38485750052 0x8400d859d0aee 0x8613684590e42)) (q (w 0x2e540b4857916a1 0x2044df8709022a 0x1e4c30e87950042 0x6c10a8041011a) (w 0xec3b8826d018a 0x157a010c07f08b2 0xe7427385370d56 0xa605e826d0782)))) (q (q (q (w 0x249a02ec04100ba 0x2024034853708a2 0xea43f9837b080a 0x49a046c59d09aa) (w 0x29d205bc0bd0706 0xac39d83df08a2 0xae05e826d088e 0x23402e80b7816e)) (q (w 0x31403f802104da 0x36dc021405d8082 0x176062803b00ba 0x2c645a8857b0449) (w 0x204215816984da 0x1fc01d804100ba 0x4540ea405d8042 0xbc02180190312))) (q (q (w 0xec062805d0276 0xbe2010c02100fe 0x26f41aa800d1496 0xc6c08884e709da) (w 0x1144385402f8b3a 0xf7c09e8a75020a 0x1e7a02ec4590f1e 0xe7402e8301005e)) (q (w 0x4ec3b08b210782 0x1e3c0628041017a 0x1dcc3d2826d08b2 0x2202010c03b0042) (w 0xbec4fe83cd0516 0xc6c0eb88e90ba6 0xbe13180bf0b3a 0x17635886b30d4d))))) (q (q (q (q (w 0x1c203fc31b16fd 0x38c11d84610026 0x4242e4860f0cc6 0x278452086591116) (w 0x167403f4013879a 0x2341c1802a80e3 0xb5c11081270052 0x33e400880c50082)) (q (w 0xae010875708b2 0x1cc03fc5eb0ea5 0x2b1c3a940bd8b3a 0x2904366837b0706) (w 0x1d4205fc3010332 0xac3a380bf017a 0x4467c8221018a 0xae020802108b2))) (q (q (w 0x20436f8ab90f79 0x15c41bd83850706 0x2da05ec76b024e 0x5a404080fb0052) (w 0x31416b80bd0082 0x8422c8cf90022 0x21dc3de40298056 0x15c4040859d00e6)) (q (w 0xe0c56387bc816f 0x66452086df06f6 0x20405b87b70602 0x2de3be876b0ae2) (w 0xbc038808f03a5 0x4bc3b2402f84c6 0x1c9400940bd811e 0x2b5a009c263088e)))) (q (q (q (w 0x35c400e80131282 0x98c01780bd00ba 0xbec5b340138aee 0x4c04b826300e2) (w 0x440208029016e 0x84062845919f2 0x181403f40138056 0x39c3a8401d8636)) (q (w 0x4c062801d0053 0x1164010801119f2 0x7dc1d0401d8082 0x1f6c43587bc8057) (w 0x15dc0178b5f00e6 0x1a8c035402f8b3a 0x13e44d3405d805e 0x20404780fb031a))) (q (q (w 0xb5c02e81d902d2 0x33e400880c50082 0x4c140802108b2 0x104017405d803a) (w 0x116467c8011018a 0x67a017c01d0042 0x221411e83cd02c2 0x2d7c10485d310da)) (q (w 0x44062802f00d6 0x74010845919f2 0x23c5fa83cc805f 0x1c61408577025a) (w 0x1c3a03fc4990eed 0x824331862704e2 0x2d7c07389cf0fb6 0x204131807f0022))))))) (q (q (q (q (q (q (w 0x76422c801100e2 0x314020805d005e 0x8422c8cf90022 0x1e7a009c01d0026) (w 0x158407c826908f6 0x1fc4436888503ae 0x174c0a1401d84c6 0x4c3a687a5003a)) (q (w 0x44062804119f2 0x19da009c4590042 0xf7200ec0130846 0x1fc443688850246) (w 0x4c00e85388043 0x1764eb812e805f 0x1bcc03985eb0de9 0x1bbc020859d00ba))) (q (q (w 0x4c37886f908b2 0x28c0548cb680e3 0x36c006837f093e 0x854238812b0496) (w 0x228c097407f8aca 0x1ac58c86f308c2 0x196c10a807f04a2 0x1be402080710102)) (q (w 0x4c37884590dde 0x2b5c37a406b805e 0x1bcc0eb80730cca 0x172c040407180ba) (w 0x1ac37388d500e2 0x1be4020859d005e 0x1bac37884590dde 0x44452e402f8026)))) (q (q (q (w 0x1b1455c86f480d7 0x65c1bd83850706 0x92c10b806b0de6 0x1bbc0208251039e) (w 0x33e405a80130de2 0x1ae00e8459005e 0x44427682c30019 0x1c62ce831b00e6)) (q (w 0x104046827f00fd 0x4c37586f10df2 0x7422c802f19f2 0x171437a406b80d6) (w 0x7403886f300d6 0x4c37886ef0082 0x7622c802f19f2 0x196a035c0130a71))) (q (q (w 0x33e4035825100fe 0x14ca038c01308b2 0x26fc371865b022a 0x74040806b00e2) (w 0x104378802f19f2 0x7600986eb08b2 0x183c4cc8d5d1415 0x1bd456b866d0cc6)) (q (w 0x1bcc33b831b00e6 0x1042ce8cf900ba 0xec37386ef0df2 0x7409686e90de2) (w 0x1b12017c01308b2 0x11943718385020e 0x50c3ed866304e2 0x33e437d86f90cb6))))) (q (q (q (q (w 0x116437780410de2 0x4c017801d0076 0x9444df87088027 0xbe0188012803b) (w 0x4c035c42103b5 0x135a038c1a3005e 0x85400983391a92 0x1ce22c80110036)) (q (w 0x2fc423881150039 0x1e3c03980eb02fe 0x4400d82150082 0x1c422c877108b2) (w 0x1ce4c882f8803b 0x1674017821503cd 0xaf4042402f80e2 0x1fe00984590672))) (q (q (w 0x13dc3ed81cd0e01 0x10a046c04116be 0x23e0d284f70156 0x9e403f8081011a) (w 0x4c00e802f0062 0x23c3a6401d80e2 0x1c40178031003a 0x1cc0bd401d8026)) (q (w 0x10a4027853d0402 0x167418d8a490686 0x15bc0358080809f 0x4b4018406b8062) (w 0x68c039c4590026 0x30c613407f803a 0x23e018831b034a 0x272a03fc01300fe)))) (q (q (q (w 0xc14104822b04a2 0x69407f842d0532 0x167440a808d056a 0x4467c80130062) (w 0x1cc04084590076 0xc040c74073803a 0x1fc039874d0f3e 0x7401d80110082)) (q (w 0x23c009401d88b2 0x33e446b401380e2 0x4c3798301005e 0x7422c86ef0082) (w 0x15bc21180dc8027 0xfe200ec4590a1a 0x209c0a180b50196 0x6cc32b8ad70cda))) (q (q (w 0x540bb81bd0846 0x15bc04085730026 0x62c56b8766805f 0xbc4010861f0cca) (w 0x108c2b9854f0e72 0x153a020c56f0102 0x20402080c90846 0x8430f40418ade)) (q (w 0x1d343b080470192 0x1043d28773114e 0x740098015005e 0x76035810b0ae6) (w 0x860a187dd008d 0x5437f8c0901f9 0x7600e836f0026 0x3f2017cb1d0d99)))))) (q (q (q (q (q (w 0x4c013814d0f8e 0x24940094041803a 0x11c0578040808f 0x4c00a801d0b3a) (w 0x8040528076803b 0x302403e882f001a 0x3cc214808304f6 0xdc4612820b035a)) (q (w 0x11642ce831b1492 0x4c0138015003a 0x4c00a801d009e 0x107c0e185528083) (w 0x2a2460484c5085a 0x29240d083710416 0x7422c859d0636 0x13c0208013002a))) (q (q (w 0x1060098015003a 0x186c3ed88c302a1 0x3a40df8251021a 0xcf420f82170b2e) (w 0x21342638067001a 0x10c0d084dd0106 0x5400e859d004e 0x10422c801b0026)) (q (w 0x60436f40439b6e 0x1a3434d40478f6e 0x2c840e4858f0ae2 0x6c0098015192a) (w 0x13e040804108b2 0x32402d40438086 0x541da80e080b7 0x222c01b406b8026)))) (q (q (q (w 0x10c020806a80e3 0x14ca020c031009e 0x2fac0068043822e 0x5400e82150a86) (w 0x742bf404f8026 0x50a035c013002a 0x4e2039c385030a 0xaa03bc02b00ce)) (q (w 0x194195404d809a 0x19600e802b00ce 0x42033c06b0081 0x1ae22c804f00ba) (w 0x230c1c286631589 0x142017c02f0d9a 0x740d58077022e 0x1d440178013002a))) (q (q (w 0x13c22c80110eae 0x1b62017c0670082 0x44023807300d6 0x2bda023c459009e) (w 0x13414c80190546 0x6ac02380650056 0x19c0098015003a 0x13c008802f0192)) (q (w 0x8200cc4590082 0x1dcc3a688a71a56 0x13c00980150032 0x59400940198082) (w 0x64020804f00ce 0x8630189a68033 0x7ec0a6815305c9 0x5400e859d004e))))) (q (q (q (q (w 0x5200ec0190026 0x7400c8013124a 0x2544928068803b 0x640098015003a) (w 0x541b38018803b 0x1aec009c01d0026 0x661fd8086802b 0x263200ec01318c1)) (q (w 0x4c50240278026 0xbe0098d5e8057 0x1061be844108c5 0x16b4023c0ef00a5) (w 0x622026c04104ca 0x218c562404f803a 0x61c186230002 0x40c4fb80d3101d))) (q (q (w 0xffc06a40518242 0x62032c2ef13b6 0x190c4d9833f07fe 0x1694028806501a6) (w 0xb4c15681ef1312 0x4c2cf40199762 0x1dac6dc876080a3 0x19e257801a80cb)) (q (w 0x1a60aa81cb0e49 0x10d2035c02b0139 0x4c07f81051062 0x17ec0b083f880e7) (w 0x62400480cf03d2 0x1ba424a811b0e32 0x1d9c3b28383100e 0xedc00c40098026)))) (q (q (q (w 0x1c0c00080090e8a 0x1ce42bb83830aa2 0x1ac3b3871d0ec6 0x632b85730056) (w 0x3f2004c06f0dc1 0x1a3a000c2f10002 0x35c38c40198956 0x19f40b8406b8026)) (q (w 0x2ddc05a833d0ec2 0x3fc10984af06ca 0x15d203bc0130eda 0x3c38e8703014e) (w 0xc0a007c0130e32 0x206c21a839d067a 0x3fc1fa800f08a2 0x1d9403b801b0602))) (q (q (w 0x1dac3b080130eda 0x1a6a007c02b0002 0x5bc0c5407d87ea 0x1d8400980c907ea) (w 0x1fe3a2801b0ed6 0x12543b081250505 0x3c3a2807f0ece 0x1db43b280770036)) (q (w 0x3fc000802b0ed6 0x1de228838c801f 0x104a03fc06b095d 0x784009897b1266) (w 0xa3414380ff1216 0x1222040c02f0312 0x13544938597066a 0x1bec0a380608107)))))))) (q (q (q (q (q (q (q (w 0x28a45a88393006a 0xcf45e740358876 0xd42198435073a 0x1d400d806f026a) (w 0xa1c07f871900fe 0x4c08287170f72 0xd604087c50f4e 0x33c3128a1d0499)) (q (w 0xfc46c8c550c8e 0x6c00681750f4a 0x24c1f1839d0312 0xd1c228881b0956) (w 0x1cc38a87bd067a 0xa1c08280ff0f6e 0xe8c388403f8026 0x2f3c3d9406191de))) (q (q (w 0x10d41ce833d16d2 0x6c03084511036 0x3fc38c807f00ea 0x1e82030c013020a) (w 0x18400e81890956 0x643df403f807e 0x40158035007e 0x19a00cc013001e)) (q (w 0x21fc01ac0b50192 0x1861598701007f 0x1f14110825d007d 0x1e9443488d8807f) (w 0x32418083e10caa 0xcf43db87bd0eae 0x2ec463c8ac480cf 0x196444586250cc6)))) (q (q (q (w 0x1d32037c3f5006e 0x19c037805b10a6 0x10d4049839d0036 0xfc228881b00ee) (w 0xa2c143801900c2 0xac07f800f020a 0x622007c0130002 0x6600f84ab0296)) (q (w 0x28e200fc9610361 0xfe00984d50cfa 0x19f401f837b0a0d 0x5e40dd40618026) (w 0xa8c0e28343096a 0x1545d8889f1252 0x28425780571302 0x15600982130066))) (q (q (w 0x5ca030c21300c1 0x1d9c3b080678026 0x1ce109806100df 0x11426381e101ed) (w 0xddc1bd84d509d2 0x1ae42ea833d10d2 0xc0401781890282 0x1de3b280730036)) (q (w 0x5640ad86350bbd 0x1dc0a085d3129a 0x1d94039801b0602 0x20c21840738ed6) (w 0x11405c889f1706 0x13541d484e91266 0xa1416840458026 0x7840224077892e))))) (q (q (q (q (w 0x5043ed861b00ee 0x1cc000802f0312 0x1160158001001e 0x4c3de855d0d1d) (w 0xe7436483da80ef 0x111c5ef833d0862 0x740c484ab023e 0x221400c801b00ee)) (q (w 0x198c2ea88690ba6 0x1cc00981410fb6 0x4007802b008a 0xbec0ce85228033) (w 0x31a44c083ed1452 0x84c38c807f00d6 0x1ce3d3806b8026 0x1d46dc873d08cd))) (q (q (w 0x1e9c03ac0130e32 0x6c18086b9067a 0x1f6c442866300e6 0x1f143dc81410ba6) (w 0x3c000802b0032 0xfc44f835a8033 0xfe00982131302 0x2d401f805b0035)) (q (w 0x1ef403387a4807f 0x2d400f806e80e7 0x186c039825d00aa 0xcc10981410fb6) (w 0xfbc21d854880ab 0x1e92037cad713ee 0x1edc3de8301104a 0x175443480450056)))) (q (q (q (w 0x1eca039c00f027e 0x1de1fa812f15ae 0x1d843a688a7003d 0x2214331807300ee) (w 0x16c09f85d30fb6 0x3c01580550036 0x11602280010032 0x18c33686250cdd)) (q (w 0x148c21d844f08c2 0xfbc20487a70686 0x2ec00d86fb00ae 0x97400f80b50192) (w 0x1143b687c50eb2 0x3e000800f0032 0xd9432880d7188d 0x88c0c14019895e))) (q (q (w 0xcf403a401f8026 0x2214434866306f2 0x1162e985d50fb6 0x16040568b5705a1) (w 0x198c5a9806513c6 0x1dac38e87630c36 0x119a02ac5771642 0x230c445837911fa)) (q (w 0x1d9c00f818900aa 0x1dac590868d00fa 0x6400d858f0eca 0x66009857701fe) (w 0xde41a580490009 0x1ac3b5400594de 0x3c00c85771642 0x50200fc02b0002)))))) (q (q (q (q (q (w 0x1d943b58b21008a 0x6400f801b0b1e 0x400785770056 0x1606380048033) (w 0x6600785710031 0x7e06880cd0019 0x196c0c9857b16a1 0x1dac2bb8761003e)) (q (w 0x24c1a3843b0e8a 0x3c01584af06ca 0x4c07f80190002 0x1d843468d2c803f) (w 0x7c024c01b0ed6 0x641db8745001e 0xfbc22f800c803f 0x15642d3855f0116))) (q (q (w 0xabc2bd81670fe2 0x24c44e585d30166 0x3c2bb813f0362 0x1d943b5871d0ec6) (w 0x400f83b70e8a 0x1c0a00fc02b0032 0xd0c4df8523089e 0x1ba41f784090ec2)) (q (w 0x7c05a80bb00ae 0xedc3a2800f0002 0x1d141db80490032 0x3c2b88019001e) (w 0x206c2288082801f 0x3fc08287050026 0x2fd402240198eb6 0x1df403081410036)))) (q (q (q (w 0x1dfc00c802b0eee 0x4007875b0ae2 0x4bc58b801a803f 0xfc09f85d3110a) (w 0x15c43bf8019003e 0x1ddc3be875b09d2 0x3c3b980010056 0x410980668033)) (q (w 0x6d400d800f0ef2 0x1ddc3be801901be 0x600787730056 0x18ec1bb82ff0059) (w 0x16e42ea834110d2 0xeec52a400f8286 0x6600982130672 0x20ea00fc0130cd1))) (q (q (w 0xb62be81450512 0xd201fc4511619 0x198c037404581fe 0x26943ed87b30093) (w 0x198c03b40558286 0x174c3ed87b7110a 0x15400d89a7134a 0xa34022828b0062)) (q (w 0x26943cf40558ae6 0xa2c146804500aa 0xfc37d40458ae6 0x148c00f84b50812) (w 0x2e2a01fc2131452 0x15c4c0803f18d2 0xec01a80a10426 0x6c05a80bb0056))))) (q (q (q (q (w 0x15c42b980130192 0xb4037895e806b 0x4fc3ed86630ae6 0xb403b8d00807f) (w 0x1f6c33185d3110a 0x62401f801b027e 0x2ed4016403f8062 0xec0228035007e)) (q (w 0xb6015801d0312 0x6c450805b0bd5 0xb43a687530066 0x263401d85730062) (w 0x3fc257402d8026 0x53401c80f4806b 0xeac1d2838b05f2 0x151403385fb0812))) (q (q (w 0x12543b08551023a 0x5ac018876b0ece 0xac3b2801d0312 0x1ba4064801b016a) (w 0xb401d87450176 0xbec10983ec8073 0x6c01c811d0cf6 0x1dac3b080b50192)) (q (w 0x6240b587670062 0x1d9401d8745003a 0xe6009802b005a 0xee41a6804b001d) (w 0x34242f58d910b72 0x1d843b18039023a 0x740c4816b0ece 0xb43b2803b0e8a)))) (q (q (q (w 0xaa407e400f8056 0x6e200ec03106de 0x17dc0e881950d26 0x6240b581410baa) (w 0x1ba400e80351abe 0x2d406480bb0036 0xec3a2802b0eca 0x6e009802d001e)) (q (w 0x842017c02f001d 0x17fc11e819b0006 0x174c2d2886d0bda 0x50c6c8825704c2) (w 0xbc0c4816b1106 0x1c743b1801b003a 0xec3a2802b0eca 0x3c01680310ed6))) (q (q (w 0x1c3c0f58b988007 0x10e2007c7110d8e 0x4c4c7401b8026 0xb600989c4803b) (w 0x2e2a017c0131251 0x4c4ae40358026 0xfe00984d28073 0x32aa022c0131085)) (q (w 0x4c0af404b8026 0x16e009867280ab 0x1642030c0130a49 0x4c04f40638026) (w 0x1ae009824680cb 0x14fa037c0130181 0x4c04940738026 0x1d60e383d28027))))))) (q (q (q (q (q (q (w 0x17a02dc1c700b5 0x71c03c405f838e 0x6001800080ef 0xe1fa80ed1589) (w 0x2c2000c0310001 0x133418e403187e2 0x106020804680f3 0x2004c0090f71)) (q (w 0xe7c00040478502 0x1fe0d2800080fb 0x2040c1190001 0x4540004083822e) (w 0x22e15b8000810f 0x2046c29f0001 0xae4000408f842a 0x25615a80008127))) (q (q (w 0x204bc2bd0001 0x11c2ef409d852a 0x2860238574813f 0x203ac0750001) (w 0x2054000406d80da 0x29658780008147 0x2053c4230001 0x2aec00040398072)) (q (w 0x2ae61580008153 0x2056c49d0001 0xfc00040af99e6 0x2c63038000807f) (w 0x201ec03d0001 0x14b4000404b8096 0x2de26f80008167 0x205cc5310001)))) (q (q (q (w 0x14cc00040bd980e 0x11e02385a6817f 0x2060c6050001 0x117400040c38c2a) (w 0x31e29d8000818b 0x202fc05f0001 0x4b400040cb8aca 0x34e2948000819f)) (q (w 0x206ac4710001 0xf2400040d7829e 0x1ce039800081b7 0x2021c0430001) (w 0x2c00040dd81d6 0x38609580008017 0x1c02000c2290001 0x38e3ab875904e2))) (q (q (w 0x2b141fa80710cc5 0x1c43ef87b680e3 0x1ac00640718482 0x1eda035c21301ca) (w 0xdc45083f50fc2 0x243d340378022 0x20c040800c8013 0xd640be803e8103)) (q (w 0x186c2818244807f 0x3962ea87db11ea 0x3a60088bf5062d 0x33fa075c07f018d) (w 0x1d6417e87b90192 0x3ac01180f10ade 0x28e01380a3009e 0x3243fb85210af9))))) (q (q (q (q (w 0x3ae3ac8c7f02d6 0x1ee2076c10107c1 0x15bc01180f101d6 0x3ae05180ff009e) (w 0x135442e809d0621 0xdbc04ec4e919d6 0x3c60a687c681df 0x13a442e84270151)) (q (w 0x146c3f289148153 0x3c607886f30662 0x654057c21f015d 0x10942cb40f383a2) (w 0x101c05b802d0966 0x2da016c093019e 0x3c435f815d032a 0x204028802d1a02))) (q (q (w 0x17dc05480f302d6 0x5042e985d50fe2 0xdbc027809300da 0x30a016c08301fe) (w 0x1ecc3bb8051843e 0x2740168083009e 0xb61b780a301d6 0x5ac0e88195018d)) (q (w 0x5042ea85f7005a 0x3ac05180ff009e 0x1fc04180ae805b 0x13c028875280db) (w 0x3bc041806d0e8e 0xb605180eb005a 0x1460ab80690e3d 0x1c02016c02b0059)))) (q (q (q (w 0x111419e843b0096 0x19b43238bd913ee 0x18c000800c8097 0x16c06d84070dca) (w 0x8c016802b009e 0x12c2000c023014e 0x25c26e80a50162 0x191c541402380fe)) (q (w 0xbf43d3879b0252 0x1cac3d887bf0efe 0x13c2b780230f72 0x4015802d0076) (w 0x78c02685e08003 0x186c33180238082 0x60138000805b 0x1604883010009))) (q (q (w 0x13601d80550ee5 0x15603e808b0261 0x3b2031c4c10119 0xcbc04640698602) (w 0x164c25a84b70036 0x6e00080970672 0x273c3a680e70dcd 0xce404282511336)) (q (w 0x9dc104801119f2 0x133c00c80970002 0x10942a340198002 0x416280190036) (w 0x6400080d28033 0x22401f80628033 0x12bc01c80d9140e 0x64000821306ca)))))) (q (q (q (q (q (w 0x400b80a08037 0x2004028804f03d2 0x1c41688390c36 0x15dc027801b000f) (w 0x4005801911aa 0x32441098034802f 0x1c00b80011626 0x23542bb80010016)) (q (w 0x82003c04f0032 0x5b41a8875312be 0x2f200bc8d5105a 0x316c00b84ef0636) (w 0x402780070022 0x1dda003c0270032 0x5e37587470d12 0x35200dc1e911cd))) (q (q (w 0xd6026882d04a2 0x1fb40ca80ff0165 0x13c0f48001026e 0x17c0d780e0807f) (w 0x13c0f4803f04a2 0x39c3d9403f8002 0x2c3d086f50f2a 0xd60008035007e)) (q (w 0x40a080ff017d 0x9c0158034807f 0x1402003c019000e 0x663b986eb01be) (w 0xb201accf90035 0x1d4c4d388e70fb6 0x1bd43d587250f7e 0x33e400880350f42)))) (q (q (q (w 0x23d403c81f0806b 0x17540aa8195044e 0x50c475809b10c2 0x13c0f484790002) (w 0x13c00c803512b2 0x2c4c67c8011000e 0x6200ac555002a 0x30200cc011006a)) (q (w 0x5446a80190636 0x45898007009e 0x2ed40258758802b 0x20e4312888d19fa) (w 0x5400380170036 0x66000800b009e 0x10ec32980870025 0x1dcc3a386eb1226))) (q (q (w 0x2ed2009c0010016 0x50c47587db0092 0x2dd200dc001009e 0x2d4109805700ce) (w 0x13c0f480010036 0x6400980010016 0x102009c015000e 0x9543ed86630b5a)) (q (w 0x1dfc00b85f104be 0x1dd43b987470dd6 0x8c3dc40178e3e 0x2ed40b586f30f52) (w 0x198c30d88e71106 0x1d6200cc1430fb6 0x1d3c3a686e70046 0x186c33180590032))))) (q (q (q (q (w 0x50c2ea87db0bee 0x9c009401991ce 0x6600c804e8027 0x13c12d80690de5) (w 0x6e4a6888510da 0x8e3a680290dcd 0x640a185d30036 0x5c009801119f2)) (q (w 0x4e00a8007009e 0x90c00680c50381 0x1dc402d80cb0426 0x1ddc027800101ce) (w 0x4c01587730dd6 0x1b8c386802c802b 0xa8c05c80870e16 0x186c4ce82cf05a6))) (q (q (w 0x17542fb80590fb6 0x5e0278001007e 0x66027800100e9 0x37400c8251002d) (w 0x4c00a802b0002 0x19c3cf4007800e 0x2ec04a80d68027 0x1bc200ac04f000e)) (q (w 0x84c009801500ce 0x4013800b0056 0x4003803b0066 0xfdc0c383cc802b) (w 0x5e5af85d3110a 0x253400b80690f3d 0x2d7c2e9886d110a 0x1c01d8011009e)))) (q (q (q (w 0x342421d8060802f 0x5c37a86f30de2 0x8c003803b0022 0x5467c8011004e) (w 0x1e01580070076 0x404b84dd0919 0x15c01c8a84802b 0x4003840f0426)) (q (w 0x1e840f488ea802f 0x342200cc773176a 0x1fac48b401b8ca6 0x8e22387b3134e) (w 0x50c0f4838301c9 0x239c128856d0926 0xa3a00dc01b03d2 0x84475815b04a6))) (q (q (w 0x257c3d580230053 0x6400d87790e4a 0x1ea00dc04f0002 0xd0c02280ff0bd6) (w 0x6400d83ef1602 0x44003804f0192 0x6e0158015002e 0x1d643a98445021d)) (q (w 0x1d3c3a387010e9a 0x54027801b0e36 0x3a41ce80668037 0x50c1c1836a805b) (w 0x239c128856d0926 0xac027802d03d2 0xac00b804f0032 0xd600b80110192))))))))) (q (q (q (q (q (w 0x1eac01180c90051 0x43bc872512be 0x113c0394023809e 0x4401a80228053) (w 0xa4580802b002e 0x4a200dc0070036 0x1d643a9804b03d2 0x1c6c3a787470e9a)) (q (w 0x5600a804f0036 0xc4c06580431b8d 0x6e0008007011e 0x5600d80270029) (w 0xe40038a8500ad 0x245a00dc0010426 0x704014c2fb03ba 0x1ac006846901a2))) (q (q (w 0xd0c00e802f01fe 0x4c00d8409081a 0x84c00580cd0072 0x13c00a80070002) (w 0x3404475402f8056 0xb40f488e704ba 0x4402780c90032 0xac01780110046)) (q (w 0xc8c0084019802a 0x1d4c3a881e918f2 0x1d1c3a680330eae 0xac000804f0032) (w 0x1743bb4019802a 0x942af40238efa 0xfd457b828311ce 0x4cc0f987b704ba)))) (q (q (q (w 0x3240a185d30fe2 0x220c01883de804b 0x940b5830104de 0xdc1ce806f06fa) (w 0x50c2e98885129a 0x8c00880c9009e 0x2b9400880c909ea 0x8e01580150032)) (q (w 0x8c4538bb51105 0x2b94008804f0192 0x8e01580150032 0xc3f98cd90cc5) (w 0x99c2ed809e8007 0x15dc26a800304d6 0x1d3c38d84e90002 0x19b42bd8a648007))) (q (q (w 0x9658c8461044a 0x209c46180050281 0x14a002c66d0cc6 0x9ac13380050b5a) (w 0xc040018759004a 0x1d5c450875100ba 0x1c6c3a787470e9a 0xac57280110046)) (q (w 0x27da001c019002a 0xb3c3b987790ca6 0xfa00ac61b0cc6 0x2b415180150fb6) (w 0x94405f808701a6 0x10c013800d01aa 0xe00080030196 0x6c204844d003d))))) (q (q (q (q (w 0x5600380010426 0x58c12b8099008d 0x5406740198592 0x53401e40158006) (w 0x3a00fc0070006 0x1f6c2fb866313ce 0x44a007c9a70baa 0x1c040c08445000a)) (q (w 0x3c38d86cd0ea2 0x24120801100ee 0x1c0558027002e 0xac00a80030076) (w 0xa200bc04f003e 0x34400e81c101fe 0x1ac006840908d2 0x2c01c80130036))) (q (q (w 0x40198213019a 0x5c0278015000e 0x2e001803b0056 0x1c4043839d00c9) (w 0x7c03b8241001e 0xac001803b009e 0x1d4445085c4801b 0x54004800d0ea6)) (q (w 0x2c0088077002e 0xc01d804f003e 0x52402a40098056 0x2fba003c003000e) (w 0x64010400b9b1a 0x2ed406489a70fbe 0x1e74391879f0f4a 0x7c00a80010016)))) (q (q (w 0xac5728011009e 0x24003803b002e 0x1402e40018006 0x1d343ab875101c6) (w 0x4400a80010e36 0xec00b802b15ca 0x18009000e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h59 h61 h64 h79 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u86 Z1222 86),Z2241,Z3559⟩,⟨Z401,Z1447,(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨(R u15 Z619 15),(R u39 Z1763 39),(R (R Z2883 u55 55) u64 64),Z3944⟩,⟨(R (R Z966 u81 81) u84 84),(R u39 Z2016 39),(R u61 Z3187 61),Z4081⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1286 u81 81) u90 90),(R u109 Z2306 109),Z3617⟩,⟨(R u65 Z441 65),(R (R Z1499 u95 95) u125 125),Z2679,Z3848⟩,⟨Z681,(R u34 Z1813 34),(R u61 Z2931 61),Z3995⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z2085 u45 45),Z3317,(R Z4137 u112 112)⟩⟩,⟨⟨Z194,Z1370,Z2343,Z3683⟩,⟨(R u15 Z524 15),(R u86 Z1540 86),(R u117 Z2745 117),Z3875⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R (R Z1877 u45 45) u53 53),Z2989,Z4032⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u34 Z2137 34),Z3397,Z4165⟩⟩,⟨⟨(R u86 Z287 86),Z1403,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3756⟩,⟨(R Z588 u16 16),(R (R Z1655 u95 95) u128 128),Z2793,Z3917⟩,⟨Z917,(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64),(R Z4056 u112 112)⟩,⟨Z1182,(R (R Z2196 u47 47) u59 59),Z3495,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2253,Z3575⟩,⟨Z405,(R u61 Z1465 61),Z2633,Z3813⟩,⟨(R u15 Z632 15),Z1780,(R Z2906 u128 128),Z3950⟩,⟨(R u18 Z974 18),Z2025,Z3220,Z4097⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1302 18),(R u109 Z2313 109),Z3632⟩,⟨(R u65 Z449 65),Z1504,(R (R Z2696 u84 84) u114 114),Z3860⟩,⟨(R Z695 u16 16),(R u98 Z1827 98),Z2947,Z4013⟩,⟨Z1063,(R u109 Z2102 109),Z3325,Z4141⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1389 u95 95) u123 123),(R u109 Z2361 109),Z3697⟩,⟨(R u15 Z531 15),Z1606,(R (R u117 Z2751 117) u125 125),Z3898⟩,⟨Z815,Z1905,Z2997,Z4036⟩,⟨(R (R Z1150 u7 7) u31 31),(R u98 Z2154 98),Z3439,(R (R Z1150 u7 7) u31 31)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1411,Z2488,Z3762⟩,⟨Z597,(R u34 (R u1 Z1666 1) 34),(R u127 (R u117 Z2834 117) 127),Z3924⟩,⟨Z934,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4062⟩,⟨Z1191,(R Z2219 u123 123),Z3505,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1260,Z2265,Z3582⟩,⟨(R u1 Z417 1),Z1478,(R Z2646 u123 123),Z3826⟩,⟨Z652,(R (R Z1794 u97 97) u103 103),(R Z2910 u128 128),Z3957⟩,⟨(R u18 Z985 18),Z2053,(R (R Z3224 u125 125) u128 128),Z4116⟩⟩,⟨⟨(R Z165 u2 2),Z1341,(R (R u109 Z2323 109) u125 125),Z3639⟩,⟨Z498,Z1516,(R u117 Z2729 117),Z3864⟩,⟨Z718,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z4019⟩,⟨(R u86 (R u82 Z1103 82) 86),(R Z2114 u97 97),Z3335,Z4151⟩⟩,⟨⟨(R u65 Z233 65),Z1394,(R u109 Z2365 109),Z3716⟩,⟨Z547,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2776 u22 22) u53 53),Z3903⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1917 34),(R (R Z3016 u90 90) u114 114),Z4044⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2163 98),Z3462,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1426,(R u34 (R u18 Z2551 18) 34),Z3769⟩,⟨Z608,(R u34 (R Z1729 u2 2) 34),(R u127 (R u117 Z2847 117) 127),(R Z3931 u112 112)⟩,⟨Z940,(R u39 Z1959 39),(R u63 (R u61 Z3128 61) 63),Z4068⟩,⟨Z1202,Z2224,Z3536,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1280,(R Z2274 u112 112),Z3613⟩,⟨(R u1 Z426 1),(R (R Z1495 u95 95) u125 125),Z2670,Z3831⟩,⟨(R u109 Z664 109),(R u34 Z1800 34),(R u61 Z2918 61),Z3981⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z2061 u103 103) u112 112),(R Z3228 u125 125),Z4122⟩⟩,⟨⟨Z185,(R (R Z1364 u31 31) u59 59),(R (R u109 Z2328 109) u125 125),Z3661⟩,⟨(R u15 Z517 15),Z1530,(R u117 Z2736 117),Z3871⟩,⟨Z722,(R u98 Z1841 98),Z2966,Z4026⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u34 Z2128 34),Z3351,Z4157⟩⟩,⟨⟨Z244,Z1399,(R u127 (R u109 Z2420 109) 127),Z3724⟩,⟨(R Z559 u79 79),Z1646,(R u117 (R u86 Z2783 86) 117),Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1924 34),Z3091,Z4049⟩,⟨Z1178,Z2179,Z3467,Z1178⟩⟩,⟨⟨Z386,(R (R Z1441 u84 84) u90 90),Z2594,Z3784⟩,⟨Z615,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2878,Z3938⟩,⟨Z962,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R u61 Z3183 61),Z4075⟩,⟨(R u86 Z1212 86),Z2233,Z3542,(R u86 Z1212 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u86 Z1223 86),Z2242,Z3561⟩,⟨Z402,(R u61 Z1454 61),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u15 Z620 15),(R u39 Z1764 39),(R (R Z2884 u55 55) u64 64),Z3945⟩,⟨(R (R Z967 u81 81) u84 84),(R u39 Z2019 39),Z3194,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1290 18),(R u109 Z2307 109),Z3618⟩,⟨(R u65 Z443 65),Z1500,Z2681,Z3849⟩,⟨Z690,(R u34 Z1814 34),Z2932,(R Z3999 u112 112)⟩,⟨(R u86 Z1057 86),(R Z2089 u45 45),Z3318,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),Z1375,Z2344,Z3684⟩,⟨(R u15 Z525 15),(R u86 Z1541 86),(R (R u117 Z2747 117) u125 125),Z3881⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u117 (R u109 Z1886 109) 117),Z2990,Z4033⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2145 98),Z3399,Z4166⟩⟩,⟨⟨(R u86 Z293 86),Z1404,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3758⟩,⟨(R Z590 u16 16),(R (R Z1656 u95 95) u128 128),(R u86 Z2794 86),Z3918⟩,⟨Z922,(R u98 Z1942 98),Z3111,Z4057⟩,⟨Z1187,Z2198,Z3496,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1236,Z2257,Z3577⟩,⟨Z406,(R u61 Z1466 61),(R Z2641 u123 123),Z3816⟩,⟨(R Z643 u45 45),Z1781,(R Z2907 u128 128),(R Z3952 u112 112)⟩,⟨(R u18 Z981 18),Z2026,Z3221,Z4099⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R u109 Z2315 109),Z3633⟩,⟨(R u65 Z450 65),Z1510,(R (R Z2697 u84 84) u114 114),Z3861⟩,⟨Z698,(R u98 Z1828 98),Z2948,Z4015⟩,⟨(R u117 Z1064 117),(R u109 Z2103 109),Z3327,Z4145⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1390 u95 95) u123 123),(R u109 Z2362 109),Z3703⟩,⟨Z541,Z1617,(R (R u117 Z2752 117) u125 125),Z3900⟩,⟨Z817,(R u34 Z1906 34),Z3003,Z4039⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3445,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1412,(R Z2513 u53 53),Z3763⟩,⟨Z598,(R u34 (R u1 Z1668 1) 34),(R u127 Z2837 127),Z3925⟩,⟨Z935,(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),Z4063⟩,⟨Z1192,(R Z2221 u123 123),Z3506,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1273,Z2269,Z3589⟩,⟨(R u1 Z420 1),Z1479,Z2647,Z3828⟩,⟨(R u109 Z653 109),(R (R Z1795 u97 97) u103 103),(R Z2911 u128 128),Z3958⟩,⟨(R u18 Z986 18),Z2056,(R (R Z3225 u125 125) u128 128),Z4118⟩⟩,⟨⟨Z172,Z1344,(R (R u109 Z2325 109) u125 125),Z3641⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1525 u22 22),(R u117 Z2730 117),Z3866⟩,⟨Z719,(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2117,Z3337,Z4154⟩⟩,⟨⟨(R u65 Z237 65),Z1395,Z2374,Z3719⟩,⟨Z548,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2778 u22 22) u53 53),Z3907⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1918 34),(R (R Z3017 u90 90) u114 114),Z4046⟩,⟨Z1167,Z2166,Z3463,Z1167⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1427,(R u34 (R u18 Z2557 18) 34),Z3771⟩,⟨Z612,(R u98 Z1735 98),(R u127 Z2850 127),Z3934⟩,⟨Z941,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),(R Z4070 u112 112)⟩,⟨(R Z1205 u22 22),Z2228,Z3538,(R Z1205 u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1282 u81 81) u90 90),(R Z2275 u112 112),Z3614⟩,⟨Z429,(R (R Z1496 u95 95) u125 125),Z2671,Z3832⟩,⟨(R Z665 u79 79),(R u34 Z1801 34),(R u61 Z2919 61),Z3983⟩,⟨(R (R Z1048 u22 22) u53 53),(R (R Z2062 u103 103) u112 112),(R Z3229 u128 128),Z4123⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z1366 u31 31) u59 59),Z2329,Z3665⟩,⟨(R u15 Z518 15),(R u86 Z1534 86),(R u117 Z2738 117),Z3872⟩,⟨Z723,Z1850,Z2969,Z4028⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u34 Z2132 34),Z3357,Z4162⟩⟩,⟨⟨(R u86 Z276 86),Z1400,Z2446,Z3726⟩,⟨(R Z560 u79 79),Z1649,(R u117 Z2787 117),Z3914⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64),Z4050⟩,⟨(R Z1179 u95 95),(R (R Z2191 u47 47) u59 59),Z3488,(R Z1179 u95 95)⟩⟩,⟨⟨Z388,(R (R Z1442 u84 84) u90 90),Z2604,Z3787⟩,⟨Z616,Z1746,(R (R Z2880 u55 55) u64 64),Z3939⟩,⟨Z963,Z2011,(R u61 Z3184 61),Z4076⟩,⟨Z1216,Z2235,Z3543,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u86 Z1224 86),Z2247,Z3572⟩,⟨Z403,(R u61 Z1456 61),Z2623,Z3799⟩,⟨(R u15 Z621 15),(R u39 Z1765 39),Z2898,Z3946⟩,⟨(R u18 Z972 18),(R u39 Z2020 39),Z3196,Z4091⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1297 18),(R u109 Z2309 109),Z3619⟩,⟨(R u65 Z446 65),Z1501,Z2690,Z3854⟩,⟨Z691,(R u34 Z1815 34),(R Z2936 u59 59),Z4009⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u109 Z2091 109),Z3321,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),Z1381,Z2345,Z3686⟩,⟨(R u15 Z529 15),Z1542,(R (R u117 Z2748 117) u125 125),Z3895⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u117 Z1888 117),Z2992,Z4034⟩,⟨(R u86 Z1126 86),(R u98 Z2148 98),Z3403,Z4167⟩⟩,⟨⟨Z329,Z1406,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3760⟩,⟨Z593,(R (R Z1657 u95 95) u128 128),(R u86 Z2795 86),Z3922⟩,⟨Z924,(R u98 Z1943 98),Z3112,Z4059⟩,⟨Z1189,(R Z2217 u123 123),Z3498,Z1189⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1247,Z2258,Z3578⟩,⟨(R u1 Z411 1),(R u61 Z1467 61),(R Z2642 u123 123),Z3817⟩,⟨Z650,Z1782,Z2908,Z3953⟩,⟨(R u18 Z983 18),Z2028,Z3222,Z4101⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),(R u109 Z2317 109),Z3635⟩,⟨(R u65 Z452 65),Z1512,(R (R Z2699 u84 84) u114 114),Z3862⟩,⟨Z701,(R u98 Z1829 98),Z2958,Z4017⟩,⟨(R u117 Z1065 117),Z2106,Z3328,Z4147⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),(R u109 Z2363 109),Z3704⟩,⟨Z542,(R (R Z1628 u31 31) u64 64),Z2753,Z3901⟩,⟨Z820,(R u34 Z1910 34),(R (R Z3013 u90 90) u114 114),(R Z4041 u112 112)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u98 Z2158 98),Z3452,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1413,(R u117 Z2525 117),Z3764⟩,⟨Z603,(R u34 (R u1 Z1669 1) 34),(R u127 Z2841 127),Z3926⟩,⟨Z936,(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),Z4064⟩,⟨Z1199,(R Z2222 u123 123),Z3517,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1274,(R Z2271 u112 112),Z3591⟩,⟨(R u1 Z421 1),Z1481,Z2652,Z3829⟩,⟨(R u109 Z654 109),(R (R Z1798 u97 97) u103 103),Z2912,Z3959⟩,⟨Z1023,(R (R Z2058 u103 103) u112 112),(R (R Z3226 u125 125) u128 128),Z4120⟩⟩,⟨⟨Z174,Z1349,(R (R u109 Z2326 109) u125 125),Z3642⟩,⟨Z512,(R u86 Z1528 86),(R u117 Z2732 117),Z3868⟩,⟨Z720,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z4023⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u34 Z2122 34),Z3339,Z4155⟩⟩,⟨⟨(R u65 Z238 65),Z1397,Z2375,Z3721⟩,⟨Z554,Z1643,(R u117 Z2781 117),(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),Z3071,Z4047⟩,⟨(R Z1176 u95 95),Z2170,Z3464,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1430,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z613,(R u98 Z1736 98),Z2859,Z3936⟩,⟨Z960,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4071⟩,⟨(R u86 Z1210 86),Z2229,Z3539,(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1283 u81 81) u90 90),(R u109 Z2303 109),Z3615⟩,⟨(R u65 Z434 65),(R (R Z1497 u95 95) u125 125),Z2673,Z3833⟩,⟨Z671,(R u34 Z1811 34),Z2922,Z3985⟩,⟨(R u86 Z1051 86),Z2064,(R u127 Z3260 127),(R Z4133 u112 112)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1367 u31 31) u59 59),Z2341,Z3670⟩,⟨(R u15 Z519 15),(R u86 Z1535 86),(R u117 Z2739 117),Z3873⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z1852,Z2977,Z4030⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u34 Z2134 34),Z3359,Z4163⟩⟩,⟨⟨(R u86 Z281 86),Z1401,(R (R Z2456 u47 47) u64 64),Z3745⟩,⟨(R Z564 u79 79),(R Z1653 u95 95),(R u117 (R u86 Z2788 86) 117),Z3915⟩,⟨(R u18 Z891 18),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),Z4051⟩,⟨(R Z1180 u95 95),(R (R Z2193 u47 47) u59 59),Z3489,(R Z1180 u95 95)⟩⟩,⟨⟨Z397,(R (R Z1444 u84 84) u90 90),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z617,(R u39 Z1751 39),(R (R Z2881 u55 55) u64 64),Z3941⟩,⟨(R (R Z964 u81 81) u84 84),(R u39 Z2013 39),(R u61 Z3185 61),Z4077⟩,⟨Z1217,Z2236,Z3546,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1228,Z2252,Z3574⟩,⟨Z404,(R u61 Z1457 61),Z2624,Z3800⟩,⟨(R u15 Z630 15),Z1770,Z2904,Z3947⟩,⟨(R u18 Z973 18),(R u39 Z2021 39),(R Z3203 u64 64),Z4095⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1299 18),(R u109 Z2311 109),Z3620⟩,⟨(R u65 Z447 65),Z1503,(R (R Z2695 u84 84) u114 114),Z3858⟩,⟨(R Z694 u16 16),(R u98 Z1826 98),Z2946,Z4011⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u109 Z2096 109),Z3324,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1388 u95 95),(R Z2354 u45 45),Z3688⟩,⟨(R u15 Z530 15),(R u86 Z1546 86),(R (R u117 Z2750 117) u125 125),Z3896⟩,⟨Z814,(R u117 (R u109 Z1898 109) 117),Z2994,Z4035⟩,⟨Z1129,(R u98 Z2151 98),Z3434,Z1129⟩⟩,⟨⟨Z332,Z1407,(R (R Z2461 u16 16) u64 64),Z3761⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),(R u86 Z2799 86),Z3923⟩,⟨Z926,(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),Z4061⟩,⟨Z1190,Z2218,Z3500,Z1190⟩⟩⟩,⟨⟨⟨Z88,Z1248,Z2259,Z3579⟩,⟨(R u1 Z414 1),(R Z1468 u31 31),(R Z2645 u123 123),Z3823⟩,⟨(R u109 Z651 109),Z1792,(R Z2909 u128 128),Z3955⟩,⟨(R u18 Z984 18),Z2031,Z3223,(R Z4115 u112 112)⟩⟩,⟨⟨Z139,(R u18 Z1308 18),(R u109 Z2320 109),Z3637⟩,⟨Z486,Z1513,(R u117 Z2727 117),Z3863⟩,⟨Z713,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),Z4018⟩,⟨(R u117 Z1069 117),(R u109 Z2109 109),Z3333,Z4149⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R u109 Z2364 109),Z3706⟩,⟨Z546,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2767,Z3902⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1916 34),(R (R Z3015 u90 90) u114 114),Z4042⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u98 Z2160 98),Z3460,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1418,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩,⟨Z605,(R u34 Z1723 34),(R u127 (R u117 Z2843 117) 127),Z3929⟩,⟨Z938,Z1955,(R u63 (R u61 Z3125 61) 63),Z4065⟩,⟨Z1200,Z2223,Z3524,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1277,(R Z2272 u112 112),Z3602⟩,⟨(R u1 Z424 1),Z1490,Z2654,Z3830⟩,⟨(R u109 Z663 109),Z1799,(R u61 Z2917 61),Z3960⟩,⟨Z1037,(R (R Z2059 u103 103) u112 112),(R (R Z3227 u125 125) u128 128),Z4121⟩⟩,⟨⟨Z176,(R (R Z1363 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3644⟩,⟨(R u15 Z513 15),Z1529,(R u117 Z2733 117),Z3870⟩,⟨Z721,(R u98 Z1840 98),Z2965,(R Z4025 u112 112)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u34 Z2125 34),Z3341,Z4156⟩⟩,⟨⟨(R u65 Z239 65),Z1398,(R Z2381 u112 112),Z3722⟩,⟨Z558,Z1644,(R u117 Z2782 117),Z3910⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1923 34),Z3086,Z4048⟩,⟨(R Z1177 u95 95),Z2174,Z3465,(R Z1177 u95 95)⟩⟩,⟨⟨Z384,Z1439,(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z614,(R u98 Z1739 98),Z2875,Z3937⟩,⟨Z961,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3177,Z4073⟩,⟨(R u86 Z1211 86),Z2230,Z3540,(R u86 Z1211 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1285 u81 81) u90 90),(R u109 Z2304 109),Z3616⟩,⟨(R u65 Z440 65),(R Z1498 u125 125),Z2678,Z3847⟩,⟨Z680,(R u34 Z1812 34),(R u61 Z2930 61),Z3987⟩,⟨(R u86 Z1052 86),Z2067,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4135 u112 112)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1369,Z2342,Z3680⟩,⟨Z522,Z1536,(R u117 Z2742 117),Z3874⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1856 39),Z2978,Z4031⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u34 Z2135 34),Z3395,Z4164⟩⟩,⟨⟨(R u86 Z283 86),Z1402,(R (R Z2457 u16 16) u47 47),Z3747⟩,⟨Z565,(R (R Z1654 u95 95) u128 128),(R u117 (R u86 Z2789 86) 117),Z3916⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),Z4054⟩,⟨(R Z1181 u95 95),(R (R Z2195 u47 47) u59 59),Z3493,(R Z1181 u95 95)⟩⟩,⟨⟨Z400,(R (R Z1446 u84 84) u90 90),(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨Z618,(R u39 Z1752 39),(R Z2882 u55 55),Z3943⟩,⟨(R (R Z965 u81 81) u84 84),(R u39 Z2014 39),(R u61 Z3186 61),Z4078⟩,⟨Z1218,Z2240,Z3553,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
