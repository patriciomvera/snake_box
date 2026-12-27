import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2541410 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62126769446959) (lf 119311441748119) (lf 25636634718)) (node (lf 95667176464518) (lf 1499191) (lf 14967070935) (lf 3522871)) (node (lf 6107127819) (lf 16980025501) (lf 59930564976683) (lf 3539313)) (node (lf 11879653543) (lf 14832738507) (lf 64329148555315) (lf 105565330604086))) (node (node (lf 11208351879) (lf 132504104607919) (lf 16711885015) (lf 3482023)) (node (lf 3422773267) (lf 35737953558581) (lf 63229100089443) (lf 3195205)) (node (lf 14832378013) (lf 106115288670369) (lf 1062978719843958954) (lf 3375485)) (node (lf 10994736874783114616842) (lf 14027399313) (lf 2007157) (lf 133053390143546))) (node (node (lf 2885804043) (lf 63225475784723) (lf 120410684874907) (lf 3359007)) (node (lf 188435) (lf 106115288719529) (lf 128108608643239) (lf 3490135)) (node (lf 1482921) (lf 126457260597382) (lf 139104396091597) (lf 105562780467216)) (node (lf 3288703019) (lf 120410953375891) (lf 139104933028053) (lf 1966192))) (node (node (lf 9887797121271134789642) (lf 837769598330101906) (lf 139103053766869) (lf 3309867)) (node (lf 5972877321) (lf 102816351084699) (lf 66528037642281) (lf 3309929)) (node (lf 127004935774343) (lf 58829979623499) (lf 13577380161132188991568) (lf 119857237147676)) (node (lf 1360113478899384334) (lf 14832804051) (lf 136905574121688) (lf 138553095848026)))) (node (node (node (lf 9799024774) (lf 62126769446953) (lf 999917878962176198) (lf 8658067569)) (node (lf 10035389073414974177288) (lf 1396146674501730326) (lf 14967054497) (lf 3473723)) (node (lf 102814874558603) (lf 1135012671697289372) (lf 1630362445917274154) (lf 3506547)) (node (lf 12416589993) (lf 14027432077) (lf 1666395641519816754) (lf 126456051843126))) (node (node (lf 13356032135) (lf 132503030833297) (lf 1117012018962530504) (lf 3522823)) (node (lf 12013723795) (lf 4362543159) (lf 15705358563) (lf 3342661)) (node (lf 1288081172219478030) (lf 1679561) (lf 68726792478797) (lf 3539325)) (node (lf 129204361732267) (lf 1728595) (lf 68727329415253) (lf 117660629778496))) (node (node (lf 9597722763) (lf 11289668611578937106450) (lf 999920078253801626) (lf 3490079)) (node (lf 5838921751) (lf 136902151184553) (lf 1071984270166999238) (lf 3490139)) (node (lf 30239724216359) (lf 7047028807) (lf 1080994218401956012) (lf 126453501706256)) (node (lf 15906218155) (lf 981902380739747986) (lf 1135041812513849524) (lf 119861129461846))) (node (node (lf 1171471) (lf 1482805) (lf 16980353229) (lf 3457327)) (node (lf 1261056277933637640) (lf 12953542813) (lf 132506789404841) (lf 3441003)) (node (lf 127005875298439) (lf 120410282221707) (lf 132507192107217) (lf 133051376877596)) (node (lf 1071953480082866342) (lf 16443449557) (lf 136904768684216) (lf 136354877866086)))) (node (node (node (lf 4764917767) (lf 91882494582086001678942224) (lf 999917328870719638) (lf 8657969217)) (node (lf 7674638247921714299016) (lf 101717107859607) (lf 14832771233) (lf 3375425)) (node (lf 120409073868939) (lf 175926222979120) (lf 130307900334283) (lf 3252619)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 134706483716275) (lf 138550679928886))) (node (node (lf 92918464454791) (lf 132504104607889) (lf 51133398212635) (lf 3457297)) (node (lf 14161436819) (lf 4362543157) (lf 57731273482279) (lf 3162443)) (node (lf 1288081172219478030) (lf 1630279) (lf 13429734148749316948012) (lf 3441023)) (node (lf 102816082649227) (lf 63227757748243) (lf 13724918087124272185396) (lf 131954281152576))) (node (node (lf 13624270987) (lf 100617462112403) (lf 68725718605909) (lf 3227941)) (node (lf 118209782145171) (lf 1531963) (lf 1071983720075411622) (lf 3162467)) (node (lf 56628540203047) (lf 14564335817) (lf 16175194343) (lf 136349106503696)) (node (lf 1941677) (lf 1744981) (lf 13872528070710125199448) (lf 133055269191766))) (node (node (lf 3154255887) (lf 7852204085) (lf 139103053652125) (lf 3162419)) (node (lf 3959660571) (lf 12550774941) (lf 136905372803241) (lf 3244397)) (node (lf 1035927981128999046) (lf 128656552321162) (lf 132507057660081) (lf 1425454)) (node (lf 1450033) (lf 48934106587159) (lf 1711438235534524508) (lf 136355146301546)))) (node (node (node (lf 10134560903) (lf 106114751783081) (lf 8120901705) (lf 3293443)) (node (lf 3422724115) (lf 828762948696850582) (lf 122060556337312) (lf 3506497)) (node (lf 1279038238836817932) (lf 1441222253865271344) (lf 131407411765419) (lf 3473785)) (node (lf 58827831877675) (lf 16174948557) (lf 134156727894194) (lf 119859250413626))) (node (node (lf 109962438189190) (lf 1466419) (lf 12765570287405265141786) (lf 3424537)) (node (lf 117110136283283) (lf 8120705081) (lf 1612345848116068390) (lf 3359063)) (node (lf 12953329809) (lf 118210990497927) (lf 132507057873069) (lf 85771570872336)) (node (lf 837765199746654346) (lf 118211795902611) (lf 136905641320661) (lf 1753174))) (node (node (lf 7453250302387237781643) (lf 102816619585683) (lf 14832853205) (lf 3309863)) (node (lf 117659959222418) (lf 1414162721943142426) (lf 62129454243881) (lf 3424615)) (node (lf 100617059377319) (lf 14564270217) (lf 16040911023) (lf 102265050841116)) (node (lf 26941189316623) (lf 7852466261) (lf 136905641238745) (lf 128657491050586))) (node (node (lf 96216999387275) (lf 16443154611) (lf 778331) (lf 3408183)) (node (lf 50031738724379) (lf 16980123829) (lf 1080992019110232232) (lf 3408241)) (node (lf 7046766631) (lf 7315497035) (lf 1085498367919390896) (lf 131953073193006)) (node (lf 35737416622121) (lf 12617996333166656798742) (lf 16980549853) (lf 138554572243056))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 119311441649815) (lf 1958111)) (node (lf 95667109314694) (lf 31339772796967) (lf 14967087321) (lf 3359035)) (node (lf 6107389979) (lf 16979959965) (lf 58830516477995) (lf 3359091)) (node (lf 12416524455) (lf 15906480331) (lf 64329148424243) (lf 1490998))) (node (node (lf 13355835527) (lf 132503030849681) (lf 136903762043081) (lf 3514795)) (node (lf 5570256915) (lf 3825655861) (lf 194620672491619) (lf 3227973)) (node (lf 8117288054694580748428) (lf 106115221553312) (lf 1071985919098699946) (lf 3391869)) (node (lf 10994736881380184383498) (lf 132505178546321) (lf 68727597867123) (lf 136351925076026))) (node (node (lf 5033287691) (lf 32439284424723) (lf 999920078253867210) (lf 3408159)) (node (lf 188423) (lf 136902151184567) (lf 131407277777063) (lf 3539287)) (node (lf 1482925) (lf 1646665) (lf 139104396091565) (lf 1179664)) (node (lf 7315267629) (lf 133605092909203) (lf 139104933028021) (lf 1982578))) (node (node (lf 95117487743115) (lf 1089973376620331187) (lf 139103053766861) (lf 3359023)) (node (lf 3825377289) (lf 102816283967642) (lf 13282196226605859799080) (lf 3342697)) (node (lf 100617059360903) (lf 1486237360156401674) (lf 13577380161132188991536) (lf 126454307012636)) (node (lf 1360112928808026126) (lf 16443416787) (lf 136905574121656) (lf 128658296356966)))) (node (node (node (lf 1105927) (lf 62125695639569) (lf 999917878962176150) (lf 8658067521)) (node (lf 10035389090457605750792) (lf 1396146124410372118) (lf 14966988961) (lf 3506491)) (node (lf 120407060603019) (lf 1135009372759752860) (lf 1630361895557480490) (lf 3539315)) (node (lf 15637815465) (lf 15906611405) (lf 1666395641519685682) (lf 128655075131446))) (node (node (lf 7305658333200028598407) (lf 106114751733905) (lf 1794139) (lf 3244301)) (node (lf 14161207443) (lf 66524816023607) (lf 16242229475) (lf 3162439)) (node (lf 157236471218198) (lf 1745097) (lf 68726792478765) (lf 3359103)) (node (lf 102815948431499) (lf 47834460741651) (lf 68727329415221) (lf 119859653066816))) (node (node (lf 11476770955) (lf 11289920813158069854226) (lf 990912328639266970) (lf 3522847)) (node (lf 3691175955) (lf 864792845495992488) (lf 1071984270166999206) (lf 3539291)) (node (lf 56628003282983) (lf 14027399367) (lf 1135037413930401964) (lf 128652524994576)) (node (lf 1450157) (lf 1089988771796639890) (lf 1135043461982617780) (lf 126458199326806))) (node (node (lf 1140973579) (lf 3825639475) (lf 14832738461) (lf 3522863)) (node (lf 1269787) (lf 16980123835) (lf 136904835915977) (lf 3457387)) (node (lf 819750800968704134) (lf 129206375243915) (lf 132507192074449) (lf 136349911810076)) (node (lf 1071953480082866318) (lf 16443482325) (lf 2072701) (lf 138553901154406)))) (node (node (node (lf 4765048839) (lf 106114751783085) (lf 1777753) (lf 3162371)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 14564335777) (lf 3408193)) (node (lf 837755303000948874) (lf 1441222253865271344) (lf 130307900137643) (lf 3375481)) (node (lf 8560118009301034123400) (lf 1712209) (lf 134706483585203) (lf 105565599039546))) (node (node (lf 110512261177481) (lf 7084346957107568115856) (lf 12765570287955625001034) (lf 3490065)) (node (lf 1946329107) (lf 66524816023605) (lf 56631493189671) (lf 3342667)) (node (lf 106113677893777) (lf 56630687883271) (lf 13429788193594314162220) (lf 3473791)) (node (lf 129205167055019) (lf 12470404365078758055954) (lf 13724936101522781667380) (lf 133053792796736))) (node (node (lf 11476885643) (lf 133602945179827) (lf 68725718605853) (lf 3260709)) (node (lf 118209782145159) (lf 172627285393450) (lf 1908841) (lf 3342691)) (node (lf 56628003266567) (lf 15638077641) (lf 16175194287) (lf 138548129792016)) (node (lf 1433647) (lf 6241820755) (lf 13872528070710125199416) (lf 136353804124246))) (node (node (lf 3154239499) (lf 11363716797751741530132) (lf 9298154428528259072156) (lf 3309875)) (node (lf 6107144219) (lf 16980074669) (lf 132506789159081) (lf 3342701)) (node (lf 1035927981531652230) (lf 1679437) (lf 132506789224625) (lf 117659421818926)) (node (lf 35737416622125) (lf 47834326425623) (lf 1711438235534458972) (lf 138554169589866)))) (node (node (node (lf 11208302727) (lf 97318524493969) (lf 14564384981) (lf 3326211)) (node (lf 1812127763) (lf 101167352037526) (lf 122060287901856) (lf 3522881)) (node (lf 1279072873654468628) (lf 12953526449) (lf 1071986469458690250) (lf 3539321)) (node (lf 32438747488267) (lf 14027432081) (lf 134156727763122) (lf 126456320278586))) (node (node (lf 109962438246537) (lf 32439284441139) (lf 121510733439179) (lf 3522841)) (node (lf 98966516703378) (lf 8120639529) (lf 1612345298024710182) (lf 3408215)) (node (lf 105563922071696) (lf 127008023044231) (lf 139104127639757) (lf 95667175669776)) (node (lf 1053937981860438154) (lf 133605361361107) (lf 136905641320629) (lf 1785946))) (node (node (lf 15944059559947) (lf 133603213631667) (lf 14832853197) (lf 3326247)) (node (lf 117659959222406) (lf 12550824107) (lf 66527500755017) (lf 3457383)) (node (lf 127005338443943) (lf 15638012041) (lf 1080995317913796782) (lf 105563585773596)) (node (lf 25841409253391) (lf 7852499029) (lf 136905641238713) (lf 131956025983066))) (node (node (lf 96216999387271) (lf 1515701) (lf 778327) (lf 3424567)) (node (lf 3959644179) (lf 12953428125) (lf 1117020816129196200) (lf 3441009)) (node (lf 3825606697) (lf 6241787981) (lf 1085498367650955440) (lf 136351119769646)) (node (lf 26941189333009) (lf 12617996332616565440534) (lf 16980484317) (lf 136355683172466))))) (node (node (node (node (lf 1204359) (lf 62126769446957) (lf 122609976631447) (lf 1949918)) (node (lf 44533509398543) (lf 1396146674501828646) (lf 14967087313) (lf 3391803)) (node (lf 102814874558611) (lf 1135012671697354924) (lf 1630362445917470794) (lf 3391859)) (node (lf 11342766217) (lf 14832771277) (lf 63228563054643) (lf 117659958689846))) (node (node (lf 11208417415) (lf 106114751766673) (lf 16711885013) (lf 3547567)) (node (lf 82814444134824463330082835) (lf 66524279136309) (lf 194621209362531) (lf 3260741)) (node (lf 1812127759) (lf 696397) (lf 1941613) (lf 3416479)) (node (lf 102816082665643) (lf 16174948497) (lf 66528306159701) (lf 138550948364346))) (node (node (lf 2885902347) (lf 63225878470707) (lf 8191345281055680184474) (lf 3440927)) (node (lf 450583) (lf 136901614297257) (lf 131407143526599) (lf 3359067)) (node (lf 12081004712) (lf 5436416071) (lf 132507057627309) (lf 117657408552976)) (node (lf 11879686315) (lf 133605361344659) (lf 136905641074869) (lf 2031736))) (node (node (lf 112710479093899) (lf 1089971177462849682) (lf 16980353237) (lf 3408175)) (node (lf 1261056275651919880) (lf 12953542837) (lf 136905372803303) (lf 3359083)) (node (lf 127005875364007) (lf 1486246156249423882) (lf 13577380161132188794928) (lf 128653330300956)) (node (lf 131403519221927) (lf 14295916693) (lf 136905573990584) (lf 131956831289446)))) (node (node (node (lf 2617368583) (lf 62126769446929) (lf 972895731106496662) (lf 8658034801)) (node (lf 6493974569610265067656) (lf 101717107957927) (lf 14832836817) (lf 3522875)) (node (lf 120409073885339) (lf 1135012671294636188) (lf 131407546245347) (lf 3277173)) (node (lf 12416524425) (lf 14832738445) (lf 1666395090623021106) (lf 131953610063926))) (node (node (lf 1140924423) (lf 132504104607913) (lf 51133398278219) (lf 3244303)) (node (lf 12013756563) (lf 3825655849) (lf 16242262243) (lf 3211591)) (node (lf 157236471218190) (lf 1745101) (lf 68727060930637) (lf 3383707)) (node (lf 129205167038635) (lf 63227623530515) (lf 68727597867093) (lf 126456722931776))) (node (node (lf 10403045515) (lf 11289920815357093109778) (lf 999919527894007962) (lf 3178789)) (node (lf 3691175943) (lf 1116994424628740264) (lf 1044962122311188646) (lf 3318163)) (node (lf 56628540153895) (lf 14564270279) (lf 1135039063399170220) (lf 131951059927056)) (node (lf 15906250925) (lf 1089990970819895442) (lf 2039929) (lf 128657222615126))) (node (node (lf 1140973575) (lf 3557187605) (lf 16980353181) (lf 3211569)) (node (lf 1946378259) (lf 12550840477) (lf 136904835915945) (lf 3539307)) (node (lf 1035927981531660455) (lf 129207314768011) (lf 132507057856721) (lf 138548935098396)) (node (lf 1071953480082833550) (lf 9003002018649834406036) (lf 14020102025498824900700) (lf 131957099724906)))) (node (node (node (lf 79187223900077411688054791) (lf 97318524526737) (lf 8120901719) (lf 3187075)) (node (lf 7674638256168252850312) (lf 101167352135846) (lf 122060556402896) (lf 3440961)) (node (lf 981870491076804746) (lf 175930450911288) (lf 131407411962059) (lf 3424633)) (node (lf 1400875) (lf 62127843418129) (lf 133605898215603) (lf 1523770))) (node (node (lf 92368641532038) (lf 8855301943827497320616) (lf 12765570287955625000986) (lf 3522833)) (node (lf 3557007381) (lf 8120639541) (lf 1612345848116297798) (lf 3293523)) (node (lf 10805813393) (lf 1468220762355195910) (lf 139104396091627) (lf 3506559)) (node (lf 129204361715851) (lf 120410953392339) (lf 13724936103172250435636) (lf 136352327729216))) (node (node (lf 13624369291) (lf 133603213615283) (lf 68725718556701) (lf 3309861)) (node (lf 100065692762246) (lf 172627285393434) (lf 66528037642343) (lf 3359079)) (node (lf 56628540137479) (lf 14027399305) (lf 16040943847) (lf 95667980976156)) (node (lf 26941189349415) (lf 7852433491) (lf 13872528070710125068344) (lf 138552827412566))) (node (node (lf 3154239495) (lf 12416622771) (lf 1826911) (lf 3522869)) (node (lf 50029725442067) (lf 16980074653) (lf 136904835670185) (lf 3285391)) (node (lf 1384489) (lf 5436448843) (lf 1085498367919587536) (lf 119858445107246)) (node (lf 26941189365777) (lf 103366625961301253300994070) (lf 139104664527069) (lf 133057014022256)))) (node (node (node (lf 13355786375) (lf 132503030849705) (lf 136903762043093) (lf 3350935)) (node (lf 3422740499) (lf 100617260679318) (lf 120960776274080) (lf 3547567)) (node (lf 1279072873654468620) (lf 12953526433) (lf 1071986469458690218) (lf 3187075)) (node (lf 58827831894059) (lf 132505178579089) (lf 1099011914909499570) (lf 128655343566906))) (node (node (lf 1138699) (lf 63225610018867) (lf 121510733439131) (lf 3391773)) (node (lf 116560313360530) (lf 106115288719541) (lf 131407277777123) (lf 3424599)) (node (lf 160532187676712) (lf 126458200129735) (lf 139104127639725) (lf 100065222246416)) (node (lf 1053944578930204810) (lf 120410819158163) (lf 139104664576213) (lf 1884262))) (node (node (lf 24740957921293) (lf 133602945163411) (lf 16980353243) (lf 3162411)) (node (lf 5972877333) (lf 12550824091) (lf 66527500754985) (lf 3539303)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 1974385) (lf 1277980)) (node (lf 1360113478899417126) (lf 102762974726248130400632852) (lf 136905641107641) (lf 133055537627226))) (node (node (lf 79174434898054) (lf 16443187381) (lf 1827035) (lf 3473719)) (node (lf 6107127827) (lf 16980123821) (lf 1117024664621220008) (lf 3457393)) (node (lf 7046832169) (lf 7315628109) (lf 1085497268139327664) (lf 138550143057966)) (node (lf 62125695688745) (lf 122610110882003) (lf 139104597410012) (lf 138554706460786))))) (node (node (node (node (lf 1204363) (lf 62125695672337) (lf 118211661586583) (lf 8658067577)) (node (lf 10035244958226898321416) (lf 1396146674501828630) (lf 14967054545) (lf 3440955)) (node (lf 120407060603027) (lf 1135012671697354908) (lf 1630362445917470762) (lf 3424627)) (node (lf 15637749927) (lf 15906513101) (lf 1666395641519816786) (lf 119858981978166))) (node (node (lf 13355901063) (lf 132504104607917) (lf 16711885001) (lf 3383707)) (node (lf 10403111059) (lf 35737953558569) (lf 133606435250403) (lf 3293509)) (node (lf 157231907782670) (lf 178126521466952) (lf 68727060930667) (lf 3441021)) (node (lf 96218878664843) (lf 1080978823225868432) (lf 66528306159669) (lf 1572928))) (node (node (lf 5033385995) (lf 63225610002451) (lf 999920078253867162) (lf 3473695)) (node (lf 712727) (lf 136902151184565) (lf 131407143526567) (lf 3391835)) (node (lf 1368103) (lf 5973286983) (lf 139104127393965) (lf 119856431841296)) (node (lf 1417387) (lf 1089990970954121427) (lf 1117027414004367540) (lf 2064508))) (node (node (lf 918828892453707914) (lf 1089973376486105234) (lf 14832803997) (lf 3440943)) (node (lf 1261056277933637652) (lf 12953542829) (lf 132506789404873) (lf 3391851)) (node (lf 127005338427527) (lf 129207314784459) (lf 13577380161131920359472) (lf 131951865233436)) (node (lf 792729753094504590) (lf 14832836821) (lf 1121530463204868280) (lf 133056342933606)))) (node (node (node (lf 4764852231) (lf 91880723694654925561987088) (lf 999917878962077846) (lf 8658034753)) (node (lf 7674566190327676371080) (lf 101717107957911) (lf 14832836769) (lf 3350935)) (node (lf 120409073868947) (lf 1581121) (lf 131407546245323) (lf 3342709)) (node (lf 15637881001) (lf 15906480269) (lf 134706483716307) (lf 136351656640566))) (node (node (lf 4899086345) (lf 132503030800529) (lf 51133398278171) (lf 3375377)) (node (lf 14161240211) (lf 8120639543) (lf 1892455) (lf 3342663)) (node (lf 157236471185422) (lf 14228750536) (lf 68727060930605) (lf 3408255)) (node (lf 129204227498123) (lf 63228026216531) (lf 68727597867061) (lf 128655746220096))) (node (node (lf 11476787339) (lf 102816619602099) (lf 1810525) (lf 3195173)) (node (lf 5838921751) (lf 1116998273120764072) (lf 1071984270166769830) (lf 3514795)) (node (lf 30239724199943) (lf 15638012103) (lf 16175194347) (lf 133050571571216)) (node (lf 1417357) (lf 1089990970954113170) (lf 66528306077753) (lf 131955757547606))) (node (node (lf 25839664226311) (lf 7852171315) (lf 139103053717661) (lf 3244337)) (node (lf 1946378251) (lf 16980074677) (lf 136905372803273) (lf 3178861)) (node (lf 1035923583082487942) (lf 119860459298954) (lf 132507057856689) (lf 105564793733166)) (node (lf 1071952929991475342) (lf 1761367) (lf 1711438235534524524) (lf 133056611369066)))) (node (node (node (lf 9597689991) (lf 132503030849709) (lf 8120901717) (lf 3227907)) (node (lf 7674638256168252833928) (lf 101167352135830) (lf 122060556402848) (lf 3473729)) (node (lf 981886983751221386) (lf 175930450911280) (lf 131407411962027) (lf 3449251)) (node (lf 58827026571307) (lf 62127843385361) (lf 134156727894226) (lf 117660227125306))) (node (node (lf 109960827576454) (lf 8855234388183685070992) (lf 12765570287955624935450) (lf 3424531)) (node (lf 5704491029) (lf 4362543145) (lf 1612345848116297766) (lf 3391829)) (node (lf 12953329821) (lf 127008023060679) (lf 132507057873101) (lf 3539327)) (node (lf 129205167022219) (lf 133605092925651) (lf 139104933028083) (lf 138551351017536))) (node (node (lf 13624500363) (lf 133602810945683) (lf 68725718491165) (lf 3326245)) (node (lf 117657878806662) (lf 172627285327898) (lf 62129454243913) (lf 3408231)) (node (lf 10847144912192706764806) (lf 15638143177) (lf 16040943791) (lf 100066027552796)) (node (lf 26941189349391) (lf 6241853525) (lf 13872528070709319761976) (lf 126458467762266))) (node (node (lf 9961448974183116652550) (lf 1482931) (lf 6376087639) (lf 3359031)) (node (lf 50029725442059) (lf 12953493661) (lf 1117024664621465768) (lf 3375473)) (node (lf 3825541159) (lf 6241755211) (lf 1085498367919587504) (lf 126455514972206)) (node (lf 62125695688749) (lf 12617996333166656897046) (lf 16980549869) (lf 136355548954736)))) (node (node (node (lf 10134610055) (lf 106114751783057) (lf 14564384969) (lf 3449251)) (node (lf 5570224147) (lf 1515577) (lf 1859683) (lf 3178821)) (node (lf 10805813403) (lf 12953460897) (lf 1071986469458493610) (lf 3219847)) (node (lf 58827026554891) (lf 16174948553) (lf 133605831098546) (lf 131953878499386))) (node (node (lf 1812062219) (lf 63225878454323) (lf 122610245066955) (lf 3522845)) (node (lf 1237015) (lf 136901614297269) (lf 128108608643271) (lf 3473751)) (node (lf 1417385) (lf 117661167575174) (lf 130307900154029) (lf 102264245534736)) (node (lf 1417261) (lf 133605361377491) (lf 139104664576181) (lf 1917034))) (node (node (lf 42333143965709) (lf 133603213598867) (lf 14832853149) (lf 3244331)) (node (lf 3825393673) (lf 12550758555) (lf 66528037642313) (lf 3178857)) (node (lf 127005875314855) (lf 1663051) (lf 62129722695729) (lf 117658213859356)) (node (lf 1360113478899417102) (lf 14564368595) (lf 136904835801273) (lf 136354072559706))) (node (node (lf 95667176464522) (lf 2007221) (lf 1827031) (lf 3506487)) (node (lf 3959644171) (lf 16980123805) (lf 1925227) (lf 3482023)) (node (lf 7046897705) (lf 14027432139) (lf 1990771) (lf 102266795671606)) (node (lf 35737416622097) (lf 119311441748167) (lf 1056863) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dba400c3bf0811 0x1d023b7c203041a 0x1cee3b7873b0402 0x1b523b7c351065d) (w 0x1cb432046d58e5a 0x4ac402c6911007 0x1b6438b8666900f 0x202639686908ccf)) (q (w 0x1a6a405c1030255 0x188c34c469b8c4a 0x1c5234cc6490632 0x203e34a880d8e2e) (w 0x1bee38a87170df5 0x198a38ac4a70991 0x204638986638e5a 0x1802409c4d50ba1))) (q (q (w 0x1caa40ac6270e56 0x1cb434148178e5a 0x206631086da8d07 0x60c14b481b8976) (w 0x205c389481d853a 0x204c40fc601102f 0x208e0c384fc9043 0x1bda412c37f0edd)) (q (w 0x189432548278e5a 0x18ce36786328c97 0x772414c1b303dd 0x198c37b482b82a2) (w 0x20be1008318905b 0x188c418c7350c01 0x1bfc32348338c92 0x2fc14b48358cd2)))) (q (q (q (w 0x20e6081812c906f 0x2241dc19d03bd 0x1c74338483d84be 0x4f4125864d0ce3) (w 0x20fe15582848497 0x17ba420c27d0b95 0x158a421c6070b5e 0xe2422c1fd09c2)) (q (w 0xd4420748478036 0x1bec2b148498696 0x14428f484b8bae 0x85c29c884d83d6) (w 0x20d4096484f8352 0x214e13a826090a3 0x15d242ac6830d21 0xf7c41248578a6a))) (q (q (w 0x112422384970932 0x594265485988fa 0xc5c402812e90b7 0x1edc17487a490bb) (w 0xbfc17a879290bf 0x13bc2f0485f90be 0x189e313872090c3 0x126a431c22d0645)) (q (w 0x187c33d4865873e 0x19ee31386408c3f 0x219e39187250d25 0x41e083810b0011) (w 0x1a12362c72d0d89 0x21ae32188698e4a 0x22436c1070f31 0x21b4082c1050212))))) (q (q (q (q (w 0x21be362872090db 0xc9c438c61d0d51 0x1cc430048738cae 0x11a4232832e8e63) (w 0x21de310866890eb 0x1ee243cc69703c2 0x1cb433b487b88f6 0x203e40785d48cef)) (q (w 0x21f614486770d21 0x110a43fc23905a9 0x11f422e8499104a 0x1af638b86bc9103) (w 0x1cb435c48838c8a 0x1902442c7130d73 0x1912320c567104e 0x189438048278c3e))) (q (q (w 0x1bfc39948878ace 0x784444c6010cd2 0x2236312866a9117 0x118c197488f83c2) (w 0x224e39287229123 0x512311c6230c91 0x8640a24649830e 0x225e1098144912b)) (q (w 0x195a44cc69f064d 0x179230ec13d0c3a 0x11fc30246578b6e 0x225e10c88969137) (w 0x17942f485bb0c91 0x22760d880088c93 0x147a44fc3c10815 0x21a433c48a18366)))) (q (q (q (w 0x22962db85989147 0x1aec453c7250d8d 0x182c30387b49153 0xcbc1cc84949157) (w 0x17a42e084ef10ea 0xe7c43a48ad8bca 0x22c62db85e0915f 0x22ce30686110f69)) (q (w 0x22d63e784e50f95 0x22de0ad84e9099d 0x19a43108647025d 0x225c13b82948cd3) (w 0x11e43e448b982ca 0x156426748bb88f6 0x5940f748bd82ca 0xc5c404872a917f))) (q (q (w 0x135425c472b8c02 0x1a6634c812e9013 0x15d2334c66903c1 0x61c2bd48c18a8a) (w 0x15dc1a984fa9187 0x3c43b148c58af2 0x1b3c39a48c78f36 0x2326419812e8e6b)) (q (w 0x232e1a883570af5 0x1532466c6210df9 0x1cb437248cf870e 0x23460ce82d68dcb) (w 0xb3609f81430599 0xc62469c1ff0631 0x17fc0ff887990f2 0x1c1e38b870691ab)))))) (q (q (q (q (q (w 0x1cb438148d78d0e 0x15dc1c3854a8e5b 0xe041b848d98af6 0x8ca46dc447089a) (w 0x60c0b642338312 0x17c4433831491bb 0x1c14392867891bf 0x189e313870291c3)) (q (w 0x9ec18547038be2 0x239638985d691c7 0x239e17181c70375 0x1934474c71d0c25) (w 0x67c475c13d0002 0x1c9438248ed832e 0x23be39687128e0b 0x1eba478c19d03c5))) (q (q (w 0x2479c7f10556 0x1be2309c6150c26 0x16842f746159126 0x23d62d1858a8df3) (w 0x23de34287250cc9 0xb5a47cc2a90629 0x504185485590aa 0x1dea47ec13f11f7)) (q (w 0xa2247fc7a3033a 0x91416c490182a2 0x1896312868c9207 0x12ea346c5a30be1) (w 0x1a0c390490582a2 0x241e310867c8d07 0x242602980550a45 0x148a485c8e10b15)))) (q (q (q (w 0x2392028c04f00a2 0x13542eb48e589aa 0x243e29a851c921b 0x17f2310c6210d2d) (w 0x188437e49118b42 0x244e29a85fc8c43 0x2242408c8110bad 0x2246221846188c2)) (q (w 0x1baa48ac10f088d 0x9fc2fe46eb8dfe 0x71c0e581ea922f 0x246e0c081ea9233) (w 0x171a36dc9070db5 0xb52483c5fd04fe 0x1c94373491d848a 0x142a48fc6790dcf))) (q (q (w 0x189416949218942 0x249627385749247 0xa12416c82d03bd 0x1c74358492782a2) (w 0x24a62d187c68d63 0x25a495c4d30bad 0x7fc3a6492d86b2 0x24be0e982010ef2)) (q (w 0x17ca486c5ff1219 0x65417149318a4e 0x24d615787b49267 0x102c49bc34d0681) (w 0xefc22649398822 0x24f629385649277 0x1b6249fc48f0815 0x116c19746d98e2e))))) (q (q (q (q (w 0x106c22c84949283 0x251622d84429287 0x251e01280290821 0x111a4a4c3e7065d) (w 0xe04223493f927e 0x15e40c584fa9297 0xd64197494d8aea 0x107c197494f87d2)) (q (w 0xd2c19749518836 0x254e24a840f06fe 0x17524aac427065d 0x8e414e495791de) (w 0x256e09f82ce92b3 0x168c2ea88ef0b15 0x257e2aa84aa92bb 0xf8419749618a42))) (q (q (w 0x17a413e85c892c7 0x11644a049658bc2 0x25a623a860492cf 0x1752447c88f0e35) (w 0x12843d7496b882a 0x228c143496d8f5a 0x134c2d085e09147 0x1bdc39085630bda)) (q (w 0x9d4165496f8bfe 0x17940c784f892e3 0x62c2f449738bc2 0x25de258856292eb) (w 0x19ae26a88870cd5 0xa5c443c18302dd 0x228a4bdc29d12f3 0xc8a451c903048a)))) (q (q (q (w 0x50c11b890384f6 0x23a434f497d8282 0xb434fc3270002 0x3a405b80b3005e) (w 0x155c25440b781ce 0x9fc2e548e98ab2 0x125a4c0c5f912ff 0xcba4c1c40b07c2)) (q (w 0x127c2cc4985873e 0x126c1c28496930f 0xca419684291313 0x263612d82e29317) (w 0x50415e816f0529 0x21ce439813c931f 0x15f24c8c1cb0645 0xd4424b499383e2))) (q (q (w 0xfa42fe49958932 0xe642b4832f132f 0x26662db85fc8ad3 0x1dc24cdc62505a9) (w 0xcba4cec74303fe 0x96c14e40338066 0x118c1b38448933f 0x268e1f585969343)) (q (w 0x17924d2c3bb088e 0x2424d3c5e1031e 0x11324d4c385071a 0xb74089494b9296) (w 0x31c09549ab815a 0x96c2cf49ad88f6 0x26c63928642935f 0x26ce09c839b0931))))))) (q (q (q (q (q (q (w 0x205e30088170ba9 0x229c39749b58b46 0xd4c1a584ce936f 0x26ee43582d69373) (w 0x102a4dec0f1135a 0x1541b849bf8842 0x4ba4e0c4470886 0x5124e1c287104e)) (q (w 0x182c18a49c583a2 0x9e42c985c6938f 0x183c40783148b8f 0x125c09a83a6901f) (w 0x2726196832b092a 0x15da4e5c38b0a95 0x149c28249cd845a 0x2746272857a939f))) (q (q (w 0x1802363c9b10d8d 0x26c637f87338e66 0x175c0f884d30af5 0x25524e9c2b90632) (w 0xe644c24955884a 0x15d40e689ca930b 0x3c409549d58af6 0x24c00b803893af)) (q (w 0x246c0f74017812e 0x186c34786b29237 0x146a359c00106ca 0x96c2cc49d98a76) (w 0x168411c859a93b7 0x209e413828693bb 0x277e1fb8883025d 0x26324f0c8330255)))) (q (q (q (w 0x13a426549e3836e 0x1cbc30049e582be 0x1c8c4f4c72513cf 0x27b608189e093d7) (w 0x1b024f7c0691191 0x1cd61fc86010e6a 0x1c8e39187250e5d 0xc9a397c9eb0bd9)) (q (w 0x63419146a98d52 0x27ce1c9849493e3 0x1b024fac56d0bc1 0x33c39a46c18d9e) (w 0x180439185f28e6b 0xb6431287368e47 0x1a6c4e349f78c02 0x1a0634e868093f3))) (q (q (w 0x27ee30082870e6e 0x27f620480270815 0xc8a4ffc29f0645 0x26c437e4a01831e) (w 0x10224d8c5610dfb 0x1022501c9fd0682 0xb142f44a058826 0x28262108972940f)) (q (w 0x5ba505c4210929 0xa5414b8a0d804a 0xa5c0a08a0c941f 0x153c3024a0d852a) (w 0x284e067812a9423 0x28561c583870929 0x12d240fc81f0bad 0xb0414a4a1789aa))))) (q (q (q (q (w 0x286e05582969433 0x13b426581830bd1 0x16ec1298598943b 0x28862aa8604943f) (w 0xcfa351c6a3064d 0x1324511c4cb0052 0x132441184d0944b 0x1a164f486849047)) (q (w 0xb6c13049e985ae 0x28a627285e0944f 0x2512515c3e30bc1 0x61c27c494586ce) (w 0x16ec129859a945b 0x1a9e3538326945f 0x165c2cf82790b95 0xc9c438865a9463))) (q (q (w 0x12ec0bc84e28cb7 0x10845014179896a 0x1b2636786c890e3 0x2532367c1110899) (w 0x106c5014a338a9e 0x146c02b836e946b 0x51c14a4a378a3a 0x28ee34282d49473)) (q (w 0x16f451ec4650bf9 0x18044db8434947f 0x126a520c0f9136f 0x1812521c49907ce) (w 0x13942ba4a4588fa 0x29260a384b6948f 0xa52525c2a90631 0x1792526c297004a)))) (q (q (q (w 0x6144234a4f8586 0x24ee240893a908f 0x282a4c0c3eb1301 0x18344094a0b88fe) (w 0x202e23c880a9027 0x2112427c553109d 0x11fc4a148458c1a 0x22e618d88b89287)) (q (w 0x24fa4e4c4671391 0x12342b4493f8902 0x186630c80008ad3 0x230dc61b0001) (w 0x18a400a40018c2e 0x29631b80a4802b 0x4f230bc64d0279 0x194409e46298c9e))) (q (q (w 0x1936329813c8c6f 0x9ca09ec6550279 0x1a8419342738cea 0xc9e35283268c9f) (w 0x18021eec6b707b9 0x1c9431e46018e6e 0xf7639283dc8c7b 0x29231cc7170c71)) (q (w 0x1bfc31840a58e2e 0x18d634e86348c63 0x18fa31dc69d0c75 0x1a7400a463f8d3a) (w 0x9ce34e8272802b 0x1aaa328c71d0da1 0x1c7432e46538e3a 0x18a638f86288cab)))))) (q (q (q (q (q (w 0x2327c71f0c9d 0x1c4431b40018e22 0x197638886a28c6f 0xc9a326c6f50c99) (w 0x1b3435a43278dea 0x186636686188ceb 0x186a34ec6cd0d4d 0xf8c2e3461b8d1e)) (q (w 0x1a3e23d8a128b8f 0x1cd22b4c39f0ad1 0x15ac2f046a188f6 0x1a9643482d48d47) (w 0x73409f84fb0af5 0x3e416a46a78a96 0x1ad600d816e8d57 0x165c1e480b10b31))) (q (q (w 0x1b3645389e68d6f 0x21ca368c38b0af1 0x25ea37ac4db09ba 0x239a37fc0050156) (w 0x1a42388c007015e 0x1bf42b24717902a 0x1c76363812c8dfb 0x26b238fc6190ce5)) (q (w 0x512392c8310c46 0x1a943214735845a 0x1cde34082868d4b 0x2532509c0f30d1d) (w 0xf844d14a518a82 0x16641f1859e9347 0x29562a8860494a7 0x15d42bd81cd0a95)))) (q (q (q (w 0x15260e8854894af 0x16e45144a3d947a 0x296e33d85f294b3 0xf2252ec7170631) (w 0x4d424c4a5f8156 0x17ba530c46b0736 0xea42cd4a638c2a 0x299e0a384ce94cb)) (q (w 0x261a534c0f31359 0x149c39149878472 0x29ae27289d48e47 0x2237ec5270df9) (w 0xa52536c0d101a6 0xea42234a6f8302 0x239a538c3f701d6 0xdfc2214a7384b6))) (q (q (w 0x11f450583bf14eb 0xcec2084a7788b6 0x29ee2128a5894f3 0x10d253ec9eb0be1) (w 0x22a41fb4a7f90de 0xebc20a80c7086a 0x2a0e16481449503 0x1c5c18a4a85858e)) (q (w 0x27fe0f889fe950f 0xc5253fca7f0be1 0x7242a64a89900a 0x2a3605f840e9517) (w 0x22547c0c907ed 0x8e441b4a918042 0x2a4e2d08586906f 0x277a54ac69d0dc1))))) (q (q (q (q (w 0x161a54bc415018e 0x14d451b4a998e0a 0x2a7652a8a029537 0x21ca54fc3b51405) (w 0x159a296c52f0a5a 0xa7c2e7832303e2 0xc8c0e582368a5f 0x1c4c29785d68b9f)) (q (w 0x14be38985d10dee 0x1622550c4ad1045 0x15ac5154aa38472 0x31c4644a2b9382) (w 0x2a9e2a485fc954b 0x17042fe4aa98b82 0xa7c2d085e49557 0x18842b34aad8be2))) (q (q (w 0x114c21a4aaf8632 0x2c437f4ab181e6 0x2ace19884108dff 0x146a55ac0230821) (w 0x1aba55bca370702 0x11c41974ab98c36 0x1874379446f88de 0x1bce1f3899688e3)) (q (w 0x149c2f64997920e 0x102405583cc9577 0x1bc42984abd881e 0xd3c1a585748a63) (w 0x15e41a98576957f 0x1c562aa87149583 0x165a561c4a70a35 0x1662562c5bd076e)))) (q (q (q (w 0xe0c1b845bf8b7e 0x14dc1b3851a958f 0x2b2e24086049593 0x29e242bc54f10ad) (w 0xddc2824acd81a6 0xcdc2044acf86fa 0x2aee2d18aba95a3 0x2b4e088836d0891)) (q (w 0x2b56088836d0895 0x2b5e268834f0995 0x28362e588411419 0x129c5618381146d) (w 0x2b6619d840e9587 0x2b6e171827704c9 0x215a56ec339065d 0xc6256fc35106ae))) (q (q (w 0x2bc1e54ae18d22 0x261424c4ae38892 0x166c075887e95cb 0x2c4388487f888e) (w 0x1532573c3cb0e23 0x2ba6291851b035a 0x11fc572841b092d 0xcac1a58abc95d7)) (q (w 0x15442738a5695db 0xea42c54aef8652 0xcb44834af18472 0x15044834af3870e) (w 0x2bde1b8844895eb 0x27041e58007015e 0x28dc27384aa95f3 0x2bee29a854f10ae)))))))) (q (q (q (q (q (q (q (w 0xc5257ec25b0529 0xe2c5454aff853e 0x682545c51b0a46 0x103a0d0c6370cbe) (w 0xa40b54b018672 0x2c162a085fc9607 0x2c0e2658b030991 0xa7414d827504cd)) (q (w 0x29ae2a88a6a960f 0xcba584c4ef065d 0x6e220ec423083a 0x34c56c4b0b80a6) (w 0x13241a68a24961b 0x2c461f58964961f 0x1dba589c4e51452 0x25923b7c3e7070a))) (q (q (w 0x280a58ac32b09de 0x14dc2ba4b1792c6 0x2c6e2e485e49633 0x4ba571cae30885) (w 0x5aa070c08b01c2 0x133401281830522 0xafc2f14b1d881e 0xd9c4ec4b1f8b86)) (q (w 0x14ec16f852093b3 0x276430183671342 0x26844af86049343 0xcac1a9896492bf) (w 0x1cc4383858693b3 0x2c8e15f85e49643 0x281a592c27f0b91 0x6242f44b2789da)))) (q (q (q (w 0x2cae27885771653 0x282a596c5350a9e 0x1722597c37f0702 0x215a598c4f90282) (w 0xe4c2bd4b33930a 0x2c664c28b18966b 0x167a591c5bb1645 0x156c3024b37878a)) (q (w 0x2cee062812a9673 0x2cf61c583830885 0x104259fc4631331 0x2cf420e4b41817e) (w 0x166a5a1c3bf0902 0x2cfa5a2c5bb04aa 0x266259fc41d1686 0x283a5a1c32f0a82))) (q (q (w 0x17142f24b4784b6 0x844314866c9693 0xcac2e089728423 0x226435883648c53) (w 0x19b6554832e86cb 0x118444ccaab065d 0xcbc29d89069553 0x21b643684469697)) (q (w 0x512327c64f0d59 0x2d3617e86ad85f2 0x81610282090c39 0x53626e814d096d) (w 0x25225a7c0cf025d 0x3442054b518702 0x176435b4b538786 0x2b7c379832e96ab))))) (q (q (q (q (w 0x6242bd4adf8a6a 0x1a9e1c186a696af 0x25325acc27704c1 0x97c17146a78d4e) (w 0x258e1c0896296b7 0xf3238ec71d0869 0xd5c4114b5d87be 0x1b043844b5f8992)) (q (w 0x2bd61968af496c3 0x277a5b1c3af07ed 0x23924efc0c7075e 0x32414448e5902a) (w 0x108422d8ae296cb 0x21d45a54b6792aa 0x2da611c82949697 0x17825b5c5c30bc9))) (q (q (w 0x21d25b6c5fd0ede 0x2dbe24d8499084e 0xc8a5b8c53b0bf9 0x3144e14b738316) (w 0x2dde2fa85e096eb 0x4ea54cca990d75 0x1a041444b798452 0x2df619085e896f7)) (q (w 0x15042ba85d90bf9 0x2e06122899a96ff 0xb242f44b838e16 0x17941f58b24970b) (w 0x2e261f485c8970f 0x16b42964b8b8bc6 0x3e421a4b8d8b5e 0x940558008971f)))) (q (q (q (w 0x2e4e20a878e9723 0xb8a5cac2b90f1d 0x13842964b978366 0x188449e4b9989be) (w 0x2e6e050824a8c43 0x185a159c2b30629 0xc5a5cec1f303f2 0x40430c485590aa)) (q (w 0x119c1974b9f81fa 0x2e8e24a8ba188d6 0x4f25d2c2b10629 0xb8a5d3c1f303f2) (w 0xf7c2cb4ba984ee 0x1ec0f64bab87d2 0x2eb610b81ea80f7 0x25025d7c3df0791))) (q (q (w 0x2c644aa494187ce 0xf7c52f4bb1884a 0x14741c1836e94bf 0xbdc0a24bb38a46) (w 0x5a5dbc2fb176b 0x2ee604b819106b6 0xcba5ddc18702e1 0x16ec2cc4bbd86ae)) (q (w 0x56c0f44bbf84aa 0x2f0e17281449783 0x72c2bc4bc585ce 0x2f2610181de978f) (w 0x2f2e07984790259 0x24c239bc0bf0e6d 0x111a341c8d10d06 0x51c0f04bcd88c2)))))) (q (q (q (q (q (w 0x2c4658885e0979f 0x2cc64b28b3112e5 0x2f3a5e8c5a10bcd 0x23841444bcf911a) (w 0xf9c22348e18b0e 0xa2436d84ba97a7 0x4fc10b88c48db7 0x204c477858697ab)) (q (w 0x24f40ce882c91df 0x252c5e9832e905b 0x21f643e831897a7 0x225aecb5d081d) (w 0xf0449c4bd78152 0x2f6e1df859e97b3 0xefc2cb82790b3d 0x2f7e0d88ada97bb))) (q (q (w 0x18861068621062d 0x11125f0c5530c09 0x59414d437186e2 0x21f6154887c97c7) (w 0x1324268818702d5 0x2f9647b82d682d7 0xb4a5f3c38b0a99 0x2fa60ef88f791ee)) (q (w 0x5040c18267052d 0x23aa5f5cb0702de 0x161a5f6c1530296 0x235c2c54bef8942) (w 0x2fc6101873e91af 0x158a5f9c2450b15 0x179426985a114c6 0x193c19a4bf58bd2)))) (q (q (q (w 0x2fde382858a8c9f 0xa125fcc88d03b9 0x8045254bfb848a 0xd5c1a7840e9497) (w 0x2ffe23a8b3897fb 0x269c13d831d0595 0x17e45924c018bca 0x102c01189369807)) (q (w 0xe2c29049378822 0x1532602c3670892 0x23dc0f14c0783a2 0x8401184d091ef) (w 0x2da60a38b689813 0x223431281dd05a6 0x30361f083ca9817 0x2562607c4e50995))) (q (q (w 0x12843ec4959828e 0x304e29385ee9823 0x16e02d805d11d5 0x15d202ec4a10b11) (w 0x2ef42f14c1589de 0x289c2904bbd90a6 0x14ec2fe838104ee 0x10ec16d8520982f)) (q (w 0x180c2244c198bfa 0x10fc3024c1b8a46 0xb7460d450f8a1e 0x306428782db0bf6) (w 0xd5c35b85e310a6 0x2c460b832f083a 0x2eac2db85990b2e 0x305e17981448a1f))))) (q (q (q (q (w 0x17944d3885304ea 0x16642cb80b10a1e 0xe0c291450f8b6e 0x1c43a14c198a3a) (w 0x3076210887a9837 0xaa60fc2010f4d 0x308621080d9067a 0x289a444c88903c5)) (q (w 0x2c41ab84f90282 0x222a513c5990b2e 0x108435b488b82a2 0x30643018c051847) (w 0x30965d58357065e 0x1ea4525c6111495 0x200c35e8691151e 0x1f043c1812d0c8a))) (q (q (w 0x982610cc2100d2 0x1664058814105ba 0x165c27c8a27184a 0x116c2244a2786ae) (w 0x3082612c47d06ce 0x14fc0a282c9031a 0x3ac17080090a42 0x25041b38c2515a6)) (q (w 0x155c46e877112aa 0xea4213847d0c0a 0x214c60e82750826 0x16640588a270bc6) (w 0x1dc2513c597077e 0xb9c5414927924e 0x2eac5138c229507 0x1e54078875c944f)))) (q (q (q (w 0x1e7c07887669843 0xff423e86b69847 0x289c5d585971442 0x309e0c485e2944f) (w 0x51419784f51196 0x2ef42918bbf035a 0xff435b8ac9087e 0x2eac5138a110a9e)) (q (w 0xff62cc85970162 0x10fe2a785390a39 0x1fe24e1c0cf1385 0x74428e4a278c22) (w 0xb9c1654bbd835a 0x179413a814510a6 0x16642cb80b1134e 0x74429043fd87fa))) (q (q (w 0x3064603851c9853 0x248e49186009857 0x30b60f481c70379 0x7ac0f3855902e1) (w 0x7a40268a90985f 0xf841e64a9183d6 0x294c4204c31887a 0x154c0f44c338b32)) (q (w 0x30de56b833e986b 0x30e60c4818303d1 0x2f5261dc1d10bf9 0x14725eac5430aa6) (w 0x60c0f3453d8a7a 0x23a42cc4c3d8312 0x31065fe84fa987f 0x1812621c9850af5))))))) (q (q (q (q (q (q (w 0x17742cb4c458ab2 0x14d42bb4c478816 0x187436984a49893 0x1b4e0b1829c894b) (w 0x133a625c5571765 0x24a43e14c4d8aaa 0x1d4c2d1874e989f 0x153c2a884a898a3)) (q (w 0x125c4c4847298a7 0x315e250878898ab 0x23404a838900cd 0x312e0d98c4a98b3) (w 0x2992414c5571051 0x30e40a24a658b42 0x11ca62dc2e705ca 0x265462ec3290656))) (q (q (w 0x3186164832298bf 0x318e2278413092d 0x30d42a981b311b1 0x102c4fe80d498cb) (w 0xe6c1d0832e98cf 0x7c01281ec98d3 0xa545eb860318d7 0xd5c5164c6d8536)) (q (w 0x17a2637c5e30bca 0x17241f4832b145a 0x13c0de4c7198de 0x13542b14c7383da) (w 0x11d4208887a98eb 0xcac4c28aee98ef 0x31e613f891295df 0x15da492c5511249)))) (q (q (q (w 0x270263dc4e50aa2 0x1540894c7d88fa 0x15f42a884fa98ff 0xbd409d4c818af2) (w 0x32164c284949907 0x321e64286031885 0xcba644c2c90bc5 0x11fc43843a38746)) (q (w 0x2af4002834090e3 0x149c4d84c8b879a 0xd5c27e49b18c12 0x141a646c5df031e) (w 0xd3438a4c8f833a 0x13ac1974c9186ae 0xc1c0a183089927 0xc261618294860f))) (q (q (w 0x206e250881b0e65 0x17a264ac4150f45 0xb041914c978586 0x326e05882669933) (w 0x181264ec2790b26 0xcb41d34c9f8aae 0x328e24a8ca18656 0xa52652cb1112ca)) (q (w 0x327414b4ca784f2 0x10241a7832e993b 0x12544a1843d08b6 0x156445f443d88fa) (w 0x250e0f28604917f 0x280a654c6270bdd 0x12da655c409069e 0x13c0f446d78dae))))) (q (q (q (q (w 0xa540548266995b 0x250c14a4caf8536 0x21360da884c9287 0x306a656ccad03d9) (w 0x2d842c64cb1874a 0x7b25b0c3af16c6 0x2362659c18b030e 0xb1c0a24cb589e2)) (q (w 0x10241a785e8996f 0x12a40ad81449973 0x32ee113814482b7 0x51265ec0f10ead) (w 0x33061128cbf8456 0x1e12661c9510935 0x107c4a04cc5818e 0x297e2008a5e998f))) (q (q (w 0x30c2601c3eb1805 0x12044004c31815e 0x2b262a78ac89003 0x291a450c5571141) (w 0x154445b4a478aa2 0x24f6304893c916f 0x24c2346c6070d19 0x11ec54749318c12)) (q (w 0x2d8e23b8b62951f 0x31225e0c5591781 0x34c3694c498a9e 0x2ac623c8ab08da7) (w 0x20e2576c35115d9 0x181c159483988f2 0x2d3e23d8b4e8567 0x32e2426c5571099)))) (q (q (q (w 0x11dc5404cb98846 0x2ec62a78bb09503 0x1882341c6090d05 0x4fc65a46218c22) (w 0x20863068820996b 0x2a5a4dac6071369 0x182c46f4a9788f6 0x2c662a78b1891bf)) (q (w 0x1c924efc47913bd 0x10945b34cc988f6 0x14be306852e96cf 0x274a5fac60917e9) (w 0xc04049d38c1e 0x1406d407f80fe 0x11f44a2408181b2 0x36e3068aba81b3))) (q (q (w 0x2f7a42ac60b10a9 0x15545614945800e 0x2b0e1948afa9577 0x248a57dc60b0e55) (w 0x11f45b34bdf8c16 0x20b6304882c96cf 0x1da4a9c47f12a5 0x172a03bc0010c5a)) (q (w 0x1662316c2eb05ca 0x2ad2665ca530b96 0x58c5834ab5803e 0xc0028112999b) (w 0x1c542538a228227 0x288e25084b68e2b 0xb04667c2bd0289 0x334e4aa8a4e99a3)))))) (q (q (q (q (q (w 0xdba2a5c3290a95 0x140b74cd586fe 0x9dc14b4cd784ce 0x336e1a0840e99b3) (w 0x154c0b281591189 0x337e00f829a99bb 0x31ba27dc54b09f5 0x338614d854b82ca)) (q (w 0x338e2658ad709f9 0x33963f584d50ffd 0xcb41f083a70929 0x15c0dc4ce78656) (w 0x16620dcc51d0a36 0x9fc2f14ce9898e 0x178c13c829699d7 0x250e129894299db))) (q (q (w 0x33be3f384d50ff5 0x17ca61bcc3709a1 0x1f52678c5f1171a 0x17c2679c7d10b46) (w 0xe2437cab110de 0x11f42244cf586b6 0x230e24588c299ef 0x15f267cc25b1865)) (q (w 0x57c2544cfb8926 0x96c57e8cfd9996 0x24ce075893299ff 0x2d615a80b504e5) (w 0x1482139c46b12a1 0x34061b68c250a9a 0x340e07984531501 0x2bf2682c3970a59)))) (q (q (q (w 0x512683cb470302 0xf8c2e44d09849e 0x1fe42d187f49a17 0x1dac22987de9a1b) (w 0x34460638b629a1f 0x2cc25c9cb930f09 0xefc2cb4d1387d6 0x345e1df89fc9a2b)) (q (w 0x346607780ed0c35 0x1b3a68dc5a11a29 0x185449e46cf86da 0x25864b0851e8c2b) (w 0xa5a68ec0a705c5 0x347e12d8afd004a 0x940ae8d09052d 0x348e21080d69a43))) (q (q (w 0x102c208834d1291 0x252620a8b62869b 0x17a266fc02119bd 0x1722692c35306a2) (w 0x24622e4c25b049e 0x7ba693c2e3009a 0x72c6564d2982c6 0x34b62ab85229a57)) (q (w 0xa5a27dc4fb11b1 0x59414a4d2f81a2 0xa6c0af8d089a63 0x27ac3464d33852e) (w 0x29942f84d358c0e 0x1b243908a65886a 0x325a69bc831102a 0x34ee2788d399716))))) (q (q (q (q (w 0x17a269ec72119e1 0x13b469fc5e31712 0x9141434d418592 0x35160e885769a87) (w 0x32a42c44d47844e 0x178c6448cb69953 0x32de16281449913 0x9fc4ed4d49857e)) (q (w 0x14c02b893a9a97 0x353e388859a9a9b 0x3ac1d488d705b1 0x51246bc4490886) (w 0x5443c14d518582 0x94414a4d538f7a 0x3556078876084a3 0x5126abc12d1072))) (q (q (w 0x3c43b24d5985fa 0x21a416982d5033a 0x178a6adcd570c86 0x40c6aa4d5d8b6e) (w 0x17a42fb8cfa9aab 0x8b42788c610bc6 0x247c1424cfb969a 0x9142508151191e)) (q (w 0x357e2a88b02923f 0x138c1bc83d51529 0x16342c4834902fa 0x77425b84bb0a16) (w 0x21dc250819d123e 0x1c1433e86eb1032 0x54412282850cf2 0x243e2a7890e923f)))) (q (q (q (w 0x357a54aca8519f5 0x154c3b84cfb89ca 0x1dfc0ce878a9abf 0x2a5617e8a949ac3) (w 0xc01081bd03d5 0x359607987589ac7 0x33126b3c0c70f2d 0x20d441c4cc5818a)) (q (w 0x1c43a54d6983be 0x2fe65fc86009ad7 0x35b63c781510fd1 0x20026b7c5510995) (w 0x20026b8c34f06ae 0x32aa6b9c34b06a2 0x2d444d18801097e 0x252c49d8d71065e))) (q (q (w 0x2d461df8481088e 0x1cca6bac8e91595 0x3c459d4d778c12 0x12dc2d089869af3) (w 0x187c36c85d3107e 0x6b429e4987901a 0x35ee10083168a7b 0x2e126becd210535)) (q (w 0xafc06a4d7f89da 0x2ac26c0c0070006 0x1cc30c4d838d8e 0x2fce1d78bf29b0b) (w 0x1cee497873b0f61 0x24be308860f0fed 0x29726c3c527191d 0x182c4374a5d8556))))))))) (q (q (q (q (q (q (q (q (w 0x155c585486f88a6 0x268628d85211342 0x6ea585c25b0b35 0x256a0ddc8e90a2e) (w 0x1c4096495b8286 0x1c3a6c5c1031b13 0x1040d14205840a 0x9c410285b08e1f)) (q (w 0x9c61b68522840b 0x16c60ee870f03c1 0x7740ef800d02ad 0x1c3e0ac814482af) (w 0x512693c1b11a4d 0xa526c6c2f305de 0x1bac2834d8f9a12 0x30266048c369b23))) (q (q (w 0x178a6c9c0ff0c25 0x18dc2984d9589ca 0x365e05f88c88a63 0x5126ccc0f10ebd) (w 0x11d46224d9b842e 0x367e37a84b69b3b 0xf226d0c3df0851 0xa2a1e4c59f14a6)) (q (w 0x140421b4da3828e 0x168453f45018be6 0x229c5324a7f8752 0xbec0a24a659126) (w 0x117c09b88589b4b 0x2f066398bc09b4f 0x4c2639c14703cd 0x17926d4c2d710d6)))) (q (q (q (w 0x184a6d5c5bb058e 0xc0c0a24dad819a 0x31226d8c3011b5f 0x2b042304db389d2) (w 0x2eee0108bba9b6b 0x36de0ca81471869 0x16d26dcc54112a9 0x11f422343d587aa)) (q (w 0x36ee2778c428b6b 0x36f65728425092d 0x24726dfc2451475 0xd242714dc190d2) (w 0xcba25dc4b70976 0x232e2bc88cb0716 0x364a5dccbb90af9 0x370e30b8d9381f6))) (q (q (w 0x25526d6c0cb1b59 0x240c0a24dc588b6 0x248e0ce89229b8f 0x238a6e4c1fd1719) (w 0x80c49e42cd859a 0x126c23589549b97 0x19442514dcd8932 0xf542c644a38c2e)) (q (w 0x13b464443d58b12 0x361603a8d848ca3 0x15e26e7c0b104c1 0x4f26e8c5350a9e) (w 0xf9c4654dd39b0a 0x375641981309197 0x13326ebc875092d 0x77a6eccc4d095a))))) (q (q (q (q (w 0x15145844ddb906a 0xe8a584c5790af6 0x67416943a3873a 0x377e1298a0e9bbb) (w 0x378611782290289 0xa546568c6b17ad 0x31c25f1c16517c6 0xb52635cc6f04f2)) (q (w 0x337461a4837906e 0x31b66568c6c99bb 0x2cd26f1c4a10b19 0x94c2df4b3583e2) (w 0x11c623885328b7f 0x12ea6f2c2010e55 0x9ec14a4de78dc6 0xbc0454de984ee))) (q (q (w 0x37ae279832e8117 0x125a6f6c159195d 0xe8443a4def92aa 0x6745f2883a9be3) (w 0x13941108a0e97cb 0x168c3b64df38586 0xaac3ab4df58ed2 0x1c7e38f824c9bef)) (q (w 0x37e617181c70619 0x20d6097883503c5 0x2c2a6fdc619174d 0x7b43b84dfd8752) (w 0x1a40a381d91bff 0x28438f4e0183e2 0x33c413868e8e3f 0x1a74339824c904f)))) (q (q (q (w 0x380e29f851e849b 0x381619784f50bd1 0x381e0e881cb18f5 0x1ce2701c1ad1c05) (w 0x13c46844e0980e2 0x9fc0a24e0b85ce 0x383e27681449c1b 0x1792708c3eb0b91)) (q (w 0xaa45ca4e139806 0x24d61548934972b 0x10fa70ac3ef1989 0x16dc35b4e17835a) (w 0x386e68c86a89c33 0x38762db89a70289 0x1cf2581c1811605 0xc540ff87510556))) (q (q (w 0x144c5634e1f862e 0x3cc3ed451380ae 0x184c3774ac78ece 0x2f3e5e7829a9c43) (w 0x2f3a711c64b1795 0x2f3e4648601017e 0x32ba712c2391475 0x75c41c4e2782be)) (q (w 0x20c457d89e90c46 0x37443df48398206 0x13942f44dd18f82 0x38ae0af8afc9c53) (w 0x283a716c6231795 0x1408a4e2f9a12 0x180c5de4e318006 0x4440878008977b)))))) (q (q (q (q (q (w 0x13b427887e49c67 0x38d60a381510326 0x45a71bc803169d 0x179208bc003000a) (w 0x61c6574e398b82 0x1fc271dc5e90cae 0x80452e48ff91fe 0x2e642b34e3d8c1e)) (q (w 0x20e630588389c7f 0x3792720c54d0a3d 0x2da40f14de58c22 0x60c2654b6985a6) (w 0x3022721c603031e 0x180c5d94c098c06 0x39162dd85e49767 0x391e3df85270f81))) (q (q (w 0x1f126fbcdf70ed5 0xebc2c64e498556 0x61435a4e4b848a 0x15dc0e888d8830b) (w 0xc140e781228d6b 0x166405888529c9b 0x373c2cc4e4f8b2e 0x217c3ad4dcf8b2e)) (q (w 0x14f6301853c90bf 0x178a702c6291c09 0xea42254e518b76 0x394e2a08a468897) (w 0x62c0e2c1c50289 0x395e0a88a229cab 0x4b272cc2e70289 0x388c3654e5b81e2)))) (q (q (q (w 0x1e746c5874a9c47 0x397613f85989b17 0x1dac72fc0f111a1 0x6743f64e618f46) (w 0x50c11b4e638f3e 0x6745b442378282 0x191c43b864310d2 0x23de0ce88f696d3)) (q (w 0x1d0a5f8cbf10f3d 0x190a732c7c10406 0x3c439c4dc19b82 0x399e61182030e7e) (w 0x1f626cccd990f2d 0x1c44644d8b9b16 0x2f3a735c7451cd3 0x3c44f04e6d80e2))) (q (q (w 0x39c661089e09cdf 0xaf4739c2c11ab1 0x7c460d8bce9ceb 0x192c31a80e09cef) (w 0x2dae15f8b6a81c3 0x232273cc0710e7d 0x30844d64e7b9836 0x39fe038812e9cfb)) (q (w 0x39fa740c2250289 0x36243a24e7f818e 0x37606e811a9d07 0x34e247bc8f70f7d) (w 0x5040c0818b15fa 0x3cc3ae4e858582 0x1f54534876c9d0f 0x218e16088629d13))))) (q (q (q (q (w 0x32ba745ce470f8d 0x391c2f94e8d9bd2 0x33cc2f84e8f8f8e 0x35a748c7d50fa6) (w 0x283c14a829702d2 0x278435e8a709d27 0x36943b24a718e62 0x26bc28b8a729d2b)) (q (w 0x1c37f80a716b6 0x181414b815f01ae 0x29ce12d8afd1a3e 0x1f843a9807113bd) (w 0x153c29a81b89d2f 0x104401489389d33 0x30840954e9b8536 0x145628a84429d3b))) (q (q (w 0x131442083e91001 0x3a7e1df8c330b36 0x210419683eb1381 0x178c21184f89083) (w 0x30a2750c2c3149e 0xbec6a84c29835e 0x40c39f4ea3857a 0x4bc09580710e8e)) (q (w 0x50467e8a189d4b 0x33e426384a899fb 0x96c14b899f0586 0x3aa66758d389d4f) (w 0x3a865108a111d41 0x34e2730ce610fe1 0x1fd2676c2c319da 0x1d8a755c7f9136a)))) (q (q (q (w 0x1fca756cdf51026 0x2faa757c7a5033a 0x3ac637f8b070052 0x3ad62058eb3881e) (w 0x39ea713c1411c4d 0xb9c7174eb7817e 0x130c69c4e2f8586 0x3ae6161860505ca)) (q (w 0x1fda75dcc8d0999 0xd5c58d4eab9d56 0x93c69c84f90656 0x34ea58dc2c3141e) (w 0x39c269dc2c10282 0x40c3dd4ebd817e 0x3b060958ebf8f2a 0x16dc32b8a5f0b2d))) (q (q (w 0x20ce4198ec09d87 0x99a75dc4031d75 0x3a865078ea104f2 0x4fc11684e911b1) (w 0x3b1669d8e2e9d83 0x1e62763cd991d05 0x1592764c75901e6 0x139464b4e3f9c7e)) (q (w 0x1a163428e609d97 0x283a730cc71195d 0x1c472d4ecd84ee 0x8ac6ef830a9cb7) (w 0x32ba6efc3231322 0x31d266bca0f19ae 0x1d4c3a5874d0a4e 0x3b4612981449d9f))))))) (q (q (q (q (q (q (w 0x3b560e98ed3941e 0x3b5e3d189230fe1 0x1fd43f68d0d00b9 0x1f8c2d18c129db3) (w 0x3b6e3f287eb0fce 0x3b764eb880b0ec1 0x3b7e57e815f1789 0x332a770c5270e5d)) (q (w 0x2bf430282e5098e 0x62c2654ee384b6 0x21440ef4ee582be 0x1f6a773c20310a3) (w 0x23346e54ee99262 0xa742638c329b97 0x24c1aa80389dd7 0x64467a408d811a))) (q (q (w 0xd562408d168127 0x279239dc1d30e75 0xa0470a49e58aa2 0x216e2ac885a99eb) (w 0x350238ac5550e29 0x18444174d178282 0x2f8e2ac8be2905f 0x31d26a0c4f11be5)) (q (w 0x180c6364c758c1a 0x34ee54a8d3a98db 0x339a66cc27b19b1 0x11ec4e14ce787be) (w 0x97e12f8d4e88f7 0x38ea4e1c32b1b75 0xb0c69c4d4f858a 0x33fe0a08cfe9a73)))) (q (q (q (w 0x28f26ddc6071c7d 0xd444ec4a3d8b7a 0x27660a08d4e86a3 0x297223bc47716c1) (w 0x182437e4a5d8c1e 0x268629d89a08dfb 0x2d8668b8eb91b1d 0x1f043de8c4f1025)) (q (w 0x1fdc76c87e49a9f 0xf841968af69b1f 0x2d7257bc8db0796 0x51255acab50046) (w 0x8ac64c41c98392 0xa5c64d8e9a96bb 0xbf417c8c999aa2 0x2e642f74c9b85d6))) (q (q (w 0x203444984550ba2 0x1cc44f38d35056a 0x341222ac5a3136a 0x159c2d785ad0576) (w 0x34162e885d70ac6 0x2fc3398d85025d 0x8e413582970492 0xa0459085890762)) (q (w 0x1cc438386010c96 0x1c455243b1853e 0x1d326f9cc51154b 0x2a9439c4e159cfe) (w 0x38fe552874a9c77 0x385471f8c130f8d 0x1804390864b1be6 0x2a943a44e7f902a))))) (q (q (q (q (w 0x38544108a211db3 0x39fc3008df30c96 0x3bb6552874e9cff 0xad415d805b010d) (w 0x18bc06f80c30182 0x80c40a8e6b136a 0x1f443a287cf00e2 0x18be73f87d50ebe)) (q (w 0x2a963a88aa50fa5 0x386c741462f8c5e 0x38432580c3072a 0x1c410186011cd6) (w 0x1d143e784170832 0x2a9431784150ebe 0x21c59a808881c3 0x128452a8ed88113))) (q (q (w 0x3c41d88a111c7e 0x192c40b8e3b135a 0x3bb407086011be6 0x3bc47543b1882a) (w 0x16c0438e8303ea 0x30406f86330c46 0x20c415a82bb0186 0x1d1403889b51192)) (q (w 0x1aa422b8e9080b7 0x105c20c8e831a32 0x16c06186230e42 0x1c44648831102a) (w 0x1f543af87d10e8a 0x4e4552805b8762 0x29cc5074087826e 0x29c20faccd101bf)))) (q (q (q (w 0x1d1c39f8b0b1302 0x4bc1fb80710752 0xaee41886c10c46 0x359c12d831d052d) (w 0x10543a843b1817e 0xec409782bb00e2 0x188c4d680f301e2 0x4dc09c88311c76)) (q (w 0xb9c0fa42bb810e 0x3a9c302855504b6 0x188c05f8ec70c0a 0x1c40e988311192) (w 0x4dc04382bb0e8a 0x161428540878272 0x21e175808683eb 0x3c46b38e690e7d))) (q (q (w 0x3b1c4d68e3b0577 0x21c1d8c8310c46 0x26b2043c1370272 0x20c471d86230576) (w 0x110c12e8c7e8577 0x37a2c2c59f088e 0x37e161825b1dbe 0x27ca317c0c713ad)) (q (w 0x3adc14d4633889e 0x3b147548b1b030e 0x21c09c82c303a6 0x1aa609c81370576) (w 0x21c16182e716c1 0x4e409b82bb0d52 0x382c75c8c6a8d53 0x3b1c14d829719da)))))) (q (q (q (q (q (w 0x20c44648623017e 0xb0c354874500e2 0x1aa609c8137010e 0x27ce2728bb11d95) (w 0x4dc1d882eb0d51 0x4dc1d846a98272 0x21c35480df0272 0x80c3a5408783a6)) (q (w 0xb5c0ce8e6301bf 0x2f121d8c64310d2 0x290c21446a990c6 0x262c1d38a438936) (w 0x185630a80da9317 0x26d2538c93d0f39 0x34d2539cd3518c6 0x1f245db875f08a6))) (q (q (w 0x1d623afc7d50fa6 0x36ea3e4c79908a6 0x290258dcd77119a 0x1f7c68787a3075e) (w 0x290a520c76b0ffe 0x290e24d857d06ae 0x2cd640f89b519c9 0x1da25b0ce890fc1)) (q (w 0x512631c7d114d2 0xb940708c7f96ba 0x37ce04382e705d2 0x1db4705c0711795) (w 0x1da270dc7530fc2 0x38ee3a787dd1c16 0x173c71fc181195d 0xbec6a881d30646)))) (q (q (q (w 0x21c6f980e105ee 0x39a6229875c81c3 0x39a43ed84df0a59 0x5fc24b842907a2) (w 0x168c2e8844f0bde 0x9a420a8a731a6a 0x1c4c1858c5f16c2 0x20c431188150e42)) (q (w 0xa7c5394e69976e 0x89417d832316c2 0x89641886231cd2 0x1d7c1128bb71481) (w 0x1f745db8c62844b 0x188c0708b5d044a 0x8966f980871062 0x1d7e24c882515c5))) (q (q (w 0x1f3a3eec0c71d39 0x9a417b87dd1b76 0xe4c21483d1028a 0x113c24c8497132a) (w 0x188c40a86f71a6a 0xf460e581f11062 0x31c17b89d70ed9 0xf443ea87a5028a)) (q (w 0xf4641886230396 0x1f543d2862f0ed9 0x354453982fb0853 0xf444818323053e) (w 0x2d746f988310c46 0x1daa1e8c08701c2 0x1e8c06389d7176e 0x3845ae83d10fa6))))) (q (q (q (q (w 0x37cc4188623010e 0x3544713814481c3 0x14bc67782f705f6 0x1da422f84990726) (w 0x1fd420a80c713ae 0x3843e887fb0f42 0x188c40a8225010e 0x1aa4070cdf31062)) (q (w 0x2edc02d4225810e 0x384118808710c6 0xf460708231154a 0xe9402d82bb0fa5) (w 0x354417d81d11486 0x8941e889030646 0x51202dc0e1010e 0x3860e582e51d0a))) (q (q (w 0x8960a0818b1a71 0x23a15dcbb70615 0x31a44d9838d0106 0x24c749800719a6) (w 0xb0c2f284250bc6 0x9fc6f48a0f02d2 0x74c2e782bb04ee 0xc8c11280e10396)) (q (w 0x23e02d80870586 0x9dc13f8d410bc5 0x139466b42bb8586 0x89404782bb1a72) (w 0x16c161832301c2 0x51202dc08703a6 0x355a047c3231c7e 0x23a112c8310c46)))) (q (q (q (w 0x16c17c82eb05fa 0x16e02d8e75010e 0xbe4047c8631ab1 0x55c1ba865a871b) (w 0x149c0ce893d0a12 0x137c1ca887286eb 0x1bf42d785ad09c2 0x1cfc3ce896b1a0a)) (q (w 0x1e8c3d2879f192a 0x205438986f70f2e 0x137c2d6837487a3 0x205c67284e109aa) (w 0x1b9c40a86f7103e 0x1054399887713ce 0x149c4bb8d868a13 0x2fe428487ff0fd2))) (q (q (w 0x1b9c40a86f7033a 0x1054472450993ce 0x142628487f10fc6 0x1f2c3e6852718e9) (w 0x1bdc28487d50fa6 0x210c2524509902a 0x12962938d87108a 0x1bdc25280710ea5)) (q (w 0x279c37388150e42 0x1ccc43b883b095e 0xe5434e452f8f8a 0x138426f813d1b76) (w 0x25ac40f85af0b5a 0x1fcc3e6874b082a 0xa04284852f0fe2 0x14be40a87130dee)))))))) (q (q (q (q (q (q (q (w 0xf442978e150f9d 0x1ef21e8c8310c46 0x1ee2297c81f09aa 0x14be3e2852f082a) (w 0x1fca32dcee31a0d 0x1e5449188151a7a 0x262c1a18995089e 0x21c5ae8ed702ea)) (q (w 0x196c0c08a190472 0x1bf60e9805b0636 0x1f463cf89230fd9 0x60450c82390dfa) (w 0x74c02d831b0cb6 0x1f7667486048dfb 0x94c13f8de9141e 0xc6c4bbc1cb028a))) (q (q (w 0x37a2520c1d300b6 0x1f76129827f0fba 0x33c237ec6fd1481 0x29061a18995089e) (w 0x2054390898b0f8a 0x1f1c0438b5d02ea 0x1bf45108ed30f82 0x16c0e9831b0396)) (q (w 0x29ce1738cd08dfb 0x21c37e83230f2a 0xe4c5208016954b 0x16b440f8b1b09c2) (w 0x1f344b584150b5e 0x1c8438986f7094a 0x12bc4f386e7102a 0x26f43b644a58a12)))) (q (q (q (w 0x1a12284c7d51d5e 0x15fc14083d1094a 0x14240e781bf053e 0x2a941608ccf05f6) (w 0x1bf4191805b14e6 0x308c16b43d1810e 0x333c17d83d11cc6 0x2a944f388690582)) (q (w 0x21c37e832314e6 0xb5c4218b9a87a3 0x12962938923033a 0x1a74284c4570be5) (w 0x207c09e84df1732 0x25ac20a85af0b5a 0x1c4c25287cd1d2a 0x279c43488150e42))) (q (q (w 0x51417d86849087 0x2e6a520ca730582 0x25ac49182d704de 0x210c3ea87f31d5e) (w 0xa040fe81f71482 0xb0414f89030afe 0x279c43488150e26 0x16c043832314e6)) (q (w 0x207c0be824a9087 0x6fc20a85af0142 0x1f440a2896b05ae 0x1fdc3fc87cf1cc6) (w 0x1c4c43483d11086 0xa04552881513ce 0xb0414f89030afe 0x21c37e832314e6))))) (q (q (q (q (w 0x24b400b424b80b6 0xa7c29740178936 0x288404386fd0646 0x115c34e424b8496) (w 0x14be2f983d1827a 0xc8a125c24b0f81 0x92c043886312ee 0x125a37ec1d300b6)) (q (w 0x29542548bab1346 0x5140e88a43130a 0x284437e82bd0636 0x16c125808710c6) (w 0x92e20a87cc80b7 0x1f5a37ec1d30ab5 0x28ea3e8c76301f2 0x262c4ca845d1aaa))) (q (q (w 0x60450c82390f2a 0xb045ae832305fe 0x210e02d82eb010e 0x3562496c45d0931) (w 0x23c02d82f91086 0x16e043805b05f2 0x35a043c2190ee1 0x96416d81e719be)) (q (w 0x56465782950536 0x16c04381410ee2 0x1bec409408f8582 0x96400446fb98ea) (w 0x23be25088ee9087 0x25de0b2855919c5 0x33ba4c5c4150f9d 0x1f2a520c81f166a)))) (q (q (q (w 0x10543ea4a43882a 0x1dac0638e6e954b 0x2cd63e987a31637 0x2d8640a87131a9d) (w 0x113c5ccc4151d21 0x1c842b38393092a 0x104c26a88150dee 0x262e5b08a431316)) (q (w 0x1f4a5b0cc9f0ee1 0x18bc6794b1b9636 0x205438988211d5a 0x1d9a410c8310c46) (w 0x11543f34b9b8c5e 0x1c4c75688210fd6 0x10642964455902a 0x174c10582b5082e))) (q (q (w 0x33cc3ea87450bde 0x115452184d5082a 0x1e5440a87130e42 0x1f3c61187248417) (w 0x1e5458d898b0416 0x2f8c3b8420b978a 0xc7c09b81390416 0x23e02d808f063a)) (q (w 0x1dc215ac4fb1189 0x23c22ac05b17c2 0x13ee10c8bc4811f 0xc8c296c2e71aa1) (w 0x23c3b884fb1206 0x155c28e472580b6 0x262e62287709043 0x22e410c821f0415)))))) (q (q (q (q (q (w 0x8645db805b0ee2 0x3aaa105c05b0ee2 0x27ac5cc421f9482 0x87c2098497089e) (w 0x1c946a882fb166a 0x82c191829f1206 0x16c3b88c45011e 0x1dc41108dc68417)) (q (w 0x71c66e472590c6 0x1c94113877103a2 0x23e02d808f0416 0x23a4105c2e51995) (w 0x1c96302825b0ee2 0x250c520c8970ee1 0x250e02d808f0ee2 0x18ce4d886331261))) (q (q (w 0x92c5528b1b8826 0x1d8a552c8e509aa 0x1f2e3e5879b0c5e 0x2cd63e78b9b0f3d) (w 0x1f4c3d1862f0ed5 0x2e661cb869c8fa7 0x4ba5cdc0851361 0x359c4d88d05010a)) (q (w 0x34125d5c79d0e7e 0x232439c87651736 0x1c4c37b80c70c5e 0x18be4188623102a) (w 0x26c468280850259 0x18bc3e687451b32 0x188c40a87130dee 0x1c4c37b8bab1062)))) (q (q (q (w 0x13544188623102a 0x21458d824a810b 0x2cd421487d309aa 0x188c09b81390f96) (w 0x327c40a88310e42 0x23c02d87250ee2 0x21602d8771188a 0x92e04289430645)) (q (w 0xc8c10c82131769 0x17cc0df83d08853 0x16b43b18b8d028a 0x239427084df0b5e) (w 0xaf416085d70baa 0x1c84389824b053e 0x368443f43d1902a 0x343c2d08497132a))) (q (q (w 0x149c2f985ef089e 0x290a317c7a30fe2 0x92c1e8829f154a 0x1c840428c9f0c5e) (w 0x1dc44f38869102a 0xf46047805b0e4a 0x1fac125829f1549 0x1c8464f83d10ffe)) (q (w 0xf4602d8771102a 0xf44317cea30851 0xf46042805b0ee2 0x6fc37a85290a11) (w 0x5142eb85af0b5a 0xa7c15e82c112d6 0x1c8438987670496 0x1fb43f287f9102a))))) (q (q (q (q (w 0x105402d8771193e 0x18bc1e887cf0fee 0x216042805b0ee2 0x5942ac8cad1859) (w 0x1dc464f80851172 0x216047805b0e4a 0x33e42a98cfd141d 0x2844254860504b6)) (q (w 0x21622a8084811f 0x158c2938d6b179d 0x1d42125c8150dee 0x39b43a643d19cda) (w 0x1426736874888ab 0xf442848e6d1d9d 0xf4609c88150dee 0x1152284ca490529))) (q (q (w 0xcba22ac1f11982 0x125c233845f15da 0x1d2a317c9890936 0x80c3a98c511826) (w 0x1c46cb82968e4b 0x1c946c7874d0472 0x205439083d10272 0x1d42392c9e70e0a)) (q (w 0x1c943fb81390406 0x4e473b43d187a2 0x39dc1728c7e8e4b 0x22392c7251322) (w 0x339c1e68d011a42 0x3a6c07582db04b2 0x2fc096829b052e 0x12ac41888c90c46)))) (q (q (q (w 0xb9c19181391836 0x29cc0428b390e4a 0x12a410547258ee2 0x306c6ea420b84b6) (w 0x299436b47398272 0x1df43bb845309aa 0x1d543ba87790ef6 0x127c07581110e72)) (q (w 0x2fc66589e30212 0x263c00481470646 0x2bf432d8d2f052e 0x82c1738cd11a3e) (w 0x196e042872504b6 0x1b5e2d184a11951 0xb6c05f89ef03cd 0xb9438782950536))) (q (q (w 0x29cc32d82e709f6 0x196e1988a8c89f7 0xf4619183d10ee1 0x1c96657818119ad) (w 0xf4439281411d99 0x16962d2864e87a3 0xa4c0588ab30971 0x9dc6578267028e)) (q (w 0x275c17d87648e73 0x193a3aac79d028a 0x17bc1bd83450b5a 0x3c29389311362) (w 0x275c17b87648eeb 0x23243ba879d0eaa 0x2fc0a381590972 0x135439c8297052a))))))) (q (q (q (q (q (q (w 0x1c84300864b07de 0x1d5639886d9102a 0xa541e981471b3d 0x128411c823f1642) (w 0x34d42f785290a56 0x34343f68d8f0f3e 0x1b6476d87550fea 0x279c39887210e0a)) (q (w 0x1ce42844755902a 0x339425087310db2 0x1ff43fc87f30fd6 0x136426b88728a13) (w 0x6647468147096e 0x141c2d585a9159e 0x206437585ef0be6 0x35dc29384a10e42))) (q (q (w 0x1fa43d187f1102a 0x14243aa87fb0fee 0x66604284fb07a2 0x1fba1e8c1370c5d) (w 0x104c39085a30c66 0x205438985d3043e 0x103c05f89d689af 0x285c1e883311bea)) (q (w 0x1ff43f987a50942 0x21426a85d309ae 0x205438986010c96 0x87c20987310db2) (w 0x135e0cc829f09f6 0x136640a87211db5 0x1d9c29484570e5d 0x105c11f83d10dea)))) (q (q (q (w 0x1fb46c7879f0ba6 0x135c3fa87f91a1a 0x104c0a281bf09b2 0x279c10f87130e0a) (w 0xa7c27d8085102a 0x1f140cc82c1057a 0x168468a87c88333 0x2fc21e8c5ef0be6)) (q (w 0xc8c25283d10266 0x31d442281f103ee 0x1d4a099c57f0a4e 0x7c410183230272) (w 0x7de3d28eaf1816 0xc2a125c1390495 0x12640e5895108d6 0x159c1c9824b0936))) (q (q (w 0x37c12543d183e2 0x50476a40df8272 0x37c19181cb07a2 0x12a414081f70266) (w 0x1bdc300862509aa 0x83a06fc8150e42 0x4f4337869d072e 0x104c472817b0c6e)) (q (w 0xdec18581bf0c66 0x24c41ed84d51362 0x4dc29385ef0b5e 0x297c3194133861e) (w 0x4cc12982970b3a 0xc8c2f785a11a2a 0x2142938c7503e2 0x2fc405413389aa))))) (q (q (q (q (w 0x2f7414b87e103ef 0x1e94254889704a6 0x275c0788836841f 0x92e30086250c96) (w 0xc8c12581370ed9 0x180432587a5041e 0xa5c0fb87d8841f 0x12a444b825317ba)) (q (w 0x4dc3b2437b8f3a 0x1e741bd83230496 0x37c3b8820f0266 0x205432586f70e42) (w 0x13ec25480850c02 0x67460540df8332 0xa5c0fb87d68267 0x1dc444b825317ba))) (q (q (w 0x83e32581f10266 0x1f5c22981370ec5 0x24c42f785a11a2a 0x2054390820f0646) (w 0x1e6c3f185270c02 0x12a404280df0fd6 0x1f5a06fc19909f6 0x17cc22985ef1a36)) (q (w 0x92e0998770841f 0x231c1bdc83713ad 0x1f6a1cbc7630f36 0x94c5ee829703ee) (w 0x92c3cf84a9112e 0x180432587ed03e2 0x308c1bd41f78f3e 0x1804312864b0ece)))) (q (q (q (w 0x7dc19181370f3e 0x66427d808501be 0x7de1ca8b9881bf 0x205447287211635) (w 0xdee26a80df053e 0x40c76e845301b9 0x3763ec81370eca 0xedc35582390b39)) (q (w 0x125c17d84730eca 0x34543ec80dd1312 0x1c4c20985d30b42 0x2394325863f0c4a) (w 0x1e740a28601102a 0x13ec254808506f6 0xb0415e829f0332 0x3763e384d501be))) (q (q (w 0x1c841078da50ec5 0x1fac3f18527102a 0x664254808501ba 0x37606f82c1057a) (w 0x83e68a83bf1081 0x114c07c850113d1 0x1fb43fc820f0fb6 0x279c45388150e42)) (q (w 0x83c17d8766841f 0xb0406e879f028a 0x12a404280df057a 0x343a06ec19909f6) (w 0x37e2f985ef1a36 0xc8c21481f10495 0x3a8c3d18601026e 0x21440a872101be)))))) (q (q (q (q (q (w 0x1ffc3fb87f10a4e 0x13ec254819901ba 0x1dc45f88e6c81bb 0x23f450740df8e7e) (w 0x135464f81998e72 0x18941cb8d771032 0x37404286010c96 0xe9c24d420f89f6)) (q (w 0x83e10787c08497 0x377c4c8897d0615 0x399c096437b993e 0x192c1cacc1b179e) (w 0x1dc41bd81390c02 0x37427d820f193e 0x168c3e1420f8f8e 0x231c6c4874886f7))) (q (q (w 0x4e41bd85d309aa 0x205438986010c96 0x13ec14f80dd16c2 0x15821bdc7c1041e) (w 0x13542e985671b92 0xe5c69a87e6872f 0x125c1c9844f0832 0xa7c10f84130936)) (q (w 0x35dc46688150e26 0x1ef21e8c20f06f6 0xa4420783311012 0x84c0d481e9028e) (w 0x20641e887710aae 0x51410f84131aee 0xb0415e808501ba 0x34d21e8c20f053e)))) (q (q (q (w 0xf443fa8497089e 0x83c14f821f0826 0x24fa10fc7c706f6 0x4b405f83bf01d6) (w 0x4e460d88c91aae 0xdee3ca86010c96 0x1c4c24d8393072d 0x205420984190dee)) (q (w 0x2e34297439791ca 0x138426f85ad0b5e 0x2054390881f102e 0x2e340fe8dba87a3) (w 0x113c2f885f30b5e 0x105c24d84970726 0x6fc1e884130832 0x1c841cb8763028a))) (q (q (w 0x7f66bb8815119a 0x107c62f8d730935 0xa7c1bd81fc87a3 0x21410782c1057a) (w 0x37410f8c9f0ee2 0x7f63e387c109f6 0x1c92107c1411bd9 0xc8c17d82f7112a)) (q (w 0x126c1398498843f 0x35dc46685670726 0x1ef419181f109aa 0x4dc19182f708aa) (w 0xe5c3de437b8ee2 0x4dc64f829f0ee2 0x2140fe837b0f82 0x1f143e380dd193e))))) (q (q (q (q (w 0x2fc1738d3281bb 0x1dc406e81391cf6 0x3b945f141fd863a 0x7f44bb85590582) (w 0x7f606e8a21095a 0x18043258c210259 0x1dc409c837b9836 0xb0471341fd83fa)) (q (w 0x37462281fc872f 0x96c67e8bc483fb 0xe543b844179442 0xe5609c86010c96) (w 0x8e43ec845314c9 0x21a40788d5b11a2 0x10663ae8d570c86 0xe52214c0f105a9))) (q (q (w 0xe5606e81fd082e 0x1d4c101807110a1 0x1db475780f10272 0x104222ac7f90f4a) (w 0x21041478597098a 0x106422bc3bf1d3e 0x1e5451086051836 0x105c3b883950272)) (q (w 0x115404280dd03fa 0x7f420b8a210ee2 0x7f606e8c4501ba 0xcdc20189890495) (w 0x57c0c58d33099a 0x330419181cb0b9e 0x288425682e50646 0x92e0fe808501ba)))) (q (q (q (w 0x1e5430081330f7d 0x7c41258a210ee2 0x92e0fe80dd0646 0x25444c1439594e6) (w 0x1f0a22ac39b18d2 0x3aec24b844f1a6a 0x73c00b84550522 0xb0415e8e8111c6)) (q (w 0x3c44f444a5895a 0x12943d2876d1d5e 0x92c0fe80dd06f6 0x28841ca8771010a) (w 0x1f74185424b81ba 0x1e521bdc3230396 0x355a1cacc1b0832 0xec65f88e670762))) (q (q (w 0x2b2a1cac3950f8d 0x3a3a20cca2108ae 0x129632184579126 0x1e542528d550261) (w 0x1a44a88497089e 0x115405f80d3011a 0x238c0e780170736 0xe5416082bd1d02)) (q (w 0x105c3b8837b0832 0x374042824b1442 0x5e06e8c4503fa 0x4dc00b408d85d2) (w 0x3741cb8bb483fb 0x92e00b82fb011a 0x100c20389c91461 0xb54538437b899a)))))))))) (q (q (q (q (q (q (w 0x190c3238869119a 0x48c1c980eb0262 0x2f423580650932 0x1654204841b12a2) (w 0x2fc11c837b098a 0x3abc6b487e080cb 0x35a43ed41318f4a 0x4c4032879f1cc6)) (q (w 0x42c22f844680cb 0x2460d8065077e 0xa6c12e80d30c0a 0x7c40af8a190316) (w 0x288419185cf05ee 0x2b4419740658ee2 0x21475180648263 0x2d745db406581ba))) (q (q (w 0x2340fe824b00ca 0x1f1406e8c45002e 0xa5c5788e9a802f 0x1c1460d88c9017e) (w 0x2d2032c5a313ce 0x7ec476408d8b5e 0x1fbc3a780c3011a 0x51c0f180650ed2)) (q (w 0x26c14b829b0472 0x2f3c464812d017e 0x223441886231836 0x21450887710c02) (w 0x922032c31d002e 0xea42c68b210b4e 0x3bc30c893f0ce6 0x2fc04d80c301d6)))) (q (q (q (w 0x128403888c9025a 0x1db43fe87531c36 0x1c1403287f30fd6 0x1dc441889e70c46) (w 0x21450882d10502 0x1aa409c82e9002e 0x9dc66b4065802e 0x2d647e808d941e)) (q (w 0x104c74e80bf1d69 0x3764188623136a 0x1da43d08e5f0fdd 0x2d414f80dd03f7) (w 0x2d63b886010c4a 0x396c3a940dd826e 0x4e406e87a50eda 0x1dc44188623026e))) (q (q (w 0x19400b80851422 0x5c50880b481bb 0x1963e38065010a 0x5c17d88631769) (w 0x922032c0dd00ca 0x12842c68b210b56 0x19cc49f87f10752 0x3bc3ef86191422)) (q (w 0x30406180eb01e2 0x23240968bcb017e 0x279c03886230e0a 0x4e43b587511062) (w 0x5c0428281026e 0x284434240b58ffe 0xbec667821e81bb 0x2d443186a901ba))))) (q (q (q (q (w 0x1943f4877b0ff6 0x19600b8a55002e 0x1e643ac8e0b0e7d 0x2d460d8d56816b) (w 0x37609c88310c46 0x1614077c9a31461 0x12a406e81fd877e 0x23c3b880851422)) (q (w 0x87e09b8065002e 0x2d46ab812511a1 0x188c3128d8b1d4a 0x238a125c8310c02) (w 0xe941918c8103a2 0x1dc41e8824b0462 0x12a410f886303fa 0x19400b808f1422))) (q (q (w 0x8e46654065810a 0x218c5db8064810b 0x5c52a8017043e 0x83a00bc01717c2) (w 0xbac00b40658582 0x67473389e8811f 0x4dc73841338266 0x3af464c421f817e)) (q (w 0x23c3b8805b05fa 0x92e00b82f905fe 0x283a1bdc45d0b09 0xefc1bd439594de) (w 0x188c0998d8a86f7 0x1dc406f88310c02 0x16c254813906f6 0x14541bd40df8ee2)))) (q (q (q (w 0x892099c3bf08ba 0x18143ca81331836 0xc7406f81390267 0x23c3b8805b05fe) (w 0x4ca06fc0170496 0xc8c4c882ff197e 0x37c17c824b1672 0x23c3b8805b002e)) (q (w 0x37e00b82f91ce6 0x2d32099cab90669 0x5c06f808f00ca 0x1e5461082d480cb) (w 0x286411c82ff044b 0x3564300862502b2 0x327c03284a90b7e 0x19600b808f01be))) (q (q (w 0x1dc402d821f1935 0x188c6ab80b481bf 0x4e460d81371062 0x12a409b80df06f6) (w 0x19400b805b1422 0x5c1c6808f0ee2 0x1960328be100ca 0x306c6108e6510a1)) (q (w 0x154536841081bf 0xdec2238443098a 0x37a10fc3bf08ba 0x1efc09c8137033a) (w 0x288404787710f2a 0xe5c6ac408f80ca 0x5c03282eb05f2 0xec46aa885081bf)))))) (q (w 0x87c3df8c1b033a 0x1dc402d86050f2a 0x37c0328a2105d6 0x2d746ac405b802e) (w 0x23c17c82ff00b6 0x29540328c45002e 0x5b80ca 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(10,130868802688602808906743815),(11,76171477220687430374391902),(25,954875282531164297),(40,1071985919098216587),(45,9150584965792367902814),(46,13651113095330943262770),(59,1697181528371671154694),(61,8781442908838572466311),(63,11678122127),(64,14362787991),(66,9298276039463032750131),(67,106114751733806),(68,673512227933573674498984607752),(69,10035389104203581497358),(70,73148498426729669506482344),(73,15637487750),(82,127242468005662085500534803),(90,86446239720617425618026543),(91,693273021172001792512732831754),(108,129207314825421),(109,114852565094406983399596124),(110,539800194662136166444155256879),(112,9298280515572252205233),(119,9298276039463033086162),(130,102814874558598),(131,120407060603014),(137,102265051635847),(139,119859250946183),(152,69823657410009293121011916),(153,3173164278885084381190),(158,222104838832168),(166,13208413748962376736809),(171,747804643539490373091471999016),(173,8634098642579275219111),(181,71939609680754869359984774),(188,891425031574052344718489616454),(194,126455515504777),(204,32703909358605518640897833045825176493563870773351),(208,32038452888361113923944458),(220,71939794188743396533059756),(221,1076485117055426698),(226,98967926169768),(228,130304208887976),(250,109412029908191688335450154),(251,1824019977129828369),(253,94909606117824643493412911),(254,41875712506513727203578876721913847964),(258,297140974715081595626671513649),(261,623996742166819354150427910327),(263,8929061902373466005673),(264,33851841631294956146851856),(271,42041764584036814272331208955467849884),(274,172635809087538),(281,7084382987553988771984),(283,1080963428250927248),(294,282275719203508000156018958354),(296,828762948898177171),(303,9003105611335123452051),(312,8781708649257690808459),(313,121510599254173),(345,1441220608355999797),(346,5111781311226268831380319266767016),(349,9187564022332707479729),(358,9298276008124199911580),(387,138551351525532),(388,1121502422369714342),(403,220457719136328),(422,8191349782456284315798),(424,1135044011537080521),(426,1094495120471548039),(434,3911088087781599674378),(440,579423041886100376784995565706),(442,275403362341466700853890314268722080336439429663416360),(445,5132051336895465461074059339423900),(454,1139543209829392544),(458,8486331036855090684078),(465,132505379938449),(484,8966135553199758000274),(490,921139219441970303187357696050),(494,126034796753829742013726740),(510,9187577560622870315190),(526,136903762043084),(532,172627285393437),(542,8597169145428731101339),(543,1085496717980573866),(549,990912328102002771),(555,15385719596536963268700),(560,139103053766856),(567,139103053611165),(568,37480832969660159670714408),(571,34760233285634986286137366),(573,391843957598208014),(593,3911169165217732329512),(605,891425031574052344718489354278),(640,63145347830456800377844449370605707290),(647,9335174031210683580598),(649,15906463915),(662,869297544836341940),(664,33853944816841031007174696),(670,9335110971469245931693),(676,131957302051020),(677,75264635363083714307678375),(692,1139543212916678865),(722,299616854830424242736373227526),(728,747805852612901954708832616486),(730,120960977617050),(739,136355885244595),(740,9298262511619103187123),(743,72542670448848202592682128),(768,28992077918),(777,213856219643910),(778,309521584070648513798452412464),(779,213308745809960),(780,222652312666118),(781,224851335921670),(782,224853617901608),(783,3449143),(784,4612194984014522097681),(785,3514655),(786,3547451),(787,3121523),(788,9335174029561080512725),(790,1117027411990945979),(792,3481873),(794,3547409),(795,218256548134952),(796,3449113),(797,3547417),(798,3416349),(799,3547421),(800,10589007621190972997680),(804,9187573042176412975271),(805,3547423),(806,220455571390504),(807,3173218324833016274950),(808,9187577554022981533865),(809,3187015),(810,3186987),(811,1139547611231617208),(813,999917878961037335),(814,218258695880776),(817,3383599),(819,2941231),(820,3468204084480583057422),(821,91580853747288713860874288),(822,76473745650166570851860680),(824,3186995),(826,3318099),(827,3383607),(829,3121439),(832,3547447),(833,37783101309053561691562010),(838,1711436585998639196),(839,157236001693722),(844,38689094508318756312367118),(845,3547457),(846,222656742391880),(847,3099395317538511470598),(848,576509136654090295),(849,9187577559523627040977),(850,157783878418458),(851,5111781311226268831380321414504648),(853,1414180314733232157),(854,139101174333608),(856,3187019),(857,3911052058430999183366),(858,9298244511517399384240),(859,9003105606939157643476),(860,3383639),(862,3449175),(864,3514711),(866,3383643),(867,2842911),(868,3514715),(870,23287824478),(871,8670969634171383144587),(872,8892402621749313249456),(873,968374537145409671),(874,3383655),(875,316950433453550346711553859634),(876,3449191),(877,31133455732197912253612054),(882,3383659),(883,3416427),(885,3481963),(889,139104060383445),(892,1711502557166149740),(893,36574286196933771584536624),(894,1080995317913796655),(895,1035943925054292115),(897,1670905838888190044),(898,3416435),(899,3449203),(903,824257699600760999),(904,1053958323832209555),(906,8966176093294126874824),(907,21542994014),(910,3468402267056395993102),(911,34456525915544701768908806),(913,4722929494952654913628),(917,70375052943408),(918,3383667),(919,4722929496601989464156),(920,28186771550),(921,28455207006),(922,1085473625149415596),(923,1950141655537868850),(925,1080969473349263407),(943,599230082514666465032343814304),(951,14832836817),(1000,8486484144393913065499),(1024,1094495120471548102),(1025,3383583),(1026,2629919),(1027,176477924704278),(1028,13208413754460270542886),(1029,157236270161942),(1030,3449209),(1031,544999332492353592),(1032,11179303435947725226040),(1033,13872496542763753201752),(1034,27717009502),(1035,4722911482202540408888),(1036,3481959),(1037,38689869460746878073749542),(1038,100617260703894),(1039,4722911475605470642232),(1040,1062978719843737770),(1041,74962256325246109491986630),(1042,119311240405195),(1043,391843957598208026),(1044,1058448728514674830),(1045,11142297321521979711530),(1046,309519165923712734181814820878),(1047,1441214007528063023),(1048,28723642462),(1049,981886981938855958),(1050,3468199578132176617486),(1052,4612109406824502353967),(1053,11142315338119512449038),(1054,1094477525801844870),(1055,11437526296992653131814),(1057,842273747645841542),(1059,13423141001),(1060,999917328803635350),(1061,316949224232551299505336025136),(1062,1062978716488294539),(1063,1085496714558021771),(1064,3468204084480851525646),(1065,837771247731761298),(1066,4611978784841981575194),(1067,1139543212648366288),(1068,120960977207450),(1069,1044962122311065775),(1070,4722789856971967348750),(1071,864759302471499804),(1072,1121530463808848073),(1073,1085473625350676640),(1074,1085489570484134048),(1075,3121473),(1076,3416379),(1077,2580767),(1078,549711876443407393187007512634),(1079,4612208486017445404701),(1080,1121522765482574024),(1082,16980353224),(1083,3481903),(1084,38688024556625686398550030),(1085,1753183),(1086,4722659247085215596566),(1088,9335038908926667669664),(1089,2810143),(1090,3088727),(1091,1035929630799093894),(1092,4722789847075960176654),(1093,38689426680315922522431502),(1094,3547439),(1095,1697883450952171534),(1096,9335052420824927125704),(1097,3416445),(1098,869293696008708268),(1099,106114953126063),(1100,9335174027361386070216),(1101,1949911),(1102,842269349062525062),(1103,8191340775807120490643),(1104,1062978718233223343),(1105,34758794281953105021190166),(1106,1139547611231699122),(1107,3416411),(1108,2842967),(1109,136352327803005),(1110,9335174030110299455672),(1111,139104395960529),(1112,1139547611231748312),(1113,136352327802993),(1114,9187528005075795230806),(1115,1085494517078286505),(1117,14631485535),(1118,1044962120432017583),(1119,1040432130981970062),(1120,8892402627796627202221),(1121,72846562286359978792247457),(1122,74962293218737005958398120),(1124,70375052591118),(1125,8892402621749917253808),(1126,3481969),(1127,1135039063399211180),(1128,1414189110826229786),(1129,11806492703664302841873),(1130,28714386544804445347258382),(1131,4503239691824098032424754027577386),(1132,76171219038350535755694252),(1133,8634076146023963771018),(1134,1035929631336022183),(1135,563013731270271032),(1136,287236849347453308771902996502),(1138,38690090848697360352739384),(1139,8633918497494601515146),(1140,16040878255),(1141,1918659564040838266886),(1142,32340684347767820887670790),(1143,299616552599090953313529299026),(1144,11142315338119445266446),(1145,9150639008432972570679),(1146,13651153631026661179442),(1147,8633341966365030137870),(1148,175930450911287),(1149,1135009372222857372),(1150,138550948733084),(1151,9150639005139001606187),(1152,11437445227251558113302),(1153,106115020226720),(1154,13208332681418425950255),(1155,9335169527061367455956),(1156,1071985919098314891),(1157,1400683263504826418),(1158,113643491664804369251631160),(1159,1139543212648317098),(1160,139104060407925),(1161,1139544862318485724),(1162,8191345281055680061587),(1163,139104060407989),(1164,130853629173902),(1165,1071952929991499918),(1166,1414193508872806426),(1167,2434173912501107104681488659439663),(1168,13355960682153647882282),(1169,4722848419710780194863),(1170,1085497268072218825),(1171,11437765008663691845682),(1172,138546586230899),(1173,13873000952519625211960),(1174,1139532766213963936),(1175,136355549028417),(1176,1711436585461702748),(1177,102816282927131),(1178,136352327213111),(1179,8486502191235264069775),(1180,8486502191235264069766),(1181,1094495120404332698),(1182,13577366650333239574576),(1184,121510733488328),(1186,8929066404873044705419),(1187,999917328870465671),(1188,12618117945200271351830),(1189,999919527894032538),(1190,74962293218737005958660296),(1191,134704738697353),(1192,14564384972),(1193,8117540288163443466390),(1194,16711885004),(1195,13688060629973029552184),(1196,100615380688935),(1197,136352328261805),(1198,316950433453550335714759475250),(1199,76473487373224943644418235),(1200,1090000867967975594),(1201,121510196502728),(1202,9298280542513307254996),(1203,14832853192),(1204,1949791),(1205,13872528070710125060152),(1206,8634112159971199967296),(1207,8356969316130658788217708012601392),(1208,864792845495984296),(1209,9187577558973267247304),(1210,1121515066820534441),(1212,69519986937908557633470598),(1213,8486326530506415587462),(1214,8855306449626147848336),(1215,138555110105300),(1216,16645005533),(1218,16174973137),(1219,69955552220664109067963232467118645286),(1220,122060287877280),(1221,15503966254),(1222,1094477526070542490),(1224,106115221528736),(1225,1085497268139327537),(1227,9335169527061367455961),(1228,1139547611231781084),(1229,238048227246106),(1230,95667175825457),(1231,1094477526070509718),(1232,626468692609219500911581560987),(1233,133605831188693),(1234,8966135555399117086874),(1235,136905573990569),(1236,8154384215269987958920),(1237,98416760938634),(1238,19193847834),(1239,1094498968359362743),(1241,999920077314203793),(1243,4722789871818260496410),(1244,1071983718934585510),(1245,157783878352922),(1246,47832715575325),(1247,1121518367436062870),(1248,8634076146574324023500),(1249,1121528814339956912),(1250,15906275496),(1251,175930249584696),(1252,1080985970856861853),(1253,1135037413930541228),(1254,8892402629997260972201),(1255,13356005721448725102666),(1256,9187564047074940551344),(1257,931027632500577751654766149697),(1258,76171219038350535756062928),(1259,1288081174434127894),(1260,9335174016363987919017),(1261,1099011914909311159),(1262,133604756594739),(1263,517963990832963598),(1264,70375052623894),(1265,8966176068551893532811),(1266,1085494518957400233),(1267,27918336094),(1268,576512433309696026),(1269,25569525854),(1270,576512435457318934),(1272,869291496448458889),(1273,9187564045425672986807),(1274,9187577559523492823249),(1275,4722789853673566847002),(1276,238052656554040),(1277,4722789852024635015190),(1278,999917878962176135),(1279,106113609965617),(1280,1049444827861950624),(1281,8486502191785355919560),(1282,999917328870719577),(1283,1121523865061089449),(1284,9187577558973267239112),(1285,136903963369680),(1286,623996742240588306150480822446),(1287,8486331036855090659496),(1288,16175161566),(1289,1288079527045947421),(1290,130307027828941),(1291,13208413754460270772294),(1292,869295345343209638),(1293,950360688727310483),(1294,9187550532427432263849),(1295,1121529913046130869),(1296,15772475614),(1297,13208386729564038815782),(1298,8781695141208057888968),(1299,1135039056150757441),(1300,1121530463808970968),(1301,338961285294703048514827667893209276227788),(1302,1080992019110232231),(1303,1121529911972389045),(1304,9298276039463033012434),(1305,74962293209729256948105416),(1306,8486502191235465887944),(1307,8781713157805590659276),(1308,101167352135719),(1309,576512433309761562),(1310,9335147007963584700620),(1311,139104530301141),(1312,106114953125934),(1314,1949915),(1315,1121528814205984976),(1317,1441214007528054831),(1318,101167352135815),(1319,1121530462130938039),(1320,626472622171621152804904214728),(1321,133605831123122),(1322,16175128798),(1323,76171219038350535755956428),(1324,9187573055923462799573),(1325,1292603470189002844),(1326,544987236320862256),(1327,119861331779735),(1328,122059549286545),(1329,1661898639633449068),(1330,8458366497383761163935109322858522),(1331,1071984270166769703),(1332,157236270391325),(1333,76171514199766513923891408),(1338,8191345281055680241869),(1339,1121529912576630989),(1340,8523395679382683172999),(1341,1121529914053157077),(1342,576529479565557852),(1343,606654394809750490895824412698),(1344,4464630030378501595162),(1345,1121502422638207156),(1346,136902151184556),(1347,70375052943416),(1348,157788509052984),(1349,76171182144862937690120394),(1351,1540279456911474743),(1352,8781442908838840983698),(1353,1666466560019808338),(1354,139104932995265),(1355,66526292623374),(1356,1544798451580813394),(1357,76473450493254742402875596),(1358,8892330561406966055112),(1359,69521425968616984666611912),(1360,614091408353144442165298528454),(1361,1666430276203339874),(1363,9335151511563212128460),(1364,9335174027361318961352),(1365,1139547610761887957),(1366,114857140314786375599358009),(1367,38689795660247138023440432),(1368,1558314196654506013),(1370,599230082440861437500792627335),(1371,8781713157805590683866),(1373,8966180598543021744346),(1374,73148203422957272563351750),(1375,1085498367919333575),(1376,1085498367919333552),(1377,76473487400253688167137481),(1378,1139544311555875029),(1379,1080983767806246939),(1380,1085496717980950733),(1382,8523395679382683443335),(1385,8670969634721742938251),(1386,8670960626972128403595),(1387,1071983720075436198),(1388,8523395679932774531207),(1389,8929066404872709161106),(1390,968390481809039495),(1391,1139543212648243404),(1392,1855553419583356976),(1393,73148203431966121018425546),(1394,1085489570752659616),(1395,73148646126798443791212718),(1396,623994324130717185556325417147),(1397,132505916858528),(1399,1135039612953878729),(1401,9335169527060293624013),(1402,9335169527061703000269),(1403,599233709365912283561411625098),(1404,599233709365916789913845137612),(1405,68725785501744),(1406,1094477526137757862),(1407,175934276632641),(1408,8191327264457543041159),(1409,589329584920792334981152489639),(1410,1139544862318362829),(1411,8929061901822569136274),(1412,75264524673627467636146349),(1413,1099011913835569335),(1414,8523395679932774801543),(1415,8781695141208057913558),(1416,9298280542513307295960),(1417,76171514204273961841959128),(1418,9298280542513911234761),(1419,69521425977624183921279176),(1420,1085496718383546573),(1422,4706091024657837519533771406647470),(1423,1139547610493149365),(1424,4722888963654916227154),(1425,1121529912375042229),(1426,138554908754132),(1427,1121523315305275561),(1428,1121523865061040297),(1429,9187564047075276161193),(1430,9335174030111171870889),(1431,136903627743435),(1432,623997044361407791259610415304),(1433,1139543212648366292),(1435,1094498968963268755),(1436,1080992568866226350),(1437,157236471455770),(1438,1067475172176052429),(1439,9335174031209609765079),(1440,999917328870719511),(1441,76473745663681218024734920),(1442,1121529911972421813),(1443,73450729886136926427529384),(1444,1121515068766748853),(1445,9335169527061300281544),(1446,16980123816),(1447,157236001693710),(1448,1094502817254269082),(1449,8966117537701804040339),(1450,616567590404861637347895853268),(1451,8892402627796627038377),(1452,102266796662930),(1453,1094477525197996179),(1454,869295344739156113),(1455,74962256325246109492125894),(1457,12618090910408166268950),(1458,1396163716999208998),(1459,1121529362820833482),(1460,86747216783386328040857614),(1461,1139547609419407541),(1462,9335174031760506552529),(1463,1139547609822265504),(1464,1139544861915709645),(1465,1049444828398821536),(1466,423369154989801486),(1467,9335174027911947329752),(1468,8892195431974849224860),(1469,1950089428668301334),(1470,9187523502581115920545),(1471,626472924403076050965243756749),(1472,1950121864529895450),(1473,1670898687632924698),(1474,1121523865061171369),(1475,9298280542512569057464),(1476,1135041812513890484),(1477,76171514204269013099806900),(1479,104575551798932480008347677),(1480,116009685147786),(1481,1117010367546597430),(1482,136351656190009),(1483,1058448728716075162),(1486,1747432393037717551),(1487,222657211752454),(1488,14832697501),(1489,999917878492332189),(1490,175930450911285),(1491,1819489987075645487),(1492,102816485294234),(1494,8892402596458196713614),(1495,981904030141407378),(1496,1121528814138884313),(1497,8670987650769452613770),(1499,12953387165),(1500,72846488431829688939323532),(1501,1049465169229701263),(1502,1058470172212813997),(1503,1121529913046163637),(1504,4827792911429812183138106617438374),(1505,106115422847144),(1506,12953542824),(1507,1085498367919390893),(1508,11142342353119804006414),(1509,157236269916174),(1510,9335052420824927109274),(1512,1121523865061097589),(1513,8191340776356541169818),(1514,9335169526511208620205),(1515,98416425255046),(1516,69521425968616430548181126),(1517,1094498968963571890),(1518,1094498968963571893),(1519,4612109392530448465962),(1520,16175055023),(1521,1040432681274704047),(1522,3947868970543292301326),(1523,1135039063399309484),(1524,2176941007070529142798),(1525,599232499111764944048062873734),(1526,31131758528153741401669642),(1527,13651113095330943262802),(1528,8855274904080005603375),(1529,111829918476942290041921591),(1530,75263602093181567148851248),(1531,1878064824006098994),(1532,4722789847626051567654),(1533,11437499272096421175334),(1534,1049460773398061206),(1535,1080992568865833055),(1536,1121530462130847905),(1537,16443654365),(1538,71032730830600308289519770),(1539,138554573168844),(1540,8523413698179507732623),(1542,1089992620221554834),(1543,9187564047074940698790),(1544,8634058074443668545626),(1546,9187564047075276095689),(1547,139100771745960),(1548,1071985919098724522),(1549,9664061455),(1550,16711884895),(1551,105560699969583),(1552,12483526683),(1553,1080966175620202523),(1554,129207314784410),(1555,1121530463204548777),(1556,1058470170803413131),(1557,9298240007917839073450),(1559,55012618834602977764950150),(1560,133055739748507),(1561,9298276039463032791218),(1562,1085464278964977830),(1563,8781690634858845749382),(1564,1071958427885191337),(1565,139104597278893),(1566,833262149740863630),(1567,1099011915781652655),(1568,74961998034795331998515350),(1569,1085498367650988208),(1570,15503966383),(1571,616567590146589204267715207318),(1572,1139543212648366256),(1573,8670987648018593210506),(1574,1058473471284658342),(1575,138554706436213),(1577,16175194339),(1578,76170517971993845298364572),(1579,8486321992267675230262),(1580,435806883542358030672054009992),(1581,8781519476630582845610),(1582,1135028616763613340),(1584,1121502421899878560),(1586,623994626140594960057253593254),(1587,8191327264458147283090),(1588,14228791441),(1589,623997044361407791257462661287),(1590,8228076619823022727334),(1591,9187577558973266985127),(1592,623997044361407791257462669479),(1593,792729753094307879),(1595,115462009700447),(1596,1139543212648267957),(1597,1121528814205984944),(1598,1053963273782313164),(1600,74962293209714411527602344),(1601,1139516271391678608),(1602,1085489570752692436),(1603,8892375599602330140848),(1604,1121530463204679852),(1605,4908912643605202259445476209877192),(1606,131957033476281),(1607,13355929156955920621615),(1608,1094503917571219657),(1609,1121524415823773900),(1611,1121523865061171383),(1614,9039854957905986379926),(1615,15772401839),(1616,131955691233424),(1617,8855437075458637340816),(1618,623997044361407792359524728976),(1619,1103483076057931942),(1620,38690238436167346920636466),(1621,8597218688323234226386),(1622,1071953480082833547),(1623,8929061902373466046630),(1624,132505177284623),(1625,1071984816164249742),(1626,76171514199768713148104873),(1627,1121498024323219628),(1628,9187478466036227449016),(1629,1085473625149415592),(1630,819740898048262171),(1633,999917328736551072),(1634,14362787863),(1635,121510733488343),(1636,8590647322),(1637,9298276039463032750258),(1638,73146875099735434166681735),(1639,869296445190406312),(1641,1121530461325631671),(1642,119860794843274),(1643,599232499111769452597506064552),(1644,12282405014),(1645,69521425955105635021537414),(1647,101167351849095),(1648,75264635363083714307678358),(1651,1080985970655518864),(1652,9003105614086855344295),(1653,136904768422069),(1654,76171514204269011489185942),(1658,5838921751),(1659,120960977551514),(1660,76171477315281164759933111),(1661,75264524642109965081100456),(1663,623996742166819330510323900585),(1664,5111761502371808746430327438917771),(1665,4612231017210325950493),(1668,842273747646120104),(1669,1135041812513841332),(1670,9298249016208954138736),(1672,1540294300586934359),(1673,5111783788315420822729688700616904),(1674,1099011914909573335),(1675,9298280542513239957673),(1676,224852074258438),(1678,842270998262898835),(1679,1094477526137757831),(1680,6899911046515666509959),(1681,1121515614361501830),(1682,136903225057464),(1683,8781492450084345192587),(1684,8781474434036232470663),(1685,1071952930192801931),(1686,1058470170803429546),(1687,968375087236792467),(1688,1040432681274720431),(1689,8523238036351483216022),(1690,563016481593081948),(1691,601692661014597149105536589850),(1692,76171514204269011489185972),(1693,9187568552321285021865),(1695,9298280542513306992820),(1696,75264524651099022461124785),(1697,11437499272096421175318),(1698,1085498367650693293),(1699,1085498367650832557),(1700,136901614297260),(1701,1094498966815826101),(1702,1094495120404078731),(1705,126456051392551),(1706,119857236893723),(1707,10552519480648845975566),(1708,139101174399144),(1709,579421830598534487744113401870),(1710,1139547611231748280),(1711,16175194158),(1712,8633913996085943459883),(1713,589330187723269991831885373575),(1714,837755298705260571),(1715,117660226895895),(1718,9150620988537844391975),(1719,1085495069049110694),(1720,1094502817254269129),(1721,1094495120404390089),(1722,124809268355247),(1724,1288081174434340893),(1725,1441222257086570543),(1726,6899911046515666370695),(1727,1121523315305357481),(1728,1121498024188764299),(1729,1292601818639646749),(1730,222654258888719),(1733,708172432675303137889026293807),(1734,16980074664),(1735,7505115550093248009750285254524978),(1736,1914089222441812010),(1737,213858971246598),(1738,1121530463808970936),(1740,963872585308356635),(1741,1085466478122492072),(1742,15503581279),(1745,1396207697397170198),(1746,106114953052317),(1747,120409476538522),(1748,3468253621326899757070),(1749,1121529912375124149),(1750,213858702778378),(1751,139100301885597),(1752,16979919005),(1753,9335137998015349260457),(1754,76473450493255291823153328),(1755,1085464278963937319),(1756,1139547611097571545),(1758,1121528813266370720),(1759,4722884448507799199770),(1760,1292596318933803034),(1761,2176950012070290743302),(1762,136904030511321),(1765,128452980529038364334481425),(1766,1121518366965891229),(1767,9003105606937009897652),(1768,1139525066746101866),(1769,1918673077040220094479),(1771,1139532766012571808),(1772,1089998668676251814),(1773,1292559484488859662),(1774,1414189110826254383),(1776,132503232192657),(1777,13651108587333000773682),(1778,62128715735087),(1779,1010267275345448851108805279782),(1780,12282405030),(1781,1085495617529675945),(1783,1121518367771558048),(1784,139103053684881),(1787,9150404801458388541468),(1788,76169411027718040785748122),(1789,19646963250823611354791942),(1790,1099011912292032595),(1791,1071953479478657070),(1792,130845172359183),(1793,8781708637711678005421),(1794,626472924366146531820909822121),(1795,136905372786861),(1796,702640709861343247),(1798,16443080872),(1799,1121524415823511724),(1800,9298262516566905512115),(1801,1121529362955043000),(1803,1085496717980688557),(1804,76473745663672971553325268),(1806,9335174031209408135340),(1807,96723215973965199523192879),(1808,200662080110598),(1809,190771374563342),(1810,806214708352213018),(1811,8929264565456276480169),(1812,1121528813870317752),(1813,8966158054153451397289),(1814,235851351302158),(1815,75264118642582117221253288),(1816,119857237680263),(1817,120409073868934),(1818,5050775606442694630595751628365863),(1819,227054990057486),(1820,1139547609419653304),(1821,86447125308448151752818735),(1822,4464621024277013389359),(1824,623994324130717173461563048106),(1825,1040455773703315625),(1826,1121529912375050421),(1827,131957099831405),(1828,136343804387383),(1829,111829881506892948957519927),(1830,5111711971772808855189187672096916),(1831,9003105606937009922230),(1832,1121529913448792245),(1833,9335174030110903369933),(1834,128105185681579),(1835,108203104088588605979025455),(1836,106115422912680),(1838,133605830860978),(1840,5111783787408652625982233968566452),(1841,8855491099955487432747),(1842,131951059410991),(1852,837748699420811279),(1854,157242646298711),(1859,10469728283),(1861,138554573144173),(1862,1089973376754573478),(1863,14020660535082456449116),(1867,623987671570221458649149792303),(1868,76473450479738993033724076),(1869,69521425950599285541626006),(1870,1288131758479097878),(1872,22747317941034843583733247583073621982705322623122),(1875,623995230861970862932915314838),(1879,9298212957725321977899),(1880,599232500034174211926862971030),(1881,40213812376413212409556016955267596438),(1887,14631256091),(1888,76171219038350535688724649),(1889,76473745663672971553079447),(1892,981886983817609243),(1896,1094475326778867880),(1902,10552519480648845975574),(1904,38690238436166247341867100),(1907,34155622603691405556719630),(1908,114856808282398597606768730),(1909,5111781311830768621140243849298070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541410,get4 s2541410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227a032c25d1a5d 0x307c0ee408f81a2 0x30fc13f8cca81bf 0x332a125c25b11d2) (w 0x96c4f184a91a96 0x96c4bc899e872f 0xec61b6855a8737 0x6dc4b08c05180d)) (q (w 0xec625581110762 0xf4614e80b1160d 0x5140ac8c3d15f9 0xb8c17782f3009a) (w 0x20ba201c25b0362 0x6d413844118d36 0x21241a041b58aae 0x105e12e8b3684e3))) (q (q (w 0x336a20cc71711a5 0x11561e6832b07be 0x378a252ce8713c1 0x206c3d744d7875e) (w 0x1f0a26cc7ad0f66 0x115449c44fb96c6 0x1426528832e88ab 0x145612e86ff0b3d)) (q (w 0x3a64294c1c7121d 0x8740ac81e88a5f 0xae454345858aa6 0x16fe50887ae8b53) (w 0x1fca2f8c5fb1b69 0x1fac3fe8eaf1242 0x18ce0588a1a8c5f 0x22337c6ff17d5)))) (q (q (q (w 0x154c5f54397872e 0x2b4057859e8ce7 0x11d42108b0c8d0b 0xdcc05b46a990f6) (w 0x1bd60028b06816f 0xa437a82dd0539 0x34c2108355081e 0x22ec37ac47510f6)) (q (w 0x18143518a088dff 0x30c41e68a0b07c6 0xa419c8117133e 0x34c210840b081e) (w 0x11d435486f50dfe 0x116c67b4117800a 0xed419c832f165e 0x34c210840b081e))) (q (q (w 0x45e08b847510f6 0x45c23cc4790f75 0x1a8e67c8d1e822f 0x44a354c5270df5) (w 0x236c44086f5823e 0x34544d7841b0b96 0x11d41df835517ba 0xd5643d81170006)) (q (w 0xed419c8c69074d 0x25444e0840f092a 0x1bd467b433988ea 0x241c1c383830932) (w 0x11d422e8339065a 0xd5443d80d3022e 0xed456e43398952 0x11d44a889fd081e))))) (q (q (q (q (w 0x149c10086fa8deb 0x1efc3e08c4f0f8e 0x399435446fb8826 0x1efc3e08c4f0f8e) (w 0x104c37d87a71366 0x3acc4fe46a988ea 0x1f1406984750d52 0x33343b887bd022e)) (q (w 0x1419c86f508b6 0x12a41aa887b01a6 0x156c16e86d28673 0xcb4483838319ee) (w 0x11d422e86050dea 0xd5443d80d3022e 0x363a354c3390952 0x1bee2ff8d0d12ae))) (q (q (w 0x1efc3e18c4f00b9 0x1bec48687130e5a 0x1b4c14d8239053e 0x34c2098bff02c6) (w 0x1bee3de81170f8a 0x7c41908aaf0f4d 0x33dc1c982e103ce 0x2ffc4c48953092a)) (q (w 0xa6c14f87c109aa 0x103c0148023053a 0x1bd4196845b0df6 0xce435487c50f7a) (w 0x34c08b85ff08ea 0xce6254835510f6 0x7ea354c029081d 0x1b9c382862f11ea)))) (q (q (q (w 0xa5c332823910d2 0x15f40f8832103c2 0x44c67b835f0706 0x1f144d981371836) (w 0x2bd41968ae50732 0x51c19c86f508b6 0xea408b815d1882 0x12a41aa8b07128e)) (q (w 0x21ec23a800501a6 0x168c0ce87ee83f7 0x77431785d50f2a 0x1a5433186e5101a) (w 0x15f40f883190d22 0xe642ff835f0706 0x306c46a87428c5f 0x18bc67b8113026a))) (q (q (w 0x116c5728c850826 0x1e9c15c8475065a 0x116c57a87c503f6 0x31040a383390dea) (w 0x12a41aa8b0702ba 0x45c23a80d3000a 0x5120fdc77110f6 0xc841608c810a8a)) (q (w 0xb9c6be462f8652 0x18be06982e50c5e 0x1efc3e186d70f8d 0x63c0c4857d0a4a) (w 0xa6c11c824f059e 0x2bd41cc85ff053a 0x15f237dc7c508b6 0x1bfe69085450396)))))) (q (q (q (q (q (w 0x310437f827b059d 0x7ec31786fb02ba 0x1ef42548355022e 0xcb422d8ae50732) (w 0x11d443d80d30dea 0x11d419c8be10672 0x1544646829a83f7 0xefc25684d1099a)) (q (w 0x5a45668b0d0676 0x21ec069847503f6 0xefc06c86f483f7 0xae440881e0859f) (w 0x104c5db87a70e76 0x57420784d51836 0x1f043e28771028e 0x2c1c7588a610f7a))) (q (q (w 0x1bd461280d90226 0x45c00285ff08ea 0x21ec06981fb059e 0xce629f89608227) (w 0xaf416082e1028a 0xce21aac29b053a 0x34c14b8d2105c2 0xce60d683388a7f)) (q (w 0xd540ae8ccf0a7d 0xb3c1b38339184a 0xd560fd887b01a6 0x149450a84131095) (w 0xa6c170829f12c2 0xb862ff8475053a 0x14fc317c27b0289 0x1e9c10082e102ba)))) (q (q (q (w 0x1dc426a833906aa 0xd9c3de87c10f8a 0x45c08986f5184a 0x21ec06981fb059e) (w 0x2c1c0d98c188227 0x44c0b185570dea 0x7ec16784ab000a 0x25a2089c87b01a6)) (q (w 0x7ec08982e18a9e 0xa6469982668227 0x13f46468141027e 0xcec626841f1422) (w 0xb3c0898169161a 0x11d443d80d303f6 0x44e23c8117000a 0x35a08bc0051569))) (q (q (w 0x32e419741fb8a2a 0x11742f48a30859f 0x252c22389a512a2 0xce61df847516a2) (w 0x116c22c82cf03f9 0x154085844306f6 0x24e414780090672 0x11d420b859f135e)) (q (w 0x1e9a0fec3bf0226 0x32e464b829f11be 0x155c72042cf88ea 0xb3c2e58a0d0286) (w 0x113c6a6859b0b42 0x116419787c71ae2 0x241b6844308ba 0x3644a8811316a6))))) (q (q (q (q (w 0x11d41df81fd0952 0x306c09342cf90f6 0x3ac16a87948673 0x285c36e86251276) (w 0x164414785e70f8a 0xcc424f82cf0472 0x1f043de8d710d9e 0xdb42218459065e)) (q (w 0x20040898b530012 0x12a406c89510816 0x21ec23a83bf03fa 0xc2462e8a2c859f) (w 0x28221aac137192e 0xb3c23c437b8b72 0x105e0898008859f 0x105c27ec0d117b1))) (q (q (w 0x11e443d811308ea 0xcc41d48a04882f 0x203450b8bef0ba2 0x1c8439386d50e5a) (w 0x135425085ff08ea 0x254459e89968a7f 0x172e22e84750802 0x31f41da8549120d)) (q (w 0x1254579854988ba 0x179e22e84750b96 0x2c7c5038daf0275 0xc2409d46fb992e) (w 0x33dc088810b04ce 0x282451683690b86 0x31a437d83530cda 0x30743148a0b092e)))) (q (q (q (w 0x117400384750bce 0x179e167887b082e 0x51404882f90275 0xf440ac81e5108e) (w 0x126408989690cde 0x134085847508ba 0xe3c1c38cf70222 0x241c19483690a8e)) (q (w 0x24e41da845d0a92 0x105c08984750bce 0x103a085c87b059e 0x42c60e8a0b04e2) (w 0x44c23a845d0bce 0xd41ae410b90f6 0x14fc06d403589ee 0x9c61b4844283cb))) (q (q (w 0x13de23a840112a2 0x1b944e784a10f85 0x17fc29385610dee 0x1cb41d48bee8a7f) (w 0x15841af86f70886 0x11d426a85a30a7e 0x1f0c3df85270bfe 0xd4454f8b308a7f)) (q (w 0x12541c9853f0f8a 0x1f1c3e087bd08ea 0x105c43d84f70bcf 0x23ba336c2cf0216) (w 0x104c21087c50b46 0x24e41d485e70dff 0x21ec08984750cda 0x1f0c08587c70f82))))))) (q (q (q (q (q (q (w 0x19b63de87bf059e 0x2fba0f2c5a303c9 0x189e2ff85ed0c4e 0x51403181a700b1) (w 0x179409d8d8100f2 0x2ffc31385a119a6 0x126c1d48c310876 0xd446558bfd09ea)) (q (w 0x117c29384751622 0x105c22d832f12a2 0x113c0f287c508b2 0x1efc16787c30cda) (w 0x1ef43e0810b0f8e 0x192c093405990f6 0x1f1426a85610e02 0x31a41a986fb1836))) (q (q (w 0x2fc24a84970726 0x1dc43378951065e 0x258469685250a76 0x33dc1da80eb00a6) (w 0x11d422e8ad30886 0xb3c25581130bfe 0x1643e087bd06da 0x233a031c87b082e)) (q (w 0x19bc27b84951852 0x33dc02989611a5a 0x44c23a8ad30886 0x18c167836d0956) (w 0x42e43d841700b2 0x20342e9829f0331 0x17b439087270daa 0x135416785ff08ea)))) (q (q (q (w 0xd647d80348333 0xd20d3c2b911bd 0x1e9c2268139080e 0x25840d781a700a6) (w 0x1ef424d81990a4a 0x254422f844f0f82 0x2fac22c845b065e 0x155c00384750762)) (q (w 0x12ac1b6810b1516 0x1f0c3e285a30226 0x16403187c7059e 0x49a01ac87b082e) (w 0x306c6108e650c82 0x135401a839318d2 0x1f043de85ff0f8a 0x2fc3b8845f08b2))) (q (q (w 0x1c23a83b117d6 0xdb40858a8b0aae 0xb3c2558063082e 0x3a8201ac11300b2) (w 0x8d404841998586 0x12c02781af046b 0x1c0414f8410809f 0x14940a1856319ae)) (q (w 0x80402789611a02 0x126c0cc87a70276 0x134c27a835b087a 0xec401a8b1106a2) (w 0x254419785570ee2 0x116c22c845f1516 0xdb43e080630216 0x12ac2ff847500b2))))) (q (q (q (q (w 0x105c003887b059e 0x7444cb403588f2 0xe0c571404f88ba 0xd441d34059865a) (w 0x42e14885e880c7 0x6661b481110891 0x125427b895117d6 0x44c23a84fd0012)) (q (w 0xd462981fd0aa6 0x49a0d7c87b08f2 0x3084468812790d6 0x4e460d82918f2a) (w 0x19cc05f81a70f4e 0x1dc4089847509fa 0x168c2a787bf0aa6 0x314c0fe87c30f8e))) (q (q (w 0x69e43d8479006a 0xb8c11c870300b9 0x8bc09d42cf8bfe 0x1c84346435b8afa) (w 0x11341d48bef0e5a 0x69c08882cf00ae 0x126c58a87c50b46 0x117c3e38951065e)) (q (w 0x113c22e845b08b2 0x1efc0fe87c3035e 0x1ef401a854f18a6 0x21ec23c84fd0012) (w 0x69e4b4811308ea 0x1eec3ae84530be5 0x26144a88a9e835f 0xe7c43d847508f2)))) (q (q (q (w 0xd601a81a70732 0x2b4032821f1dd5 0x15400480d1021e 0x11d41df84470886) (w 0x19643d80350226 0x30847328be50f29 0x2452087cc1b0f7e 0x66400481a78782)) (q (w 0x4e408741fd88ea 0x15643b88555026e 0x25440fe8499006a 0x44c43d8475092a) (w 0x33640af8144843f 0x151c20083bf07a2 0x7f401a85fd167a 0x21ec23a849512a2))) (q (q (w 0x21b403242cf8226 0x16b43e18375077e 0x137c16787c70b46 0x17542eb85a109c2) (w 0x198c372880d119a 0xc6434886950d2e 0x87c3d382010572 0x17fc23a84950826)) (q (w 0x21ec25781130502 0x1dc43e287c10856 0xd42aa87bf0ab2 0xc7451c81e280cb) (w 0x306c08782e3032a 0xae4417421f8272 0x23d411c821f0f4e 0x1c8434d888d0e5a)))))) (q (q (q (q (q (w 0xea461880db0e52 0xcdc40084090f86 0xd423a848f065e 0x113c3df87c110f6) (w 0x1f1c22f845908b6 0xffc550421f88ba 0x1944b442cf877e 0x9c613889c080cb)) (q (w 0x155424d821f0ee1 0x254401a84750ab2 0x1944b4887b08b6 0x200458840658f8a) (w 0x1164197833709d6 0x1084505845d08b6 0x11e443d803500ca 0x6be72381ae80cb))) (q (q (w 0xd410fc47514a9 0x110a032c06506eb 0x43a1b6c9c106da 0x1332083c479020e) (w 0xe9c0a3833706a6 0x1e54446819903c2 0x80c2b2882d0e02 0xed463487431836)) (q (w 0x1efc25682710a4e 0x311400485550ee2 0x11d4249808f0c0a 0x1941c980350bfe) (w 0x1f04089847910f6 0x41a1d8c7c706ea 0x106c4a88c6903fa 0x216424b85550ee2)))) (q (q (q (w 0xd423a8605188a 0x11e443d837500ca 0x241a083c3b10226 0x159426985250df6) (w 0x80c1c985ff0ace 0x9c41da8c690e86 0x2884249808f0012 0xdd43e0811300ca)) (q (w 0x11e40838c450ee2 0xec601a847510f6 0x6642a48b271b19 0x1c04446883b0f2a) (w 0x1d0c60d82030762 0x2413883b518d2 0x44c0328493011e 0x28843df83750f82))) (q (q (w 0x11e40838c450ee2 0x9c601a847510f6 0x10844a88387132d 0x41c13884970763) (w 0x41e43d806508ea 0xdfc0048951011d 0xefc223844300aa 0x21ec0328475020e)) (q (w 0x1efa047c11308f2 0x1dc410186151442 0xd4c45e87c30f8a 0x1d0c19b8d7306a2) (w 0x11643e38c69065e 0x23c227845d08b6 0x11d443d84790f82 0xdd40328393006a))))) (q (q (q (q (w 0xdc2032c783006b 0x1112047c007014e 0x319c053808f06fe 0x21ec01a84750816) (w 0x41e3128224811f 0x23c1d4858d0e16 0x1e540328245026e 0x23e24987bf0942)) (q (w 0x1f142d083a11411 0x188436b8ca90e86 0x21ec2ff808f0f4e 0xe4c3ca8065048a) (w 0x1ef425087c10a4e 0x3146a1408f8f7e 0x208c19d81fd0f2a 0x1c6c3408951083e))) (q (q (w 0x19443d82af0baa 0x1f142d185ff0826 0x134c0a384cc8227 0x158c0f0833b04e3) (w 0x306c087820303fa 0x1e9c09b81390e86 0x44c2ac87711496 0x1c6434d888d119a)) (q (w 0x168c29385d50e36 0x254420985ff0f8e 0x1943e2887b055e 0x228a089c7c10f7e) (w 0xdc6032819d018a 0x584010801b0469 0x80442584d3099a 0x43417587a70276)))) (q (q (q (w 0x1dc41b8879503fa 0xffc16780eb0ab2 0xe0c59e838f0892 0x44c02789070a4a) (w 0x1efc256821f0f82 0x104c24c87c30bfe 0xabc4a8841f0836 0x282c3e28475092a)) (q (w 0x2d7a00dc06510f6 0x1cb42c3849f1592 0xffc2d185d50e26 0x2d2c06c87c70752) (w 0x1f0c2ff801b0aaa 0x254420f841b0826 0x1f1423a8495055e 0x6e032887b1416))) (q (q (w 0x142c2a988ed0ee1 0x7f41af86a70016 0x91c1d487950886 0x1745f7823d048a) (w 0x1b54372872d029a 0x1f1c2d185d50e26 0x107c20985ff15ea 0x11d424a82af12a2)) (q (w 0x19443d8a0b0f8a 0x1ef43e187bf0942 0xd141e9864e809f 0xfbc29f81e50dfe) (w 0x285c009895106e6 0x243438986d5096e 0x19443d82af0826 0x1f0c3df84a109aa)))))))) (q (q (q (q (q (q (q (w 0x2fbc1a285a4821b 0x31dc29283a90ac2 0x4343e385cb120e 0x285c25b83310026) (w 0x1c6436a872d119a 0x1f0426a890d0e26 0x17fc3df84a1009e 0x106c20983ef0f86)) (q (w 0x1254157895106e6 0x21ec50587c508ea 0x4e00d87bd00ca 0x13e0a880c50511) (w 0x1a0430285570ee2 0x2b243e0890d0e36 0x6c3de84ab0026 0x12542098951055e))) (q (q (w 0x282c3e2806508ea 0xcec411401390f6 0x6e43d832903fa 0x265c1d4895d0f8d) (w 0x20941c382af0886 0x108420d89510f8a 0x21ec2ff84750826 0x31f2086c0650f86)) (q (w 0x262a089c47514ea 0x18843d38137021e 0x1efc1c98475011e 0x31a43a189850f82) (w 0xb4443d8113076a 0x241c50a8548811f 0x80c5f4410f88ea 0x9143a1819d1836)))) (q (q (q (w 0x3ac48e416180ca 0x8d623a837f0892 0x349405f829f1a85 0x189411a832f1092) (w 0x12842c6870b0d02 0x5843b88d9d0f7a 0x125c04787c7021e 0x1f0c23a8245021a)) (q (w 0x31a41d487bf00ca 0x44c1da89850f82 0x1c62047c01310f6 0x15642ea87711b96) (w 0x1ef45af85a3055e 0x108437f83ff0f8a 0x19443d85ff0826 0x1322087c7c10752))) (q (q (w 0x6c197833706a6 0x17ba00dc98510f6 0x298c49e41619126 0x6c2ac87710406) (w 0xe4c2ff87c50b46 0x1f042938c690e86 0xce43b8401b930a 0x134438085590c96)) (q (w 0x942b080eb017e 0x134c2248ad90676 0x18c652837f03fa 0x149c08785e70036) (w 0x1f0c2ff84750bd6 0x1f0425687bf0726 0xed46348743130a 0x1e54009887b0226))))) (q (q (q (q (w 0xbac641401b811e 0x4c1d8849718d2 0x1e9a087c47510f6 0x43c3e341fd85d6) (w 0xed404787950036 0x6e009887b0226 0x1dc44468c1b1791 0x17540ca81b30e36)) (q (w 0x1f043a189610f2a 0xe1c12285a3055e 0x20943e2898518d2 0x108420d8951021a) (w 0x1f0c43d85ff0826 0x23e00d801300ca 0x111c1b680a70011 0xed44fe840b021b))) (q (q (w 0x21ec23a8399130a 0x102c06c810c821f 0x43643d847513fa 0x285446b819512c1) (w 0x19211ac47506fe 0x1cdc42442cf855e 0x8d447a832f0e16 0xce62d18475048a)) (q (w 0x15540ef866b0f79 0x1dc43028c1b0406 0x28544b088a1032a 0xe4c2ff847506fe) (w 0x223c2e9433b8e86 0x306c10184d502a2 0x20a462687710f7a 0xd4c1a58b91003e)))) (q (q (q (w 0x2419d832f0dea 0xb3c19c879515a6 0x1f0c2ff87c50b46 0x43c3e0847500ca) (w 0x31a43a183c10752 0x6c047810d076a 0x2cc219cc01310f6 0xed419c83511442)) (q (w 0x11d4047810f021a 0x17ac00d801310f6 0x13542d384a2811f 0x162c2c6817d040e) (w 0x233438285650ac2 0x2fc6a1867d0cf2 0x2d2c16785251092 0xe4c2ff87c5120e))) (q (q (w 0x1d0c23a887b09fe 0x1f0c032824518d2 0x28544888234840f 0x1684485423588ea) (w 0x2fc2f0829f1a86 0xcbc42483531a4a 0x11d41228207046a 0x43c3e080650f86)) (q (w 0xec408683b50752 0x6c009808f0f8e 0x21f40fe420790f6 0x1dc43de820302a2) (w 0x2e4400f8829189a 0x1bd41a9834b017e 0x2b4c4af8009065e 0x31a43a182070f2a)))))) (q (q (q (q (q (w 0x4343e083c1076a 0x23c3e383b1021e 0x17fc23a80130036 0x319a009c06510f6) (w 0x111c205801b814e 0x11e2047c03508ea 0x2fc53c40138026 0x8e405682870012)) (q (w 0x20342ea85a10b36 0x11d437686e90d02 0x19415784130bfe 0x273c10f87c0821f) (w 0x110c02a835f021e 0x11d400983bf088e 0x28c424f84a9011e 0x1f143e389c1065a))) (q (q (w 0x11d400983bf0f7e 0x674285408f90f6 0x35d424f87950ee2 0x1e9c5ed86e505d6) (w 0x175440789ab0e26 0x104c16785a1023e 0x2cf424a84990bfa 0x1efc3e289c10226)) (q (w 0x1541af808f0bfe 0x4c1df84470886 0x282a047c87b08ea 0x23c43d83bf0226) (w 0x2544086408f8026 0x23c00983bf01b2 0x1ef2009c47910f6 0x168427585270c4e)))) (q (q (q (w 0x17942f487c10752 0xb3c3e28b151972 0x1f0c009844f08ea 0x174a047c29f0f8e) (w 0x1a04406828904e2 0x36c05f87290e4e 0x2bbc19b87c1081e 0x4c22785ff08ea)) (q (w 0x1f1c2d187bf00ca 0x154c0a8877081b3 0x2fc1988a570db6 0x11d41a684091956) (w 0x116c4a8806508ba 0x306a06dc7bd0026 0x7843d3810d8272 0x7c43b8831902a2))) (q (q (w 0x134c52b857d0aa6 0x1a6c44687130ba6 0x189c385872d0a4a 0x1f0406d83a917de) (w 0x19422785ff03ca 0x11d422d89510936 0x4c22e87c70b46 0x3643df87bd0942)) (q (w 0x254422c832f08ba 0x300206dc01308b6 0x1ef41d486270b42 0x1f042758cab0a4e) (w 0x36c3e28b1512ca 0x113c01a84750936 0x23c25687c70f86 0x254422c832f0f7e))))) (q (q (q (q (w 0x23e009845d08b6 0xb3c3e28b250bc9 0x116422d895108ba 0x288206dc29f0026) (w 0x196c404410f88ea 0x155c3b881510512 0x1c4c34086d512d2 0x1f0426a85d30e36)) (q (w 0x11d408787bd05c2 0x116c4a880650bfe 0x1f1c2d180db011e 0x43e3e1801308ba) (w 0x5440f1810d01bd 0x80c4b7411380ca 0x148409c85250e86 0x44c41781950f4e))) (q (q (w 0x19f433b88770d22 0x155c3b881510512 0x12ac21d80bf1516 0x13ac6558bfd0f7a) (w 0x1f1458a89650f82 0x113c23a849b021e 0x254422e87c700ca 0x4c22c845b065e)) (q (w 0x319a047c0db011e 0xd3401a8bdb0152 0x4c1df845b12a2 0x6c49d40db88ea) (w 0xd46298abf0a22 0x36c2548475069a 0xcbc4a88801066e 0xefc009845908b6)))) (q (q (q (w 0x27742e9401b811e 0x1b543408713050e 0xb3c26a8a170dba 0x1dc201ac0650bfe) (w 0xa7c36d81511aea 0x1f0401a87c51972 0x2fc06d849f0036 0xcc40328475069a)) (q (w 0x254440083370f7a 0x4c22c845b065e 0x36200dc08f077e 0x238201ac7c3095a) (w 0x31345458147093e 0x19400980350aaa 0x168c23a84090752 0x1dc201ac7c30f8e))) (q (q (w 0x1c6c2ab86811202 0x13543df85d31516 0xd43de84ab03ca 0x1f1421d85a3055e) (w 0x21241a88409017e 0x123422785ff08ea 0x11743e380650f86 0xd2c1a989850f82)) (q (w 0x4c22c845b065e 0x35cc19740358036 0x116422d801b006a 0x2a2a009c87b0026) (w 0x6e4d18a3112c6 0x11e201acd1312e5 0x54441f40138026 0x269c4b8859880cb))))))) (q (q (q (q (q (q (w 0x23443bf408f8bca 0x139458740d98f16 0x35bc0c08cb481b7 0x21c2087ccfb09ca) (w 0x44e2108a59076e 0xc8a08fc34b0811 0x4c40a41e5859a 0x81e49a878083fb)) (q (w 0x87e30686070ff1 0x3b7211acee90fb1 0x9c60098d551376 0x1fda166c64b1675) (w 0x319a167c6070c12 0x18243e042e1800e 0x20ca0d7c1af0673 0x40c21a433b8026))) (q (q (w 0x202c36383458026 0x2fc455833a869b 0x27545d08bfd09de 0xd321b6c491026e) (w 0x1f8420480bf0752 0xdb45d0834f17fa 0x113c4c2849b13aa 0x1b341a2434f88ce)) (q (w 0xdc6009883086db 0x34da1bac01315f5 0x11ca1c7c0131c4a 0x2aec253838b1346) (w 0x102c05f82708763 0x1a2c3648b8f0752 0x2f843b888d1033a 0x1eec3ae8d550f7e)))) (q (q (q (w 0x2844227801308fe 0x267442a427188fe 0x1efc3d38103033a 0x4d43b887c70f76) (w 0x26142a9849b026e 0x119c23f82d1069e 0x23e40628806869f 0x28441a743ff8026)) (q (w 0x28a2138c27108fe 0x8b4630434f8b76 0x1046081838e880f 0x105e00981511111) (w 0x1b42208c44f0821 0xe2c519442b870a 0x39140a2443b870a 0x281a21ec2270642))) (q (q (w 0xb3c208444589e2 0x27ac11a445f84e2 0xe3e07c838e846b 0x1eea23ac3a10935) (w 0x324c2f0445f88be 0x1efa23cc46708d6 0x25ca249c7c10d06 0x3174081887114fe)) (q (w 0x1ec2251c013089e 0x1044266c6090c16 0x163c58e441184e2 0x137e27583371a4a) (w 0x113c62284930ee1 0x9c41d8810308fe 0x4c426f849a8927 0x11ac09b8ba108f2))))) (q (q (q (q (w 0x11fc622849308ce 0x165a098c45f0822 0x2a12235c5e1097e 0x2e8424d8d2505f6) (w 0x117c20884a3026e 0x4c623f82710262 0x1d5a208c1371b99 0x4c1b6445f818a)) (q (w 0xb244ba8c6086db 0x9c419c813088f3 0xfac23584088263 0x1eea138c47f07c2) (w 0x87c3ff41318262 0x4c609887c6843f 0x1f143ae8607071d 0x113c21082730f76))) (q (q (w 0x86463041318262 0x4c609887c6871f 0x4c3d385a90f89 0x124e30787c488d7) (w 0x24bc3d844a38f4e 0x128c23544df9166 0x13862a7850888d7 0x23a27bc0d31601)) (q (w 0x2ff42548599051e 0x178432b887509d6 0x13ae098846b0b6e 0x1f6c3088a8913ad) (w 0x2fc1a687ab0ec2 0x113c43a84ef17fa 0x195c14f85b70bc2 0xd32284c3a90026)))) (q (q (q (w 0x11bc5fe87bb017e 0x288465583a90a12 0x16dc2f0844f09d6 0xd3623f813108d6) (w 0xb62237c8750261 0x192c3128d8b033a 0xb4408184350d96 0x21ac16c44eb8026)) (q (w 0x1f640ce8d551aae 0x219409c8c1b09d6 0x165c11c83a908de 0x1dc452a84a90b32) (w 0x4c1a6844f17c2 0x1f1430687c088df 0x166c05480d489d7 0x1eea06ac40b13fa))) (q (q (w 0xea4275836d86da 0x13ac02d40d581aa 0xd34227846f01aa 0x11b409840d58026) (w 0x40c38e40d581aa 0x20d2237c0131836 0x260406a4509818a 0x1446113857c81ab)) (q (w 0x10241a580dd0935 0x5aa06ec01305a2 0xcdc56b840f004a 0x11d2012c555094e) (w 0xea41b6416b8272 0x113c43a84eb01ba 0x3545088c9f0ee2 0xd3417f8131069a)))))) (q (q (q (q (q (w 0x2d3206ac47f0262 0x35406ec5b7134e 0x21d206ac131069a 0x2e5418c434d883e) (w 0x4c41a680d486db 0x51432884a881ab 0x107e1158c608263 0x10d4079845f0949)) (q (w 0x11d600989e7114e 0x22ac3ff860f0f6d 0x276c12d8a0c8a7f 0xea42a984750a8f) (w 0x295450184a9129a 0xe2c1c2853f089e 0x317423f84730f2a 0xf8454e447581aa))) (q (q (w 0x11d623f8c5d08ea 0x1e9c2a4cb950629 0x151c300869b0ac3 0x2954254894d0aa6) (w 0x1234239838b0f2a 0x317406a847507ce 0xf9e009853f08fe 0x11d60098b95150d)) (q (w 0x1edc3d887230f5d 0x113c009853f08ea 0x271c532869288eb 0x4c3fb8ac70572) (w 0xc5c22b86928acb 0x14fc3d385650402 0x1dc423a825b0f8e 0x113c06a8795188a)))) (q (q (q (w 0x10d21f3c3e708fe 0x4c4f388a71d0e 0x1814125854688af 0x28c41d484568497) (w 0x113c29f83e70952 0x115e4f58e8e87cf 0x102450184c51135 0xf9c1f089a30836)) (q (w 0x2c5a1f3c47f18ba 0x10ee23f843b12a2 0x11d630082ab13f1 0x28d22b2c0d50f29) (w 0x16a623f85a587c2 0x172e4cf86a90735 0x180434d853f0ac1 0x26da2b0c0130a7e))) (q (q (w 0x145c4c685d581d6 0x113c2b086050a8e 0xe04450853f08fe 0x4c1d484730716) (w 0x159423f848f1406 0x31741f383b10b52 0x175e23f8c548ac3 0x1ec43d6820711c9)) (q (w 0x180434d85490f6a 0x175a2a4c0130a7e 0x31741d885a90ac2 0x38c44bd456187ce) (w 0x145c2cd898d14be 0x181412d8547141a 0x11fc2b084130a92 0xe042b288a10876))))) (q (q (q (q (w 0xec42d484730716 0x1e1a1f3cc5d07ce 0x12a42d4824b08ea 0x14fc23f8c5d14aa) (w 0x1f7c06a87990fc2 0x8d400983e70f56 0xf9c3f0853f089e 0x37943b842358026)) (q (w 0x11cc1c583811142 0xec421d85a90fb6 0xf9c3cc87ab046a 0x8d60098c5d01aa) (w 0x229c1f3cab10eb9 0x2ac223ac01313ce 0x11d4303876b1c46 0x151e09c87c71836))) (q (q (w 0x15f22a4c4750f8d 0x19a22b0cc811402 0x181c3c78d6d018a 0x306c00985490f8e) (w 0x151c2b081f10462 0x28c41c2838b0752 0x1dc410585a908e6 0x31745f08a5518a6)) (q (w 0x11fc11a85650c0a 0x102426280ee8417 0x3be23f83e10836 0x129210fc2cf043d) (w 0x13145a082cf8026 0x1f1c23a83a91462 0x11fc30280ef043e 0x28c41d4854881df)))) (q (q (q (w 0x87c07784a90b52 0x3be3dd8c5d0416 0x1dfc07982cd0c01 0x11fc10f80170eb2) (w 0x16b4126420b8026 0xa2426d826f013a 0x54440f8927102e 0x1fdc3f2878d055e)) (q (w 0x4c30086810826 0x1e0c15788e4849b 0x9be00987c50f7a 0x104c450857f049a) (w 0x23245e5845e849b 0x180432581391836 0x2cea166c013043e 0x9343b6879101e6))) (q (q (w 0x180432582cd18aa 0x22843b8837301aa 0x5c23983810716 0x82c009847f043e) (w 0x317421d85a901aa 0x1eec07783b1046a 0x164c2ea8df8802f 0x2efc1d48421011e)) (q (w 0x3be43880130952 0x205434882a9138d 0x3bc3f087ab0f0e 0x24c2be40ef8026) (w 0x4540268de11352 0x37e42e580d30276 0x11cc1c580ef04b6 0xf0c3ca8be1177e))))))))) (q (q (q (q (q (q (q (q (w 0x261453584a910e2 0x354210811318aa 0x317423f8017089e 0x1f1c30587a68127) (w 0x1f8430587aa81df 0x24e07780928417 0x1e943ac8d830169 0x13c471740b58f32)) (q (w 0x2f2c3ae4235992e 0x2f2c22f812e849b 0x1f1c1f386cb0c96 0x13c472c42cd8026) (w 0x31433481f10afa 0xb343eb878702a2 0x306c05a8bbf046a 0x24c5f081390ee2))) (q (q (w 0xe2c43884a90752 0x26142398c5514d6 0x11fc62e80d50226 0x24e00980170842) (w 0x13347238a5b0499 0xffa11ac7c71836 0x1e9c3ae878301e6 0x26a2166c7c7099a)) (q (w 0x4540a2804d0396 0x2d4c5868df90072 0xb345938b2304b6 0x31143b88795046a) (w 0x11fc62e80d5089e 0x108413884730126 0x219c6bd4039802e 0x82c62289310ee2)))) (q (q (q (w 0x1f843d587d90fb6 0x24c23f844f0072 0x13e40858c2e8073 0xc340e5813f03ce) (w 0xd040268053081e 0x1e546fc8e31022a 0x11fc59c842108fe 0x10844b985930b76)) (q (w 0x35401c88710786 0xe6049801718ba 0x136210827106f5 0x190c45388930a01) (w 0x399412680f310a2 0x4c60d875d0f7e 0x1eec3e387c10c12 0x4e423f8c450ee2))) (q (q (w 0x1f0430485ec80a7 0xf9c36287211c8e 0x1824397410b8f8e 0x1f843ec87db0a4e) (w 0x21c42d083a90216 0x315401c805312e6 0x31742278093009a 0x4c00b842108fe)) (q (w 0x13623f8a110073 0x14e3a481510e79 0x24e0db81151bf1 0x1d643c9886f0f49) (w 0x24e06a80930f32 0x1422085c01314f9 0x456009878d1c6a 0x3b9a085c6090215))))) (q (q (q (q (w 0x1f843b6875301e6 0x17a40c881150216 0x6b40a28a85063e 0x4e41aa8c1b016a) (w 0x155c0ca87710126 0x164c2c7851b0a42 0x1344b985a10b76 0x258c2398c550716)) (q (w 0x21c42d483a90786 0x5c21080390762 0x3542278c5d08fe 0x1c5c1b640178026) (w 0x13623f8be08073 0x226a03dc16700f5 0x20f447340938aa2 0x1e9c4ce836c8217))) (q (q (w 0x4c29f88150d22 0x2e841398865026a 0x1e5400b847f0496 0x24c25489a3009a) (w 0x484432409381aa 0x24c23f84211742 0xbc40a24093802e 0x24c1748564822b)) (q (w 0x26044ed4093802e 0x57c202899e8323 0x391c283420b9616 0x45211ac7c70f7e) (w 0x60c267424b85da 0x133451387b6849b 0x113c009845704e3 0x3543ca82e90126)))) (q (q (q (w 0x155c44d4093802e 0x284404940d58126 0x9cc01242cd88fe 0x11fc2aa84a70036) (w 0x1e34155804e8037 0x80401c404f8fca 0x1cc430f804f0026 0xe63e28013043e)) (q (w 0x1e9a027c2ab130d 0xb3400d87710072 0xba400b809301aa 0xe5a00dc0170aca) (w 0x2e845a984f7020a 0x11fc00d8a2104e6 0x6e2b28093002e 0x2c2a01ccc1b03bd))) (q (q (w 0x8ca139c3e107d6 0x270c2f481350a72 0x26142778865182a 0x24cc21a42338a9e) (w 0x279c44688a703be 0xea42c980130c02 0x1cec60d85e10812 0x373463483530696)) (q (w 0x119c23f844f0242 0x9c43b884211742 0x119c2108ba10466 0x6c2b280d508fe) (w 0x159417480170126 0x5443c64017802e 0x11e40a2401b8fca 0x3560628b7a8127)))))) (q (q (q (q (q (w 0xc6200bc0170f75 0x486100804f0d2a 0x1802012cc910049 0x1dc452a8d5301aa) (w 0x4c3c1847f009a 0x311471e877081ab 0xd8434f42338026 0x10d421980f701ea)) (q (w 0x16841ec85970752 0x135402785d302aa 0x8cc25487bd11ca 0x1cc44f3880d114e) (w 0x21d41a180d50f82 0x1efc2518b950f06 0x1eec3d387c50eba 0x4c00b847f089e))) (q (q (w 0x3560098730809f 0xcba07ac01314b9 0x11fc2348c45004a 0x9600b84a7158a) (w 0xbcc59984f30289 0x5c232843b05de 0x1e0c6a9812081ef 0x2e543e087bd09aa)) (q (w 0x1dc426f87a70f8a 0x159407b847f193e 0x5c236804f004a 0x9600b856505d6) (w 0x2dba027c013136d 0x21d42f083531802 0x5c01285b70842 0x1a643d3402588fe)))) (q (q (q (w 0x31a460d873b0026 0xbbc0a2818d06ba 0x1dc405f829f12b6 0x12f426f840f15fa) (w 0x21d41a68337098e 0x64425488e918a6 0x943028273002e 0x12a40c840f78aca)) (q (w 0x305c2fc820a8243 0x5c07b812105de 0x35ea07bc0250aca 0x1e9c3e0812b100a) (w 0x2fc090c7710026 0xd344c685cb01d6 0x226c5108c9f0a2e 0x5c50884df0322))) (q (q (w 0x11fc012856501ee 0x3dc175856481ef 0x297c14b40f7802e 0xbcc6a4865702ab) (w 0x15942db825b1616 0x5e00b802501ee 0x5c50185a51915 0x3de62787c4804b)) (q (w 0x4ba095c0130255 0x4c096412f8026 0x4a60098128825b 0xfe20c8c013086d) (w 0x4c1fd420b8026 0x9c600983f68467 0xfd2139c0130871 0x4c42e42cd8026))))) (q (q (q (q (w 0xd0e00988c8866f 0x275a1aac0130cd1 0x4c4fd435d8026 0xdb6009881686c3) (w 0x279a1c2c0130c01 0x4c39943978026 0xf0e00989f68763 0x2f7a1f5c01313c1)) (q (w 0x4c5c743f58026 0xfe6009881a87ef 0x1cba1fdc0131641 0x4c6ab43ff8026) (w 0x106e0098d34880b 0x35e2219c0131475 0x4c6ad44358026 0x10e60098922886f))) (q (q (w 0x299221dc0130e55 0x4c6d444578026 0x11ce0098bf888cf 0x27a223ac0131115) (w 0x4c41c44a58026 0x13360098b74898b 0x36fa26ac0131bc9 0x4c42844df8026)) (q (w 0x13de0098ee089e7 0x3b72280c0131069 0x4c74e45098026 0x16e009805a8a2f) (w 0x136220cc0130831 0x4c4f644d98026 0x4e0098a868a7f 0x514684827b052d)))) (q (q (q (w 0x56461c829a8a8f 0x34a22a3c6030a8e 0x180c6954549803e 0x158671683708aab) (w 0xd522b2cb7f12a9 0x259c012458f82a2 0x16a62788b848b27 0x16a22d6c2c71691)) (q (w 0x50427882c91716 0x36e42be45cb952a 0x25c22eac985190e 0x15ec6448d490312) (w 0x14dc25484e51b2a 0x1f1a2ebcc530a8a 0x2d0c07745e78c16 0x12c28f45ed884e))) (q (q (w 0xac004836b0722 0x95c0b6807f0102 0x89c01d814504a6 0xcf42f682310442) (w 0x291c2ba84a909e2 0x255462985d70af2 0x10842cd8597130a 0x354c0f0404b884e)) (q (w 0x306c13886c3111a 0x1e142c788b484af 0x1dc460d8cc504ae 0x157411882211a82) (w 0x95e0f884210826 0xe463ea860b0f51 0x14dc2bc825701dd 0x261462984a91762))))))) (q (q (q (q (q (q (w 0x3224077425792aa 0x95c52384e50a8a 0x2d0c2ca898512aa 0x95e02583a9084e) (w 0x36e210855101b5 0x108412b8a450d6d 0x2a142a2857c8b1f 0x192c09745d78642)) (q (w 0xac36180690bdb 0x634662808104e2 0x242eb83910596 0x261424c89550332) (w 0x177c13a885311ba 0x108419e847d0826 0x182c3c0418d884e 0xb9c13042758f22))) (q (q (w 0x13c40778277028a 0x6362a9818d0bc6 0x359c14d814711ed 0x41c3618271017e) (w 0x3774435812c820f 0x41c3cb87cd1b32 0x2b944d981371836 0x276c07782c312aa)) (q (w 0x153c2a98771031a 0x2c423e80db0b1e 0x95c2cc86b70472 0x1084209804b0752) (w 0x1672025c4271686 0x8b43d340db82aa 0x23642dd8155828a 0x12c2ec84271686)))) (q (q (q (w 0xa643c8418d8aa2 0x1af410580bf0192 0x164419885070dd2 0x132c267819d093e) (w 0x51410e81810ee2 0x182c1c887f30f4a 0x1084209818d061e 0x2d0c46c85dd0b76)) (q (w 0x26142ba8525084e 0x6362a8804b0bb2 0xc4212bc09911d9 0xaa410586c30d36) (w 0x2bf419882750192 0xe440a28181099e 0x154446c81f1061e 0xb4136825684c3))) (q (q (w 0x39e07480e7050e 0xeac1ee845106c5 0x38c01786190d3a 0x76c044402d805a) (w 0x2cc04c80610516 0x1bc0a78014805f 0xb4072802f11da 0x18dc09e86b10c56)) (q (w 0x1aec07382a30c2e 0x1b0c340863b0c6a 0x141c0cb819f0a0a 0x32410586bf0dd6) (w 0x15444c285750a4a 0x1d0424f83310f02 0x2bf41c887b70f5e 0x8bc3b884cb099e))))) (q (q (q (q (w 0x5d410e8181045a 0x63413081450aa2 0x1084209895506e6 0x23642ee85bb0b42) (w 0x109c5a1804b0bb2 0x26144aa88c10aa2 0x5602585d90aa2 0x15d42a285e702a9)) (q (w 0xb64c289551886 0x64c0b981fb0735 0x354c145402f806e 0x1861128d1f0f06) (w 0x182044c5450a21 0x190c32288690c3e 0xbc68f8cc5025e 0x8e40a2822d11fa))) (q (q (w 0xbe0448c1b0952 0x9c405f8ea71989 0x3ac09686450d7a 0xc2c38883c90892) (w 0x154c301857d0706 0x167c39a83a90112 0x154c25485bb005e 0x4dc3dc80891836)) (q (w 0x154c3b886031366 0x26144aa8ae501de 0x104c00a802d0c06 0x16ec2138b430842) (w 0x2ec402585dd0bb2 0x127200ac04b0bb2 0x13bc5be402d930a 0x10f42bc402f9386)))) (q (q (q (w 0x2614017832f0a6e 0xb62d4854f005a 0x512017c2271611 0x512025c6b70b76) (w 0xbc02584a9069e 0x26146428a0b08fa 0x351c2ed8322805f 0xba030c2270916)) (q (w 0xb600a802d0b52 0x5401686031909 0x16dc4308b42805b 0x16ec0c48144805f) (w 0x13bc0e685e10bd2 0x3ba044c9c3182a 0x5600a802d005e 0x150c016c27b1c39))) (q (q (w 0xc74077402f9332 0x16e42f2849d005e 0x1eea017c015084a 0x355432188a704e6) (w 0xfb41d480b50a12 0x1c42680bb0ee2 0x12a428f835f06de 0xb9c17d8dcf038e)) (q (w 0xcb423e8145198a 0x16b45278605074a 0xcac08989a714f6 0x26642f085730ad6) (w 0x10942dc802f13ea 0x27d44cc80ef002a 0x542dc8425005e 0x220c11940158f86)))))) (q (q (q (q (q (w 0x21d44aa8088805f 0x117435b8c53130a 0x2262db846508d2 0x10842f084ef10e9) (w 0x1e0a044c5b70112 0x1efa04cc7b908f6 0xc7443240b58522 0x3bc27785e908fa)) (q (w 0x38e3e180150112 0x16a40718da518b9 0x3bc27785e10b76 0x38e3e180150112) (w 0x2f843b88cb10131 0x8e429c8579090a 0x17942cd84a9053e 0x29ec1f089a3149e))) (q (q (w 0x51400b82270b72 0x22407785a91b56 0x10ac19780150f86 0x38c2d48145044e) (w 0x5404480ef1b56 0x38c00a89670f86 0x11bc0ce87d88133 0x167c43483a905ae)) (q (w 0x355420282390c86 0xb9c60d8795086e 0x12c17d8c550272 0x268c3b88967002e) (w 0x180c2a78c530aa6 0x113c2d480e30132 0x1f0c00a808901de 0x38e4c881448133)))) (q (q (q (w 0x101c35b85bb0bba 0x224077860518a6 0x123c21084250f86 0x250400a80990906) (w 0x5600a8099084e 0x2a546e28b1512cd 0x28aa04cc0150afe 0x153c6428495065a)) (q (w 0xc7c2be40e588fa 0x283c11c810681cf 0x1dc466283f31c5e 0x36448e879481d3) (w 0x5b4040802b1c66 0x252c07589ab141e 0x21a435e82710752 0x3a409786430c8a))) (q (q (w 0xae3b8857f0b96 0x20610585ed0d85 0x202046ce2f0119 0x172c0468cc50056) (w 0x39c2ef87b90afe 0xec09b807f1836 0xda41cc89b30ebe 0x2b8c19e8af90706)) (q (w 0x104c2128421084e 0x172c3b8809901ca 0x15fc2a785510aa6 0xae522847d002a) (w 0x2d201dc02102e1 0x9e466b4081998a 0xb84512408d941e 0x7ac256816700fa))))) (q (q (q (q (w 0xf8c29c8061186a 0x16b451481450392 0xe1c62183a512aa 0x139468b8c7b0af6) (w 0x358a030c9c3152a 0x840f581c7178a 0x2a5465a806102e2 0x71c5e281bc8133)) (q (w 0x32d404c8cad03d2 0x15b451b4099952a 0x12242f240b58732 0xc2c13f8a1101b3) (w 0x6cc54a8323026e 0x39600a857f0132 0x5c447e80511895 0x4dc61a81eb0042))) (q (q (w 0x2a54542832301ca 0xac04c80610956 0x7aa010c0150afe 0x6a42bb8c351776) (w 0x18404c80210a72 0x2d2010c0150afe 0x15e463d85770956 0x542bf853900a3)) (q (w 0x306c04040618056 0x15e41d282e71136 0x8403082fb0ee2 0x1eec1d783e68043) (w 0x2063dc80618f8e 0x1252010c1d10041 0xac3dd40999c26 0x4ac4058d64816b)))) (q (q (q (w 0x190c453806081cb 0x540158a9501ca 0x18605a80c7026e 0x327452740b58f72) (w 0x9464240e78586 0x179427283e3004b 0x2a5458a847f0bd2 0x11fc01240e98842)) (q (w 0x860108a84804b 0x941f08a0b0ad6 0xc846858a290bc2 0x2c5407380e9058e) (w 0x2d423f84210816 0x542bf802b152a 0x15ac2b98020804b 0x282c52785e10bca))) (q (q (w 0xf3c1e683e107c6 0x15fc0158a5f0156 0xd02010c025002a 0x27f42048b1514aa) (w 0x542bf8a9508fe 0x1ee2012c0610f72 0x8403080250842 0x966e084348043)) (q (w 0xb9c030cd3b1785 0x39e0388744816b 0x542bf85cb1789 0x51c25d40218042) (w 0x182417587c681d3 0x44e01087c1020f 0x13e20aac3390f8d 0x7c08b4167988a)))))))) (q (q (q (q (q (w 0xb2c0c48c42822f 0x5b613e8a950b82 0x17920b8c3991ca5 0x12b20b9c2bf194e) (w 0x1ec0f48c370352 0x38203dc559042a 0x2ff427c418d85d6 0x736078812c837b)) (q (w 0x2eb20edc48109f9 0x376c09741fb8aa6 0x35a12bc071042b 0x1a7a130c003000e) (w 0x772136c3d30146 0x15444e8427582ee 0xa662a18bc68523 0x4a2170c69b062d))) (q (q (w 0x192c1c2432181d6 0xd061c38960867b 0xd3e2ab81b31235 0xf0a1b1c1f10875) (w 0x96468e4369833a 0xe1e1468d268707 0x210a1c8c6030aaa 0xeae14d829702c6)) (q (w 0x25242d1888512d5 0xf762d08dfc8787 0xf867618b3f0cad 0x4a2027c3af009d) (w 0x180c028402f805e 0x309c2bd405188fa 0x209a1f3c60309e2 0x17a2215c24501e2)))) (q (q (q (w 0x13c450385e102da 0x120c243856482db 0x13820b6c60302da 0xcb41cc8b1909d2) (w 0x37ac59943298652 0x40c079885e886f 0x170c13d85e4887b 0x11be35e827088a3)) (q (w 0x11ee3d386110f81 0x269a270cb8317e5 0x2ca21f3c3e7090e 0x13c42ba8577090e) (w 0x255422844fd8c06 0x15042fb83e7028a 0xf9e3d3849303a2 0x512282c9170289))) (q (q (w 0x1146282848308a2 0x12141cc839f1131 0x180c27e84510532 0x1f041f387a70926) (w 0x182c3e387a70c22 0x3884299439f8f4e 0xe061c0836e87cf 0x1812228c9550945)) (q (w 0x124e077839f0ad2 0x81a27ec32d08a1 0x117457c4207972a 0xc4615483108a0b) (w 0x1e2a283c7ad0f12 0x141c25085bf0622 0x161c2c58239072a 0x1b0c35d869b0e0a))))) (q (q (q (w 0x1e0a188c1f1073e 0x5140c080c90536 0xebc18884fb017e 0x1eea188c7b90aa6) (w 0x3a3457382dd1296 0x72c1ca81450302 0x141e64180ee89f7 0xaa4283891f0f29)) (q (w 0x1efc0a28783045e 0x72c3b8855d0f4e 0x72c18885cd09f6 0x1f0c0b885a10bba) (w 0x2c142ec85d50826 0x150448b8b7f0aa6 0x11a4249839f16de 0x128c21080ef08a2))) (q (w 0x11440b887bd09fa 0x244a0b8c4a301de 0x5c442b85d910ea 0x128c213849301de) (w 0x15fc00a84a282e3 0x17182e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(9,8590467128),(10,136905371951218),(11,133605495619799),(13,8855473083357954695207),(16,1121528811319730305),(18,517946396431851546),(21,1121528813064822913),(22,9335174031209408176300),(23,3210102802479558344718),(25,954875282531164297),(26,623997044361407791259945992392),(28,1360166255524700202),(29,1035927981128999055),(37,616567590146571189319584022696),(38,16174997679),(39,4722884447410435317786),(40,75264561580639609889218736),(41,8486322008206566809616),(44,73148756843296081651089613),(45,1117014766332076160),(46,13651113095330943262770),(48,75264561580615967167668396),(49,76171514204273410609610896),(50,93696215596106098189680687),(59,1697181528371671154694),(61,73148535446313658018480273),(63,11678122127),(64,12766281925974237085811),(66,9298276039463032750131),(67,106114751733806),(68,1139547611231822045),(69,10035389104203581497358),(70,606663767748263064370077352104),(71,75264635376617605148704950),(73,9187451432341821816992),(76,9187568541877468266680),(82,127242468005662085500534803),(90,9187568552321285054647),(91,693308382694947378185122226186),(106,3440768),(108,1121530462600626337),(109,604188189753717388217981264050),(110,1139547611231617217),(111,11142698173774585741350),(112,9298280515572252205233),(113,869295895233233056),(114,1288131758479073302),(115,963849490866233359),(116,891425033308082321392344514600),(119,16913006721),(122,66524816007216),(123,138555110080629),(130,102814874558598),(131,106115422494833),(133,73450877460084016599351430),(134,106113676992527),(135,5111783787106347402141422176354478),(137,1121502422638010497),(138,102816418168989),(139,8929224050653896237191),(143,8191327264458147504329),(144,8855301942175141675030),(147,173174826385422),(148,157231907782670),(149,19193348118),(150,19193348110),(151,19193315342),(152,75264635336085756714582188),(153,3173164278885084381190),(158,222104838832168),(166,13208413748962376736809),(170,16913399937),(171,747804643539490373091471999016),(173,8634098642579275219111),(176,1878071421747232876),(179,8855486616152975990952),(181,999917878022512785),(182,1139547611097456809),(184,132505715343489),(185,1121515066753458342),(188,891425031574052344718489616454),(194,126455515504777),(198,1121502422638190769),(200,1558296054712582170),(204,8191345281055344517259),(208,32038452888361113923944458),(211,8191345281056015605907),(215,14020606488587319607421),(218,1058470171944280203),(220,71939794188743396533059756),(221,1076485117055426698),(222,72544146395566073649102998),(226,98967926169768),(228,130304208887976),(230,157234122432526),(237,8486488680434569994374),(242,623996740321928747607938826396),(250,109412029908191688335450154),(251,1824019977129828369),(253,1085463729074946190),(254,3383424),(258,297140974715081595626671513649),(259,136352328237113),(261,1540279456911376406),(263,8929061902373466005673),(264,33851841631294956146851856),(266,216198623455789070),(271,138555110064257),(274,172635809087538),(281,1540278906820018198),(282,13356577748428912345130),(283,1080963428250927248),(293,12550733981),(294,8781695141206178603177),(296,828762948898177171),(299,216198623455789073),(303,9003105611335123452051),(304,14362534027),(310,28110587807869520008265734),(311,9150620988538381803608),(312,1540279456911474710),(313,1558295504352788506),(314,11142090152090762821673),(328,1121528813870252208),(332,1139543212849496237),(345,1441220608355999797),(346,5111781311226268831380319266767016),(349,9187564022332707479729),(358,12617969311018801217558),(359,85770497646614),(368,238052857880624),(387,138551351525532),(388,1121502422369714342),(400,157240564826126),(403,220457719136328),(404,9335169526511544410281),(411,576496489652731918),(412,16107184253),(413,119859250724886),(414,2351232),(416,8929282592500579123370),(417,8590114830),(418,1558296054712647739),(422,139103053750487),(423,1058448728514699406),(424,1135044011537080521),(426,216198623187353614),(429,596758434119136660110869536924),(430,157234122432534),(432,576491542320398358),(433,11879317569),(434,3911088087781599674378),(436,4722848400468722704410),(438,576527280542253112),(440,3506304),(442,8389140528),(445,75264598469620857803808968),(448,121510666264714),(449,842273747041968275),(450,3539072),(451,589315982808027556989122175115),(454,1139543209829392544),(455,1121502421832769696),(456,67404514359065691985125515),(458,8486331036855090684078),(459,3408000),(461,73450729886136376067539078),(463,14966849665),(465,132505379938449),(469,6899911046515867697290),(472,3473536),(481,316950433453550337364362461206),(484,8966135553199758000274),(488,8929174493463661822102),(490,921139219441970303187357696050),(494,1094477526070108243),(496,76473745663672971351752855),(499,307042983687456023622700843014),(501,8590147606),(506,562985691509047338),(507,12765561280206010277917),(508,4722884455657577693222),(509,576524531696156754),(510,9187577560622870315190),(511,576529479565672540),(513,9335146978823103701131),(514,1288149350664855566),(515,1121528811319795872),(520,1121518366966161565),(523,4722830383870988599310),(524,576496490189807633),(525,68727597850716),(526,136903762043084),(527,1121502421430042769),(532,172627285393437),(533,4243142982560129671197),(537,70372704010266),(538,157234122645533),(539,9335137998014074421417),(540,576519580135342127),(541,8590467120),(542,864759304283488283),(543,1085496717980573866),(546,1121528812863414441),(549,990912328102002771),(554,599232500440088165882096926854),(555,1032515441575166157706788298778),(559,100066027339799),(560,139103053766856),(563,265735469504053262),(565,2031808),(567,1896063827473743894),(568,37480832969660159670714408),(569,576487143736950822),(570,4722830383871055749134),(571,34760233285634986286137366),(572,1121515067424448672),(573,16107700353),(593,16644571265),(594,70372703944730),(605,891425031574052344718489354278),(610,562999985562935343),(614,30790016974862),(618,7583834159),(619,111829881547431942942285874),(620,599233709660938544266187636774),(623,576523978181894170),(624,35063091929836598069747738),(629,16644964481),(633,216198623455821838),(635,4722929496602325114972),(640,211692274780913678),(642,626470808524565250188259262668),(644,1288149350664855574),(647,9335174031210683580598),(649,15906463915),(650,8966153571994233585811),(651,157242646298646),(660,1139543212648317101),(662,869297544836341940),(663,9335137998015013798062),(664,33853944816841031007174696),(670,9335110971469245931693),(671,70374851567638),(675,67404514350054094482522262),(676,8781474434036232544391),(677,75264635363083714307678375),(682,1004398935782244491),(688,70374851321870),(692,1139543212916678865),(706,1085468127255675049),(713,8486502194534202138824),(722,8486502194534135013576),(724,1121528812863496361),(728,747805852612901954708832616486),(730,120960977617050),(735,1085489568872742976),(739,136355885244595),(740,9298262511619103187123),(743,72542670448848202592682128),(760,9335137999663945965744),(777,213856219643910),(779,213308745809960),(780,222652312666118),(781,224851335921670),(782,224853617901608),(783,3449143),(784,4612194984014522097681),(785,3514655),(786,3547451),(788,9335174029561080512725),(790,1117027411990945979),(791,12416549032),(792,3481873),(793,116010826260627),(796,3449113),(798,3416349),(799,3547421),(804,9187573042176412975271),(805,3547423),(806,220455571390504),(809,3187015),(810,3186987),(811,1139547611231617208),(814,218258695880776),(817,3383599),(819,2941231),(824,3186995),(826,3318099),(829,3121439),(832,3547447),(834,133605830647955),(839,157236001693722),(845,3547457),(846,222656742391880),(848,576509136654090295),(849,76171477315281164759916679),(850,157783878418458),(853,1414180314733232157),(854,139101174333608),(857,3911052058430999183366),(858,9298244511517399384240),(859,9003105606939157643476),(860,3383639),(862,3449175),(864,3514711),(868,3514715),(871,8670969634171383144587),(873,968374537145409671),(876,3449191),(883,3416427),(885,3481963),(889,139104060383445),(892,1711502557166149740),(894,1080995317913796655),(898,3416435),(899,3449203),(903,824257699600760999),(904,1053958323832209555),(906,8966176093294126874824),(911,34456525915544701768908806),(922,1085473625149415596),(925,1080969473349263407),(951,14832836817),(1000,8486484144393913065499),(1025,3383583),(1030,3449209),(1031,544999332492353592),(1033,13872496542763753201752),(1036,3481959),(1038,100617260703894),(1040,1062978719843737770),(1042,119311240405195),(1043,391843957598208026),(1044,1058448728514674830),(1045,11142297321521979711530),(1047,1441214007528063023),(1054,1094477525801844870),(1055,11437526296992653131814),(1057,842273747645841542),(1063,1085496714558021771),(1069,1044962122311065775),(1073,1085473625350676640),(1074,1085489570484134048),(1076,3416379),(1077,2580767),(1079,4612208486017445404701),(1082,16980353224),(1083,3481903),(1084,38688024556625686398550030),(1091,1035929630799093894),(1094,3547439),(1096,9335052420824927125704),(1097,3416445),(1098,869293696008708268),(1099,106114953126063),(1101,1949911),(1102,842269349062525062),(1104,1062978718233223343),(1106,1139547611231699122),(1107,3416411),(1108,2842967),(1110,9335174030110299455672),(1111,139104395960529),(1112,1139547611231748312),(1115,1085494517078286505),(1118,1044962120432017583),(1119,1040432130981970062),(1121,72846562286359978792247457),(1122,74962293218737005958398120),(1125,8892402621749917253808),(1126,3481969),(1127,1135039063399211180),(1128,1414189110826229786),(1132,76171219038350535755694252),(1133,8634076146023963771018),(1140,16040878255),(1141,1918659564040838266886),(1142,32340684347767820887670790),(1144,11142315338119445266446),(1145,9150639008432972570679),(1146,13651153631026661179442),(1148,175930450911287),(1150,138550948733084),(1151,9150639005139001606187),(1153,106115020226720),(1154,13208332681418425950255),(1155,9335169527061367455956),(1156,1071985919098314891),(1159,1139543212648317098),(1161,1139544862318485724),(1162,8191345281055680061587),(1164,130853629173902),(1166,1414193508872806426),(1167,2434173912501107104681488659439663),(1170,1085497268072218825),(1172,138546586230899),(1173,13873000952519625211960),(1174,1139532766213963936),(1176,1711436585461702748),(1178,136352327213111),(1179,8486502191235264069775),(1180,8486502191235264069766),(1186,8929066404873044705419),(1188,12618117945200271351830),(1191,134704738697353),(1192,14564384972),(1194,16711885004),(1196,100615380688935),(1200,1090000867967975594),(1202,9298280542513307254996),(1203,14832853192),(1205,13872528070710125060152),(1206,8634112159971199967296),(1214,8855306449626147848336),(1215,138555110105300),(1218,16174973137),(1222,1094477526070542490),(1224,106115221528736),(1225,1085497268139327537),(1228,1139547611231781084),(1229,238048227246106),(1231,1094477526070509718),(1232,626468692609219500911581560987),(1235,136905573990569),(1238,19193847834),(1239,1094498968359362743),(1241,999920077314203793),(1244,1071983718934585510),(1245,157783878352922),(1246,47832715575325),(1247,1121518367436062870),(1248,8634076146574324023500),(1250,15906275496),(1251,175930249584696),(1252,1080985970856861853),(1253,1135037413930541228),(1254,8892402629997260972201),(1255,13356005721448725102666),(1257,931027632500577751654766149697),(1260,9335174016363987919017),(1261,1099011914909311159),(1263,517963990832963598),(1265,8966176068551893532811),(1266,1085494518957400233),(1272,869291496448458889),(1273,9187564045425672986807),(1274,9187577559523492823249),(1278,999917878962176135),(1279,106113609965617),(1281,8486502191785355919560),(1283,1121523865061089449),(1285,136903963369680),(1287,8486331036855090659496),(1288,16175161566),(1289,1288079527045947421),(1290,130307027828941),(1292,869295345343209638),(1294,9187550532427432263849),(1295,1121529913046130869),(1296,15772475614),(1297,13208386729564038815782),(1300,1121530463808970968),(1303,1121529911972389045),(1304,9298276039463033012434),(1307,8781713157805590659276),(1310,9335147007963584700620),(1311,139104530301141),(1312,106114953125934),(1317,1441214007528054831),(1318,101167352135815),(1319,1121530462130938039),(1321,133605831123122),(1322,16175128798),(1328,122059549286545),(1331,1071984270166769703),(1332,157236270391325),(1339,1121529912576630989),(1341,1121529914053157077),(1344,4464630030378501595162),(1345,1121502422638207156),(1346,136902151184556),(1348,157788509052984),(1351,1540279456911474743),(1352,8781442908838840983698),(1353,1666466560019808338),(1354,139104932995265),(1355,66526292623374),(1356,1544798451580813394),(1357,76473450493254742402875596),(1361,1666430276203339874),(1363,9335151511563212128460),(1364,9335174027361318961352),(1365,1139547610761887957),(1366,114857140314786375599358009),(1371,8781713157805590683866),(1374,73148203422957272563351750),(1376,1085498367919333552),(1377,76473487400253688167137481),(1379,1080983767806246939),(1380,1085496717980950733),(1382,8523395679382683443335),(1386,8670960626972128403595),(1389,8929066404872709161106),(1391,1139543212648243404),(1392,1855553419583356976),(1394,1085489570752659616),(1395,73148646126798443791212718),(1396,623994324130717185556325417147),(1397,132505916858528),(1402,9335169527061703000269),(1403,599233709365912283561411625098),(1406,1094477526137757862),(1407,175934276632641),(1409,589329584920792334981152489639),(1410,1139544862318362829),(1411,8929061901822569136274),(1413,1099011913835569335),(1415,8781695141208057913558),(1417,76171514204273961841959128),(1418,9298280542513911234761),(1423,1139547610493149365),(1425,1121529912375042229),(1426,138554908754132),(1427,1121523315305275561),(1429,9187564047075276161193),(1430,9335174030111171870889),(1431,136903627743435),(1432,623997044361407791259610415304),(1442,1121529911972421813),(1443,73450729886136926427529384),(1446,16980123816),(1447,157236001693710),(1450,616567590404861637347895853268),(1451,8892402627796627038377),(1452,102266796662930),(1453,1094477525197996179),(1454,869295344739156113),(1457,12618090910408166268950),(1458,1396163716999208998),(1459,1121529362820833482),(1460,86747216783386328040857614),(1461,1139547609419407541),(1462,9335174031760506552529),(1463,1139547609822265504),(1464,1139544861915709645),(1465,1049444828398821536),(1467,9335174027911947329752),(1468,8892195431974849224860),(1472,1950121864529895450),(1475,9298280542512569057464),(1476,1135041812513890484),(1481,1117010367546597430),(1482,136351656190009),(1483,1058448728716075162),(1486,1747432393037717551),(1487,222657211752454),(1488,14832697501),(1489,999917878492332189),(1490,175930450911285),(1491,1819489987075645487),(1492,102816485294234),(1495,981904030141407378),(1496,1121528814138884313),(1497,8670987650769452613770),(1499,12953387165),(1500,72846488431829688939323532),(1502,1058470172212813997),(1504,4827792911429812183138106617438374),(1505,106115422847144),(1506,12953542824),(1507,1085498367919390893),(1510,9335052420824927109274),(1512,1121523865061097589),(1513,8191340776356541169818),(1514,9335169526511208620205),(1515,98416425255046),(1517,1094498968963571890),(1520,16175055023),(1521,1040432681274704047),(1523,1135039063399309484),(1526,31131758528153741401669642),(1528,8855274904080005603375),(1529,111829918476942290041921591),(1530,75263602093181567148851248),(1531,1878064824006098994),(1533,11437499272096421175334),(1536,1121530462130847905),(1537,16443654365),(1540,8523413698179507732623),(1542,1089992620221554834),(1543,9187564047074940698790),(1544,8634058074443668545626),(1547,139100771745960),(1548,1071985919098724522),(1549,9664061455),(1551,105560699969583),(1552,12483526683),(1553,1080966175620202523),(1554,129207314784410),(1557,9298240007917839073450),(1561,9298276039463032791218),(1562,1085464278964977830),(1563,8781690634858845749382),(1565,139104597278893),(1567,1099011915781652655),(1569,1085498367650988208),(1570,15503966383),(1571,616567590146589204267715207318),(1572,1139543212648366256),(1573,8670987648018593210506),(1577,16175194339),(1579,8486321992267675230262),(1580,435806883542358030672054009992),(1581,8781519476630582845610),(1584,1121502421899878560),(1586,623994626140594960057253593254),(1588,14228791441),(1589,623997044361407791257462661287),(1590,8228076619823022727334),(1591,9187577558973266985127),(1592,623997044361407791257462669479),(1593,792729753094307879),(1596,1139543212648267957),(1598,1053963273782313164),(1600,74962293209714411527602344),(1602,1085489570752692436),(1605,4908912643605202259445476209877192),(1607,13355929156955920621615),(1611,1121523865061171383),(1615,15772401839),(1616,131955691233424),(1617,8855437075458637340816),(1621,8597218688323234226386),(1623,8929061902373466046630),(1624,132505177284623),(1625,1071984816164249742),(1626,76171514199768713148104873),(1627,1121498024323219628),(1629,1085473625149415592),(1630,819740898048262171),(1633,999917328736551072),(1634,14362787863),(1635,121510733488343),(1636,8590647322),(1637,9298276039463032750258),(1638,73146875099735434166681735),(1641,1121530461325631671),(1642,119860794843274),(1643,599232499111769452597506064552),(1647,101167351849095),(1648,75264635363083714307678358),(1651,1080985970655518864),(1652,9003105614086855344295),(1653,136904768422069),(1654,76171514204269011489185942),(1658,5838921751),(1659,120960977551514),(1661,75264524642109965081100456),(1663,623996742166819330510323900585),(1665,4612231017210325950493),(1668,842273747646120104),(1669,1135041812513841332),(1672,1540294300586934359),(1676,224852074258438),(1679,1094477526137757831),(1680,6899911046515666509959),(1681,1121515614361501830),(1682,136903225057464),(1688,1040432681274720431),(1689,8523238036351483216022),(1692,76171514204269011489185972),(1693,9187568552321285021865),(1695,9298280542513306992820),(1698,1085498367650693293),(1700,136901614297260),(1702,1094495120404078731),(1705,126456051392551),(1706,119857236893723),(1708,139101174399144),(1710,1139547611231748280),(1711,16175194158),(1712,8633913996085943459883),(1715,117660226895895),(1718,9150620988537844391975),(1725,1441222257086570543),(1727,1121523315305357481),(1730,222654258888719),(1734,16980074664),(1736,1914089222441812010),(1737,213858971246598),(1738,1121530463808970936),(1741,1085466478122492072),(1745,1396207697397170198),(1747,120409476538522),(1749,1121529912375124149),(1750,213858702778378),(1752,16979919005),(1753,9335137998015349260457),(1755,1085464278963937319),(1758,1121528813266370720),(1760,1292596318933803034),(1761,2176950012070290743302),(1766,1121518366965891229),(1767,9003105606937009897652),(1768,1139525066746101866),(1769,1918673077040220094479),(1771,1139532766012571808),(1772,1089998668676251814),(1779,1010267275345448851108805279782),(1780,12282405030),(1781,1085495617529675945),(1783,1121518367771558048),(1784,139103053684881),(1787,9150404801458388541468),(1788,76169411027718040785748122),(1789,19646963250823611354791942),(1791,1071953479478657070),(1792,130845172359183),(1793,8781708637711678005421),(1794,626472924366146531820909822121),(1795,136905372786861),(1796,702640709861343247),(1798,16443080872),(1799,1121524415823511724),(1800,9298262516566905512115),(1803,1085496717980688557),(1804,76473745663672971553325268),(1806,9335174031209408135340),(1807,96723215973965199523192879),(1811,8929264565456276480169),(1812,1121528813870317752),(1813,8966158054153451397289),(1815,75264118642582117221253288),(1817,120409073868934),(1819,227054990057486),(1820,1139547609419653304),(1821,86447125308448151752818735),(1825,1040455773703315625),(1827,131957099831405),(1828,136343804387383),(1829,111829881506892948957519927),(1830,5111711971772808855189187672096916),(1831,9003105606937009922230),(1832,1121529913448792245),(1834,128105185681579),(1835,108203104088588605979025455),(1836,106115422912680),(1838,133605830860978),(1840,5111783787408652625982233968566452),(1841,8855491099955487432747),(1842,131951059410991),(1852,837748699420811279),(1854,157242646298711),(1861,138554573144173),(1862,1089973376754573478),(1863,14020660535082456449116),(1867,623987671570221458649149792303),(1869,69521425950599285541626006),(1879,9298212957725321977899),(1887,14631256091),(1888,76171219038350535688724649),(1892,981886983817609243),(1896,1094475326778867880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ea188c4bd0951 0x21946eb417182e2 0xf1e64583c688a3 0x12542fa892510e9) (w 0x21d42488ac28927 0x2ddc2be44bd88ba 0x287459684ac89f7 0x13f627888b10aa2)) (q (w 0x3bc1cf8aab1909 0x27d423d84a302e2 0x128c24a8c850b82 0xe7c077817108f6) (w 0x11b4111813a8a0f 0x21d4277849109f6 0xe7c0b884510a0e 0x4ee23d84a301de))) (q (q (w 0x514111c2f30f29 0xa7c0c485c3123e 0x4ec3b888ad0bc2 0x1e9c308860f0f06) (w 0x21d4277849109f6 0x15fc28384bd0f7e 0x5c422884a3002a 0x1ef4077847b073e)) (q (w 0x2c7c5bc81448277 0x13ec236813b088a 0x13bc1cf84510922 0x11ec251850710ea) (w 0x28a209dc0ef02e2 0x141c248813b0926 0x5c4251847b08a2 0x51209dc39f01de)))) (q (q (q (w 0x28a42e184fd1c0e 0xe7e0fe8ae082e3 0xd0a23dc0710259 0x3943cc44918276) (w 0xdfc51b40e58a12 0xa7c00944938a36 0x10643a144a38bca 0x7e40a584728833)) (q (w 0x323c285837908e2 0x52e1cb86e7033a 0x1b645f080e918d9 0x1e540a580d50ee2) (w 0x1efc25081cb05e6 0xac430e86e30a52 0x1734009829f056e 0x6fc3de855d0bd6))) (q (q (w 0x128c2db84ab0f86 0x2dac0a2813b0f4e 0x352074c171088a 0x1ee20a5c5890e0e) (w 0xcc405f83f3081a 0x134c14f84b506c2 0x35436c85e10bca 0x16242c685a10752)) (q (w 0x35438387bd048a 0x4ec0b880e90f06 0xbcc59581448563 0xdfc4c9843a856f) (w 0x51422189c109e2 0x17dc15b82f30c06 0x170c158879509fe 0x4ec2d083fb0752))))) (q (q (q (q (w 0xfe21f9c7c30f4e 0x2af43b883311aa6 0x1f0c3de86030aa6 0x10342fb82b6881b) (w 0xfcc3dd83af0f72 0x17042e182b10f2a 0x5c409d85a107f6 0xac62fc80e90f86)) (q (w 0x1a441588aff0bc9 0xac609d87a703fa 0x23e07485b7011d 0x23c3e184a10561) (w 0x5c43de84ff0952 0x244c22e8380811f 0x153c29a851b00ae 0x15e04787bf121e))) (q (q (w 0x51427883631891 0x243c02b85c3038e 0x23c3df813b0f4e 0x12ac57f865680af) (w 0x1e9c0fe869100ae 0x1bda02bc13b02e2 0x31c19d408f83fa 0x564636417185ce)) (q (w 0x4e419142b1858a 0xabc5338b64856f 0x1f1420a878304de 0xd8e063827084df) (w 0x204c3de4381882a 0x2c2c4d785a1094e 0x10360798cc887e7 0xbd474744a38f76)))) (q (q (q (w 0x13ac3e287c107e6 0x9bc157892a87e7 0x1f0c19883f30f06 0x252410583a9085e) (w 0x203430f88930702 0x3541cb83eb0d82 0xcec251875d06e2 0x1f043018415018e)) (q (w 0x1f143dc847d0f76 0x4aa137c4eb08fe 0x7ba1f9c1030c46 0x51c0ca849f1812) (w 0x1c2414582d90b1a 0x9141f9867f0d16 0x1eec0818603075e 0x11fc3dc80cf08fa))) (q (q (w 0x16344cd870a885f 0x1f225ec1030947 0x1ec13081ef0a92 0xa746988d490352) (w 0x1e0a03dc4ad0c06 0x12f411c807b048a 0x1ee43e183af093e 0x2c1c217878280f7)) (q (w 0x134461b8005004e 0x9bc3dd860300f6 0x11fc3e1879508fa 0xddc281836480f7) (w 0x392c02083d7068e 0x8cc1a2827305b2 0x21a43828129151e 0x19e431186c10d92)))))) (q (q (q (q (q (w 0x33c122828b0cfe 0x1ec0a381650f06 0x1f0c1d787950206 0x11f43dd847f0f72) (w 0xddc250836480f7 0x392c02083d7068e 0x8cc1a2827305b2 0x21a43828129151e)) (q (w 0x19e431186c10d92 0x33c122828b0cfe 0x152a094c3af0206 0x148c0e482bf04fe) (w 0x7260ac86030a36 0x128a16cc99b0d95 0xd7c0e487bf0942 0x40c13782d904e6))) (q (q (w 0x51c0948783075e 0x1eec23f87b90f2a 0x4ec66441c988fa 0x1f1a16cc2c304e7) (w 0xdc409d8609169a 0xb6414b80bf07e6 0x1e0c0ac81c90472 0x40c13781470252)) (q (w 0x1ee423e87bb0f2a 0x7263de87c108fe 0xd162f1842709f1 0x83c657827902e6) (w 0xd142f24365852a 0x2fcc1f98708868b 0x1ee423e87bb0f2a 0x12cc017437788fe)))) (q (q (q (w 0x104c659847700d2 0x16842f285e3068a 0x40c137860306ee 0x1ef40948245075e) (w 0x1eec23f87b90f2a 0xd943c180cf08fa 0x724137847f0f72 0xbe3e1807b0956)) (q (w 0xb643c18245104d 0x9bc017807b853e 0x11f43dd87950206 0xbe23f87b90f86) (w 0x1ef43c18d530251 0x23604683448253 0x2764244832304e5 0x5046578e610302))) (q (q (w 0x9bc09482d9011a 0x11f43dd87950206 0x1dc423f87b90f86 0x14fc3dd402f805e) (w 0x1f1a046c79508fa 0x1f0409d860905fa 0x1ee4063808c8253 0x1ab43e341c988fe)) (q (w 0x72409d86090252 0xd9601787c11c4e 0x178c3e384ed1699 0x2342d0813b0c12) (w 0xd943c180cf06ee 0x9bc23f87b90f82 0x1f0c03d802f0f86 0x40c137847f0f72))))) (q (q (q (q (w 0xbe23e87bb0f2a 0xb241638d590f8d 0x9bc3e0813b0c12 0x1dc460d834280f7) (w 0xd962298456811b 0x11f423f81710f71 0x2a244d6417180f6 0x5c43d38377853e)) (q (w 0x1e54081847f0f72 0x5c603d847d0f76 0x5c41bb8a850f4d 0x9bc23f87b900f6) (w 0x11f43dd87950206 0xade11582b682e3 0x1f1c73e867b035d 0x1adc17c82f7094e))) (q (q (w 0x16ec6d58345084a 0x11fc3dc847d0282 0x6be0b8802f04de 0x21a4112823908ad) (w 0x1d7422987950206 0x3645b98144868b 0x1f1c2db8d5d05fa 0x1f040d781c90c12)) (q (w 0xbe0b8802f04de 0xbe017813b0391 0x11fc0b8c9ad0f71 0x24640a241af8c96) (w 0x7c43b882ed0562 0x10ec26a878300d2 0x1d7406388f9025e 0x1eec30181af01e6)))) (q (q (q (w 0xe14325869b08fa 0x1d720d7c47f0f72 0x11f43dd8a6905d2 0xac6017847f0f72) (w 0x192c15881af0f4d 0x1f04017826f070a 0x1ec6ae87c6835f 0x9bc3e081af0c12)) (q (w 0x41e083813a835f 0x3f4199820d00ed 0x4bc41783190202 0xa7c06389ad0466) (w 0xbb62098d1081fb 0x1e9c17680fd0bd1 0x1a6c32586c10562 0xebc083838506e2))) (q (q (w 0x1f043de81af0f86 0x11fc3dc847d0f76 0xdc207ec02f04de 0xcc411981af8d82) (w 0xcce3dc86030992 0x1684199849f07f5 0x6bc17643338f86 0x31c19985e106ef)) (q (w 0x1f043e18107075e 0x11fc3dc847d0f76 0x41e07e802f04de 0x2c2c45e825f175d) (w 0x2a3c16687830662 0x1e0a12fc4130f72 0x166c585823906c2 0x31c0d7825f0752))))))) (q (q (q (q (q (q (w 0x11f421385dd0e2a 0x3f4017847f0f72 0x41c03d826f053e 0x273c21889ac835f) (w 0xe5c27b864b0dce 0x11f43dd87c1070a 0x168403d847f0f72 0x6bc45887c70bc2)) (q (w 0x129c3df849f04de 0xc5212fc10701fa 0xac416542cd8d36 0x390c03d8281067a) (w 0x17842dd80fd04be 0x1ee083826f035e 0x26bc1e48bbd0e21 0x1ec3c1825b10b6))) (q (q (w 0x16ec12f8e43028a 0x11f408381af0bc2 0x3f4017826f08fe 0x35c053810a80f7) (w 0x347c698829704c2 0xbb2053c7150b22 0x2a3a083c3af1532 0x1b9c36089cf085a)) (q (w 0x182427b839706e2 0x29c3e387bf0f06 0x41c3e18d5d0e2a 0x109c58785a1093e) (w 0x1ec2f485e30826 0x1eec3e0860301fa 0x9bc23f87b908fa 0xac43d3407b805e)))) (q (q (q (w 0xd841c282a90c96 0x29e23f87b9018e 0x51405382e70275 0x166c11c8b4509da) (w 0x17640178b0b0f06 0x4ea07ec26f00f6 0x13e4053818b0646 0x2c2c11c878301fa)) (q (w 0x109c244802f0b36 0x29e137807b0bb2 0xbd417480ef06e1 0x1b043258a690eba) (w 0x29c1d482710d86 0x104c017847d0f76 0x29e23f87b9018e 0x391c077c161072d))) (q (q (w 0x1f043e3860901fb 0x2e5c0348320820f 0x354c06787711052 0x12dc0a38afd0f06) (w 0xe1406a864b0db2 0x182408384a70f7a 0x195c2d085910f8e 0x9bc3e080a70bca)) (q (w 0xbc03d849f09a6 0x2d52053c47f0f72 0x42e23f847d084a 0x223406f82b71835) (w 0xe143c18d53082e 0x1dc42768afd0f7a 0x6b40d9804b0c92 0x16e423f847d032a))))) (q (q (q (q (w 0x195c3e386090bca 0x1f043018c2b0216 0x29c0858657005e 0x182407e826f00f6) (w 0x179432b85a10f8e 0x9bc3e080a70216 0x1be42f2404b80f6 0xdc444986c105da)) (q (w 0x1f1c3048e47072e 0x12c3e1826f0f82 0x11f43dd847f0f72 0x37e2768c16814f) (w 0x3f603d802f04de 0xfec085c2eb0275 0x170c07e87bd0942 0xebc017826f0b42))) (q (q (w 0x11fc3dc804b0f86 0x29c3df847d0f76 0x58609d837081fb 0x179417682eb0d82) (w 0xbc13780a701fa 0x12c3e1847d0f76 0x2552053c47f0f72 0x3f62f2848316e2)) (q (w 0x1e9c0d984d50ee1 0x13d419782eb1832 0x3f42e085c3028a 0x2c920d7c6030a7a) (w 0x180c51b825f865a 0x11f402580a7035e 0x9bc03d87c1005e 0x29c0d7825e85db)))) (q (q (q (w 0x1ec3e0802f0096 0x2ef42a6425f84de 0x29c0d782ed04be 0x1f04137802f00f6) (w 0xbb61bb85e484bf 0x6bc3e3860904be 0x1ec017826f0f82 0x12c3e1847d0f76)) (q (w 0x6be053847f0f72 0x11f43dd82ed04dd 0x11fc3dc804b0f86 0x97c2d083fa84bf) (w 0xebc3e087c70c12 0x1eec23f87b90f86 0x6bc025849f08fa 0x3f42e18c1684bf))) (q (q (w 0x6bc25584ed04be 0xbc137804b014e 0xbcc317404b80f6 0x3f618a87a6814f) (w 0xe14311869b0562 0x1f1c304829f06e2 0x12c0c787c1014e 0xe5a017c02f00f6)) (q (w 0x18cc06b404b97ee 0xa5c526847f145e 0x316c191407b84a6 0x29e2a781b30442) (w 0x15ea0d7c20d0875 0x33aa12fc4e90aa2 0xb1c728426f84f6 0x8e011833e8563)))))) (q (q (q (q (q (w 0x3ba176c6eb0761 0x1684077c5270c12 0xcce66283428643 0xee0f5803b03d1) (w 0x4e4191822b1789 0x852073c77301ce 0x2c413241eb998a 0x11942738c4284cb)) (q (w 0xa0c25d433d90ea 0xf5e157836c86ef 0xfce6ca8b891c51 0x15f2216c4071789) (w 0x314c72e442f8746 0x26e4011425584aa 0x5140ad88b703da 0x1a4438989d28047))) (q (q (w 0x7160c481c48863 0x18121ffc5a307fd 0x264409d4465805e 0x282c210859288ef) (w 0x72c0a2449f88fe 0x12ce2968c6c8947 0xe5a25ec13b0025 0xbb428544c98276)) (q (w 0x1e8c155879285db 0x4fc2a188c489cf 0x77610081dc89ef 0x38616180e10645) (w 0x91421a886b0851 0x10a4078812689f7 0x10a656f8056824f 0x19a27ec4ab0a5d)))) (q (q (q (w 0x12604a80970092 0x232a04bc07109e5 0x1e465144f38ede 0x4e403f40798966) (w 0xd45988bd700f2 0x11e40c584f505d6 0x93c12d8d3b164e 0x396464b801f0526)) (q (w 0x96400f8d23049e 0x16146cd8c34803f 0x12840a54035849e 0x1fe69d8e2e80f3) (w 0x180c42182db0a91 0x5140b6802e8297 0x12ce12782f302db 0x124a01cc73b0071))) (q (q (w 0x19a281c603119e 0x36409a85c9065a 0xe428180950122 0x2ecc1c28195111a) (w 0x62c27684f10956 0x96c69f847d027e 0xe63b8813b049e 0x2ecc25583f3005d)) (q (w 0x6401c8145035a 0x93c259847d19be 0x52c421825b051e 0x13b42558ae88033) (w 0xb9c196814506de 0x2d407080d90b92 0x34fc23e86030032 0x93c147825b0966))))) (q (q (q (q (w 0xe605a802e8033 0x1efc3de84d70f71 0x1c14033c7bb0f86 0x134401c80958992) (w 0x8e423e8019095a 0x9c069829304b6 0x51200cc6031086 0x179201cc4f11c2e)) (q (w 0x52e68583cb07be 0x19a1b7c43d0f55 0x79a21ec0d50e0e 0x1d1a259c89705b6) (w 0x1c40738e3b16c6 0x3541a1864b0d7a 0x1f52073c771070a 0x39c19c87fd1d2e))) (q (q (w 0x39e09c84130ee2 0x39c5988ca10131 0x111a073c13905d2 0x13b427a80e712ce) (w 0x51469c814b05ba 0x2fc17382eb0646 0x337c25980d3016a 0x6412c824f051e)) (q (w 0x63412d82931086 0x298409a8dee816b 0x10ec3d740e79742 0x23a0c6c13b0a4e) (w 0x6342b1408f8276 0x236c033418d8276 0x307c3b843398ab2 0x1c141f580eb0672)))) (q (q (q (w 0x23c0c6813b0992 0x2fc11c87c10f8e 0x34c0a580b50032 0x34fc26982591086) (w 0x1814127828f04b6 0x37c6ec408f8032 0xfac21d836e81bf 0xb740f388db03e2)) (q (w 0x4ec19683cb05b6 0x349404c414b8bd6 0x52c4aa8629065e 0x23c30280df0ab6) (w 0x2fc127825904b6 0x9c0698cdf0526 0x210c05a828f0032 0x2661bf8340811f))) (q (q (w 0x10ec06fc2010f81 0x1dc40a5c13b0f4e 0x23c1498829031b 0xa3c4218cdf016a) (w 0x37e06f87a6811f 0xfac03380eb15ed 0xfcc26487050276 0x93c12c825b0472)) (q (w 0x2d414780d3017e 0x640478a111086 0x51417a835a8673 0x2c141798b6f0bb2) (w 0x25542b488750a82 0xce44568605084e 0x93c00c80b5011e 0x4fc6c64019851e)))))))) (q (q (q (q (q (q (q (w 0x1d3c03c8748811f 0x8bc24880710e96 0x15f205aca950276 0x253c01b8541073a) (w 0x1dc201bc19306b2 0x168401b821d016a 0x51427884450bc6 0x93c12d8239011e)) (q (w 0x640018293017e 0x6c401a4037851e 0xdc2a88c0e806b 0xde149825b095a) (w 0x12ac1b58adf1c51 0x6dc487853512c2 0xa3c00c825b006e 0x640018d22806f))) (q (q (w 0xb3c3dd408f84b2 0x1fc05f813b18fa 0xcb412584ab087e 0x17946858e110b92) (w 0x13c40a281ab011e 0x93c01b83f31a7e 0x64147803504b6 0x10ec3d340378526)) (q (w 0x12cc047c13b00ff 0x6c40f381f1049e 0x124205ac2930032 0x2fc05a8069003e) (w 0xc5c3d8401f8ee2 0x1f045fa87c6816b 0x391c56a87ba8357 0x4ac3ae87c701e6)))) (q (q (q (w 0xe4c50580d6843b 0x233434880b50ace 0x6ac10e86471006 0x134c06f8003017e) (w 0x348c2f28d0b1a7e 0x18c50540b58006 0x156c232406381ae 0x37e69185e481af)) (q (w 0x25820d5c0031806 0x4ec05a421d86d6 0x8be01789c8816b 0x17240018d23016a) (w 0x93c0018d230bca 0x6401b801f0356 0x2d612d8259051e 0x2d4070813900c5))) (q (q (w 0x348c2f285c9065a 0x6401b81ab0006 0x18e12d8259051e 0x35a05ac4251c71) (w 0x2c9c27a832f043a 0x37c2fb8d230bd2 0xb6c0318d8d016a 0x96412d801f03a6)) (q (w 0xdc00c8003051e 0xa6c1f9816e8033 0xb142788d3e803f 0xfb42ed8d44806f) (w 0x11fc23e8485079e 0x180c1cc898512aa 0x45405d81450396 0xc01b801f04b2))))) (q (q (q (q (w 0x7e127825b0032 0x180c031c1d10af1 0xdc0a2801f0396 0x25200fc25b049e) (w 0xb9c427847f08fa 0x6c401a854702ca 0x6412d8239003e 0xe440b28c70803f)) (q (w 0x96c0d885470aaa 0xa6a01ac019049e 0x25600c824f196e 0xa3405dcd3318d5) (w 0x25600c825b012a 0xd404a82e70319 0x2ec14d401f803e 0x96c0a282c5006e))) (q (q (w 0x23b201ac019049e 0x6cc41040378b4e 0x2ee172870e812b 0x8640ac82c118d9) (w 0x94c355876881af 0x8e421940df8472 0xd5208ac0bf052e 0x51c05f818d9836)) (q (w 0x6e625581b88357 0x2c8a10ec1830c5d 0xafc12985bb01b6 0xa441f4898481b7) (w 0x382127cd951c52 0x25542f440e185d6 0xb9c0ac8d08851b 0x41a148c29b052e)))) (q (q (q (w 0x9e40a282fd193e 0xa5c67081590b42 0xce602d82c30536 0xa4c0f38069024d) (w 0x152a093c0bf0472 0x1efc09383090642 0x1f1c3ae81c7193e 0xb0c10982fd05f6)) (q (w 0x1f043ca833900b6 0x564706854a824f 0xa4e093805b0586 0x9e42f1835702cd) (w 0xb0c10c889702e6 0xc2a0b3c05b0612 0x11bc06a4173826e 0x1ee420985970752))) (q (q (w 0x5cc1f086570b6e 0x37a47468c9f0952 0xa4c0b3832317c6 0x2fc02d82c3024e) (w 0x2d7407141278672 0x3a340e58ed081c7 0xc241618b5d0646 0xc8c0c085ce82cf)) (q (w 0x2d7413b84a282e7 0x89213cc2c30646 0x306c0e6864310d2 0x1e54149c1370eba) (w 0x48a190c1270ee2 0x10441c4843301d6 0x255405e830b1742 0x9746ae8425084e)))))) (q (q (q (q (q (w 0x3a340e5818b08f2 0xb0c19085cf02e6 0x8e402d81270f2a 0xb0c1498322817b) (w 0x8dc05e41238f2a 0x1dc402d82390246 0x6ac18440bd824e 0xb0c73280bd052e)) (q (w 0x2f6093877100b6 0x116c3dd8d55009d 0x26cc3e187b9089e 0x334c2608a1f0842) (w 0xbdc13f826f149e 0x9e40e58395028a 0x4e4191816716ba 0xb0c0938795017a))) (q (q (w 0xbe4071404f80b6 0x1f0430487c70272 0x2d3205ec04f0586 0x2f410f813916ba) (w 0x48c3b840bd809e 0xa5c0ac81810472 0x38e16080bd0536 0x1dc4091ce650319)) (q (w 0x2fc05e814702b2 0x1a941ae40bd81c6 0xbfc3ca875d1842 0x2fc05e83090472) (w 0x13ac027815501c6 0x13c0aa8b4d009e 0x25e0788096809f 0x21a461088d10f7d)))) (q (q (q (w 0x4dc3ae81cd0c86 0x1dc409c8c1b0f2a 0x13c1c6804f1422 0x38e30387c4817b) (w 0xaec65d412780b6 0x59e16188630646 0x8e43df89f3141d 0x190c434822511a2)) (q (w 0x23f46108c1b039a 0x59c09c81370eba 0x2f43e381270586 0x2f63ca8771009e) (w 0x2f208ac11507d5 0x1f0a027c04f17c2 0x181c540864308ae 0x36422987c51cfa))) (q (q (w 0x9dc13f87c70eba 0xaf417c82f71206 0x1eec081847f0f72 0x2f6027879508fa) (w 0x2a0432183450f85 0x59c3e286071cfa 0x40c23f87b90916 0x1d743e384530f2a)) (q (w 0x18c027847d0f76 0xbf402782fb0c06 0xc2c5b48dd080c7 0x122c09b8e7d1836) (w 0xb0443182b70ee2 0x2f4031814501ae 0x11fc3dc87950aba 0x38c22b4063809e))))) (q (q (q (q (w 0x114c3e180df00f6 0x229c17c87c70102 0x1d740e6864310d2 0x51460d82bd05ee) (w 0x89c118822d0ee2 0x1eec08180630442 0x13c23e847f0f2a 0xbac027c04f005e)) (q (w 0x6405d829480c7 0x1ee16182e70522 0x1ec02dc4eb00b5 0x16a03dc02f009e) (w 0x31c3dc405b805e 0x2f600c829a8177 0x33b206cc2c30612 0xbac1618c6b0986))) (q (q (w 0x16c06c84650032 0x2fc0914019809e 0x1dc400c80df852e 0x38409c82c300f6) (w 0x13c02d80d9028e 0x6412d80de8033 0x38409c80d9028e 0x1ec3b8805b0586)) (q (w 0x14546914019809e 0x34842a98c530aa2 0x192454a8035052e 0x13c00c82e701b2) (w 0x122430240358586 0x3841618649006a 0x18402782e701b2 0xd600c804f05ce)))) (q (q (q (w 0x13c17587c7024e 0x1865e1804e80b7 0x1ee417d8d030eb9 0x1f143e186031136) (w 0x1f1c23e87bb006a 0x2a5a031c05b00c6 0xb0415b87711836 0xebc031806101ae)) (q (w 0x1ee43e187c50f76 0x16c301889b08fa 0x230c50c405b806a 0x18e301822d10c6) (w 0x6403182e700c1 0x186027805b04b6 0x314c2cc8a530c59 0x16c12d80610c0a))) (q (q (w 0x660278019006a 0x72c2be85db1995 0x4fc50781d105e6 0x15f201ac25b0b32) (w 0xb140c78ccb0bee 0x3212027c5990312 0x17dc4e58cff1a46 0xa5c1ca81870afa)) (q (w 0x5140278d1f15fa 0x145412a8a11006a 0x26142cc8be114aa 0x181412d8c5314a6) (w 0xa4013899e806b 0xa60e38382804f 0x1eea027c415101d 0x9840958d4d173e))))))) (q (q (q (q (q (q (w 0x71c10e405b817e 0x25ac3da4061931a 0x200c4068691062a 0x26ba031c13b0c8a) (w 0xe0c05580290376 0x18414e4029800e 0xe6a030c25b052e 0x18434288e9098e)) (q (w 0x96c0028029053a 0x4060812a8053 0x7742d880410cbe 0x6fc34888030cc6) (w 0x8040a288790626 0x13fc3e087a704f6 0x1dc444384a90016 0x6409d88e9098e))) (q (q (w 0x51c302803505a2 0xa7414b8183053e 0x603080eb04b6 0x1104005c5210ab5) (w 0x1a8c2ee840f0792 0xa416f82f303a2 0x5a401389af00c2 0x60c2cc827d028a)) (q (w 0x181412d829d052e 0x1f1c437875c804f 0x44417987bb0f4e 0x9c00481450212) (w 0x181401480350032 0xea414e818300c2 0x166413e85a1135e 0x9e12d82970002)))) (q (q (q (w 0xbcc3dd886f0f8d 0x5140828e330eba 0x9f401381630f4e 0x26bc2cc83a90b42) (w 0xa5c03081830002 0x612d8019053a 0xc54719829f1a3d 0x200c1b286910f76)) (q (w 0x1d743e3812b0c86 0x37e4075813b0f4e 0x50c179825b05e2 0x5ba013c0bf0032) (w 0x9fc6f48c3f19d2 0x23a409040618282 0x100c005407b8276 0xc3403d85990bee))) (q (q (w 0x2fc00c810900aa 0x18140308035004e 0x416f80eb04b6 0x2e30280290012) (w 0x244f181b10ab5 0xd4014800b131a 0x19640ab400b8c0a 0x3ac4c6819500b6)) (q (w 0x198c19b812b00ea 0xa7c18986911006 0x8040ba815f15fa 0x1f043d381450012) (w 0x2c25785590ee2 0x6409d828100c2 0x9c05f802904b6 0x2e01a86050002))))) (q (q (q (q (w 0x1ae440783dd0701 0xc4c3e28691082a 0x5143dc8201058a 0x6409d87c10f4e) (w 0xa668f8771053e 0x1684162804f0f89 0x30fc3d381450f72 0x34c14f827b0052)) (q (w 0x64013800b1a3e 0x4302803504b6 0x1ecc26b87aa8003 0x2e3d787ad0f52) (w 0x1ebc3d680790f65 0x37ac62140278276 0xd605e82948053 0x7fc3f6842f0e95))) (q (q (w 0xb1401a404f8402 0x16dc2cb405b82ba 0x15e54a805680c3 0x69a010c0210275) (w 0xcb451e40798902 0x2ae2a88ec080f7 0x76a05ec46315e9 0x18446bd40d7800a)) (q (w 0x37e542813a81b3 0x24b2015c02b0275 0xe2c02c40e188fa 0x4160e8809480b3) (w 0xdea084c3671341 0xcac2d241118656 0x49e30383c28243 0x330a089c1130275)))) (q (q (q (w 0x154419e415788fe 0x57e54a842882bb 0xc5a027c1f1009d 0x87a0b3c30f0276) (w 0x2f1409d416981be 0x60609d84d882e7 0xffa0c6c54f1535 0x154408741a78c0e)) (q (w 0x6ae1108770821f 0x12a20ddc47d0a09 0x38045b241db89da 0x8761268d5c8403) (w 0x18343b580f10f45 0x18343a642259846 0x2b7c63e42378ea2 0x11f4572839907be))) (q (q (w 0x181c3a8424d81c2 0x7445dc42558ea6 0x181c3d2425b839e 0x18343b3425d8f46) (w 0x18343d142618ed6 0x5643b842798f3e 0x1db4304876684fb 0x17942dc89848523)) (q (w 0x15e41cc89550527 0x50c66b81d10396 0x10f214ace07027e 0x181401c847f08fa) (w 0x4ec14a8b470956 0x283c11c81430032 0x1d2a01cce07027e 0x38ec0ff87491446)))))) (q (q (q (q (q (w 0x188c40c800b062e 0xdc41d887050d22 0x244264877103fa 0x5bc0018cdf15ee) (w 0xb741788147030a 0x4ec66b803504b2 0x73c0e581430032 0x2e09f8a0f0472)) (q (w 0x4ec1b886c106c5 0x17642cb83a90f72 0x13bc24f8ba30826 0x127c0058b47060e) (w 0x134c703813f0032 0x314c2a7860309de 0x2552005c0390ad6 0x2c2f4857d0732))) (q (q (w 0x1ada005c1d10396 0x13cc2308c53002e 0x35744cc86f309de 0xbcc66b85b70cae) (w 0x72c09f81430016 0x2f82005c1d11c0e 0x72c2a98579090e 0x124201cc00b03a2)) (q (w 0xe414940918032 0x74400585530af2 0x1a404840398396 0x71c0fd8091817e) (w 0x7c1d5416f8016 0xbcc0b7829717c2 0xe9403e401f8016 0x7ec0e881cb0af2)))) (q (q (q (w 0x154c0e38c3502c6 0x99c00381cb0016 0xe414b801f0286 0x2c0e381fb0122) (w 0x7f434880fc800f 0x64003829f0276 0x15e466a851e8017 0x14e40d4884f042e)) (q (w 0x15e472a8574803f 0xe660c85370926 0x1012048c0c50f0d 0x51207ecd551376) (w 0x314280405b80b6 0x616301891882df 0xa2c144826b0e3d 0x73e4e289988353))) (q (q (w 0x1e0a12cc4e70efd 0x7444cc4267818a 0x15e40c585748527 0xaa400942958c06) (w 0xade3d3813b0f06 0x180c254815b1781 0x11320adc219027e 0x1b7a15dc449181a)) (q (w 0x2adc24e42bd8ca6 0xff2160c49b0c06 0x1e0a161c5bb143e 0xe8407342df951e) (w 0xe944e440e79b9a 0x29840ab895118d2 0xc1e6aa8ec882af 0xce11580330091))))) (q (q (q (q (w 0x5142fd8295005d 0x12617e848505f2 0xb3a184c47d0f75 0x12409d830908da) (w 0x2492024c47f0176 0x16dc4d340bb8a86 0x11fc13987b8859f 0x10c2139c47d060e)) (q (w 0x6742524309882a 0xa564c282948617 0xbf42fb8145005e 0xc3613982f90b7a) (w 0x26f2167c955059d 0x56c3df8771033a 0x1d7401787950a6a 0x17f461d8dcf028a))) (q (q (w 0x1ee402482f9061a 0x56e139801908fe 0x10ac186c2af0f89 0x1e543e18783152a) (w 0x11fc3dc875d005e 0x56e0ad82730032 0x188c3c1801902c1 0x4ac23e8ebe84e7)) (q (w 0x11fc3dc80c704e6 0xc4e181815a84e7 0x354406896b0f89 0xc9a18bc13b126a) (w 0x13a43868aa706e6 0xd1c1ec84cf0b66 0xea411982710662 0x16846e7859b0952)))) (q (q (q (w 0x8e411d8147062e 0x17ac49a83610512 0x1a042bf82810c06 0x4ec1b886c1070a) (w 0xcc410e423399ea 0x104c254820b09da 0x8cc2db89a71b9e 0xa0430183710d82)) (q (w 0xb3a105c13b19ea 0x87602489990a76 0x51410e8329005d 0x10da10ec15b0602) (w 0xbc119c535147e 0xc4c0a2820b043a 0x56c024830105fe 0x82e23f87b904e6))) (q (q (w 0x4ec1b082450f85 0x87415487a6843b 0x9cc23f87b919ea 0x1e540ad82ff0416) (w 0x33c40e878282b7 0xbbc0b6420b817e 0x82c1f5416d82b6 0x8e44f280668417)) (q (w 0x3cc509820b0f06 0x12b43dc87bb0eba 0x4ec1b886230276 0x11fc23e84c90e0a) (w 0xbbc17582f5028a 0x1fa033c02f02b6 0x5142558db303e2 0xbac0c68c790276))))))))) (q (q (q (q (q (q (q (q (w 0x11f40178af500ce 0x1260b6815b0092 0xa42de89db1729 0x10ec34d81f1062a) (w 0x514301813b070a 0xbac0b6804905de 0x56c17587a702b6 0x1dc47158e1e80cf)) (q (w 0x97c14f83a50046 0x10ec34d81f1062a 0x19c3d384a9070a 0x5b423f86030466) (w 0x4ec17781450092 0xa52011c15b05d6 0x514011832d0a82 0xbcc017815b05de))) (q (q (w 0x22a41fb402382b6 0x2c52024c3af16c6 0x5dc25b40678afe 0xb432b407f82fe) (w 0xe65648038805b 0x1e6a0adc0ab1975 0x1e2a0b6c79d0942 0x674415417798ae)) (q (w 0x82e05e8ade831b 0x68a10ec6e309c5 0x20f45cb423b8cc2 0xb6149802c84e7) (w 0x7fe1c281ff05c1 0x9c214acd6707d5 0x10cc14a42718d82 0xb3e0028ccc852b)))) (q (q (q (w 0xbd609d84190f4d 0x58c0d282171869 0x110c59789c08603 0xe4c505431388fa) (w 0x1d2c10687ae862f 0x13c45ab85e88643 0x47e08f8a02864f 0x51201dce070075)) (q (w 0x240c173832b831e 0x240c195432d8646 0x1b46c9432b8646 0x55a036c12f0256) (w 0x2e946e14157826a 0x125c4d98954866f 0x95e10182568673 0x327a19ec5f11225))) (q (q (w 0x8c30243418046 0xc3e18784bc868b 0x1d6a1acc0190f4d 0xeb42c6435b81f2) (w 0x1bc4309865d0482 0x157c29984710dde 0x10c00781c302fa 0x288c0f184730692)) (q (w 0xec440c8385111a 0xbb41bc83970e0a 0xedc08f42418942 0xd7623f8495190a) (w 0x4a106c20d06e9 0x271a009c13b040e 0x36dc1694363955a 0x914340862517f6))))) (q (q (q (q (w 0x2fec0ea82d286cb 0x2f6c3e14367848a 0xdbe20a87c486d7 0x95e3ed82570e8d) (w 0x39e21b9c0190f05 0x38241f5834301e2 0xd34575437b8686 0x11421c1c02308a2)) (q (w 0x93622e8023049a 0xa240a88a550f35 0xe2e0ce87948713 0xe3609d82eb0f7e) (w 0x1f1a1c8c2e50275 0xe4454180e381c6 0x5121c9c38d0276 0xe440aa8395880e))) (q (q (w 0x4ec1c98477071a 0xe6439a821e8733 0xe441c9832308ee 0x1d321c6c38d0276) (w 0x23b21c8c7530c12 0x53c1c9c247047a 0xa1e14482870292 0xe2e3df838d0715)) (q (w 0x1a721c6c10b02a9 0x17c1e981f70116 0x3b405281190236 0xa8c09e88ed0166) (w 0x5243228197099a 0x190c31e8355029e 0x31409786470c62 0x2dc4aa408b80e2)))) (q (q (q (w 0xa1c3e180dd0826 0x18e430f808b0506 0x1c409783550c8a 0x1cfc5f88eaf018a) (w 0x4dc09c86090eb2 0xe346b08e6304f2 0x67c0ce813b0032 0xe22045c38b0f7e)) (q (w 0x8c09786450c3e 0x23fc12e8071055e 0x4ec09c80210e7e 0xe2c3df819d03a6) (w 0x181c3f540a58116 0x840b980ab1ada 0x64144815105d6 0x187c09d80a50116))) (q (q (w 0xe2c038812f0c8a 0x35b4042828a8167 0xb940a280ab0952 0x4bc322861f0032) (w 0x22c05282e700e2 0x128425d40858276 0x4ec00c8d6d0fd2 0x2dc0558172816f)) (q (w 0x1b642ae80850f86 0xabc038812f0c8a 0x1b8c09d808b014a 0x1efc0cb82a30c3a) (w 0x29417580b3055a 0x22c1c580210276 0x4e40108254810b 0x4ec05280850216)))))) (q (q (q (q (q (w 0x1e42042c08b0716 0x843c7860705d6 0x643bf813b0032 0x31404240a58276) (w 0x6741c5808b014a 0x199c72b40858f7e 0x181c3c7408b9056 0x25c11b40a58f22)) (q (w 0x126423480328167 0xcfa019c13b18d2 0x18200ec193003a 0x11ea05bcd5d03b6) (w 0x89411b82d310d6 0xc7405b80ed84f2 0xbfc11c80850272 0x2d64058827704c6))) (q (q (w 0x42e09d801905d6 0x42c630803301d9 0xbf4131807b028a 0x640aa82eb05fe) (w 0x9dc11c80850276 0x98405982788067 0x2c40a2822b016e 0xbac17f8b5904c6)) (q (w 0x7c413b80850032 0xcc0e5813b0636 0x6403881ea8167 0x4ec23c84210276) (w 0x5141158391043e 0x7c418f81cb0166 0x9dc042813b0066 0x10b41314033805e)))) (q (q (q (w 0x6401080150afe 0x38c01982770276 0x4ec00c80a48167 0x3b639a813a814b) (w 0x1e52085c45d0b69 0x2b4085808501fa 0xbac5ac80b105fe 0x2b609d80b30032)) (q (w 0x4ec2fc810d0931 0x12a42cb8cb10046 0x5140568cb104be 0x2d6413180b101da) (w 0xcc05982eb05fa 0xce13b813b0032 0x187c41589ff17f5 0xb4c344868710ee))) (q (q (w 0x2b60a8813b048a 0x2940568c330f85 0x12bc2548033010a 0x5405687828167) (w 0xc7404280190166 0x5ba056c7950276 0x29412a815100e2 0x2b419140b38042)) (q (w 0x2b604280b30276 0x2b419182c91789 0x38c09d80850166 0x1fac30387e8815b) (w 0x4ec0b980ab0167 0x3b4010839481db 0x3b609d82e705ca 0x15fc256810f0f79))))) (q (q (q (q (w 0x2b409d8019002a 0xcac09d40fd83a6 0x46417d81e48233 0x1ad409d80ed0032) (w 0x3f405680b30aa2 0x3c406284668233 0x4dc3b5807180e2 0x21409d86070232)) (q (w 0x3f412e8255014a 0x1db208cc0ad01da 0x29409d813700e2 0x4ec00c81e480e3) (w 0x4645db825d00e2 0x3f412a80b30156 0x21409d80ad01da 0x101c12d814480e3))) (q (q (w 0x4ec09c890301c6 0x1d8a038c071074a 0x5143cd82f7012e 0x1c40f88227045a) (w 0x15fc256810f010a 0x74c09d8019002a 0x2ae1b9813a814b 0x22c269826f0289)) (q (w 0x3b4052408b802a 0x2ac3df808b0e92 0x542bf84ad021e 0x89c11681d30032) (w 0x4ec038823103e2 0x167c3e14071810a 0x1c603880e28117 0x14040f8815d1aa5)))) (q (q (q (w 0x5ac60d80c5042a 0x4ec00c878310ea 0x17d42cc40a58046 0x2b6279857d18a6) (w 0x7c411880970e85 0x1e5402487c3015a 0xd5c3dc82eb0192 0x1d740528413069a)) (q (w 0x6443a87830f76 0x113c01980850276 0x1c4457846d08ba 0x33d423387948093) (w 0x1ee41758cb11d7e 0x8c1c18499049a 0x25e09d80190f06 0x3142808a551aa5))) (q (q (w 0x1e0c04b81391836 0x8c09d80850032 0x4aa024c0710092 0x2d3409d40719b82) (w 0x2960248154812f 0x2b645283111ab9 0x51c0f8801d1bb1 0x32f200ec1e303be)) (q (w 0x6416b82d3048a 0x21a43ca87c30276 0x1084213801d0cca 0x2141648d7f015a) (w 0x29417f82eb0066 0xbe417e81450276 0x6a00ec13b014a 0x78c0ef80530406))))))) (q (q (q (q (q (q (w 0x74c00e855a8037 0x12437e401d8092 0xbe417e801d1c1e 0x124275813b014a) (w 0xce02484ea803b 0x4ec00e822b1835 0x14c086832280a7 0xcc00e813b0592)) (q (w 0x74356813a803b 0x124094804902aa 0xce58184ca803b 0x76011801d0c09) (w 0x4e45b78df10671 0x16dc09840538046 0x740aa4085914a 0x18243d2401d8092))) (q (q (w 0x129c27c40498f3e 0x36ac1618427014b 0x2b609d81410562 0x17f45b7848d1c39) (w 0xd14056850d05fa 0x4ec00c850f0b6e 0x277c12b40ad8046 0x2640ca8cc51836)) (q (w 0x104c21089550f72 0x7405687c30032 0x8c5b7813b00a6 0x14c4be809302aa) (w 0xbf409d81d302aa 0x2d9a049c13b02aa 0x14c24b8ca1104a 0x4ec056845d01c2)))) (q (q (q (w 0x74049815508fa 0x51429c82c080a7 0x2e1c58982c70956 0x2a545088483090a) (w 0x15fc015813b080e 0x14e4028402b802a 0x15bc0dc4051844e 0x240c172826f09ca)) (q (w 0x153c0e98051028a 0x15fc09d8407003a 0xac6de4015802a 0x5600e8053002a) (w 0x3002015ca210039 0x4ec00c848f0bf2 0x1ef40a8812280a3 0xac09d8019198a))) (q (q (w 0x5409d81390042 0x12ac0848c2480a7 0x37408f83c7074e 0x14c50584211a4a) (w 0xbf418e80b500a2 0x840158155003a 0x2ac00a813b0272 0x5600a8021005e)) (q (w 0xae00a802301c5 0x9c2029c01501c5 0x5427540938752 0x740158a208133) (w 0x5404b80e28057 0x8cc17584fc8157 0x14c01580990652 0x74c09d80150156))))) (q (q (q (q (w 0x10747024015803a 0x1e641838024803b 0x4ec00c87870ec2 0x541a08770804b) (w 0x5444a87708057 0x14e09d82f905fa 0xbfc6aa84e10049 0x1c2012c13b05d6)) (q (w 0xbfc00c8cc51842 0x2663e1813b05d6 0x112438580eb1701 0x741d4837f0b16) (w 0xac04c83131416 0x1442ac82c9152a 0x25c6308023068a 0x4ec00a877100a6))) (q (q (w 0x16dc3e182450b42 0x47c69283c6803b 0x943dc84211416 0x16842db87c3003a) (w 0x318401180510ab2 0x2d400a877100a6 0x4ec04b82c9068a 0x1646aa8070803b)) (q (w 0xac55382ff0f86 0x331402885fd152a 0x318400e89a70842 0x8c04b801900a6) (w 0x2c45ac401d8276 0xb2400e80b7010a 0xbe417e8019012e 0x76015813b05d6)))) (q (q (q (w 0x8c00e8be109d5 0x1daa00ec0150ee2 0x743c1402581e2 0xbac3ca813b0032) (w 0xcb435a401d8276 0x14666587c28057 0x1f0a029c01d01c5 0xec54240598b32)) (q (w 0x154c0108323080e 0x543b880190442 0x740aa80530276 0x1c600e81548077) (w 0x14c19181c71509 0x1dc409d82210076 0x71c01d4085802a 0x17942d48e0c812f))) (q (q (w 0x4ec038805301be 0x26f40244071812e 0x4dc08980498522 0x1ee401d81950646) (w 0x25e00e80530276 0x25e04b81c702d1 0x65417b82e50091 0x7409d87b90076)) (q (w 0x12610c8213028a 0x8602980210109 0x740108421012d 0x76038803b00a6) (w 0x14c03884210091 0x543b8801d0442 0x761c280158276 0xd0a010cb5b0f85)))))) (q (q (q (q (q (w 0x2bc1f6403b802a 0x12605c8ba904fe 0x14e00a843b0f61 0x1d743dc80150819) (w 0x1c623e847f0f76 0x3352042c1850289 0xe94017405580aa 0xbec173837a812f)) (q (w 0x2c00a8cc50596 0x180c650801f0ee2 0x11fc4d38145012e 0x292005c48708fa) (w 0xd4c00586b7130a 0x11fc23e85e1134e 0xbc4038400b890e 0x2964c2802e8133))) (q (q (w 0xba005c00b0b72 0x5140c7818911b2 0x264011800b0c06 0x29ec2548e4e8133) (w 0x640528ca10b72 0x2ae04c800b012e 0xf9472680eb0529 0x12a452985970472)) (q (w 0x121465085b914f6 0x8c00580970916 0x2ac038847f0132 0xb62005c0a5002a) (w 0x11fc3dc847d1d7e 0x8c182813f0596 0x3284632808c8133 0x6245038965198a)))) (q (q (q (w 0x11fc09f818f0306 0x264011800b090e 0xbd43b8408d802a 0x7a41c3807c814b) (w 0x180c180821703f6 0x12b460440ab834a 0xdfc7018165117e 0x2ac65083a71662)) (q (w 0x121c23f8603034a 0x514052802306a2 0xa7c04c808d0596 0x13ec3ae408d8016) (w 0xb9c17d87830f2a 0x2c04680190f86 0x121c0468479028a 0x541b8400b8916))) (q (q (w 0x9ec04b800a811b 0x32c404287708017 0x26142e2834300d2 0x13c42f2847f198a) (w 0x5400584870bd2 0x13c40038144810b 0x214243800b0bd2 0x121c00585e504fe)) (q (w 0x540e44007805e 0x88419688d88017 0x21630182e7014e 0x2a442b880551141) (w 0x11f430180491752 0x1260d98487090a 0x81c19182e502b5 0x1c2458023053e))))) (q (q (q (q (w 0x10543504055805e 0x2d940a384cf0662 0x1f1430180d50c3e 0x11fc3dc8015000e) (w 0x15600580550f06 0x1c6005824b00e1 0x156017805509d2 0x1e9c1a18201073d)) (q (w 0x1e0c0678603040e 0x11fc06a861f0f72 0x27fc5b24097802a 0x1dc4658815108ea) (w 0x35430f8097010a 0x2c24580550f7a 0xbc003847f0f72 0x15600a80230f06))) (q (q (w 0xd3c34880691c6d 0x81c3d38145062a 0x180c042801f0092 0x1c245802308fa) (w 0x1e0c23f87b90016 0x5402a802f130a 0x32c423f8332803f 0x54017801f0ee2)) (q (w 0xe041ee896a803f 0x1f0c16686c30e36 0x5406382b9024e 0x1eec3dc87c50f4e) (w 0x11fc011847d0f8e 0x7c00c800b000e 0x1e5421a875c800f 0xdc431182f70f06)))) (q (q (q (w 0x2e00a801905ca 0x1f0a00fc3bf0f85 0x165c3e1404984a6 0x2162cd87c280ab) (w 0x12b204bc83d0f85 0x16543e140998afe 0x29e00a8318814b 0x1f0a055c57f0799)) (q (w 0x542e840ad8b6e 0x2c600a85d2815f 0x1f0a059c3bb0f85 0x542f740b5878a) (w 0x2e600a8314816f 0x259206ec57f0955 0x28c43e140df8afe 0x38e00a836081c3))) (q (q (w 0x1f0a076ca3f0f85 0x29dc3e1407b80f6 0x4262bf890681fb 0xdb2086c01503f9) (w 0x5406a410f802a 0x44e00a839681ab 0xfaa08cc0150761 0x545d2411b802a)) (q (w 0x49e2bf89448247 0x1f0a094c57f1805 0x541fc4131988e 0x50600a83fa8277) (w 0x10e20a4c0150865 0x5421d414f802a 0x56e2bf8c6a82ab 0x11d20b2c01508e5)))))))) (q (q (q (q (q (q (w 0x542524169802a 0x5ce00a84de82df 0x6020c2c57f041d 0x4443e141818afe) (w 0x2f62bf80bc8223 0xf4208bc57f022d 0x15fc22a418f8afe 0x5e00b87c28327)) (q (w 0xcea0dcc015082d 0x15fc07b41c9802a 0x76e2bf8ae681ef 0x1f0a0efc01505c1) (w 0x15fc57b41e5931a 0x6ee2bf81ba83d3 0xf1a0f5c015073d 0x38643e141f78afe))) (q (q (w 0x18603087c283f7 0x1582044c0890f85 0x5417641fd802a 0x600087c28403) (w 0x9a08ac0150229 0x15fc56d40278afe 0x12e00a804a8407 0xaea06dc0db0f85)) (q (w 0xa4c3e1420f8afe 0x73e0e787c2842b 0xda20d7c015035d 0x541eb4219802a) (w 0x7fe00a81fe843f 0xb3a112c0150615 0xb43e142278afe 0x8b613987c2805b)))) (q (q (q (w 0x992118c015066d 0x15fc10542338afe 0x8de00a82408417 0xd8a120c35d0f85) (w 0x339c0554015802a 0x154c110802a8497 0x88608687208057 0x3642126c2a9061d)) (q (w 0x2da129c1190942 0x4ec3cd42558b02 0x395c3bf42578f3a 0x9a12dc79d0f36) (w 0x1e0212ec781048a 0x97e3d687af1cae 0x2e2042c2390109 0x7434d87a71c92))) (q (q (w 0x2db42be426185fa 0x118c0e58aa909de 0x150c1308215015a 0xc3c1418588815b) (w 0x1e4c3ce816d1446 0x35438386d90f36 0x162c075844a82db 0xdfc0b6824502e6)) (q (w 0x35438385a10532 0x13bc55484d305fa 0x381c0e380dd121e 0x30ec05682f30a86) (w 0xea45e6416d88ba 0x9140b9858b01d6 0x180c2a9877104b6 0xa0426984ef02da))))) (q (q (q (q (w 0x35438386d90b42 0x381c0e380dd121e 0x2b422e82f31876 0x59c0a7804e82db) (w 0x13e140824504ba 0x13c3c981ff0e7d 0x15dc1d185530ee2 0x7434d816d0afa)) (q (w 0x16842e080dd121e 0x30ec70381cb038e 0xbf42a1845d05e6 0x964187404f815a) (w 0x1943f1416d8f26 0xb4c0a788ff0f5e 0x1a04312816d048a 0x2f542978771003a))) (q (q (w 0xbcc17e828101ba 0x29a032c0ad009e 0x1dc447f82ab06ce 0x189416986810d36) (w 0x72c1b240a7848a 0x37da12dc0ad003a 0x5cc053825b01e2 0xc0c1798281003a)) (q (w 0x1d6a053c0ad009e 0xc0c17e80a709f6 0xbf4140816d015a 0x145a053c04f05e6) (w 0xc0c17980cf00c6 0x1942a8833d0b42 0xbf402781cb014e 0x120420440638f72)))) (q (q (q (w 0x96c49a806284b7 0x12fc19e832f07c6 0x15dc053851d0416 0x71c03285511582) (w 0xbf402780bd0396 0x1eb2027c543015a 0x462031c0f5031a 0xddc1ea40659032)) (q (w 0x193430e870d0dc6 0x5b2053c2a1054e 0x1f440b940ad85e6 0x243c60880a6817b) (w 0xb4c15580f9032a 0x17ac2ae80b9123a 0x1a6c12280dd037e 0x1c1c36c801d0c4a))) (q (q (w 0xc0c11180bd01aa 0x3e40b9416d809e 0x13c17e816d0f56 0x12843b240f98446) (w 0xc3c48782ab014e 0x2f407c875b038e 0x88c06a86d90e0e 0x6fc2f5855d01ba)) (q (w 0x2f602782fd0606 0xaac07cc35b0f55 0x21d461d85a10162 0x15dc56084d3004a) (w 0x150c70381cb123a 0x189405e85510606 0x13c06a880d003a 0x5742fe402585fa)))))) (q (q (q (w 0x1a5440680b10b42 0x1e8c12c87930172 0x942a8857709a6 0x2f470382f30396) (w 0x9617e85430502 0x8942df88f3061d 0x13dc3b886030a9e 0x852058c2fd17aa)) (q (w 0x355405840898112 0x224181804f02ba 0x1bc35940b1804a 0x5a40cd805f0486) (w 0x20ac08e82d50322 0x3e43d6874100c6 0x229c3d5875b0f6a 0x554446863f0c4a))) (q (q (w 0xc0c027801d0226 0x7c422780250112 0x2c410b87710452 0x2ec43a404f85fa) (w 0x150c0768985009e 0xd5c2be404f804a 0x72c4c28c851902 0x3b4011813f009e)) (w 0x2b401280890a86 0xbf414080250112 0x4b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,122058341539954),(3,1827025),(5,1581237),(9,136352328237121),(10,114859759901112008570536001),(11,121510666362994),(12,1581239),(13,747788327763868571996120236046),(14,432),(15,120410953375858),(16,842266599142613106),(17,2072799),(18,139104395567159),(19,70730646814484620961644594),(20,8892402616801242251433),(21,76171219020313594237935776),(22,1139547609688113266),(23,1966303),(25,71939646596776408078753966),(26,1121499123901980838),(27,2454461274771610029127131088437254),(28,8892402629447102603444),(29,180238),(36,100617462112370),(37,63779392602162),(38,16174997679),(40,9298276030114096889970),(41,131954281152560),(42,134155586912370),(43,139104932995288),(44,134155586650226),(45,9187320822455069933703),(46,13651113095330943262770),(48,1139547610090717298),(50,359),(51,9298280541962477576307),(54,1752057489169498129),(56,1826984),(59,1697181528371671154694),(60,990912328974688403),(61,1139542662825287794),(63,1612345298024603689),(64,12766281925974237085811),(66,134154512384051),(67,106114751733806),(69,124258908258418),(70,428),(71,1572912),(72,119858981978135),(73,1932160244524965910),(74,1062978719843836079),(75,842271545871089778),(76,15705333875),(82,124808731189362),(83,4126125166683064173642484422395012804478689324),(85,981901281160478835),(87,1693419988130267224),(89,120410819158130),(90,120410684416114),(91,208915598835820),(92,21475369016),(106,420),(107,1035948325248360595),(108,175929444278319),(109,9187496482082192269426),(110,15436898419),(111,9298280537014675341427),(112,9298276030116244635762),(113,30790016974870),(114,1288149352678916118),(115,1121518363744641169),(116,9335174030109896605879),(119,68727262290027),(122,66524816007216),(123,138555109056627),(126,1121516718168580210),(130,1058470169796796589),(131,138554573144180),(132,9335169523761758765171),(133,139102919475354),(134,413),(135,66528238829624),(136,9187559539076192968818),(138,101167351160858),(139,8191336271652905345139),(140,424),(141,213014),(143,8486502191785355919569),(144,1035949974918717653),(145,21475369013),(147,6899902034917157068915),(148,16443482227),(149,19193348118),(150,19193348110),(151,19193315342),(152,616562452064250361556197621874),(153,3173164278885084381190),(157,517972787932479526),(158,222104838832168),(160,63779392733266),(164,3959832602),(165,16107700271),(166,13208413748962376736809),(167,58827831918639),(170,532528),(171,122060220375185),(173,623997044287575753677247668339),(175,1139547611097555148),(176,3506368),(178,26391433527334),(179,21475369008),(180,463901001410535438),(181,999917878022512785),(183,3959767066),(184,19194888218),(187,8634112154473641828406),(188,891425031574052344718489616454),(192,70730646814484068185931814),(194,6863017558368448749683),(199,7785363769252576936051),(201,569519521498012310903213572211),(204,8191345281055344517259),(208,32038452888361113923944458),(211,563016481593196636),(212,6287829244992428595538186706436102),(213,132504104607790),(215,7583834129),(218,1058470171944280203),(220,463901001343385614),(221,76473192153257771737383027),(222,72544146395566073649102998),(226,101716906614955),(228,14631256086),(230,157234122432526),(231,9335174018562608398450),(237,70730056608798486438461555),(238,11142342363015744405542),(239,29058670640),(242,842273747041992818),(244,579423041849184339849221587059),(245,4362534960),(250,109412029908191688335450154),(251,569519521498016848592064020595),(253,76473745587107379573063794),(254,6107144206),(255,4362461201),(256,58830449360938),(257,6899902032168378056819),(258,297140974715081595626671513649),(259,136352328237113),(262,68727060570129),(263,67103463626397585247453299),(264,33851841631294956146851856),(268,481917599077490714),(270,15053083657681976754216),(271,66528238829623),(272,381),(275,6863013050369096867955),(278,71031291772857637833588850),(279,131955892592797),(280,96716463911636486173450246),(281,950359589014364275),(282,13356577748428912345130),(283,2515303550009019421672902249234470),(285,14905446625006609326090),(288,8892366592403075424370),(293,72543740513147204565860467),(294,532535),(295,1121528813870055600),(296,828762948898177171),(297,517973337956999210),(298,14020088509201847705651),(299,70730646787462470421659686),(303,7261682063566002567025611843829807),(307,1490967),(310,28110587807869520008265734),(312,1932092624492707862),(314,11142090152090762821673),(318,100616656707630),(326,136904768585912),(345,1441220608355999797),(346,5111781311226268831380319266767016),(347,1573046),(350,2957639),(367,1540331134025130066),(388,124528251822921401642967105),(390,16643465271),(391,532536),(395,136903963369553),(400,8633940996796946661425),(403,9187564047073933918377),(418,2072814),(423,1058448728514699406),(428,1499200),(437,1017933926738837618),(439,16643727447),(442,8389140528),(455,1121502421832769696),(457,284758549830683712087677796358),(499,307042983687456023622700843014),(506,562985691509047338),(515,1121528811319795872),(525,68727597850716),(526,136903762043084),(527,1121502421430042769),(559,100066027339799),(560,139103053766856),(565,2031808),(605,891425031574052344718489354278),(610,562999985562935343),(612,3408064),(618,7583834159),(649,15906463915),(663,9335137998015013798062),(664,33853944816841031007174696),(730,120960977617050),(739,136355885244595),(777,213856219643910),(779,213308745809960),(780,222652312666118),(781,224851335921670),(783,3449143),(784,4612194984014522097681),(785,3514655),(786,3547451),(788,9335174029561080512725),(805,3547423),(810,3186987),(824,3186995),(826,3318099),(832,3547447),(839,157236001693722),(845,3547457),(864,3514711),(868,3514715),(871,8670969634171383144587),(873,968374537145409671),(876,3449191),(883,3416427),(885,3481963),(894,1080995317913796655),(899,3449203),(911,34456525915544701768908806),(925,1080969473349263407),(1036,3481959),(1045,11142297321521979711530),(1055,11437526296992653131814),(1082,16980353224),(1083,3481903),(1094,3547439),(1096,9335052420824927125704),(1101,1949911),(1102,842269349062525062),(1132,76171219038350535755694252),(1133,8634076146023963771018),(1140,16040878255),(1141,1918659564040838266886),(1142,32340684347767820887670790),(1144,11142315338119445266446),(1146,13651153631026661179442),(1154,13208332681418425950255),(1156,1071985919098314891),(1162,8191345281055680061587),(1164,130853629173902),(1172,138546586230899),(1176,1711436585461702748),(1179,8486502191235264069775),(1180,8486502191235264069766),(1192,14564384972),(1194,16711885004),(1196,100615380688935),(1203,14832853192),(1206,8634112159971199967296),(1215,138555110105300),(1235,136905573990569),(1247,1121518367436062870),(1251,175930249584696),(1254,8892402629997260972201),(1272,869291496448458889),(1278,999917878962176135),(1285,136903963369680),(1288,16175161566),(1290,130307027828941),(1296,15772475614),(1297,13208386729564038815782),(1312,106114953125934),(1317,1441214007528054831),(1322,16175128798),(1353,1666466560019808338),(1361,1666430276203339874),(1363,9335151511563212128460),(1379,1080983767806246939),(1380,1085496717980950733),(1382,8523395679382683443335),(1410,1139544862318362829),(1447,157236001693710),(1457,12618090910408166268950),(1458,1396163716999208998),(1481,1117010367546597430),(1486,1747432393037717551),(1491,1819489987075645487),(1492,102816485294234),(1496,1121528814138884313),(1506,12953542824),(1507,1085498367919390893),(1510,9335052420824927109274),(1512,1121523865061097589),(1513,8191340776356541169818),(1520,16175055023),(1523,1135039063399309484),(1526,31131758528153741401669642),(1548,1071985919098724522),(1549,9664061455),(1552,12483526683),(1553,1080966175620202523),(1554,129207314784410),(1570,15503966383),(1573,8670987648018593210506),(1580,435806883542358030672054009992),(1588,14228791441),(1591,9187577558973266985127),(1593,792729753094307879),(1615,15772401839),(1621,8597218688323234226386),(1626,76171514199768713148104873),(1634,14362787863),(1635,121510733488343),(1659,120960977551514),(1661,75264524642109965081100456),(1668,842273747646120104),(1676,224852074258438),(1680,6899911046515666509959),(1705,126456051392551),(1711,16175194158),(1718,9150620988537844391975),(1730,222654258888719),(1737,213858971246598),(1745,1396207697397170198),(1747,120409476538522),(1750,213858702778378),(1752,16979919005),(1769,1918673077040220094479),(1779,1010267275345448851108805279782),(1789,19646963250823611354791942),(1791,1071953479478657070),(1803,1085496717980688557),(1835,108203104088588605979025455),(1854,157242646298711),(1861,138554573144173),(1869,69521425950599285541626006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2541410 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x212027c0bf0235 0x884498405f8b42 0x1be293825280c7 0x452042c0950ee1) (w 0xa7c1874089853e 0x2b60698226812b 0xaa01cc54f0071 0x31401d402b85d6)) (q (w 0x5541ed82048163 0x18e0778063061e 0x50c15f8d210069 0x31a4505405b80b6) (w 0x2f623f81568177 0x111a076c0c50235 0x51207cc3b50242 0x6cc1a789191752))) (q (q (w 0x2ec419341138aae 0x4562788603000e 0x180c0118cb5005d 0xbc203808e8047) (w 0x6240c585e90912 0xba011c02303e2 0x2ba011c023022a 0x23e26d84b5068e)) (q (w 0xc3a08ac5130211 0x75c0e640898112 0x234029816f0c46 0xa5a029c7670f3e) (w 0x17c071404f809e 0x11fc4df405f821e 0x3a600c80e8821f 0x3e208ec47f0261)))) (q (q (q (w 0xb440e440f98902 0x4c6078816e8243 0x111a09fc2470515 0x2945664143803e) (w 0x288a052c47f0952 0x160c138406580ca 0x32410f80e3011a 0x308c0294157855e)) (q (w 0x53c05f895880a7 0x5b602081a082bb 0xa2a0b9c23704a5 0x7140f74189818a) (w 0x79c3b8418b83da 0x34007813a831b 0x1140238200801b 0x11e13f85e4801f))) (q (q (w 0x9d20c8c47f0f71 0x6943b8419b82f6 0x11fc1b787b88343 0x11e13d8046834b) (w 0x11c0a281d1178d 0x8c0038603005e 0x11aa023c413034a 0x55c3c141a58032)) (q (w 0x11c0d287b90f8a 0x24c02f415788fe 0x1dc202fc2af011a 0xc2401740938226) (w 0x1e9c0038603021a 0x6443e287830032 0x55c02f87c4800f 0x11c0c880070192))))) (q (q (q (q (w 0x1c0118070800f 0x327a011ca55000f 0x1c5f0402f800e 0x288202fc771008f) (w 0x1c5084071800e 0xbe01787708193 0x1f1a089c0070c09 0x7d410c41578836)) (q (w 0x2f3444880eb06be 0x64600383a9033a 0x6763b880071889 0x1dc20dfcd931739) (w 0x1ac09641c598e6 0x30c06082310c32 0x4f430b821100da 0x4c40b681cc80d7))) (q (q (w 0x1aa036c08d0c46 0x40c26282d70382 0x74312808d0c46 0x48c4e3837502f6) (w 0x62a035c10d0d22 0x58c369829b0092 0x552024c0d30aae 0x1a441598d85174e)) (q (w 0x3ec5f640c1821a 0x100414d40c381fe 0x73c03082c502b2 0x18c3e3402d805a) (w 0x1074033832e80c3 0x18e06e8ac901f2 0x23c2033c2c50309 0x1e5429787bf02ba)))) (q (q (q (w 0x34e3b8801d111a 0x53c478823f0185 0x3ac06980630f7e 0xec0aa812d03e6) (w 0x234311879501ba 0x11c3b8801d111a 0x2a4a031c46b0f7a 0x118458284a10322)) (q (w 0x14bc211841d0f7e 0x15e3b8879500ae 0xfd40b7823f037d 0x15c3e3837503ae) (w 0x11c3b8806300ea 0x1c1c3ca87bd01ba 0x11ac26486e701aa 0x15e063803a808f))) (q (q (w 0x163411c8095052d 0xec05f89390752 0x18e00380d50e0e 0x1e540448db11841) (w 0x1da04ac46b00ce 0x1f1c106808901f6 0x1284031800d012a 0x2401e81b50f7e)) (q (w 0x1ef406e81d3015a 0xf606b87c10f2a 0x4e424b816b12cd 0x32c0994063800e) (w 0xe4a03bc0cf019a 0x187c01d828b00ea 0x1d40d4408981aa 0x8ea01fc03f02a2)))))) (q (q (q (q (q (w 0x5a402281c10c32 0x32c06681250372 0x4ac01f812e812b 0x99a01fc64b0d02) (w 0x369c3ae40c38032 0x48408d80eb01e2 0x172061c7950186 0x1763de87c51252)) (q (w 0x102a069c007081d 0x1c4fe40d7800e 0x3ee0038a1481f3 0x24da07fc0071229) (w 0x1c5e94103800e 0x48e00389388243 0x236a092c0071955 0x1c3674133800e))) (q (q (w 0x5660038e9a829f 0x64a08bc007022d 0x1c0cc415d800e 0x5ae00381e882c7) (w 0x7da0b6c0070379 0x1c000416f800e 0x5ee003820e8003 0x47a073c00701cd)) (q (w 0x1c125411f800e 0x1e0038142830b 0x1dc20a1c5570ee1 0x6c43b8418b8366) (w 0x20e0e980828323 0x1dc20c9c21b0ee1 0x23a43b841998426 0x49e09387708353)))) (q (q (q (w 0x1dc20d8cc4b0ee1 0x74c67d41b38da6 0x1360268770836b 0x1dc20dec1d303b5) (w 0x8b43b84105820a 0xce0e98032837f 0x1dc20e3c89d0ee1 0x19c3b8402b8056)) (q (w 0xb6016877080cf 0x1dc2056c0ad0ee1 0x1243b8403d807a 0x7261c787708093) (w 0x1e9a0e5c0c308d5 0x1a4452541cd8186 0x134c5e841cf821a 0xcc41d484b90096))) (q (q (w 0xa2c05f80d301ae 0x35436c801d0d02 0x39e09a80e681af 0x4d6061824d0f4d) (w 0x7460cb81f31055 0x6d40198183049d 0xce27285510996 0x60e3f9832106e9)) (q (w 0x704104826b00d9 0x4c40aa8149061e 0x4d43c1406d81e2 0x12405281b281e3) (w 0x5640918103023a 0xdbc5b14049803e 0x30c01e40a58f76 0x1b60368764807b))))) (q (q (q (q (w 0xf6078803d0399 0x95c09d846d00d9 0x51c0178a0b0302 0x5bc06f83310696) (w 0x574069818f0772 0x19c061810f02da 0x72c07880ad0842 0x49406f4067807a)) (q (w 0x39405e822f030a 0x11b4072406d8842 0x18a4055811f1416 0x19c05f80d100da) (w 0x1084078801d0c96 0xf63de803d0396 0x7432580e71cf9 0x19c0d7874280cf))) (q (q (w 0xf4033c7b9039a 0x31c072403d8396 0x1b600e864b01ce 0xa3201ec03d0f81) (w 0x3f41b58125051e 0x6a42108049003e 0x3c40e580670226 0x2ea024c7c1007a)) (q (w 0x1efa033c111002e 0x1f1c0e687430c42 0x5c033802d062e 0xf401784a901b6) (w 0x1b200bc0f10092 0x1ec0fd402d8092 0x5c01687b880cf 0x1840c1402d8396)))) (q (q (q (w 0x5c0e68067005a 0x12a42e680490186 0x1f0401e81cb005e 0x39c39d8154802f) (w 0x14a016c0170186 0x72c0e6802d09aa 0x5e0ce80170186 0x1f0400b84d50399)) (q (w 0x5a016c023002f 0x11c120403d80be 0x54035844f0f76 0x30c3ca80e90f8e) (w 0x1a4421080170aba 0x734078810d0e42 0x39c60d40158396 0x5843118e7d00ae))) (q (q (w 0x1ee401e81cb0186 0xb4400ac02d002a 0xb61758014802f 0xb4009c0130f4d) (w 0x1bac2508234807b 0x11e3df87bd0232 0xba400a4049832a 0x49c119813280a7)) (q (w 0x18600a8ba905c6 0x52033c2ef0029 0x6dc00a406b835a 0x1ee0c5801480db) (w 0x5204bc0970029 0xb8c00a40ab85ba 0x2ee00b81a2815b 0x5205ec0170491))))))) (q (q (q (q (q (q (w 0x64400a40c38342 0x34616d8014818f 0x52069c2f30029 0x3fc00a40db85ce) (w 0x86010801481bf 0x52072c1270029 0x342400a40f18362 0x3fe0a7801481fb)) (q (w 0x1c7a081cbc50029 0x58c00a410f802e 0x4760de80148223 0x5208fc1e50029) (w 0x21400a4105820a 0x1e603c8014810b 0x52000c0010029 0x80c00a4035806a))) (q (q (w 0x49e70b8014824b 0x52098c1bf0029 0x71c00a41359752 0xae01580148293) (w 0x5202dc05b0029 0x5c04a40158126 0x5e00b803e8127 0x163201fc0eb01d9)) (q (w 0x32c04e809f02ee 0x25c05a808a812b 0x1a40e2408b8292 0x192c0678b4f0516) (w 0x9f401a40978d02 0x9fc63740b5858a 0x5240a282bf04a2 0x16e05a80c300b6)))) (q (q (q (w 0xc3c14f815b0069 0x1e9c10380b8806b 0x1e24037879081db 0x50c48480f0829f) (w 0x56407280f082b3 0x3ac133812a81e3 0x5e2095c01d0c96 0x1de6d680770dbe)) (q (w 0x40a078c0dd01e1 0x40e6af81ab196a 0x4ca0accd190dc5 0x56e03d81490782) (w 0x11645f381930051 0x1e40a2807d0216 0x306404281050782 0x49409a8143002a))) (q (q (w 0x56072815b00c2 0x11740dd80fb0211 0xa402f80468053 0xef436082df0826) (w 0x524099808d0752 0x1ee4072819500f6 0x18200ac0dd002a 0x33da00ac015005e)) (q (w 0x11a014c45d022a 0x5ac1da8029009a 0x4940ca807b0266 0x560728015000a) (w 0xa622c80b30b69 0x38425480ff0261 0x1c0858cc701f2 0x22a003c029003e))))) (q (q (q (q (w 0x357c553401f818e 0x42c1a281110b8e 0x2e4c16f404d88ba 0x23400e86c1012e) (w 0x4d40038a410f72 0x7c05683a90472 0x1e600a802f0952 0x1e0c1038cc501c5)) (q (w 0x2b411c800700f2 0x5401784a9003e 0x24026897f00aa 0xa400f8021015a) (w 0x7e00a802f0952 0x234360841505bd 0x4cc1d487c50f72 0x1c017801f0006))) (q (q (w 0x7f40484003802a 0x1e0468623025e 0x1f5c3f0806f0fb1 0xad40c38dfe802b) (w 0x1f6a00fcd5f11b2 0x3c40244015802a 0x4bc003845e8043 0x1a4003c08d0c46)) (q (w 0xac0d58137003e 0x434348802101da 0xc07880c3007a 0x8e40c48782803f) (w 0x1a040c68147015a 0x4d40a24021803a 0x860108199010e 0x840348053000d)))) (q (q (q (w 0x4c001801f000f 0xb406880508007 0x1ec25480030016 0xabc07140038026) (w 0x2b411c8783018a 0x1e32001c0030f8a 0xa009c78b029e 0x7240a240038256)) (q (w 0x11a00fc0c30016 0xc0ca802d0206 0x860178061005e 0x1db43b1806f0ec9) (w 0x31408d8ac701e6 0x4dc08180150026 0xc0ca801f005a 0xe0178021000e))) (q (q (w 0x34402c85a1020d 0x44c0d4802f00be 0x1e0c6d1818c800f 0x74340803b00d2) (w 0x8e45208783018a 0x2c0168007015a 0xe15b812b0006 0x1efc25083af0281)) (q (w 0x2b2003c7bd0f76 0x694001401381fa 0x7e02d8002802b 0x2b2009c0d30025) (w 0x47c00987a7006a 0x6400a80b5003e 0x13a009c05f0006 0x7434d80b9053e)))))) (q (q (q (q (q (w 0x643d3801301d6 0x2ac00940038006 0x6a001c19d0006 0x4e08c88771836) (w 0x5609c89f118b1 0x18c612895102f5 0x331436080a48037 0x6c08b808d0f72)) (q (w 0x14c018813918b2 0x8ac28c806d0012 0x51400181950026 0x52004c11300d6) (w 0x2400280530106 0x1ac0a280130456 0x1bf40ca800300da 0x107a004c0030226))) (q (q (w 0x1ac0a280130272 0x11c00481950006 0x55a004c195005a 0x20406f87c5089e) (w 0x2a4091808d0d92 0x49405680050466 0x4e004802d00a6 0x178c4d384f50241)) (q (w 0x20200ac0df0252 0x48c00a808d0d92 0x1411980a90592 0x14c09280ad028a) (w 0x24009802d01b6 0x1f046a981dc800b 0x263d3811910ee 0x4e01d80930259)))) (q (q (q (w 0xc0e780050f4d 0xa12002c7c10f06 0x1200ac23d0542 0x169c013401b8192) (w 0x25406688ed047a 0x137409d81730112 0x1e043d7825f02a2 0x46440c87ad0f6a)) (q (w 0x2c200fc0d50e0e 0xc6b680f503b2 0x20fc1238d848043 0x4ea013c7f1174e) (w 0x20ac013802982e6 0x5408c88770372 0x23b2013c0d50c3e 0x4c04a80cd03f2))) (q (q (w 0x234311803b02d2 0x35430f80150e0e 0xac0eb81548057 0x36140f14027804e) (w 0x91c5d380cd11da 0x20fc07a81750512 0x1fa43f181450556 0x940108015004e)) (q (w 0x187c08c88770bd6 0x7c3c1800301aa 0x1401685eb0036 0xe40af401f8006) (w 0x12ec6d686de8043 0x5cc0ba8089033e 0x5440128905028a 0x1eb43c087af12da))))) (q (q (q (q (w 0x46440c85eb0aba 0x54401487be804b 0x12840e880a6804f 0xac0eb87bf03d6) (w 0x17342ae8151004e 0x1c1c08c881910ee 0x9e2f587bd01aa 0x8040a9837907cd)) (q (w 0x46443b81e304a6 0x9401387828057 0xb400f85cd0042 0x7e00280dd0006) (w 0x4e04686230025 0x3d45ce8dad0511 0x187c3d38207002a 0xa1200ac07301aa))) (q (q (w 0x4f2010c23d054a 0x65c2508619029a 0x4c04a80cd033e 0x46440c803b0372) (w 0x187c0a880210e0e 0x70c6e9402581aa 0x534476825302ca 0x1efc02e84a1048e)) (q (w 0x2064010802500ea 0x354383861f0232 0x379a010c00302a2 0x3340be819f0c36) (w 0xec0b481b9012a 0x54425b80d50e0e 0x1f12012c1191032 0x23aa010c7bd0042)))) (q (q (q (w 0x804006852b0086 0x9b2006c1b904a6 0x9e20d80b706fa 0x9c0a980110275) (w 0x188c01d812d001e 0x20640478721011a 0x9e08687130232 0x7c00d80210f05)) (q (w 0x12ec29282548037 0x5140cd84f1139a 0x361405686e1032a 0x2d9414580a10472) (w 0x226c3dc80cf0d1e 0x188c0a885cd0aba 0x21dc0868721011a 0x35430f81191032))) (q (q (w 0x1ee420e80d6805f 0xa14145829f019e 0xc06a861f02a2 0xcd40bf8b648063) (w 0x241425b84bb0692 0x2e740aa403582a2 0x153c01786130f4e 0x4c3e3807300ea)) (q (w 0xc411e824709fe 0x49c00f87bd0006 0x374002801b0072 0x4c2508024805f) (w 0x1fc476800c8027 0xa2414580a104d6 0x4ec1a480770236 0x1efc3e384a11cae)))))))) (q (q (q (q (q (w 0x544009807500e6 0x46440c85cd0aba 0x1ef400180d50c3e 0x1400d801f005e) (w 0x5f430d821c800b 0x1940f080110692 0x143c1400d8276 0x2200dc00b000b)) (q (w 0xc0028135032a 0x5440b240098036 0x7e06480088037 0x1eba012c0cb027d) (w 0xd4250800b02ce 0x1d430d86af0dc6 0x17340a8855d004a 0x1400d81690082))) (q (q (w 0x46440c810d0d22 0xc3de80d50c3e 0x6e004801f0042 0x1d40398dfb0f4d) (w 0x157413480250026 0x2c0a880d50c3e 0x1401085cd0036 0xc3de801f0012)) (q (w 0x163c1800500ce 0x2620f80db0289 0x163c1803f0009 0x3d2009c14b0005) (w 0x1e9c3e2801503b2 0x1400180130066 0x1e0c058802d0132 0x12009c00500e2)))) (q (q (q (w 0x2c004401580e2 0x13543d380098272 0xc0588c1b0f82 0x1c8407b80b68017) (w 0x2c3e38e8b021a 0x1401180150026 0x2e1ac80058f06 0x7434d80d90005)) (q (w 0x4e00283590f82 0x4a00ac0270281 0x1684003401b8046 0x21d458280eb0216) (w 0x25543dc8171023a 0x3a42108427084a 0x14064808d0c46 0x1e00d80030026))) (q (q (w 0x12ec1a482bd0669 0x1d40ec813b1446 0x16ac551401f8942 0x340a38bed053a) (w 0x4b405f809b001e 0x7cc0fc801f0076 0x223404686230942 0x35438386d9003a)) (q (w 0x12ec0ac8170801b 0xfbc02b807503b2 0x39c0fc800d0eba 0x188c36c874302aa) (w 0x23406a81ff0942 0x1ef43d387bf0f8e 0x1734064801b000e 0x157400280190006))))) (q (q (q (q (w 0x2ec0f140078026 0x28c05088f4801b 0x1c1c08d803b0182 0x27c025401f81aa) (w 0x3240094021813a 0x4401b8588804b 0x754056813b0472 0x7cc0fc802b032a)) (q (w 0x77c075809b001e 0x188c00e803b025a 0x128406a8707011a 0x75c0ec8028801f) (w 0x1f143df800f02aa 0x4c2ae80250f7a 0x2c003801b0006 0xf4c29881a6801f))) (q (q (w 0x2f447a83b3064a 0x2e9c5ce86750ce2 0xacc0ef81f303f2 0x195400640118d36) (w 0x77c0f98b9d17da 0x12c4057400d911a 0x2f447a858907e2 0x114338801103c6)) (q (w 0x77c0068b9d0202 0x22340468623025a 0x354383810d0e26 0x8400e869b0566) (w 0x128400a400d803e 0x302006c5a3001a 0x3dc006801f0042 0x3c2f587bd0f8a)))) (q (q (q (w 0xc003801b0016 0x4c2ae80050502 0x72000c001000b 0x1ef40628007802e) (w 0x2e00180050f06 0xada003c0070f79 0x3601680018002 0x1c40018005000d)) (q (w 0x400c8783018a 0xec0048c1a800f 0x1e0c0008003018a 0x3ba004c0010032) (w 0x1d4039810f0b5e 0x1f04071803b0236 0x1f1418687bf0f8e 0xc003800d018a))) (q (w 0x1e0c00280230012 0x6400580010032 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h94 h95 h97 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3928 u39 39) u76 76) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2541410 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1191,Z2200,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R (R Z351 u79 79) u103 103),Z1341,(R u127 Z2420 127),Z3579⟩,⟨(R u15 Z633 15),(R u94 Z1545 94),Z2710,Z3832⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2921,Z4035⟩⟩,⟨⟨(R u65 Z126 65),Z1217,(R u112 Z2255 112),Z3335⟩,⟨(R u1 Z423 1),Z1395,Z2499,Z3633⟩,⟨(R u94 Z713 94),Z1649,(R Z2751 u125 125),Z3873⟩,⟨(R Z1046 u17 17),(R u112 Z2055 112),Z2965,Z4062⟩⟩,⟨⟨(R u1 Z206 1),Z1245,Z2320,Z3460⟩,⟨(R u15 (R u12 Z513 12) 15),Z1425,Z2624,Z3722⟩,⟨(R u82 Z907 82),(R (R Z1795 u97 97) u103 103),Z2793,Z3903⟩,⟨(R u18 Z1077 18),Z2103,Z3003,(R (R Z4110 u39 39) u103 103)⟩⟩,⟨⟨(R Z272 u2 2),(R Z1282 u81 81),Z2361,Z3524⟩,⟨(R u12 Z574 12),Z1490,Z2665,Z3799⟩,⟨Z953,Z1860,(R Z2880 u55 55),Z3951⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128),Z4132⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1200,(R Z2217 u123 123),(R u63 Z3266 63)⟩,⟨(R Z375 u16 16),(R (R Z1366 u31 31) u59 59),(R u112 Z2468 112),Z3594⟩,⟨Z652,(R u94 Z1550 94),(R (R Z2724 u55 55) u61 61),Z3840⟩,⟨(R u82 Z1007 82),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),Z4044⟩⟩,⟨⟨(R u65 Z130 65),Z1224,(R Z2273 u76 76),Z3349⟩,⟨(R u65 Z446 65),(R u12 Z1400 12),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3641⟩,⟨(R (R u15 Z746 15) u16 16),(R u98 Z1735 98),Z2761,Z3879⟩,⟨Z1053,Z2064,Z2971,Z4068⟩⟩,⟨⟨(R u65 Z221 65),(R Z1256 u17 17),(R Z2326 u125 125),Z3465⟩,⟨(R u12 Z522 12),Z1438,(R Z2641 u123 123),Z3739⟩,⟨Z922,(R u34 Z1802 34),(R Z2802 u114 114),Z3912⟩,⟨(R u82 Z1109 82),(R Z2112 u97 97),(R Z3016 u114 114),Z4114⟩⟩,⟨⟨Z300,Z1288,(R u112 Z2369 112),Z3540⟩,⟨(R (R u12 Z590 12) u16 16),(R u94 Z1529 94),Z2680,Z3805⟩,⟨Z963,Z1887,Z2888,Z3958⟩,⟨(R Z1177 u95 95),(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1205,(R Z2222 u123 123),(R u63 Z3273 63)⟩,⟨Z402,Z1375,(R u112 Z2476 112),Z3614⟩,⟨Z664,(R (R (R Z1627 u16 16) u30 30) u31 31),Z2732,Z3854⟩,⟨(R u82 Z1012 82),Z1955,Z2947,Z4049⟩⟩,⟨⟨Z173,Z1228,Z2285,Z3395⟩,⟨(R u65 Z452 65),(R u12 Z1406 12),Z2598,Z3661⟩,⟨(R (R u15 Z750 15) u31 31),Z1746,(R Z2776 u50 50),Z3883⟩,⟨Z1063,Z2080,(R Z2989 u50 50),Z4075⟩⟩,⟨⟨(R u65 Z233 65),Z1264,Z2335,Z3491⟩,⟨Z554,Z1447,(R Z2646 u123 123),Z3765⟩,⟨Z935,(R u98 Z1836 98),(R u127 Z2837 127),Z3916⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2117,(R Z3092 u59 59),Z4121⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1303 18),Z2375,Z3553⟩,⟨(R u15 Z621 15),(R u94 Z1534 94),Z2691,Z3813⟩,⟨(R Z967 u81 81),(R (R Z1901 u97 97) u103 103),Z2901,(R (R Z4022 u39 39) u103 103)⟩,⟨Z1182,Z2174,(R (R Z3200 u30 30) u61 61),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1213,(R u12 Z2243 12),Z3325⟩,⟨(R u1 Z414 1),(R Z1391 u123 123),(R (R u112 Z2485 112) u128 128),Z3618⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z1631 u16 16) u31 31),Z2742,Z3862⟩,⟨Z1032,(R u112 Z2051 112),(R (R Z2960 u123 123) u125 125),Z4055⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1235,(R Z2302 u61 61),Z3434⟩,⟨Z495,(R u12 Z1413 12),(R (R Z2619 u55 55) u59 59),Z3716⟩,⟨(R u112 Z823 112),Z1781,Z2783,Z3896⟩,⟨(R Z1070 u81 81),Z2094,Z2994,(R (R Z4103 u39 39) u103 103)⟩⟩,⟨⟨Z244,Z1273,(R u112 Z2356 112),Z3505⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1473 u31 31) u61 61),Z2654,Z3787⟩,⟨Z948,(R u98 Z1840 98),(R u127 Z2850 127),Z3945⟩,⟨Z1135,(R u34 Z2131 34),Z3111,Z4128⟩⟩,⟨⟨Z329,(R u82 Z1323 82),(R u63 (R u15 Z2398 15) 63),Z3574⟩,⟨Z628,(R u94 Z1539 94),(R Z2696 u114 114),Z3827⟩,⟨(R u18 Z974 18),(R u34 Z1911 34),(R Z2909 u128 128),Z4030⟩,⟨Z1187,(R Z2195 u59 59),(R u94 Z3222 94),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,Z2205,(R u127 Z3260 127)⟩,⟨(R (R Z352 u79 79) u103 103),Z1343,(R u112 Z2462 112),Z3589⟩,⟨(R u15 Z634 15),(R u94 Z1546 94),Z2719,Z3833⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z2922,(R (R Z4038 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z127 65),Z1218,Z2257,Z3337⟩,⟨(R u1 Z424 1),(R u12 Z1397 12),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3635⟩,⟨Z719,(R (R Z1657 u95 95) u128 128),(R Z2752 u125 125),Z3874⟩,⟨(R Z1048 u17 17),Z2056,Z2966,Z4063⟩⟩,⟨⟨(R u1 Z207 1),Z1247,(R Z2323 u125 125),Z3462⟩,⟨(R u15 (R u12 Z517 12) 15),Z1427,Z2627,Z3724⟩,⟨(R u82 Z910 82),Z1799,Z2794,(R (R Z3906 u39 39) u103 103)⟩,⟨(R u18 Z1089 18),Z2106,Z3004,(R (R Z4111 u39 39) u103 103)⟩⟩,⟨⟨Z276,(R Z1283 u81 81),Z2363,Z3536⟩,⟨(R u12 Z579 12),(R (R Z1499 u95 95) u125 125),(R Z2673 u50 50),Z3800⟩,⟨Z960,(R (R Z1874 u33 33) u39 39),(R Z2881 u55 55),Z3955⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128),Z4153⟩⟩⟩,⟨⟨⟨Z88,Z1201,(R Z2219 u123 123),(R u63 Z3268 63)⟩,⟨(R Z378 u16 16),(R (R Z1367 u31 31) u59 59),(R u112 Z2470 112),Z3595⟩,⟨Z653,(R u94 Z1551 94),(R (R Z2726 u55 55) u61 61),Z3841⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z4045⟩⟩,⟨⟨Z139,Z1225,Z2276,Z3375⟩,⟨(R u65 Z447 65),Z1401,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3642⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 Z1736 98),Z2762,Z3880⟩,⟨Z1057,Z2068,Z2972,Z4069⟩⟩,⟨⟨(R u65 Z226 65),(R Z1259 u17 17),(R Z2327 u125 125),Z3467⟩,⟨(R u15 Z524 15),(R Z1441 u76 76),(R Z2642 u123 123),Z3741⟩,⟨Z924,(R u98 Z1826 98),(R Z2804 u114 114),Z3913⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2114 u97 97),(R Z3017 u114 114),Z4118⟩⟩,⟨⟨(R u15 Z302 15),(R u18 Z1290 18),(R u112 Z2370 112),Z3543⟩,⟨Z618,(R u94 Z1530 94),Z2681,Z3806⟩,⟨(R Z964 u81 81),Z1888,Z2891,Z3959⟩,⟨(R Z1179 u95 95),(R u98 Z2160 98),Z3177,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1210,Z2223,Z3317⟩,⟨Z403,Z1381,(R u112 Z2479 112),Z3615⟩,⟨(R Z665 u79 79),(R (R Z1628 u30 30) u31 31),Z2736,Z3858⟩,⟨Z1021,Z2011,Z2948,Z4050⟩⟩,⟨⟨Z186,Z1229,(R Z2297 u61 61),Z3397⟩,⟨(R u12 Z460 12),Z1407,Z2610,Z3670⟩,⟨Z817,Z1766,(R Z2779 u50 50),Z3884⟩,⟨Z1064,(R Z2086 u33 33),(R Z2990 u50 50),Z4076⟩⟩,⟨⟨(R u65 Z237 65),Z1265,Z2339,Z3493⟩,⟨Z558,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2647,Z3774⟩,⟨Z936,(R u98 Z1837 98),(R u127 Z2841 127),Z3917⟩,⟨Z1129,(R u34 Z2122 34),(R Z3093 u59 59),Z4122⟩⟩,⟨⟨(R u15 Z314 15),(R Z1311 u30 30),Z2380,Z3560⟩,⟨(R u15 Z622 15),(R u94 Z1535 94),Z2692,Z3817⟩,⟨(R Z969 u81 81),Z1905,Z2904,Z4023⟩,⟨Z1184,Z2185,(R (R Z3201 u30 30) u61 61),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1214,(R u112 Z2250 112),Z3327⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R (R u112 Z2486 112) u128 128),Z3619⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1643 94),(R Z2747 u125 125),Z3864⟩,⟨Z1037,(R u112 Z2052 112),(R (R Z2961 u123 123) u125 125),Z4059⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1236,Z2307,Z3439⟩,⟨(R (R Z506 u66 66) u76 76),(R u12 Z1414 12),(R (R Z2620 u55 55) u59 59),Z3718⟩,⟨(R (R Z824 u76 76) u79 79),Z1792,Z2787,Z3900⟩,⟨(R Z1072 u81 81),Z2096,Z2995,(R (R Z4104 u39 39) u103 103)⟩⟩,⟨⟨Z249,Z1274,(R u112 Z2357 112),Z3506⟩,⟨(R (R Z563 u76 76) u79 79),(R u94 Z1478 94),Z2655,Z3789⟩,⟨Z950,(R u98 Z1841 98),(R Z2855 u103 103),Z3946⟩,⟨Z1141,(R u34 Z2134 34),Z3112,Z4129⟩⟩,⟨⟨Z332,(R u94 (R u82 Z1325 82) 94),(R u63 (R u15 Z2401 15) 63),Z3575⟩,⟨(R u15 Z630 15),(R u94 Z1540 94),(R Z2697 u114 114),Z3828⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),(R Z2910 u128 128),Z4032⟩,⟨Z1188,(R Z2196 u59 59),(R u94 Z3223 94),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1197,Z2209,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z363,(R (R Z1363 u31 31) u59 59),(R u112 Z2463 112),Z3591⟩,⟨Z650,(R u94 Z1548 94),(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),Z2932,Z4039⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R u112 Z2261 112),Z3339⟩,⟨Z429,Z1398,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3637⟩,⟨(R u15 Z735 15),(R u34 Z1723 34),Z2753,Z3875⟩,⟨Z1051,(R u112 Z2057 112),Z2968,Z4064⟩⟩,⟨⟨(R u1 Z211 1),Z1248,Z2324,Z3463⟩,⟨(R u15 (R u12 Z518 12) 15),Z1429,Z2632,Z3733⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1800 34),Z2795,Z3907⟩,⟨(R u82 Z1103 82),Z2109,Z3007,(R (R Z4112 u39 39) u103 103)⟩⟩,⟨⟨Z282,(R Z1285 u81 81),(R u112 Z2367 112),Z3538⟩,⟨(R (R u12 Z587 12) u16 16),(R u94 Z1527 94),Z2678,Z3801⟩,⟨Z961,(R (R Z1875 u33 33) u39 39),(R Z2883 u55 55),Z3956⟩,⟨Z1162,(R u98 Z2152 98),(R (R Z3120 u123 123) u128 128),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1202,(R Z2220 u123 123),(R u63 Z3269 63)⟩,⟨Z400,Z1369,(R u112 Z2472 112),Z3596⟩,⟨Z654,(R u94 Z1552 94),Z2727,Z3847⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z4046⟩⟩,⟨⟨(R u12 Z146 12),Z1226,Z2281,Z3385⟩,⟨(R u65 Z449 65),(R u12 Z1402 12),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3644⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z1739 98),Z2767,Z3881⟩,⟨Z1058,Z2074,Z2977,Z4073⟩⟩,⟨⟨(R u65 Z231 65),(R Z1260 u17 17),(R Z2328 u125 125),Z3488⟩,⟨(R u15 Z529 15),(R Z1444 u76 76),(R Z2644 u123 123),Z3756⟩,⟨Z926,(R u98 Z1827 98),(R Z2805 u114 114),Z3914⟩,⟨(R u82 Z1115 82),(R Z2115 u97 97),Z3071,Z4119⟩⟩,⟨⟨(R u15 Z305 15),(R u18 Z1296 18),(R u112 Z2371 112),Z3546⟩,⟨(R u15 Z619 15),(R u94 Z1532 94),Z2682,Z3809⟩,⟨(R Z965 u81 81),Z1898,Z2897,Z3960⟩,⟨(R Z1180 u95 95),Z2166,(R Z3198 u61 61),Z4158⟩⟩⟩,⟨⟨⟨Z113,Z1211,(R u12 Z2233 12),Z3318⟩,⟨Z404,(R (R Z1389 u95 95) u123 123),(R (R u112 Z2482 112) u128 128),Z3616⟩,⟨(R Z666 u79 79),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2738,Z3860⟩,⟨Z1023,Z2027,Z2958,(R (R Z4053 u39 39) u103 103)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1230,(R Z2299 u61 61),Z3399⟩,⟨(R u12 Z471 12),(R u12 Z1410 12),(R (R Z2615 u55 55) u59 59),Z3704⟩,⟨(R u112 Z818 112),(R (R Z1768 u33 33) u39 39),Z2781,Z3885⟩,⟨Z1065,Z2091,(R Z2991 u50 50),Z4077⟩⟩,⟨⟨(R u65 Z238 65),Z1268,Z2348,Z3495⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2652,Z3784⟩,⟨Z937,(R u98 Z1838 98),(R u127 Z2843 127),Z3943⟩,⟨Z1130,(R u34 Z2125 34),(R Z3094 u59 59),Z4123⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1316 82),Z2382,Z3570⟩,⟨Z625,(R u94 Z1536 94),Z2693,Z3823⟩,⟨Z970,(R u34 Z1906 34),(R Z2906 u128 128),Z4024⟩,⟨Z1185,Z2192,Z3220,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1215,Z2252,Z3328⟩,⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),(R (R u112 Z2487 112) u128 128),Z3620⟩,⟨(R (R Z695 u16 16) u30 30),(R u94 Z1644 94),(R Z2748 u125 125),Z3866⟩,⟨Z1038,Z2053,(R Z2962 u123 123),Z4060⟩⟩,⟨⟨Z194,Z1239,Z2309,Z3452⟩,⟨(R (R Z509 u66 66) u76 76),Z1421,Z2621,Z3719⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1793 u97 97) u103 103),Z2788,Z3901⟩,⟨(R Z1074 u81 81),Z2097,Z2997,(R (R Z4108 u39 39) u103 103)⟩⟩,⟨⟨Z261,Z1277,(R u112 Z2358 112),Z3517⟩,⟨(R u12 Z569 12),(R u94 Z1479 94),Z2656,Z3792⟩,⟨Z951,Z1850,Z2859,(R (R Z3949 u39 39) u103 103)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2140,Z3113,Z4130⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u82 Z1329 82),(R u127 (R u112 Z2411 112) 127),Z3577⟩,⟨(R u15 Z631 15),(R u94 Z1541 94),(R Z2699 u114 114),Z3829⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R Z2911 u128 128),Z4033⟩,⟨Z1189,Z2197,(R (R Z3224 u125 125) u128 128),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1198,Z2211,(R u63 Z3265 63)⟩,⟨(R Z374 u16 16),(R (R Z1364 u31 31) u59 59),(R u112 Z2466 112),Z3593⟩,⟨Z651,(R u94 Z1549 94),(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),Z4040⟩⟩,⟨⟨(R u65 Z129 65),Z1223,(R u112 Z2266 112),Z3341⟩,⟨(R u65 Z443 65),Z1399,Z2525,Z3639⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2755,Z3876⟩,⟨Z1052,(R Z2060 u103 103),Z2969,(R (R Z4067 u39 39) u103 103)⟩⟩,⟨⟨(R u1 Z212 1),Z1251,(R Z2325 u125 125),Z3464⟩,⟨(R u15 (R u12 Z519 12) 15),Z1433,Z2633,Z3735⟩,⟨Z917,(R u34 Z1801 34),Z2799,Z3908⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2111 u97 97),(R Z3015 u114 114),(R (R Z4113 u39 39) u103 103)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1286 u81 81),(R u112 Z2368 112),Z3539⟩,⟨(R (R u12 Z588 12) u16 16),(R u94 Z1528 94),Z2679,Z3803⟩,⟨Z962,Z1886,(R Z2884 u55 55),Z3957⟩,⟨(R Z1176 u95 95),(R u98 Z2154 98),(R Z3121 u123 123),Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1203,(R Z2221 u123 123),(R u63 Z3271 63)⟩,⟨Z401,Z1370,(R u112 Z2474 112),Z3613⟩,⟨Z663,Z1606,Z2729,Z3849⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z2946,Z4048⟩⟩,⟨⟨(R u12 Z159 12),Z1227,Z2283,Z3392⟩,⟨(R u65 Z450 65),(R u12 Z1404 12),Z2594,Z3651⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2768,Z3882⟩,⟨Z1059,Z2076,Z2978,Z4074⟩⟩,⟨⟨(R u65 Z232 65),Z1262,Z2329,Z3489⟩,⟨(R u15 Z531 15),(R Z1446 u76 76),(R Z2645 u123 123),Z3763⟩,⟨Z934,(R u98 Z1828 98),(R u127 Z2834 127),Z3915⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2116 u97 97),Z3086,Z4120⟩⟩,⟨⟨Z306,(R u18 Z1297 18),Z2374,Z3547⟩,⟨(R u15 Z620 15),(R u94 Z1533 94),Z2690,Z3810⟩,⟨(R Z966 u81 81),(R (R Z1900 u97 97) u103 103),Z2898,Z4019⟩,⟨(R Z1181 u95 95),Z2170,(R (R Z3199 u30 30) u61 61),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1212,(R u12 Z2239 12),Z3321⟩,⟨Z405,(R (R Z1390 u95 95) u123 123),(R (R u112 Z2484 112) u128 128),Z3617⟩,⟨(R Z670 u79 79),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2739,Z3861⟩,⟨Z1027,Z2030,(R (R Z2959 u123 123) u125 125),Z4054⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1231,(R Z2300 u61 61),Z3405⟩,⟨(R u12 Z472 12),(R u12 Z1411 12),(R (R Z2616 u55 55) u59 59),Z3708⟩,⟨(R u112 Z819 112),Z1780,Z2782,Z3886⟩,⟨Z1069,Z2093,Z2992,Z4078⟩⟩,⟨⟨(R u65 Z239 65),Z1271,Z2349,Z3496⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2653,Z3786⟩,⟨(R Z941 u17 17),(R u98 Z1839 98),(R u127 Z2847 127),Z3944⟩,⟨Z1132,(R u34 Z2128 34),(R Z3096 u59 59),Z4127⟩⟩,⟨⟨(R Z323 u39 39),(R u94 (R u82 Z1319 82) 94),(R u63 Z2394 63),Z3572⟩,⟨Z627,(R u94 Z1538 94),(R Z2695 u114 114),Z3826⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),(R Z2907 u128 128),Z4028⟩,⟨Z1186,(R Z2193 u59 59),(R u94 Z3221 94),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1216,(R u112 Z2254 112),Z3333⟩,⟨(R u1 Z421 1),Z1394,Z2488,Z3632⟩,⟨(R u94 Z700 94),(R u94 Z1646 94),(R Z2750 u125 125),Z3868⟩,⟨Z1039,(R u112 Z2054 112),(R (R Z2964 u123 123) u125 125),Z4061⟩⟩,⟨⟨(R u1 Z205 1),Z1242,Z2313,Z3458⟩,⟨Z512,Z1424,Z2623,Z3721⟩,⟨(R u82 Z906 82),(R (R Z1794 u97 97) u103 103),Z2789,Z3902⟩,⟨Z1076,Z2102,Z2998,(R (R Z4109 u39 39) u103 103)⟩⟩,⟨⟨Z262,Z1280,(R u112 Z2359 112),Z3521⟩,⟨(R u12 Z573 12),(R u94 Z1481 94),Z2664,Z3793⟩,⟨Z952,Z1852,Z2872,Z3950⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),Z3117,Z4131⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u94 (R u82 Z1332 82) 94),(R u127 (R u112 Z2414 112) 127),Z3578⟩,⟨(R u15 Z632 15),(R u94 Z1542 94),Z2700,Z3830⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2912,Z4034⟩,⟨Z1190,Z2198,(R u63 Z3235 63),Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
