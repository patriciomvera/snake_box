import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524510375) (lf 66526963769369) (lf 102264245534736)) (node (lf 5570224147) (lf 4094074901) (lf 127008761233574) (lf 15704809578)) (node (lf 102264984453258) (lf 1581121) (lf 62129655578672) (lf 16241279043)) (node (lf 56628540137479) (lf 1712331) (lf 139104664527069) (lf 56628540137479))) (node (node (lf 11208302727) (lf 62126769446953) (lf 68725718605853) (lf 100065759117336)) (node (lf 117108525703317) (lf 100617327796375) (lf 136905372803273) (lf 11677769774)) (node (lf 1318945) (lf 14228750536) (lf 63228495937586) (lf 16107044954)) (node (lf 3288670247) (lf 132505178579089) (lf 3244315) (lf 3288670247))) (node (node (lf 10403029131) (lf 132503030800529) (lf 53332555735073) (lf 95667980976156)) (node (lf 100615582834823) (lf 16711688345) (lf 129207851638955) (lf 131953610063926)) (node (lf 53330676293657) (lf 5436416009) (lf 112434528969722038816768052) (lf 128658296356966)) (node (lf 58827831894059) (lf 6241820755) (lf 3293509) (lf 58827831894059))) (node (node (lf 385035) (lf 133602945179827) (lf 860261) (lf 11678277678)) (node (lf 3959660571) (lf 12550815898) (lf 132507057873069) (lf 12885450816)) (node (lf 1466531) (lf 128656552321162) (lf 66528306077785) (lf 1466531)) (node (lf 1417261) (lf 48934106488855) (lf 3342697) (lf 1417261)))) (node (node (node (lf 1204363) (lf 11812593834) (lf 51133398278171) (lf 9664413712)) (node (lf 12013707411) (lf 16443154611) (lf 66527500755017) (lf 16241680498)) (node (lf 121506572230805) (lf 35738154827808) (lf 132507057856689) (lf 786518)) (node (lf 96218610196615) (lf 1712209) (lf 16980476124) (lf 96218610196615))) (node (node (lf 13356032135) (lf 132503030849709) (lf 53332555702301) (lf 10201251864)) (node (lf 1677910023) (lf 16711606453) (lf 1117020816129196200) (lf 133052584837166)) (node (lf 6509830173) (lf 12027664485213765386246) (lf 134156727894194) (lf 827488)) (node (lf 11879653543) (lf 50033618231379) (lf 3326245) (lf 11879653543))) (node (node (lf 13624369291) (lf 8855301943827363070096) (lf 53332488618016) (lf 10469531676)) (node (lf 100065692762246) (lf 1116992775226982552) (lf 129207784521898) (lf 105565599039546)) (node (lf 106113677893777) (lf 15638012103) (lf 136905641320661) (lf 138553901154406)) (node (lf 96218878664843) (lf 7852499029) (lf 3342663) (lf 96218878664843))) (node (node (lf 5436219409) (lf 102816619585683) (lf 57731273482311) (lf 12483584058)) (node (lf 6107127827) (lf 35738222026797) (lf 139104396091597) (lf 12885729344)) (node (lf 1417379) (lf 7315497035) (lf 8121024600) (lf 1417379)) (node (lf 11879686315) (lf 48384350666774) (lf 3285391) (lf 11879686315)))) (node (node (node (lf 1105927) (lf 35737416622125) (lf 50583642390554) (lf 131951059927056)) (node (lf 14161207443) (lf 30239992635415) (lf 66528037642281) (lf 16912769148)) (node (lf 990879889489084564) (lf 581699) (lf 132506990543024) (lf 16107044950)) (node (lf 100617059360903) (lf 62128917192777) (lf 3195139) (lf 100617059360903))) (node (node (lf 110511187435657) (lf 106114751783057) (lf 139103053717661) (lf 126454038577176)) (node (lf 47832447000599) (lf 12282306713) (lf 59930564976683) (lf 105565330604086)) (node (lf 4362346513) (lf 15503777927) (lf 133605831098546) (lf 16241279072)) (node (lf 15637815465) (lf 50033618214931) (lf 3162419) (lf 15637815465))) (node (node (lf 95117487743115) (lf 32439284424723) (lf 106993846205060452603936802) (lf 10469810204)) (node (lf 10268893321) (lf 33539064487963) (lf 68726792478797) (lf 12483035194)) (node (lf 105563922071696) (lf 15638143177) (lf 134706483601589) (lf 138554169589866)) (node (lf 129204227498123) (lf 16443416787) (lf 3244369) (lf 129204227498123))) (node (node (lf 936836693155217544) (lf 6863008549520194945170) (lf 56631426072614) (lf 1335382)) (node (lf 50031738707987) (lf 68723570860077) (lf 1080994218401956012) (lf 133053792796736)) (node (lf 1482925) (lf 14832738507) (lf 136905574121688) (lf 1482925)) (node (lf 15906218125) (lf 53332287348809) (lf 3187075) (lf 15906218125)))) (node (node (node (lf 581639) (lf 62126769446959) (lf 53332555817037) (lf 85772107743256)) (node (lf 7748434236364146507923) (lf 30239925518358) (lf 132506789404873) (lf 11677491246)) (node (lf 270363) (lf 11953940565911115726914) (lf 64329148424243) (lf 786522)) (node (lf 6715398561535624495238) (lf 14027432081) (lf 3326211) (lf 6715398561535624495238))) (node (node (lf 221195) (lf 132504104607917) (lf 138553297895580) (lf 136349643374616)) (node (lf 5838659591) (lf 16711688373) (lf 58830449360938) (lf 12214599734)) (node (lf 53328528777233) (lf 5973286983) (lf 66528306159669) (lf 16107044965)) (node (lf 1400875) (lf 133604958691475) (lf 3350935) (lf 1400875))) (node (node (lf 918828892453707914) (lf 92487031301390908245950482) (lf 128658297348258) (lf 133051376877596)) (node (lf 7969714099905612644488) (lf 32989308600346) (lf 110016824868412175078228012) (lf 131953878499386)) (node (lf 417827) (lf 58829979607051) (lf 1135043461982863540) (lf 136355683172466)) (node (lf 129205167022219) (lf 16443482325) (lf 3162467) (lf 129205167022219))) (node (node (lf 7674638256168252833928) (lf 8929061901273685835922) (lf 127558852821190) (lf 1335392)) (node (lf 102814874558603) (lf 68723839311917) (lf 62129722695761) (lf 737347)) (node (lf 56628003282983) (lf 14027432077) (lf 68727262249052) (lf 56628003282983)) (node (lf 3288719403) (lf 66526963769429) (lf 9663963152) (lf 3288719403))))) (node (node (node (node (lf 1138823) (lf 96768768688294) (lf 136903762026649) (lf 105562780467216)) (node (lf 3422773267) (lf 7852236853) (lf 1908841) (lf 16107044899)) (node (lf 1286173) (lf 35738221944865) (lf 62129655382064) (lf 16643981379)) (node (lf 88858040197222780681601030) (lf 1712327) (lf 139104597410012) (lf 88858040197222780681601030))) (node (node (lf 13355786375) (lf 62126769446929) (lf 68725987057749) (lf 102264782405656)) (node (lf 954862087519248530) (lf 100617260679318) (lf 136905372803241) (lf 126455514972206)) (node (lf 2214830105) (lf 1630279) (lf 134706483716275) (lf 16241279066)) (node (lf 7046766631) (lf 132505178546321) (lf 3178789) (lf 7046766631))) (node (node (lf 11476770955) (lf 132504104607889) (lf 53332287299617) (lf 100066027552796)) (node (lf 83573018345606) (lf 16711491737) (lf 129758144512202) (lf 133053121708086)) (node (lf 53330676293649) (lf 7047159881) (lf 112434676543674628493180980) (lf 131956831289446)) (node (lf 58827026554891) (lf 7852433491) (lf 3342661) (lf 58827026554891))) (node (node (lf 385031) (lf 102816485367955) (lf 893029) (lf 12214255651)) (node (lf 6107144219) (lf 12550750362) (lf 139104127639757) (lf 12885606464)) (node (lf 1859747) (lf 1679437) (lf 66528238960728) (lf 1859747)) (node (lf 4094042157) (lf 47834326425623) (lf 3244397) (lf 4094042157)))) (node (node (node (lf 1335435) (lf 11812593830) (lf 51133398212635) (lf 9664462864)) (node (lf 14161191059) (lf 1482901) (lf 66527500754985) (lf 16643981347)) (node (lf 121506572230797) (lf 4362469408) (lf 132506789224625) (lf 827478)) (node (lf 127005338443943) (lf 62128917192781) (lf 139104597410012) (lf 127005338443943))) (node (node (lf 891803995751907463) (lf 106114751783081) (lf 68725987057693) (lf 10201284632)) (node (lf 3691192343) (lf 12953510057) (lf 1117024664621220008) (lf 136351119769646)) (node (lf 2214797329) (lf 12027736542807803314182) (lf 134156727763122) (lf 15435874400)) (node (lf 1384615) (lf 63227757764691) (lf 3162407) (lf 1384615))) (node (node (lf 13624500363) (lf 1466419) (lf 53332220182560) (lf 10469687324)) (node (lf 1253401) (lf 1116998272785121432) (lf 1941613) (lf 12482797626)) (node (lf 106113677861009) (lf 14564335817) (lf 136905641320629) (lf 131957099724906)) (node (lf 129204361732267) (lf 6241820693) (lf 3162443) (lf 129204361732267))) (node (node (lf 114910844559501) (lf 133603213631667) (lf 57731273482279) (lf 12885426211)) (node (lf 3959644171) (lf 35738222026781) (lf 139104396091565) (lf 126456722931776)) (node (lf 1482915) (lf 6241787981) (lf 136905641238745) (lf 1482915)) (node (lf 11611234445) (lf 47834259308566) (lf 3309941) (lf 11611234445)))) (node (node (node (lf 73735) (lf 35737416622121) (lf 50033282596890) (lf 133050571571216)) (node (lf 12013756563) (lf 3691397158) (lf 108807751456828358694338600) (lf 100067235512366)) (node (lf 990879889489084556) (lf 614467) (lf 132506722107568) (lf 16241279062)) (node (lf 127005875364007) (lf 62128917192721) (lf 3227907) (lf 127005875364007))) (node (node (lf 900812294115631238) (lf 132504104607919) (lf 139103053652125) (lf 128653061865496)) (node (lf 3691175955) (lf 16711606441) (lf 59380809351242) (lf 12214362166)) (node (lf 6509830161) (lf 126457260597382) (lf 2007157) (lf 16643981408)) (node (lf 1384585) (lf 63227757748243) (lf 3277107) (lf 1384585))) (node (node (lf 95118293082253) (lf 63225878470707) (lf 106994141352965631956762658) (lf 126454307012636)) (node (lf 10805780629) (lf 32439015923739) (lf 68726792478765) (lf 12483076154)) (node (lf 105563922038928) (lf 15638012041) (lf 139104933028053) (lf 133057014022256)) (node (lf 102816082649227) (lf 14295916693) (lf 3293523) (lf 102816082649227))) (node (node (lf 936845489248239752) (lf 8929061901273753084066) (lf 128108608643239) (lf 737315)) (node (lf 50031738707979) (lf 68723570860061) (lf 1135037413930401964) (lf 136352327729216)) (node (lf 98967590600866) (lf 15906480331) (lf 2072701) (lf 98967590600866)) (node (lf 1062946280693907596) (lf 66526963769431) (lf 3219847) (lf 1062946280693907596)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 68725987057755) (lf 10200834072)) (node (lf 10182981059645553156114) (lf 12282388647) (lf 132506789404841) (lf 11677646894)) (node (lf 270359) (lf 1679561) (lf 63779392733266) (lf 827482)) (node (lf 8486285992611741450374) (lf 16174948553) (lf 3350935) (lf 8486285992611741450374))) (node (node (lf 614411) (lf 132503030833297) (lf 138553297830044) (lf 138548666662936)) (node (lf 5838921751) (lf 16711590041) (lf 130307900334283) (lf 12214640694)) (node (lf 53330676293661) (lf 7047028807) (lf 68727329415221) (lf 16241279077)) (node (lf 32438747504683) (lf 14228807826) (lf 3178821) (lf 32438747504683))) (node (node (lf 139275) (lf 92487031319405306755432466) (lf 133056343859362) (lf 136349911810076)) (node (lf 1269787) (lf 32438948806682) (lf 110016824881924623227781164) (lf 133053390143546)) (node (lf 811043) (lf 12175328511995280900106) (lf 1117027414004367540) (lf 138554706460786)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 3309923) (lf 6862972516324592599178))) (node (node (lf 1812111379) (lf 1482805) (lf 127558852821158) (lf 15435874339)) (node (lf 85772310036618) (lf 68723839311901) (lf 62129722499121) (lf 786499)) (node (lf 56628540153895) (lf 15906611405) (lf 68727262249020) (lf 56628540153895)) (node (lf 3288719399) (lf 53332287332377) (lf 10939924496) (lf 3288719399))))) (node (node (node (node (lf 1204359) (lf 96768768688294) (lf 136903761928345) (lf 9664225296)) (node (lf 5570256915) (lf 1482931) (lf 66528037642343) (lf 16107462768)) (node (lf 51131384569883) (lf 4362567728) (lf 62129386946608) (lf 16912449603)) (node (lf 88859811084653856798556166) (lf 1663175) (lf 16980541676) (lf 88859811084653856798556166))) (node (node (lf 11208417415) (lf 106114751783085) (lf 53332555767837) (lf 105563317338136)) (node (lf 1237015) (lf 12953510069) (lf 132506789159081) (lf 128654538260526)) (node (lf 2214830097) (lf 56630687899719) (lf 134706483585203) (lf 16643981402)) (node (lf 3288670217) (lf 1080978823225868432) (lf 3260709) (lf 3288670217))) (node (node (lf 13624254603) (lf 7084346957107568115856) (lf 53332488683600) (lf 102265050841116)) (node (lf 100065759912082) (lf 864791196094234776) (lf 129758144512170) (lf 136351656640566)) (node (lf 88521223381137) (lf 14027399367) (lf 112434676557187076642734132) (lf 133056342933606)) (node (lf 90067113590792198824411146) (lf 6241853525) (lf 3162439) (lf 90067113590792198824411146))) (node (node (lf 1215997189231296518) (lf 133603213615283) (lf 958565) (lf 12215148598)) (node (lf 50031738724379) (lf 102816283967642) (lf 139104127639725) (lf 12885639232)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 8121122920) (lf 10773348927599370633250)) (node (lf 7315267629) (lf 48384350765126) (lf 3309933) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 11745444006) (lf 50583642456138) (lf 9664503824)) (node (lf 10403111059) (lf 2007221) (lf 57731273269289) (lf 16644333688)) (node (lf 720662262378037388) (lf 12953460897) (lf 132506990739664) (lf 15435874390)) (node (lf 127005875314855) (lf 53331750395921) (lf 3162371) (lf 127005875314855))) (node (node (lf 84122371432583) (lf 97318524493969) (lf 105180088500219139439820828) (lf 10201333784)) (node (lf 5838675991) (lf 12953510041) (lf 1925227) (lf 138550143057966)) (node (lf 4362346521) (lf 15503794375) (lf 1099011914909499570) (lf 15704342624)) (node (lf 15637749927) (lf 63228026200147) (lf 3309863) (lf 15637749927))) (node (node (lf 909820593553113227) (lf 32439284441139) (lf 1859683) (lf 10469720092)) (node (lf 396334361072549908) (lf 1531963) (lf 68727060930667) (lf 12482953274)) (node (lf 88521156264080) (lf 15638077641) (lf 139104664576213) (lf 133056611369066)) (node (lf 102815948431499) (lf 14564368595) (lf 3342667) (lf 102815948431499))) (node (node (lf 114910844690577) (lf 133602945163411) (lf 57181517660230) (lf 12886237248)) (node (lf 6107127819) (lf 68723839311931) (lf 132507057627309) (lf 128655746220096)) (node (lf 1417385) (lf 7315529805) (lf 16712114409) (lf 1417385)) (node (lf 15906218155) (lf 1777753) (lf 3342709) (lf 15906218155)))) (node (node (node (lf 188423) (lf 62125695688745) (lf 1810525) (lf 136349106503696)) (node (lf 14161240211) (lf 3691397142) (lf 108807751488355205353373736) (lf 102266258800686)) (node (lf 990878240020267148) (lf 680003) (lf 1990771) (lf 16643981398)) (node (lf 127005338427527) (lf 12396716465226405969936) (lf 3260675) (lf 127005338427527))) (node (node (lf 900812294652502150) (lf 132503030849681) (lf 138553297895628) (lf 131951596797976)) (node (lf 5838659603) (lf 16711606425) (lf 59380809351210) (lf 12214517814)) (node (lf 6510092321) (lf 1646665) (lf 68727597867123) (lf 16912449632)) (node (lf 1908905) (lf 63228026183699) (lf 3309875) (lf 1908905))) (node (node (lf 112710479126669) (lf 63225610002451) (lf 106994141370980030466244642) (lf 128653330300956)) (node (lf 10268876937) (lf 32989308665898) (lf 68727060930637) (lf 126456320278586)) (node (lf 319523) (lf 1663051) (lf 139104933028021) (lf 136355548954736)) (node (lf 129205167055019) (lf 14832836821) (lf 3244381) (lf 129205167055019))) (node (node (lf 936845490254913676) (lf 8929043885775664726162) (lf 128108608413863) (lf 1335386)) (node (lf 85232590957988797898440714) (lf 35738221977629) (lf 1135039063399170220) (lf 138551351017536)) (node (lf 1368103) (lf 14832771277) (lf 68727329366109) (lf 1368103)) (node (lf 1433647) (lf 53332287348761) (lf 83572547584016) (lf 1433647)))) (node (node (node (lf 4764917767) (lf 62126769446957) (lf 53332555816989) (lf 10939990040)) (node (lf 86321931657363) (lf 12282388631) (lf 136904835915977) (lf 11677679662)) (node (lf 221207) (lf 1745097) (lf 63779392733234) (lf 15435874394)) (node (lf 8486322021408760414342) (lf 14027399313) (lf 3244303) (lf 8486322021408760414342))) (node (node (lf 5033385995) (lf 106114751733905) (lf 53332555800657) (lf 10469269532)) (node (lf 47832446984199) (lf 12953395353) (lf 130307900334251) (lf 126456051843126)) (node (lf 35736342700049) (lf 5973352521) (lf 68727597867093) (lf 16643981413)) (node (lf 58827026571307) (lf 16242073746) (lf 3195205) (lf 58827026571307))) (node (node (lf 139271) (lf 102816619602099) (lf 133056612294818) (lf 138548935098396)) (node (lf 1946378259) (lf 102816351084699) (lf 139104396091627) (lf 136351925076026)) (node (lf 1368227) (lf 15772262603) (lf 1135043461982617780) (lf 138555109113976)) (node (lf 8633859947400709554314) (lf 48934106587207) (lf 3342691) (lf 8633859947400709554314))) (node (node (lf 1812127763) (lf 4094074931) (lf 1044962122311188646) (lf 15436374118)) (node (lf 102265051635858) (lf 68723570745373) (lf 62129454063665) (lf 15704342595)) (node (lf 30239724199943) (lf 14832738445) (lf 68727262117948) (lf 30239724199943)) (node (lf 3154468903) (lf 66526963769417) (lf 95667175669776) (lf 3154468903))))) (node (node (node (node (lf 1335431) (lf 96768768688294) (lf 119311240331416) (lf 9664380944)) (node (lf 10403094675) (lf 12148170901) (lf 62129454243913) (lf 16241279011)) (node (lf 121506840682651) (lf 4362567712) (lf 132507057856721) (lf 737366)) (node (lf 100617059377319) (lf 13960298694) (lf 16980541660) (lf 100617059377319))) (node (node (lf 13355901063) (lf 97318524526737) (lf 68725987057741) (lf 10201096216)) (node (lf 1677910035) (lf 12282405017) (lf 1080992019110232232) (lf 131953073193006)) (node (lf 4362346525) (lf 56630687883271) (lf 134156727894226) (lf 16912449626)) (node (lf 7046832169) (lf 1728595) (lf 3309861) (lf 7046832169))) (node (node (lf 11476885643) (lf 8855234388183685070992) (lf 53332488683552) (lf 105563585773596)) (node (lf 100065759912070) (lf 1116998272919437480) (lf 129758144315562) (lf 138550679928886)) (node (lf 106113677893785) (lf 14564270279) (lf 139104933028083) (lf 136354877866086)) (node (lf 102816082665643) (lf 7852466261) (lf 3211591) (lf 102816082665643))) (node (node (lf 1187857) (lf 133602810945683) (lf 1892455) (lf 12482723875)) (node (lf 3959644179) (lf 35738222026805) (lf 130307900154029) (lf 12885688384)) (node (lf 1384611) (lf 6241755211) (lf 8121122904) (lf 1384611)) (node (lf 7315365933) (lf 48384350765078) (lf 3342701) (lf 7315365933)))) (node (node (node (lf 89070240874630) (lf 1450033) (lf 50583642456090) (lf 128652524994576)) (node (lf 12013723795) (lf 1499191) (lf 66528037642313) (lf 16912449571)) (node (lf 8117288054694580748428) (lf 12953452704) (lf 132506990739632) (lf 15704342614)) (node (lf 127004935774343) (lf 62127843418129) (lf 3187075) (lf 127004935774343))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 105181121517887267174711324) (lf 10201374744)) (node (lf 47830433718279) (lf 16711688375) (lf 59930565173323) (lf 102266795671606)) (node (lf 6509830169) (lf 13490512007) (lf 1099011914909499570) (lf 16107044960)) (node (lf 1450153) (lf 63228026216531) (lf 3162411) (lf 1450153))) (node (node (lf 86321394720907) (lf 63225610018867) (lf 63229100089443) (lf 10469769244)) (node (lf 396334361072549896) (lf 33539064487979) (lf 62129722712109) (lf 12482986042)) (node (lf 105563922071704) (lf 14027399305) (lf 139104664576181) (lf 136355146301546)) (node (lf 129205167038635) (lf 14832804051) (lf 3211601) (lf 129205167038635))) (node (node (lf 792721505079361672) (lf 133603213598867) (lf 57181517660198) (lf 704547)) (node (lf 6107389979) (lf 68723570860085) (lf 139104127393965) (lf 131954281152576)) (node (lf 1482921) (lf 7315628109) (lf 16712114393) (lf 1482921)) (node (lf 15906250925) (lf 53332287348821) (lf 3252619) (lf 15906250925)))) (node (node (node (lf 319495) (lf 35737416622097) (lf 53332555817045) (lf 138548129792016)) (node (lf 14161436819) (lf 3691298838) (lf 136905372803303) (lf 105564793733166)) (node (lf 990879889489035404) (lf 811075) (lf 64329148555315) (lf 16912449622)) (node (lf 127005875298439) (lf 16174948557) (lf 3293443) (lf 127005875298439))) (node (node (lf 1138699) (lf 106114751766673) (lf 121510263619740) (lf 133051108442136)) (node (lf 3691175943) (lf 12953493657) (lf 59380809154602) (lf 12214550582)) (node (lf 35736342732817) (lf 5436416071) (lf 66528306159701) (lf 15704342629)) (node (lf 15637749897) (lf 102157552558725185994768402) (lf 3277117) (lf 15637749897))) (node (node (lf 918828891648401546) (lf 92484965266054652776169490) (lf 133606435250403) (lf 131951865233436)) (node (lf 10805780617) (lf 32989308665882) (lf 110016382146554406048989228) (lf 128655343566906)) (node (lf 352291) (lf 58829979623499) (lf 139104664330421) (lf 138554572243056)) (node (lf 129204361715851) (lf 16443449557) (lf 3318163) (lf 129204361715851))) (node (node (lf 936845490254913672) (lf 8929061900174174208146) (lf 127008828350631) (lf 786467)) (node (lf 102814874558611) (lf 68723839311925) (lf 1974385) (lf 704579)) (node (lf 30239724216359) (lf 15906513101) (lf 68727329366077) (lf 30239724216359)) (node (lf 26941189349415) (lf 66526426882073) (lf 85771570872336) (lf 26941189349415)))) (node (node (node (lf 4765048839) (lf 35737416572945) (lf 68725718605901) (lf 95667712540696)) (node (lf 99516339658901) (lf 12282290327) (lf 136904835915945) (lf 11677728814)) (node (lf 2147696662) (lf 1745101) (lf 63779392602162) (lf 15704342618)) (node (lf 1384489) (lf 16174948497) (lf 3178773) (lf 1384489))) (node (node (lf 5033517067) (lf 132504104607913) (lf 53332555800609) (lf 10940022812)) (node (lf 100615582834835) (lf 16711688361) (lf 130307900137643) (lf 128655075131446)) (node (lf 53328528744465) (lf 7047094345) (lf 68727597867061) (lf 16912449637)) (node (lf 32438747488267) (lf 5973385299) (lf 3227973) (lf 32438747488267))) (node (node (lf 385041) (lf 100617462112403) (lf 827491) (lf 11677319203)) (node (lf 1946378251) (lf 12550815914) (lf 132507057873101) (lf 138550948364346)) (node (lf 1400995) (lf 15772246155) (lf 2039929) (lf 1400995)) (node (lf 8633913990596238000266) (lf 48934106587159) (lf 3309929) (lf 8633913990596238000266))) (node (node (lf 3422740499) (lf 7852171315) (lf 127558852591782) (lf 15704342563)) (node (lf 102265051635850) (lf 95509714816837451367415836) (lf 62129655578704) (lf 16107044931)) (node (lf 56628540203047) (lf 15906480269) (lf 68726725247036) (lf 56628540203047)) (node (lf 26391433527334) (lf 53332287234073) (lf 100065222246416) (lf 26391433527334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7e10d82230d2d 0x1d7c2fe82190c05 0x1d861a583208ebf 0x1d8e39584850e65) (w 0x1d5439784010c69 0x1d9e077811e8ecb 0x1da639286dd026a 0x1b423b5c0db05c1)) (q (w 0x115c23c476d81de 0x1dc624285628edf 0x5942e085d70b4d 0x6b425547738632) (w 0xe641ce83208eeb 0x16fc2f785e28eef 0x83226cc31909b2 0x5fc0ff45e383aa))) (q (q (w 0x36c0dc82e28ef3 0x1df610c830a8ef7 0x1dfe390841d0cad 0x4d43c0c0bb0ecd) (w 0x1e1617586568f07 0x1e1e09a81310c15 0x1e260b0826f001d 0x9642d185f10b61)) (q (w 0x11d4254425982ca 0xbb418244758692 0x1e2e146855c8b63 0x1e3629f82ef0af5) (w 0x85610a84910a01 0x72c3c7c2290411 0x1e4e14282708f23 0x14323cac1ed0b09)))) (q (q (q (w 0x17bc2df479789ba 0x10b621683190baa 0x14aa3ccc19308f5 0x1374261479b8a8e) (w 0x1e7e15b81728f3b 0x3a3d0c671001d 0x3dc07c86758cea 0x1a4400747a38d9e)) (q (w 0x19b6336800e8f4b 0x3a33cc679001d 0x7bc18746698cd2 0x1e7a3d4c5890f4f) (w 0x2407e479f857a 0x92c16b40fd81fe 0x1996332800e81ff 0xa8a3d5c225061d))) (q (q (w 0xfcc36247ad8326 0x5ca3d7c6b90d6a 0x16ec18c46718ce2 0x57c0b082de8f63) (w 0x1a440b947b38f3e 0x5942cd85a88d23 0x16a60e9820c8b37 0xb7c3dac29b0419)) (q (w 0x11c16f47b7838e 0x8123ddc2e10f73 0x151c29447bd83aa 0x1f0622b84c48f7f) (w 0x15c23e1c1930415 0x125c38647c58a8e 0x8e418747c78e22 0x1f2e0c9847e8f93))))) (q (q (q (q (w 0x1c723e6c1930419 0x1f463a287cf875e 0x3a3e9c2fb0611 0x113c39647d58cc2) (w 0x193c07187188faf 0x1f6e0e982088fb3 0x12a20cdc15d0335 0x1f76288850f069a)) (q (w 0x1f7e0c3822b0415 0x1f861a583510a25 0x1f8e34d83f30d55 0x193c39a84210e31) (w 0x1f9e1bb84f48fcb 0xe9618e831f0749 0x1fa60b681710591 0x1a7a3f5c2170615))) (q (q (w 0x6d43ee47ed80be 0x1fc61bb84f28fdf 0x6d43f9c5130a1e 0x1fde0d782448feb) (w 0xb823fcc24b05bd 0x71c10447fb850a 0x1ffe0d786708ffb 0x168c400c5f10b19)) (q (w 0x70c401c1650002 0x120c2b241bd837a 0x201620085668387 0x16362c7858d0001) (w 0x77a2c7c5330af5 0x704355480783d2 0xe6c19048098dba 0x116e0b1845a9017)))) (q (q (q (w 0x160a406c4dd0989 0x754104480f8a66 0x204e12986d09023 0x160a40ac5330b0d) (w 0x17c305481789ba 0x206e20a88149033 0x82240ec1ef0411 0x94c16b481f8352)) (q (w 0x132c29985849043 0x209626585889047 0x1622413c4990a19 0x17c42e5482987b2) (w 0x20ae2a985868b97 0x20b635382170c21 0x20b2417c1f50432 0x13342bf482d8ebe))) (q (q (w 0x20ce19684789063 0x12a241ac4cd0a05 0x20de28685110362 0xb2a41cc24b0545) (w 0xf3c190483b82da 0x20fe1fb8566907b 0x129e2b881b5094d 0x832420c5330ac9)) (q (w 0x11ac280484383ae 0x66e0d5819a908b 0x16ea30ec61d001d 0x16ee18c80011002) (w 0x200612682511005 0xb220b3c167001d 0x14a2423c30f035e 0x9ac1514849889a)))))) (q (q (q (q (q (w 0x213613582e49097 0x1c32427c3d70b05 0x394325485182fe 0xc7c21d48538e0e) (w 0xe4c22544398872 0x21561ec85268877 0x17fa42bc1b50ae1 0x1ab242cc69300be)) (q (w 0xdf4039485b8b0e 0x2b408f437d86ea 0x217e135853090bb 0x1032430c5350acd) (w 0xd1423f48638836 0x115c2934865869a 0x21a617d830690cf 0x12ca435c23f0a1d))) (q (q (w 0x125c289486d899a 0x21c6077841090df 0x21ce1d883a90b75 0x83c43ac4830a25) (w 0xb7a43bc30b0ad2 0x38408f48798512 0x21f620d841090f7 0x173240fc81f0419)) (q (w 0x41ad85990b72 0x21fe13585288b9b 0x121e243839109fd 0x15240b984e10955) (w 0xd7c26448818aa2 0x1544138488388ae 0x220c293853103b2 0x2216004866108ae)))) (q (q (q (w 0x47a3d3c7a70f3d 0x13840b9488781c6 0x215c25382851113 0x22361c483869117) (w 0xe1c447c3890895 0x224e34f812f1123 0x222c1f684030c3e 0x225633085490a56)) (q (w 0x1a5a448c8910d3d 0x48409a87a78f4e 0x1f8c449861f1122 0xccc34f8661112a) (w 0x10742234885910a 0x225605d811e9127 0x11ea426c1d91099 0x22660c688978936))) (q (q (w 0x15442a6817309ea 0x115c441852703a2 0x47a0e8c31f0cc2 0x100c30f80ad025e) (w 0x19842a4852b1116 0x1a5a44dc69f1107 0x4bc09a861f055a 0x226c3f18891113b)) (q (w 0x1a6c34e869f01de 0x111a426c84d0d2a 0xccc4264891882a 0x220a426c88503a2) (w 0x112c34f488381b6 0x220c3f1889d0712 0x213434d83870d3e 0x74644281d10666))))) (q (q (q (q (w 0x15e421081150c81 0x15341ed83d90d5a 0x12ec34e85270a66 0x132c0e880450092) (w 0x14c425e82e4808b 0x1e9c30f41d18f12 0x1e9e090812f026a 0x1a7434f80bb0ece)) (q (w 0x74434a869b0cc2 0x213620d857883a3 0x132c441c69d0d3e 0x226e2158446910b) (w 0x14cc2a688850d59 0x3c0e880930a56 0x1ab20e8c661008a 0x14ac299854d1106))) (q (q (w 0x132c0e8869304da 0x1163308045001e 0x111c0e8c41b10b5 0x1a7c30f869d025e) (w 0x222c1f6840307aa 0x216e33085490a56 0x14cc2a6884d0d59 0x221620d84469107)) (q (w 0x111a0e8c41503a1 0x1f8c44181d10f4e 0x132c330869d0d3e 0x170e2e1831883a3) (w 0x7423d3c0bb07d1 0x63c44b41d190b6 0x11ea0c7c17309ea 0x5b444084790052)))) (q (q (q (w 0x149c2a8854d031e 0x1140e8831f08ae 0x222425340458cc2 0x141c2b8418f90ae) (w 0x216e099844683a3 0x15e2440c141088d 0x2ec14a48838a66 0x222e24285689113)) (q (w 0x1a6a44bc6ab0fc6 0x227612586931112 0x15fc17682ab0d2d 0x9ac0b986950836) (w 0x132c330889d04c2 0xc8427186ad09ce 0x220c29544e7808a 0x1ab4265841b09ce))) (q (q (w 0x116022832109c6 0x1a7a273c0ef05b5 0x1112022c69d008a 0x43c320489d87da) (w 0x129a320c1210252 0x15e41f687e30a66 0x2540458641088e 0x132c34e83bb0836)) (q (w 0xdfc1bd831f008a 0x1a5a045c4e30d5a 0x19060908135061e 0xf341e884a7112d) (w 0x1a8c022808b0642 0x1214236408b8d4e 0x22e045869e912f 0x187c34b83f51101))))))) (q (q (q (q (q (q (w 0x19840c782bb0572 0x106c34d83d1079a 0xc8434e84dd0d5a 0x63e022808b09be) (w 0x4bc34b879f0c3d 0x1f8c2238661026a 0x138420d818f0f3f 0x22c26e86ad0d3a)) (q (w 0x6ac23d408b8d3e 0x11ea44fc49f031f 0x228e24f88a1831a 0x22962a582610a51) (w 0x151c19083cf0b0d 0x16fc18c44e389c6 0x132c299884c8b7f 0x213602284e30d5a))) (q (q (w 0x7b426483550819 0x25c1dd831f09ea 0x115c1d3884d0a52 0x138c356841b0116) (w 0x138e34e869f008a 0x1202426c3310901 0xf923bac4790eea 0x1141d3869b0fc6)) (q (w 0x115c27187750646 0x15c2271c69f0116 0x106c3cf4775892e 0xf4434e87750d3e) (w 0x137c3568321079a 0x11427184dd09c2 0xb0434b40458116 0x4bc09a861f0117)))) (q (q (q (w 0x1e7e20d844909c7 0x229e2a582610a55 0xfb427c8883094d 0xe1a441c7a708da) (w 0xe2444188a98646 0x106c35186a70f3e 0x129c15a84069107 0x22ae27c85790a66)) (q (w 0xe2445588a908d9 0x106c35186a70f3e 0x1a6c34f88830d26 0xc841ae84c3089a) (w 0x1612441c69d008a 0x220c35688ab8a8e 0x170418c4883808a 0x14cc22685268b83))) (q (q (w 0x22b6242877108da 0x149c29882890ab9 0x1dc420a880e915f 0x79426c480f888a) (w 0x17f41cc838683cb 0x111c45681330646 0x1aac351841b06ba 0xc8c446880e89b3)) (q (w 0x1364356835d115a 0x1aac35386a30fc6 0x11419088830d3e 0x68c24a44d98d3a) (w 0x1e4a0d1c46d08e2 0x14ac133c26504ce 0x7a40b9854b114e 0x131c28685110946))))) (q (q (q (q (w 0xc8426c835d072e 0x20da24ac661008a 0xc840228495072e 0x90c2fe449589b2) (w 0x136609a81330d2e 0x129c1f6812f088d 0x152425384030c3e 0x229c133480f8836)) (q (w 0x144425181e902e6 0x19843cf83890a1a 0xe2444e42678a56 0x11b4241850d0ae2) (w 0x106c431844707ba 0xd541c0851109b2 0x1144078267098e 0x12542a48527089a))) (q (q (w 0x99e34f86a30d36 0x99c330c5850d59 0x1a7424a8549008a 0x1a8c3b886a684cf) (w 0x1a8c44586a68ee3 0x198420d885a8f3f 0x1e7c41b839f0bfa 0x1aac34e869f0fc6)) (q (w 0x1112330c04504ce 0x106c3b888370712 0x1ab434f87e30d3a 0x1aac33085330a9a) (w 0x99e022849504ce 0x112224ac41b0891 0xd741904661882a 0x14cc3f185668ee3)))) (q (q (q (w 0x149c2a486ab0a4e 0x1dc434f826708ae 0x99c02284570986 0x1dc624b850c84cf) (w 0x9da22cc16308b1 0x5740cc427782c2 0x11760b1845c8333 0x76a13ac16104e9)) (q (w 0x57c0ef41db82be 0x7760af81dc83bf 0x9e20cec15d0339 0x584139427982c2) (w 0x9c60b0827084e7 0x20b23c9c1610f25 0x57c403479f8602 0x150e2328542900f))) (q (q (w 0x124a1adc31306b5 0x11942a2449388c2 0x150623285408a8b 0x95a12dc15904b5) (w 0x5540c1425782b2 0x136e23184da8307 0xeda231c46309ad 0x55c0e243b7862a)) (q (w 0x5560aa8184838b 0xca20c2c3110655 0x56c22943298622 0x11460ad84508657) (w 0x962229c15b08a9 0xc4c2e6425982b2 0x6f60ab81bc8627 0x222ac31510e5)))))) (q (q (q (q (q (w 0x166400044d78b2e 0x16462c880008b2f 0x22c9c5930001 0x168c0b240018b2a) (w 0x16662d281648b2b 0xc620b2c5a702c9 0x17c42ec43198b7a 0x16962f885c48b47)) (q (w 0x16ba2d3c5f10b55 0x17cc2c845ab8be2 0xc662f983188b23 0x16fa2c9c5ef0b25) (w 0x17a400045af8bde 0x16662f485988003 0x135a2dec5d70ba5 0x175c2e044d78bae))) (q (q (w 0x165e2dc85968b7f 0x3a0aec15d001d 0x58c007416b82d6 0x57e0af800e82c7) (w 0x3a0b0c161001d 0x19f4007416982d2 0x1706344800e8b73 0x3a2e2c685001d)) (q (w 0x1a3400745cd8c7e 0x175e340800e8ba7 0x5ca007c5fb001d 0x2c0b94007800e) (w 0x3600681728017 0x11420b9c3170655 0xc5c229432b862e 0x5ce22f817288a3)))) (q (q (q (w 0x1142195c45f0655 0x6b423a445188be 0x2c003816088a7 0x1766077885c88eb) (w 0x17a61dd80970a51 0x17be244848b0ee5 0xb822f8c04703b9 0x1dac20745f3812a)) (q (w 0x16d626b85b48bf7 0x215231fc0e31129 0xf44298467d879e 0x7bc27946818a52) (w 0x166a342c50d0a26 0x15243ba468985f2 0x5cc2cb85dc8d1b 0x203e107830a8ee7))) (q (q (w 0x1c3ea482d8a22 0x14aa3eac00b001a 0x92c4244837874e 0x1a9441886a69093) (w 0x216e13582e090ab 0x1f52439c20f061d 0x147a441c2b9057e 0x103a2fdc5fb0496)) (q (w 0x132c261488d875e 0x229e052811e913b 0x159a456c5330a35 0x13342bd48b1902a) (w 0x22d6095885c9167 0x61245bc4cd09fd 0x47a2e4c5970b92 0x36c44a48b981b6))))) (q (q (q (q (w 0x22f6270850e9177 0xa5245fc2ed0611 0x92c17048c184a6 0x1622462c0db1187) (w 0x10542c448c789d2 0x10c421983209193 0x23362cd85e69197 0x15e2427c3d5109d)) (q (w 0x79c23148cf899a 0xb82231c5790afa 0x90c18748d18512 0x235615b87d491a7) (w 0xd161a483450a19 0x235e288834d0a1d 0x22ba46cc30b0d2d 0x115c26148af88ae))) (q (q (w 0x23762a7852891b7 0xc3a46fc32308f1 0x175421748e18292 0xdbc0f2442f8b5e) (w 0x12140f2c4ff0a0a 0xdbc1b384b28bab 0x17862cd85e091c7 0x118e2df85e508c5)) (q (w 0x13d22f2c535119d 0x132402281ed0636 0x11ea472c45711b6 0x1e5a1a4c4810692) (w 0xa521a5c34b06a2 0x3e417148e78496 0x15f20ecc1d911d3 0x23ae28f840f05a2)))) (q (q (q (w 0x17ea2f9c0970be5 0x23b629a85fb875e 0x124a477c1cf05c5 0xe2422448f1834e) (w 0x11e4014819891e7 0xa1413b419988f6 0x137c26148f58546 0x23de250832089bf)) (q (w 0xc8247cc49d08f1 0x111a202c4050806 0xdd43b048fb87da 0x6bc3ea476187aa) (w 0x23fe272858891fb 0x15c42aa82c30fa9 0xfc430f81e50906 0x112422583c507ea))) (q (q (w 0x7962b986990d42 0x161a480c2ed060d 0x24c13a49038aaa 0x241e16f890585c6) (w 0x7162ca85ab0389 0xa8a2d5c03500e5 0x974170490984d2 0x128c0d7850e9217)) (q (w 0x1f52487c4dd121b 0x132c46449118aaa 0x23fa48ac4b31227 0xe242884917882a) (w 0x9ac0e782de9233 0x247644f81989237 0x1f5248fc4150b0d 0x132c2c2492189da)))))))) (q (q (q (q (q (q (q (w 0x2496055811e9247 0x1a5c1fa81410895 0x249e15a82af0c3e 0x24a62a582650a55) (w 0x23f2495c05300dd 0x23f6286851309c2 0x1612496c92309fd 0x17a4293492f89d6)) (q (w 0x24c603e84d68bd3 0x76a499c4e90809 0x154c253493583da 0x172c1ad4937863a) (w 0x22dc35349398f62 0x247249dc483092e 0x11b2493c93b124e 0x15c42c68483064e))) (q (q (w 0x146c29085330106 0x9fc2a2493b889e 0x1ec249ec51b0a42 0xb0446c493f9276) (w 0x2506272858491b3 0xc2c17c821f0b35 0xe541608697060e 0x170c18c853b0b9e)) (q (w 0x197c34c86a108c6 0x138411d851088c7 0x247615a891c9287 0x14ec2cd82210115) (w 0x14042bc85c303c6 0x1a9c42a84cd0716 0x187c48e8483092e 0x1a841f883ef07ea)))) (q (q (q (w 0x1a94493865f0d32 0x14ee41583208117 0xf9c1f2801d0309 0x137e1ae84de90ab) (w 0x166a493c31d086d 0x11ba4a2c21d0442 0x1502245c48b02f6 0xa0c1e385bf0bd6)) (q (w 0x15fc2bc838b0a83 0x25262a48526928f 0x15062bf85410af1 0xa5414980bd02a9) (w 0x170c2cd85ad04fa 0xe2c11083070b7e 0x248c49685010886 0x120c32f86990d42))) (q (q (w 0x1a5c1f783f10ae2 0x78415a86930582 0xfd430f82bb0faa 0x202a05ec3ed10ae) (w 0x152c47e4397872e 0x6bc490480b8ae2 0x143428986850a96 0xc82342c4970eea)) (q (w 0xd2e26e834b109e 0x21aa427c1af0a25 0x87c12c486b8936 0x20ce24c883284b3) (w 0x161a47ec26f05c9 0x1f8c22349218a9a 0x24b607689389247 0xfbc1c58939881e))))) (q (q (q (q (w 0x111c24a886307e2 0x1a7c34c86a1075e 0x1a6c35486ad0d3a 0x1a524a5c4ad0d4e) (w 0x1aac29a88ed11d6 0x1a8a475c69b075e 0x22c20787b11276 0xfc41f7838b06b2)) (q (w 0x111c24a886307da 0x1a844a586a508ba 0x1a6c1d7865f0d32 0x1ab435486a711d6) (w 0x23ac271869f0d3a 0x1aa4356869d0d3e 0x95e2d982568117 0x1254431836508c5))) (q (q (w 0xfc41f783f50c3e 0x1ab434f84ad110a 0x1a6c34e86a9075e 0x2472231c08b09ee) (w 0x24fc20744e3892e 0x1a8c431835706b2 0xfbc1fa861f09c6 0x117444283ed07e2)) (q (w 0x1a6435084630d4a 0xebc356869f0cbe 0x22c34d869d0d52 0x118c3f1888488c7) (w 0x118e34e86ad0d3e 0x22c23184d90c81 0x2214356408b8d3e 0xe9c13344638d3a)))) (q (q (q (w 0x24741aa849d10c6 0x99e356845711ca 0x11b41ee89390819 0x16fc27c85db08a2) (w 0x1a8c24a838b0a82 0xfbc1fa861f04ce 0x1a84256846307e2 0x1a74356869b0d32)) (q (w 0x99e2af86a70a2a 0x111c1f889470929 0x157c13386a5099a 0x1ab434d86990d42) (w 0x248c35385150d3a 0x103c1b2892c84cf 0x83c46c43dd881a 0x128402284638a22))) (q (q (w 0x187c22483891016 0x11622383ed07ea 0x115226cc4470d3d 0x15e414c84d10302) (w 0x217c299824b0d26 0x3bc34a85270a62 0xe9c1ef811f0072 0x68a268c65f0d42)) (q (w 0x12bc2ef8597064e 0x3a42a085bf0b86 0x1034207835706b2 0x1a14351845909a2) (w 0xfc41f784950712 0x11435284d907da 0x197c34c86a10abe 0x145434e86ad0d36)))))) (q (q (q (q (q (w 0x1a7c045826709ee 0x2352022c69f1246 0x187c320823d046e 0x1a5c09985fd025e) (w 0x1a7c022808b826a 0xfbc1ee8448808b 0x1a84256844707e2 0xfaa0d1c3af0d32)) (q (w 0x170c2cb811d0032 0x103c1c5835901d2 0xfc41f78449081a 0x1a6435086a5088e) (w 0x68c35383af0cbe 0xe2423141a38d36 0x187c3f184dd0892 0x99e34d844707ea))) (q (q (w 0x24f41ab85bf0bd5 0x138c351844f081a 0xfc41f783f50c3e 0x117422383f30fc6) (w 0xebc0d182670d4a 0x1a6c34c86a10d52 0x1f520d1c5730d3a 0x187c42b82bb1282)) (q (w 0xfb43f183f50a8e 0x1140d1869b088e 0x92c29442678d3e 0x2ec14a845907bb) (w 0xad405e869308ce 0x1f8c1fa85470c3e 0x1a6c3538267088e 0x2f634f80450346)))) (q (q (q (w 0x2222231c4dd1155 0x14a434984af8496 0x1dd430f8459056a 0x151c22383ed07ea) (w 0x68c05e82671246 0x22c022869b0d3e 0xcc423f40458d3e 0x106c34e40bd832e)) (q (w 0x68e022869f0d5a 0x2152133c4dd1191 0xe44268c7b10b4a 0x13742c444d98896) (w 0x1f4076859689c7 0x170c1c383550826 0xe241c8801d0646 0x1a9c22583e707ca))) (q (q (w 0x197c34c86a104ce 0x11420b84190346 0x1aa434d83af0d3e 0x136435344f98d3a) (w 0x1f5226cc6990d42 0xc842c4855709d6 0x105424d8499123e 0x247c2ab87d48b67)) (q (w 0xcb40d481ef0642 0x11e4289850d08f6 0x136444788c70b66 0x10640d1841508ce) (w 0xebc34f8045082e 0x117434e86a90d36 0xd642cb44d989f2 0xc9403f85c3122a))))) (q (q (q (q (w 0xf9c1f28521003a 0x1a9426c86a3089e 0x197c34c86a109f2 0x11420b84190346) (w 0x1aa434d83af0d3e 0x244448f401d8d3a 0x244c27f407f922e 0x125c24180450d4e)) (q (w 0xb0c03f845d123a 0x794353407f808a 0x68c256891704ce 0x24f20f2c0450d3e) (w 0x1a8c0f286a5089e 0x16fc30f85eb00fe 0xfcc3f183f107ea 0xebc00e83ed087a))) (q (q (w 0x1a7420c84170d36 0x11434f86990d42 0x7635481a30ae6 0x163203fc32d11f1) (w 0x159c35541e580b6 0x68c48f85330a8e 0x247a133c045003a 0x68c00e87e30a8e)) (q (w 0x7634f8267008a 0xc2a022c31f09e1 0x68e225856909fa 0xf9a133c5470b0d) (w 0x22c00e44d9875e 0xebc1f2401d8d3e 0x13e63c482e08117 0x220a27ec5550b09)))) (q (q (q (w 0x1d842b845b38472 0x153c2c345fd8b06 0x19062a785848c3f 0x197e190837b0a19) (w 0x103a342c1ef0b09 0x74c17140e581ca 0x1a560ea82e48d27 0x82234cc4570991)) (q (w 0x1a8616c869d8372 0x1652351c2f7060d 0x135a352c2110426 0xc1a353c0e901da) (w 0x84c0b246a985ce 0xbac18446ab8422 0x3400586648d5b 0xf342934665800e))) (q (q (w 0x11cc10543d787ae 0x232611a82089017 0xf5a46ac1d505c5 0xf341dd48d988ae) (w 0x23ae23b820c91cb 0x23b640f819d0419 0xc4a475c8eb0991 0x201c10643138076)) (q (w 0x8d410548078416 0x24460c5847a91f3 0xc3a489c26505bd 0x9bc1704915846e) (w 0x44c0438116922f 0x24760d6819c810f 0x248e132854b0a51 0xb7a496c18b0409))))))) (q (q (q (q (q (q (w 0x199249cc2e30126 0x24f615b893b857a 0x81a49fc1750419 0x14724a5c175041e) (w 0x132c281494d84a6 0x20964128502929f 0x1f724a8c1ed0411 0x5824a9c16d0452)) (q (w 0xa24138408f811e 0x15ea4aac5310a4e 0x64440344d389a6 0x57c0ae820c92af) (w 0x1c841cf860892b3 0x130a4adc219042e 0x11fa49ac4c9126a 0xdec21b495d86a2))) (q (q (w 0x147a4afc5870b0a 0x120c280496184a6 0x2596129829292c7 0xc5e18b845f1005) (w 0x1caa4b3c3930ea5 0x125c23d496982fe 0x21d61c4887492d7 0x25b612682ef05a9)) (q (w 0x1622196c32d12b9 0x113c25a44ef89de 0x5d441c495d8382 0x25be227851c9073) (w 0x17a24b8c4a10a19 0x25d61eb89738a8e 0x215c142894108e9 0x14a4293809712ea)))) (q (q (q (w 0xdcc26449758a8e 0xf5c2f44977898a 0x25a64b486b892f3 0x193a4bdc0bb07cd) (w 0x4cc301497d85f6 0x1384262497f8dce 0x1e7e3cf830a9303 0x1b9c37a88630dc9)) (q (w 0x1c1a3cfc1210f3e 0x260e431862b10ba 0x260c38b885d0c75 0x1c24058811e9307) (w 0x261e35c89858c5a 0x4843cf82c11306 0x3ec010811700e6 0xe0419882090902))) (q (q (w 0xb8c06d804902c2 0x13241aa83a712ea 0x129c26281ef03e2 0xc841e9867d1302) (w 0xa1423a81cf12ee 0x14a404b879310ae 0x25fa010c52712f2 0x48403c84a78f0e)) (q (w 0x8418e85e880f3 0x184c11886f08043 0x2c00385c08f3f 0x8ac112800692f3) (w 0x2c003866892ff 0x57c0ae82049307 0x260a4c4c00b000e 0x344c44983801a))))) (q (q (q (q (w 0x16141ec855a9313 0x19b24c6c5891317 0x74c003898f801a 0x2c4c74991838e) (w 0x304151498f800e 0x1a043c549938322 0xa6c16349958a52 0xaa4cbc1ab050a)) (q (w 0x115c23d49998662 0x267604a852a9337 0x262e272898b11fd 0xeea4cfc3230901) (w 0x20a42ad49a1879e 0x268e3ca81ed1053 0x269610681cb100d 0x13124d3c4eb12a5))) (q (q (w 0x26ae0e589a989ca 0x82a4d6c1c705c5 0x26c60d789af8356 0x15624d9c28505bd) (w 0x107432e45599052 0x57415148298836 0x1b4420e8644936b 0x26e626e850e936f)) (q (w 0xb824ddc41b0d8d 0x1c9a4dec7fb04ea 0x20a6414864d0856 0xb8a4dfc44f0d79) (w 0xdec27849c183d2 0x161c2c281d51387 0x271e14689b3138b 0x13220c4c1890415)))) (q (q (q (w 0x942f149c983aa 0x20de29988369397 0x207a3f2c8290fc9 0x267448b49cd83aa) (w 0x16144e18586933b 0x100409f843a9387 0x27460ca820a939f 0x10da4e9c0250415)) (q (w 0x27561ec88cb06ea 0x26024ebc1ef0ff9 0x121428049d98396 0x116a4eec21913b7) (w 0x27542c449df8a46 0x125c28749d58b0a 0x278e2f887fa93c3 0x16124f2c3970a25))) (q (q (w 0x154c1cb49e789ba 0x11c4ce80fa93d3 0xc824f5c2df05c2 0x70425a49ed8746) (w 0xd441a3876e93df 0x127e24f847a86a3 0xc2a3b7c8cb0b15 0x113c23849f18282)) (q (w 0x27d6112820893e7 0x12aa3f1c7e30d3d 0xfdc316434d869a 0xfd439949f787e6) (w 0x18a24fcc9f70c72 0x9da4fdc7090802 0x14961448525012e 0x27f611489510a1d)))))) (q (q (q (q (q (w 0x27e64fc89fb0e29 0x27fe39683f50c65 0x280631b83f50e61 0x822411c8230ac9) (w 0x75c1044a038396 0x281e1bf8056940b 0x6c40d6c1ad0415 0x282e25187f29413)) (q (w 0x2492506c2230a05 0x74c04749258246 0x2092047c2e105c6 0x8e43324825882a) (w 0x8f43324a0f847e 0x1842cb4a11846e 0xc7c2034a138b86 0xab449e4a158636))) (q (q (w 0x27de4fb89fa927b 0x25c223ac00d08e9 0x56c18b49718736 0x262e0b8898a862f) (w 0x226a4e3c171138d 0x5b450549fb8276 0x17be23085ee9417 0x3160628005018d)) (q (w 0xc1a063c26f1339 0x8cc2d9499d8282 0x164c2ce80648b67 0x1a042ae852880cb) (w 0x16760c888f48abb 0x11ba50bc2fb0af9 0x7c0c14a19889e 0x60e18d84f2803f)))) (q (q (q (w 0x82a50dc1df0411 0x17742284a1d82ea 0xaac15287d4943f 0x64c0c387dc9443) (w 0x60e0c184a89447 0x5a2512c0950a61 0x984136898f0392 0x11ec1a484aa944f)) (q (w 0x1d24242875c9453 0x28ae33e85e88e93 0x76a516c05300e9 0x1f0446d804b03d2) (w 0x124e2f08492945f 0x13d22f0c32508a9 0x1d6227ac4c512ee 0x25623a2c745090a))) (q (q (w 0x25fc4bbc00b001a 0x174a4bfc2250456 0x28c6003800b001a 0x28ce38c84d90e11) (w 0x14d438b4a358e62 0x71c3c74a378e26 0xd4e1a980349473 0x16251dc39f0299)) (q (w 0x3dc170437f86fe 0x28fe2f882e0947b 0xb7c2f981cd01f5 0x9ac4ca4a4185c2) (w 0x9ac520852a9487 0x291627585889483 0x24ba523c3af0a35 0xb7a524c4eb0ab2))))) (q (q (q (q (w 0x25fc1874a4b83da 0x1e9429a8978949b 0x1c005800d0ba6 0x80c14d82de949f) (w 0x2c00681628407 0x97423a4a51800e 0x2956006815c94a7 0x295e3ab85350ea5)) (q (w 0x3ea2ccc5990b6d 0x16de49c82e30092 0x159252cc0ad09b1 0x11dc1c34a5b890a) (w 0x37c06e859694bb 0x37e3e6845a81bb 0x170a52fc26b05bd 0x74c3e64a61928a))) (q (q (w 0x2634022855a94c7 0x299614680459386 0x2632197c32f070d 0x1312022c04503de) (w 0x82a533c4f503de 0x60c3f94a69830e 0x103c41b857c8307 0x29ae1f98446906f)) (q (w 0x2942536c0b1052d 0x2942537c2bf0572 0x1872538c2a90566 0x1876003800b001a) (w 0x3400580070bad 0x29d60e3893894e7 0x29de006800702bd 0x193253cc9d50a21)))) (q (q (q (w 0x125c0cc4a7b81c2 0x29ee0778a7a94fb 0x220a53fc56d0b09 0xb7c4c1898913de) (w 0x142424b85b9089e 0x1374539815f0996 0x2c00680070b82 0x13ac52884750f7e)) (q (w 0x812441c2b9057e 0x57c0ae87d50b66 0x13ac006800b000e 0x260a2d9c2bf0572) (w 0x6642dc895d05be 0x57c44185b303ea 0x1c53987bf0b82 0x29440058475001a))) (q (q (w 0xae426584dd09d6 0x25922d9c2bf055e 0x25e416f898302fe 0x5840af85b90f7e) (w 0xafc52882af0cca 0xafc15c80070572 0x3415c82bf0016 0x7d453e82bf0572)) (q (w 0xae415f8a51055e 0x1f5411989888b83 0x170615f82b90b82 0x8e42c2856d0a1d) (w 0x18a22d9c5b30b82 0x19d22e0c0bb0156 0x1c2e68679083a 0x19e22e6c00b001a))))))))) (q (q (q (q (q (q (q (q (w 0x220e005800d000e 0x45c088804100ad 0x286e0018a1a9503 0x1b32541c0e30c89) (w 0x1ad2542c623015a 0x17062e08621015a 0x2a1e095812f0c15 0x16e2544c00b001d)) (q (w 0x2a2e005800d000e 0x18024bcc00d12f1 0x17c3074a8d80be 0x2a4602f8608951f) (w 0x1d1a549c7ed0c15 0x184a54ac6c502fe 0x17c30a4a9780be 0x2a6e1cf85129533))) (q (q (w 0x212254ec0bb052d 0x1594149846f0a66 0x2a7e13288dc9093 0x26a2550c1910bc5) (w 0x6e40ff49a9839e 0x2a9610c83089547 0x1f603e82510531 0x47a533ca670411)) (q (w 0x15421a4aa78fb2 0x193a02ac111021a 0x18426b4aa9824e 0x2062556c1651557) (w 0xebc4b04aaf828a 0x1594235896492c3 0x20bc3af86ee88d7 0x20be26689ee8ebf)))) (q (q (q (w 0x812558c231061d 0x9ac2954ab38536 0x20ee0b8883a956b 0x16342cf809b0199) (w 0x6407080eb01ce 0x111c1f383e90782 0x3bc37c8673015a 0x1c1c38c86a9025a)) (q (w 0x32c4fb812d01de 0x167e20a88b08137 0xc1c17687171102 0x32c4fb812d0e12) (w 0x26e096809b10ba 0x28a255bc5c1023d 0x17c3034ab982ea 0x1a2255ec69b1577))) (q (q (w 0x1754224468985ee 0xfe41fe85c30716 0x8240dc84b68bab 0x17ce2f98530957f) (w 0x150c560c9450bd9 0x15a42b283f90506 0x109c2f74ac3860e 0x89c1168670958b)) (q (w 0x109c21185c2958f 0x2b260ca884c8847 0x552131c26305c1 0x2824514401b8036) (w 0x28dc2b2415588f6 0x2b3607b87a09597 0x15de2b285770a01 0x2532567c1930bc5))))) (q (q (q (q (w 0x11ba4a6c713146e 0x7e2428897003e 0xb6244bc1890f41 0x3ac2c64ad181de) (w 0x2b5609a890095a7 0x115c24fc18b093d 0x2b66090811095af 0x2b6e4f081ed0fe5)) (q (w 0x19c256ec4cd0969 0xc1a56fc22f0452 0x3bc43e4ae1826a 0x1c2243ec3550e0e) (w 0x1b8c1768ae395c2 0x2b9e442870695cb 0x822574c07f0641 0x11cc1064aeb841e))) (q (q (w 0x2bbe57286cc95db 0x2bc638380ef05ad 0x2bce29886810775 0x104257ac1b915d5) (w 0xc3a258c57f0962 0x51c5264af78466 0x2be62e08a4d856e 0x1c24077841b106d)) (q (w 0x192c57c876695f7 0x2be63838afb05e6 0xc3a57dc2bd0ce1 0x62c1054afd828e) (w 0x2bbc57c86cc95ff 0x8ac112867095f3 0x2adc580cafd056e 0x3bc57882f30c96)))) (q (q (q (w 0x1c4c35a82530e0e 0x2be65778af90d9a 0x4bc3258b010c51 0xadc3144b038252) (w 0x181c338812b160b 0x2c1e1158231044a 0x2bbc57c8121061e 0xe4c215844895df)) (q (w 0xe4c24a4af98e12 0x2c2e05b858c9613 0xe8c202868d0641 0x2bc2586c86f0742) (w 0x1b8c1768aef0496 0x4d43844af18d9a 0xbcc07082d6961f 0x2c4e11888e09623))) (q (q (w 0x2c042e082950d69 0x2bbc1258b110c96 0x232a577caf10d9a 0x2bc6275858911ae) (w 0x70a588c80f0dc5 0x12944f24b158a66 0x2c664d88670962f 0x2c6258dc3930e11)) (q (w 0x1c5c57885870a9e 0x12644f24b1d95de 0x2474479851293cb 0x13741058a1b13ca) (w 0x10c446588d70e12 0x1c5c5788b1d082a 0x115c1a4491d95de 0x2c624f2c70d0316)))))) (q (q (q (q (q (w 0x161c2a7858912a2 0x298250dcaef0e2e 0xfe41738a618716 0x159c1858ae10892) (w 0x22ac2c287150a66 0x1b8c337870b0dee 0xe2c1fc85c29633 0xc2c2248447128a)) (q (w 0x1bdc13d82bb0e2a 0x82258ec66f0e16 0x2b0a58fc6710f2a 0x1c544f2830b090a) (w 0x2c7c0b682c309e2 0x1c2458c8581163a 0x10544658433066a 0x2c4448e87111436))) (q (q (w 0x1c5c366866f0e16 0x160628a86e315de 0x192c371820f0d59 0x1a82356c6cd0b02) (w 0x1b8c32582eb01c2 0x160635686cd0b02 0x1b34350c7670e0d 0xb4414a46ad8b82)) (q (w 0x1ab24f2c11f123b 0x69c2b245818b02 0x286e20e80e48d5b 0x16521e1c3c30a89) (w 0x1a7416d45458b4e 0x1c4c129870701de 0x160458886cd0d6a 0x169e27586708b03)))) (q (q (q (w 0x4542c58145140d 0x2240b882890222 0x9e413980090126 0x5140f88a0684e7) (w 0x24c0448111022a 0x148c29289550012 0x22613985870b12 0x1602139c5c10d41)) (q (w 0xb6a13cc6e3161e 0xa342c3452581e6 0x16044d786708b03 0x2bbc38b8b010fd2) (w 0x26c42d346a184f2 0x10a40f287b08b4f 0xff41fc80b3016e 0xe4c225811f0892))) (q (q (w 0x1bdc164814b0c0e 0x1c2435a866f0e16 0x18a205bc0e10e2a 0x1c4405b82bd124a) (w 0x160435a85890b4e 0x2c0c350864b01c2 0x1b3457787170e12 0x111a0f2c279061e)) (q (w 0x1c24350c41513f2 0x13ac4798510940f 0x2dc3884b11882a 0xaf432586711622) (w 0xc3c5038b01056e 0x160433840b79606 0x9e40f282250456 0x11220f2caef0e2e))))) (q (q (q (q (w 0x1c241c98415160e 0x8c430382330e22 0x1c5c13c81e5016e 0x2de38486cd15de) (w 0x11220f2c9030ce1 0xb041394a078726 0x2dc36687091606 0x2b9438b40b784f2)) (q (w 0x84265858e84e7 0x9cc36642798f82 0x94403e82d684e7 0x1f841bd832080fb) (w 0x115c13c458f8a22 0x1f861218a9a84f3 0xb64572c0ef0e0d 0x11bc29e8ac495df))) (q (q (w 0x5fc2bd857f0f1a 0x132438684cb089a 0x6e40dd8699098e 0x19bc37b887d15de) (w 0x1c2438a869b0d6a 0x2384303457f8e2e 0x5fc0ff820f00be 0x2dc34d86b50e1a)) (q (w 0xf4c33e81148f1b 0x11c02189550776 0x115c34c89350012 0xb3c1494043816e) (w 0x10c386878d02fe 0x2dc34d86b510fa 0x1c5c179864b04e6 0x5dc149478d8d9a)))) (q (q (q (w 0x2dc3c6857e91c3 0x2bba2bfc6cd0e12 0x7fa3c6c70f0382 0xb6a439c1c110e6) (w 0x21ca49ac0e704a2 0x181c2ca814902ee 0x184031805f0b1a 0xbcc178864b126a)) (q (w 0x1c3c0e0896d0f1a 0x19bc38586f70afe 0x9cc05b869b0d6a 0xa622bfc6cd0e2e) (w 0x5dc18b4873823a 0x3ac178887302fa 0x25b449a82db05aa 0x15ec26584c4862f))) (q (q (w 0x166c0bb89648af7 0xbbc235832b0bba 0x19bc38584ad0af6 0xc5c0dd81b9089a) (w 0x70438742ef84a6 0x2534129831705de 0x1c542bf8713146e 0x1b3405b869b0d6a)) (q (w 0x69c23742ef8e2e 0x16342ee859508a2 0x7fc03080630b2e 0x21f4021431782fe) (w 0x192c18b870d0d9a 0x2b9416c82f305e2 0x19bc38586f7095a 0x24d428a80b70d36))))))) (q (q (q (q (q (q (w 0x1b3438b86b512da 0xa5c16085c08087 0x5dc55643178d6a 0x1e34178831702fa) (w 0x1bdc49a896d0086 0x1a6c35a866f0e16 0x1c5c13986cd016e 0xc5e0738ad28087)) (q (w 0x11bc238848d0651 0x176c2e3880108a2 0x2b9426b859105ae 0x1c340bf807d00c6) (w 0x19bc38586f704f2 0x6fc0dc85150d6a 0x1f60e0870f0376 0x1f416781fd0525))) (q (q (w 0x1c2402187170d6a 0x10e05b869b0d9a 0x5f40bb83170b29 0xb544b6887305e2) (w 0x7f44b2407d85b6 0x10c389825300fa 0x19bc38586f705de 0x1c5c05b869b0d6a)) (q (w 0x2cc58540438d9a 0x5f40bb880084f3 0xb52177c1bb037e 0x287c24543298382) (w 0x114612888010b2e 0x1b8a235c03b0971 0x92c194447195c6 0xf0c290448b8e1e)))) (q (q (q (w 0x17b419583c38a3a 0x12362ca859b0b46 0x20022bdc45712e9 0x7fc00a821300c2) (w 0x15fe1498297059e 0x15fa3c6c2e902fe 0xba4337870b0dee 0x14a458a847a8aff)) (q (w 0x11ac387487d88ae 0x92c167880110fa 0x19bc174870b0dee 0x15a404489f8926b) (w 0x11ec1a484831196 0xbac325845710fa 0x1c5437186cd08e2 0xf449840898086))) (q (q (w 0x1c3c0e084b905b6 0x5cc49a82950112 0x5dc0b285950b46 0x14542bf817502fa) (w 0x1e3438682e705d2 0x1a6c37184710e2a 0x19bc36686b5016e 0x1492044c6f70e16)) (q (w 0x2041db84d7037e 0x16f428e85210a6e 0x70418b82da8693 0x16542d183490656) (w 0x2594470817d02ca 0x2243898253052a 0x19bc38586f70f1a 0xba405b869b0d6a))))) (q (q (q (q (w 0x1b8c366847105ce 0x27c431440898e2a 0x1c442b88219080a 0x116423784dd0906) (w 0x10c421985e9089a 0x1c242a388ab04ce 0x1c4a1a4c17f08ce 0x5fc1a483b792ca)) (q (w 0x1c3a1a4c2eb0c96 0x17a4226845713de 0x22ac13384cb0862 0x1c1a292c70d0a8e) (w 0x3c4383453781e6 0x70416d853709ae 0x168c2f683c30656 0x5dc0b285950b36))) (q (q (w 0x1c4c129896502fa 0x1c2c37b83490a4a 0xb9c17485730cde 0x2242af82eb0c96) (w 0x1ad436686e308e2 0x22602180b70d36 0xd2616c811d052d 0x5414b447182fe)) (q (w 0x11c40df81bb08a2 0x5fc337870b0dee 0x11c60e0834888a3 0x11422bfc17f0525) (w 0x5fc238857f04a6 0xd54209870688a3 0xd240dc82d30d32 0x115c1258531074e)))) (q (q (q (w 0x114438684710e1e 0xb4c43982d685a7 0x232c432882685a7 0x132c26785890e22) (w 0x20042ed817313de 0x1c3c429853709ae 0x944177887d05b2 0x19bc38586f70496)) (q (w 0x5f40ba870d0a2a 0x140438842d782ee 0x11ec40684cb0906 0x7dc1a4c4570f82) (w 0xca416a870f0372 0x1c34169817505ae 0x94c43942d388a2 0xcac29c851c85af))) (q (q (w 0x135a238c5db02ca 0xb5c0be847101ce 0xb5447081bf0376 0x1c4c12988210652) (w 0x1c2c37b845105a6 0x1a6c35a86cd0cde 0x39e38a8043016e 0xa5c03080151001)) (q (w 0xb4e337870b0dee 0x22ac3df84e508b1 0xafc14986710496 0x1ad40bf84670572) (w 0x94c439882085af 0x5fc16b871308a3 0x132c4f742d78d6a 0x1efc238c44d1156)))))) (q (q (q (q (q (w 0x19f429d44cf8e1e 0x14de2f4831d063e 0x1b34021857b0915 0x15ec26780b70d36) (w 0x10c04482d70e1a 0x39c36680b70d36 0x16142728a6e8917 0x1c3c226851d0a66)) (q (w 0x11ec26589628aff 0x5d40fb857f098a 0x1c3c16a81b908a2 0x122c38982530652) (w 0x1ad436682d70e1a 0x16cc38880b70d36 0x39e044804301ce 0x7fa16ac0631555))) (q (q (w 0x150a16bc1e30376 0x15942b485eb07f2 0xb4c03081a709ae 0xb3c0ff8297002a) (w 0x19bc37b824d04a2 0x1c2438a85150ae6 0x5fc149817f05ae 0xae415f867085a7)) (q (w 0x25c138432989ca 0x1efc293817108a3 0xca422c848b89e2 0x151c455826706f6) (w 0x10c36682d30b66 0x1ad423380e70112 0x5fc1db80b70d36 0x2dc34d86b50d9a)))) (q (q (q (w 0x1c1c01d841285a7 0xe9c2b281a71002 0x115c29485310a66 0x92c337870b0dee) (w 0x1ad414b801503fe 0xca636680b70d36 0x161440085330d59 0x27bc25c84cb0076)) (q (w 0x5cc16a85da876f 0x54194870f076e 0xb4416781ff052e 0x19bc38586f704a2) (w 0x2594389871505ae 0x1a6c07382d30e1a 0x10c36686b5016e 0x1dca168c6b50526))) (q (q (w 0x79c25b89ef0076 0x168c0b9846a85af 0x1c3c16b88010b2a 0x93412882cf10fa) (w 0x19bc38586f70496 0x5dc0be81750e1a 0x47414a41738a2a 0xd24387424d85b6)) (q (w 0x9340dc81c103ee 0x5ce0ba870d02e6 0x94c16d811d1181 0xb440b981fd0e26) (w 0x1a6c35a86cd0e2a 0xb4c0738043016e 0x1c4c2bd84ce82e7 0x93635a824b04a6))))) (q (q (q (q (w 0x1c3c1bd84710915 0x15ec2a388ab04ce 0x16cc05b869b0d9a 0x1c340b980890086) (w 0x47448e408985a6 0x1c3412686b505b6 0x165c04088c084a3 0x147428f832b0bba)) (q (w 0x6fc0dd848d0506 0x5f40bb82510382 0x93404487130526 0x1b34337870b0dee) (w 0x1c3407385730d6a 0x2dc34d82d30abe 0x1442021c04302e6 0xf542c7408989ba))) (q (q (w 0xaa41598670816f 0x5ce251867081cf 0x6ee0f481ef098d 0x144428984ed11ed) (w 0x9361d089ec837f 0x8ec3384251837e 0xa342c242d18482 0x27e4447887685a7)) (q (w 0x1dba16bc7090e2a 0x143c46b84831082 0x83c16b82a70b4e 0x2b84175830b0c96) (w 0x1c5402187090d9a 0xcae22785208653 0x2752194c3290e21 0xede288834991ae)))) (q (q (q (w 0xca613983290dc5 0x192c235c2eb060d 0x143c46b856d0ede 0x1b341548adf0b4e) (w 0xd2404444718086 0xca423887108693 0x161a194c2730dc6 0x10c14682a70d42)) (q (w 0x2b0c18544718e12 0xb9c2cd85d48917 0xc1c2b48221043a 0x1bdc38684850616) (w 0x1c24366866f0e16 0x123638a84ad0ae6 0x19c4158809b0c51 0x64c10281cb08e2))) (q (q (w 0x1c5440786cd091a 0x2fc3d0409b8086 0x12363e1804288e3 0x8741738545003d) (w 0xc2c183844f0442 0x1c2c38684850916 0x1c54021828f0cde 0x203c246401f8d9a)) (q (w 0x1b8c04d870f003e 0xca413985730e12 0x1394455401f8d36 0x72c26280df0137) (w 0x37e02180e709ca 0x151c3df87951565 0x13ec33085888917 0xf0c16784b50996)))))))) (q (q (q (q (q (q (q (w 0xc1c35489450bda 0x122c389844f0616 0x157c2b9866f0e16 0x1b3402180e7101e) (w 0xb3e387870d08b2 0x64c1e1c80f0415 0xb3e02182cf0917 0x12360b885551385)) (q (w 0xca400f80df059d 0x9cc37187090d36 0x203c3f789b8803f 0x292433840df89ba) (w 0x137416981af145e 0x7d426e80df0692 0xb3e0da88a081bf 0x37c194c77d0e21))) (q (q (w 0x37e00f82730dc6 0x10a267c26111b9 0xf1c2a144ed8562 0x19c2278c5650ad2) (w 0x8ec55d44ed89da 0x13ee0b684eb0fba 0x133e02184cf09d9 0x181a276c8cd09b5)) (q (w 0x83c10b8511073e 0x113c4f784cb0616 0xb5c27d84cf0e26 0x116419486cd0e1a) (w 0xda426d44cf8e1e 0x2a6a26dc9ef0972 0xe8c28944fb8936 0x13a441e43a38932)))) (q (q (q (w 0x153c29585850b0e 0x10c27d867104c2 0xe7c28845458746 0x15162a284eb0aff) (w 0x4422c7c8530d99 0x232c0a285a3813e 0xb6433880db0b1e 0xe8c36681c109f6)) (q (w 0x16f615380428b4f 0x14c46581450225 0xb642d380db0b1e 0x163e1d186cd0382) (w 0x1dbc08b83db0ab5 0x16f433884eb00a6 0xbac32588cb028a 0x117416b88990b1e))) (q (q (w 0x85c30383a30a8a 0x1c3c021830b041e 0x37c19484cf0d9a 0x37e00f82730dc6) (w 0x76c32581e915e1 0x130c184804b05d6 0x1b34231845b101a 0x83c1a441db89ba)) (q (w 0x76e0fa84dd03b6 0x39e2a3892f01cd 0x7fc1b4817909d9 0x1c4c22789ef0972) (w 0xc2417482e701ce 0x15cc021866f0e16 0x5e636681c109ee 0x179c389844f09b5))))) (q (q (q (q (w 0xc1c173859b01ce 0x7040bc82130422 0x1c2c38681db0e1e 0x15cc02186cd0cde) (w 0x27a42fe40e789ee 0x39c24b84dd0f2e 0x13ac27d867082f3 0x83c10b89e10c0e)) (q (w 0x76e02182a90612 0x1dc41a289e90edd 0x228c23c867109d6 0xbac325852508ba) (w 0x125c154817903b6 0x10c36680e708ce 0x232c41540e78652 0x39c06f41798642))) (q (q (w 0x7e00f86e304e6 0x82a06fc5470a6d 0x113c25c40e7958e 0x1c2409a801e83b7) (w 0xb54355401f8dc6 0xb5e029811684e7 0x1ada1a2c8850dc9 0x16d412d4349910a)) (q (w 0xda654e86b684b7 0x1b1a1d1c40912f5 0xda61b4841b153a 0xf6e3ae841b0e49) (w 0x82c0ba8369088d 0x118e125829886d3 0x22e417044c382ea 0x136e0e387f2899f)))) (q (q (q (w 0x147a276c05f0039 0xc2c1a244fb875e 0xc2c37a4345841e 0x23a21a2c20f068a) (w 0x231414a452583a6 0x2ec2adc8950a8b 0x169e09085ff0b1f 0x722dac8850c11)) (q (w 0x16f61a2805f06d2 0x1f8c10581751539 0x16f43d7880f00be 0xd141b486968b7b) (w 0x16f437983f300be 0x80a1a2c5a70242 0x169e4c48369838e 0x34003800b1369))) (q (q (w 0x203c2d345bd94a6 0x13b22d3c12109da 0x176e51885d58f6e 0x169e2d385d5131d) (w 0x169a2eac3f31109 0xd161a282a70562 0x185c30a83f30b69 0x1ff21a2c121068a)) (q (w 0x38c39345a7844e 0x19742dac0bb023e 0x18fc39245dd8d8e 0xfcc4fd86428bcf) (w 0x164c2d080f48bd7 0x184041888501eb 0x47c324863d02fa 0x2ec44d8a9d052a)))))) (q (q (q (q (q (w 0xb342ee83f30bd6 0x196c2f386c482fb 0x16860f682e28b27 0x17761f987e5088d) (w 0x1bcc3ae88690cb5 0xd140a285e78bba 0x163c35c43458242 0x220c3db87ec8b1f)) (q (w 0x4842c782b1054e 0x193a2f5c3450c16 0x17f639a86e710d2 0x17f234cc8370e61) (w 0x4841a285eb028a 0xc4418a83ea868b 0x7ec105801c8bd7 0x96a350c20f02ea))) (q (q (w 0x7212dc1590106 0x133450646ad9522 0xc8c1f4476f8726 0x1e360e388588ee7) (w 0x22e210fc21f0615 0x1a424a47e38242 0x2ec18585ff0d6e 0x1a609080db023e)) (q (w 0xb8c08a81eb08e9 0x34c03481eb85c2 0x5141a282bb0586 0xbfe2cc82fe80d3) (w 0x4842ccc8bb0d8d 0xb0c06981ea8fdb 0xd1403487ed0576 0x34e15a834480d3)))) (q (q (q (w 0x89c104406980d2 0x2254434864283d7 0x1fbe44a86428fdb 0x1a409080db0fd9) (w 0x2b822ccc1210b32 0xb84257864305f6 0x16d22ccc59900d2 0x1664363865d0242)) (q (w 0x8ec128406980d2 0xd1415a806884a3 0x17c4d6869680d3 0x22e415d82c3131e) (w 0x51430186b10176 0x18fc37245998242 0x1ac42cc86470242 0x1a60698069068a))) (q (q (w 0x92c1a2c8890d71 0x16643f182e08b33 0x1a42ccc6b90176 0x16d605d8aa680d3) (w 0x34c034465d8242 0x34e02f861080d3 0x17da3f1c05f0c2d 0x2164548863f00be)) (q (w 0x29ac39247ed803a 0x29ac32d482b8242 0x1f9441581210c7e 0x1ebc223482b828e) (w 0x4843f2882b107b 0xab4415c2c1028e 0x16d435c484180d2 0x1a40a388410b6b))))) (q (q (q (q (w 0x1a603482ad0242 0xb82420c1450871 0x219621c8853820e 0xb8c257878d0cc9) (w 0xaec0348151020e 0x219403488410586 0x222441e478d80d2 0x92c03484150242)) (q (w 0x1e3603488650f1a 0x176c30a483d856a 0x10540908a6b04ba 0x20f41588069028a) (w 0x4842f345db8f1a 0x1a4432883d0bb6 0x10e60a384388bb7 0x1ae22edc0690bb6))) (q (q (w 0x176c2cc45e7856a 0x1edc3f5869e8b33 0x51430582b11106 0x9742fe86e70242) (w 0x21942ed81210b32 0x1a6034843900d2 0x15f221cc3f50c49 0x904289457d8836)) (q (w 0x18aa2ccc39f0946 0x73c4c045db910a 0x3d604280f48bfb 0x82a34fc22d14d1) (w 0x20f60c3878d835e 0x9d2420c00b14ed 0x3dc083890304ce 0x17c27d861290cb)))) (q (q (q (w 0x743ca85330a8e 0x223e161847490fb 0x1ca43ec24b10fa 0x11d40f7889991e6) (w 0x10442b841501ae 0x3ec2a382671156 0x24c432827502a2 0x10603482bb0242)) (q (w 0xb8c35682bb10f9 0x18c06e4275828a 0x10dc1b1811f0b86 0x1e540f685530b12) (w 0x1be4339871b003a 0x37635b80bb0c9a 0x196443ec4550a3d 0x3b403186510c7a))) (q (q (w 0x1b0a450c11f01c6 0x228405d83df0a3e 0x151c299801d01ba 0x7b42c4843706c6) (w 0xb8c23a87950aa6 0x17c30148a18496 0x9d643282749147 0x9d416180411141)) (q (w 0xaec1f783f10242 0x190a020c3ed00d2 0x225435b82759126 0x1a409080db10ca) (w 0x7b4448858890cb 0x224415d888e9123 0x2194034812105c6 0x18fc32740418082))))))) (q (q (q (q (q (q (w 0x1c6435c8aaf10cb 0x10600e81210082 0x16240f682c31081 0x223e42982df1206) (w 0x1054450c3df081d 0x3740f68589023e 0xb7c06d82c31082 0xfbc1f882bb05c2)) (q (w 0x3400580fa81bb 0x37606e85b4919b 0x224446ec8950d71 0xb7c15d82c31082) (w 0x223c06e82e101b6 0x10609080690082 0x73c27285b7098d 0x8ec275851081bb))) (q (q (w 0xad40204891873e 0x232c46383208083 0x23860a28aba918f 0xbec57148f7803a) (w 0x1ec249ac64b1263 0xefc1b2806104f2 0x111c19e840f0822 0x38c20e811f0892)) (q (w 0x19bc38586f7128b 0x192c3838709129b 0x284a4aac1210d6a 0xed41df836500c6) (w 0x111c19e840f0822 0x258e071841d0892 0x255413589658e26 0x7409088f70c96)))) (q (q (q (w 0x1c1c337870b0dee 0x24d247bc0410e12 0x238638b86e311c2 0x7249ac041003a) (w 0x192c38386b5129a 0x223e3848121111e 0x223a4a6c7bb0f41 0x10447b8935056a)) (q (w 0x223e44486b68083 0x514125888910b1 0x8ec120847491ef 0x12bc3d78274926b) (w 0x191c31f86b092ab 0x223c47b89549303 0x223e12580410242 0x23de3aa84dd0e9d))) (q (q (w 0x1842fc887d0c25 0x118419f805f00c6 0x10642c385330ac6 0xfcc223844b082a) (w 0x51400e86ad1532 0x173c1ca487d8242 0x158c19f83190efa 0x109421485870a66)) (q (w 0xc66223844b082a 0x1c941f986f90e36 0x193400e80670242 0x196c4b187588b9f) (w 0x2556381873d0d16 0x1cdc37e867f12c5 0x294a32ac74d0caa 0x19fe135898b0562))))) (q (q (q (q (w 0x148419b844f09a1 0x194432c83af0116 0x107420c84170c92 0x19fc32a84470896) (w 0x4842e7895507e6 0x9ac1258069003a 0x191c4b186f089a3 0x1ba433586e10dca)) (q (w 0x54400e812109a2 0x92c447826b10fa 0x10ea268c04100d2 0x1bcc30186ef07e6) (w 0x77426e875f0616 0x162416f87bb03da 0x74090814510a6 0x1926350830a8b9f))) (q (q (w 0x1adc3728655953a 0x1bf64a2865a8cff 0x1c0c39e868b0d8a 0x9fc17f4737803a) (w 0x2b8444482130422 0x19442b9830b0ace 0x9d41f9863f0c7a 0xb3439b827587e6)) (q (w 0x19fc4c0863d803a 0x1a402081210b9e 0x51435645cf89a2 0x1c6c18c801c8c7f) (w 0xa9c2de43198df2 0xc6432645bd8562 0xfcc31f815100ce 0x10409087250dca)))) (q (q (q (w 0xfcc2b3431980d2 0x161c2998a990c7f 0x740a288530ca3 0x111c450811e8d5b) (w 0x38c20e81210e6f 0x38c39b487d8cb6 0xf9a450c41d111f 0x2556223811f0812)) (q (w 0x292c2de80a507e6 0x26d629985669303 0x26044f4c3f30b0a 0xc64356812110fa) (w 0x1a402084d10b9e 0xac415388828083 0x1346557801c8633 0xc2c18382f50d55))) (q (q (w 0x173e08f80b505aa 0x1344356c64f0fb2 0x1ca433b86fb0dce 0x10600e81210082) (w 0x514268c9450c95 0x26061c585ba90fb 0x48435a887d1575 0x1c1c337870b0dee)) (q (w 0x21f600e80410e12 0x27b600e80411575 0x253606080bf1299 0x15340f4837d086d) (w 0x290406b858914be 0x9ac4a685bd1496 0x51432589630e26 0x1c1c470887d13da)))))) (q (q (q (q (q (w 0x1bdc385866f0e12 0x106090801d0082 0x35e0b881ed1209 0x131243eca3f05bd) (w 0x1b12470ca511082 0x206c223490591ce 0x16844c6481b8ace 0x2536170847504d6)) (q (w 0x1d544f6c3f31035 0x28360b6894c93f7 0x284e30b841b0c11 0x287e32b82fb0ead) (w 0x112450f820f1231 0x2466183877d0616 0xe8628883a1086d 0xb9642088cd05c9))) (q (q (w 0x109621484250b85 0x13ac52283d90741 0x166a1d0c23b125e 0x21a4393442985ea) (w 0x3bc39b4a2f8c9a 0x29be02f8a12947f 0x17c05d87670c01 0x74548801d10b2)) (q (w 0x48453bc01f10b3 0x25143224a998082 0x199c36586d30d9e 0x2ec43d4aa78d5e) (w 0x1fba555c6b70c9a 0x2aac51f80ef083a 0x1b423f7c01d154e 0x2aae35c87190f02)))) (q (q (q (w 0x5143f7c01f0fde 0x2a6602081211532 0x1cda556c7810e31 0x180a557c0ef083a) (w 0x2a3400e44ed89da 0x223c3224ab38082 0x48436789b7111f 0x1045598145003e)) (q (w 0x2a445098a3e9567 0xad454c4ac380be 0x20a451f8a2e9533 0x2b160908ac3028a) (w 0x2a4451f84150ca1 0x1c7c0e082d88ca3 0xbac070851109ba 0x83c326895b0e42))) (q (q (w 0x120c2b44ad38432 0x195c1f98ae39536 0x2b4c51f841d0cb6 0x514185820f0432) (w 0x4845598ac50ca2 0x2a64020801f003a 0x22fc0fc82d89533 0x193a0fcc0ef05da)) (q (w 0x17c30581450b9e 0x1bec368871901de 0x48454c87290cee 0x2a66020801f003a) (w 0x228c0a28aaf0c8d 0x7c00e81210dca 0x10454c86c90dce 0x1c1c05d86b68083))))) (q (q (w 0x4d42a2811e9147 0x181c2ff80bb1533 0x2abe15a801d00be 0xfcc442881b0c2d) (w 0x2a4402f86070c2a 0x2abe00e8aaf026a 0x2ace16f8a4b1081 0x35e55980d708e9)) (w 0x4d408f877b03fd 0x2b160bf82190ef7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,10847144907794660253719),(14,1425454),(15,12886425686),(16,9187577560622870315190),(32,105564794527897),(33,12483739734),(34,76473708765688922161709233),(42,76170148775871153234411665),(50,19948973277228446670471174),(52,1135009921240342615),(60,7674710322558048206881),(62,2535548808413768866215935795871778),(63,136904701657289),(67,990879889489027212),(68,1139543212648169648),(69,517963990832963654),(71,842269347921715334),(77,1139547611231772845),(91,1085489020795486384),(94,127558852468871),(98,12215058583),(99,134156727574675),(105,131951059927087),(107,8929291587603662274728),(110,1139539910891774108),(111,139104933011682),(114,414381199000559645),(115,810744151335379030),(122,1825622382324587710372599866408966),(126,12483526811),(127,98410317701146),(170,9150666051479267565734),(174,91819019944070),(175,94018043199622),(176,98416089710726),(177,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(185,9187564044322738634838),(188,1139547608614240413),(190,41874475128478059730231553970600796192),(193,5111781311226231937892171847663784),(194,1468229558448218118),(196,96768768680071),(199,127558852821161),(204,8560329705972183711912),(205,126455515504774),(206,1035927981128999046),(209,4464621025927824416800),(214,128104917229737),(221,129206173704365),(222,2170465435547780508135207559380998),(223,9187564032779745624237),(225,15637356660),(226,2028384577127457100133599765872650),(232,9187577559523492823249),(236,129205166907531),(237,517972787932512298),(238,1053937981860438154),(239,1053944578930204810),(242,9335174018562071527510),(245,96218878656657),(252,4612095881731566329888),(257,842273747444818090),(266,544997684566941737),(271,35736879628305),(294,132505379938449),(296,1121528812594897041),(299,14757656497436332810258),(300,18943527341843943880276972752645275665),(301,282270278373146871828672757766),(305,102816485163155),(307,139104933011676),(312,837769598330101906),(313,247607957531410640065261748242),(314,344395998425249340840020137418945823367200),(315,1089973376486105234),(316,14351864157160289263626),(359,127008761110697),(360,1085466478122246230),(361,16980476085),(362,1823994136123162642),(363,8117346603139205333137),(370,6899893029368377966748),(375,2028404386284037923464322595741730),(383,2515266397298923014271456770277404),(393,3911052058432072990726),(395,14351864159359312551942),(396,100616857919584),(404,1080911193931374624),(405,517972787932577842),(406,127008157278374),(407,114362766925959),(418,100062001291314),(420,6715177846115918069792),(421,1139543212648243404),(422,1117024664621293736),(424,1094503917571219657),(425,1049431082355728518),(429,1486246156249423882),(436,842273747444818093),(446,995408229403074696),(447,1067447680156934282),(459,16174973137),(464,1139543208486994065),(465,3431504273660417859611),(466,131955691233424),(475,139104396083376),(481,96218408034336),(491,133605831155925),(493,1135043453593067613),(494,134156727894067),(514,136903761952921),(529,123315045737123898500644930),(530,123314123386407213708361757),(532,1012665177679282903948303024157),(534,2028478672963555933725056765018140),(535,2515266406971510306941989988876316),(540,7084234324780115484736),(541,508960090112655377),(552,950361788171845811),(553,136355079839911),(554,2028466291749516060052333485178886),(556,15705358563),(557,16242229475),(558,16242262243),(561,98409981984790),(565,35738087587869),(568,6752197464743073595478),(570,98968060395688),(579,508966138433773641),(581,1040432130981109792),(582,1139547611030438069),(585,2434149150677748454006948261855266),(586,563003285842821152),(591,1121523315976298665),(595,12886081569),(599,12013199415),(600,37782879880570133077647386),(609,98417498316822),(615,102816282837014),(616,25921974398954098545563887037923475488),(617,563013732276863021),(619,14942159955973048975366),(620,517963990832963606),(621,623994626214584604382704558251),(623,132506923581645),(625,139104396075228),(627,50031738896426),(630,105564794388544),(631,139102986543277),(632,13724936103721805086772),(634,9298240006267967209642),(636,1094477524124123270),(637,522480784801194034),(638,139104932954293),(658,102816082534539),(667,1139547611298947298),(669,1139547609688015048),(672,20771621605574722358532351492748804162),(673,13724936101522781667380),(674,102808028405782),(684,1117027414004564148),(685,842220962765340694),(686,9298276039463032750258),(699,4612231016111686524976),(701,1139547611231772903),(702,563013731606028348),(703,132506990280849),(704,16980345013),(710,14351864145614343323654),(711,842273192319574048),(712,14499438098204019736582),(713,9150404801462079774752),(714,14315123789751604543522),(715,15089733908562725388294),(716,136905372278929),(717,15089887040847405711394),(718,73146875099735434166681735),(719,139096341848152),(720,130304678666394),(721,8117382631936224346265),(722,3187015),(723,102816082665617),(724,102816082608267),(725,515043509127709528072547041414),(727,14647165200672710262850),(728,68723839295536),(729,139104932995265),(730,819740900531560480),(731,111612980969628),(732,1035908187906162790),(733,2028448957264014187361744988487686),(734,842273747176202390),(735,14942313105852063088706),(736,12215058455),(737,15052993570294320398402),(738,1080944184179867760),(740,252561531298705554139634548742),(741,3187019),(742,810742502202245213),(743,2028456381881677010621397532385306),(745,1116972981198831736),(746,4612231007314721300512),(747,1053922586415644778),(748,409875398806208537),(749,5608373201693344792600),(750,9297861641218447564832),(752,17115838912022541379696567684838801414),(753,129205167055014),(754,4612231017211802509404),(755,136899466100790),(756,134156727894228),(757,5839020054),(759,2454431560583041301546289728946210),(760,1053937981860438171),(761,1094498966815785107),(765,6899604764352240640087),(766,1085496717980688557),(782,810742502202212376),(783,139104530170037),(798,344406965185120316068186342724581345206304),(799,66528238903383),(800,139104530301109),(804,4362395680),(808,626472618592317716332710060064),(810,47833118335008),(814,725165308356780087),(815,8892375600151817486536),(816,121502545084448),(818,819754099772031030),(820,837749804301860922),(822,864771402066083904),(824,98967590600790),(826,80273610948698),(828,80273610948704),(830,133605831188693),(831,864791190053773344),(832,133605831123122),(834,139104596926637),(836,123617277192009961460531234),(838,9187573055923462799573),(840,1135006073687965820),(841,102816082509963),(842,1058448728716075162),(844,440744437123748379979445403674),(846,11812593707),(847,100617059377297),(848,401447),(849,68723839246368),(850,117269494144196338226946082),(851,14942272563556993163270),(852,35738087759904),(853,122105197422654854925770786),(854,3164303515194947363683989369143328),(894,337586030365625531381055492082627267280928),(923,3579082731498988896282),(930,9150675058121249792105),(932,9298276032309361516649),(943,8855301942176215605295),(944,14832836817),(945,1117019159009239136),(946,1117024659184681049),(947,50031738748950),(948,9150422796067836272662),(949,12550815771),(950,102261024579611),(951,4612194984015662948369),(952,1121528814205984976),(953,109407313256470),(954,1121530463808970968),(955,14228791441),(956,463901001410535466),(957,56520861028094580783104022),(958,62126769430560),(959,1080949679992873053),(960,409875398806396960),(961,3579078225698862096439),(962,8855139778499468304443),(963,9664208929),(964,1094477525801844870),(965,138555110105300),(966,11745435814),(967,132502896615594),(968,132506923163821),(969,102266796662930),(970,139104596893867),(971,1139543212648366288),(972,1044962122311065775),(973,1139547611231568050),(974,1139543212648317130),(975,8929021365024385925136),(976,80273610948694),(977,707150362641645626),(978,1134987379708313724),(979,48384350666807),(980,1139531664957218976),(981,106114617548960),(982,1040432131183337622),(983,136351656386614),(984,14315123807345938333762),(985,106115422847129),(986,100617327861930),(987,102816619552941),(988,102816283844747),(989,12550815883),(990,1058448728581857446),(991,1139547611231699122),(992,1094504467595583658),(993,127005875372207),(994,1139547611231748312),(995,1121524407836917846),(996,132504104575136),(997,1044962120432017583),(998,127005875364010),(999,1035891143059628115),(1000,1089997560506671187),(1001,562985690770702365),(1002,810743601982406702),(1003,1053905541636317280),(1004,10469769243),(1005,102816149790859),(1006,9150670557827942449320),(1007,106115154436265),(1008,132506721984657),(1009,138548129792047),(1010,16912711773),(1011,1135039063399211180),(1012,136351657074840),(1013,35737282281489),(1014,6715398554937010610208),(1015,7084387493902395080736),(1016,1135037413930442924),(1017,9298244509318241452204),(1018,9298244509314483323049),(1019,864788446912544912),(1020,12550750259),(1021,12550840474),(1022,102816149790893),(1023,98967926177878),(1024,16616688732438838669006218255830958086),(1025,2028404384168011861222355525255174),(1026,66528238903321),(1027,1053944579131490442),(1028,9150422825756194070571),(1029,1049465722005487791),(1030,1139543212648317098),(1031,11878801440),(1032,129205167063215),(1033,837732759052410931),(1034,16980344949),(1035,1139544862318485724),(1036,9664462895),(1037,1139477232688496672),(1038,130303873360042),(1039,11745444009),(1040,517946946456313882),(1041,139096341979240),(1042,1139472834373484592),(1043,1085497268072218825),(1044,138548934877277),(1045,76169447898677743029330007),(1046,1085497266527543328),(1047,4612194984015730008111),(1048,563012083009683516),(1049,132506655146185),(1050,563012083009585200),(1051,73448811145479500027363354),(1052,100615380688935),(1053,136352328163480),(1054,12282355881),(1055,66528238821401),(1056,98967590625448),(1057,129204361674891),(1058,4169450606049607680039),(1059,9150454355355659141272),(1060,8965662612559271223334),(1061,1094477526070509718),(1062,127008760971399),(1063,132506722107561),(1064,1035875196986581031),(1065,995398333932773533),(1066,12027736551604970209352),(1067,136905573990569),(1068,6863008546219310637088),(1069,133603213631642),(1070,47830903504921),(1071,1094498968359362743),(1072,68727597850712),(1073,563003285842837578),(1074,5755816546595225657376),(1075,1099011915513651410),(1076,68723839074333),(1077,1085497268072095913),(1078,563012083009732682),(1079,1121528813870252208),(1080,50583642390587),(1081,30239925518363),(1082,132502963167313),(1083,8892267458776856535072),(1084,134702725243050),(1085,32437740740630),(1086,1053945129088696492),(1087,1099011914909311159),(1088,436899747295928345),(1089,98967590600800),(1090,563003285842886688),(1091,50029926785046),(1092,5838921778),(1093,66528037625944),(1094,517964540790104090),(1095,460560846300209164299276861472),(1096,139104395567249),(1097,436899197539844125),(1098,47832447057946),(1099,6494042136799083577430),(1100,53198086249403780589912096),(1101,563003285641101341),(1102,129207784521837),(1103,136904701657257),(1104,436899197472735261),(1105,12214550551),(1106,1121529913046130869),(1107,10133700634),(1108,13960298567),(1109,139104933011692),(1110,134697892724818),(1111,76171477315286115515269330),(1112,139102985855064),(1113,563013732679901244),(1114,47830500843537),(1115,563012083009781840),(1116,10402136086),(1117,85217990074400),(1118,1085496718383251629),(1119,562985691509030944),(1120,63225878470678),(1121,12550619187),(1122,12549775387),(1123,1139543211104600221),(1124,132502896590993),(1125,139103053611165),(1126,810742502202245275),(1127,563013732679901276),(1128,134702725243034),(1129,132504104468625),(1130,129205167055002),(1131,132506990485680),(1132,1094503917571219669),(1133,1094504467595583690),(1134,819707914578296858),(1135,127558852821063),(1136,1062978716756705448),(1137,58830449516621),(1138,14564352146),(1139,12012937238),(1140,102815746990219),(1141,8671010157221442347178),(1142,1035927981598785670),(1143,129205167038618),(1144,13282196222757367775281),(1145,114905475416096),(1146,8929061901822569136274),(1147,9335169524304802873450),(1148,132502896558225),(1149,119303521927200),(1150,1094477525197996179),(1151,139103993299117),(1152,68723839295520),(1153,139104932823221),(1154,1116992775159480342),(1155,1089973926376145066),(1156,842273746773524627),(1157,102816619602074),(1158,136905372827817),(1159,1139547611097555113),(1160,1044962122311000233),(1161,133603213615274),(1162,106114483224721),(1163,133603213394067),(1164,623993112179009972413598654496),(1165,1094503914618151085),(1166,274752016553828374),(1167,16980541533),(1168,139104530170069),(1169,1121529913046163637),(1170,30238516133913),(1171,121509726724252),(1172,1121529911972421813),(1173,6494033124652764766344),(1174,1040428282691272873),(1175,139104597450925),(1176,68725248630813),(1177,9335174030111306096793),(1178,1085466478256726161),(1179,9335174029561080512725),(1180,12550750355),(1181,7121262966551658831926),(1182,106114416058422),(1183,11745443879),(1184,139104597401773),(1185,1085496716772614289),(1186,2028481148238286020342419254673437),(1187,1393959929388077116453983849704481997908934722),(1188,1121529913046376658),(1189,96218676338727),(1190,76473708517959602950963354),(1191,130299711848496),(1192,130303940485293),(1193,9150670557827942441133),(1194,3579078226250094084118),(1195,8633913996643820191879),(1196,96217066455174),(1197,941301804506161199),(1198,4243237584543737667631),(1199,139104597213340),(1200,4280162589091381600311),(1201,2332724721747607905148502559424541),(1202,40211175353641944179279808537018236957),(1203,8929305058264664907793),(1204,1035927976296177703),(1205,1121528813870399654),(1206,562982392705753130),(1207,522480785875066930),(1208,136905372827849),(1209,1139547611231699156),(1210,1139547611231772898),(1211,810744151738220678),(1212,1089970077414260850),(1213,48384350765111),(1214,702630267789516861),(1215,106114953126063),(1216,153824247165813226898073070755602438897670),(1217,837768498281513018),(1218,684599923609698330),(1219,819738701507854362),(1220,810744701695393960),(1221,1139547061408850093),(1222,1139547061408858292),(1223,864790096045736000),(1224,58035339234529919429312576),(1225,824256600088977543),(1226,1135043461848514738),(1227,136352328212647),(1228,1040422783455133831),(1229,1094503917638443174),(1230,53330676514841),(1231,127008760971335),(1232,14832787602),(1233,9335169527057608974507),(1234,837765749569536138),(1235,9335169526511208620205),(1236,1139539913509134509),(1237,1139539913509036205),(1238,102816082665626),(1239,11812593833),(1240,1433769),(1241,12550840490),(1242,16442663000),(1243,837755298839748666),(1244,1139543212648366256),(1245,9297978721614351261750),(1246,1089973926375932050),(1247,8486321992267675230262),(1248,102816216883354),(1249,1139544862251368620),(1250,76473561182699992212930731),(1251,1139542659670909103),(1252,1058470170803527855),(1253,1058448728514551943),(1254,129205167055017),(1255,544997683828563985),(1256,127005405601927),(1257,96768768532615),(1258,139104060317896),(1259,130304678682797),(1260,1085496717980590253),(1261,544997684567400496),(1262,4464621031976145002543),(1263,134705611301043),(1264,1121528814205984944),(1265,8633918499143869104299),(1266,274752016553869334),(1267,139104597450987),(1268,1139540456217780311),(1269,1099011912291991708),(1270,1139477232688488480),(1271,486447590205251631),(1272,53330676416537),(1273,517972787932479526),(1274,106114617548970),(1275,10201538649),(1276,16644243545),(1277,76473708756611344968114208),(1278,132506721837229),(1279,1053925882802675799),(1280,1089954680358510679),(1281,129204428857517),(1282,129204428857483),(1283,508960090381090833),(1284,15637799081),(1285,9298280541963685331113),(1286,76473708517959602951004314),(1287,8892199938323725557814),(1288,7121262966551994310710),(1289,1134986277444886544),(1290,14564303000),(1291,563013731270271005),(1292,517972787999858726),(1293,436899197137412125),(1294,11812593703),(1295,9298239962829606625341),(1296,869295345074798638),(1297,74962293209700666021634215),(1298,1094498966211616915),(1299,4929100957977402469016370397888576),(1300,9150666051479267508390),(1301,134156727894237),(1302,7674638263316085186705),(1303,1134992874044661792),(1304,1116991675178483832),(1305,63228361768982),(1306,133047350132758),(1307,1135040155125456982),(1308,132503701938349),(1309,1085482419967197336),(1310,102816283861139),(1311,3579082731498989117472),(1312,9003105585496331755676),(1313,9298276039463032807607),(1314,139104395952301),(1315,522480785270988887),(1316,9335169527061702672557),(1317,130304678707373),(1318,106114617417881),(1319,76171477310752275358351477),(1320,124806650757288),(1321,842273747646120104),(1322,6641602578041531351174),(1323,9298249016208954138736),(1324,517963990832963609),(1325,66528239034471),(1326,1040456322452635815),(1327,133603213631658),(1328,153824247165813226898073070772647151149090),(1329,1040434330542137483),(1330,76473708779200820958544044),(1331,9298240006267967234218),(1332,100617126535337),(1333,544988887400505376),(1334,47832447107097),(1335,1134986277444886575),(1336,136904432869548),(1337,1053941280395296874),(1338,102816082665619),(1339,7084387493902394982432),(1340,1139543212715212976),(1341,10469466139),(1342,75264524642109965081100456),(1343,139104932954345),(1344,66498447125093785481150608),(1345,837755298705260571),(1346,102264782405655),(1347,9663946777),(1348,54408008319304680359378960),(1349,1035926881885814886),(1350,102264245534767),(1351,128652524994607),(1352,9664413743),(1353,11678122080),(1354,9150620988537844391975),(1355,133050571571247),(1356,842226460994756630),(1357,132506721845393),(1358,5838921766),(1359,1139544311555645621),(1360,1058448729051619463),(1361,94011465785382),(1362,508942496047685664),(1363,56221765929537958977069088),(1364,85768349949985),(1365,837769592692203552),(1366,432393396943249440),(1367,6899865994024838766657),(1368,106114617442449),(1369,1067455928105058472),(1370,1099011913835569335),(1371,100065758937114),(1372,9150666051479267508263),(1373,9664380975),(1374,11678122070),(1375,792729748933271626),(1376,112736502093620529255030818),(1377,76167639734911862927908896),(1378,463023730647602500172299755542),(1379,810745251450986582),(1380,127008761045127),(1381,1135040155125350486),(1382,6899789433930282745942),(1383,1058472918575931567),(1384,50031806079018),(1386,68725986828347),(1387,9187573052624927580329),(1388,990878240020267041),(1389,623997044324487282614945054891),(1390,563012083009732650),(1391,1085466478122491990),(1392,6510092348),(1393,1085464276951310424),(1395,563003285641543712),(1396,1121523315976601804),(1397,11745443889),(1398,1049465722005479594),(1401,133605830836370),(1402,11744452651),(1403,132504104591520),(1404,4612194972466428485649),(1405,869293695672983638),(1406,106114684526745),(1407,127005405601961),(1408,869290945887281238),(1410,106115019489304),(1412,4612194978517701885969),(1414,75264598474125004569256081),(1415,5771894817),(1417,106114617417873),(1419,1085484071919157417),(1421,62128178995217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a7207ac0f512f5 0x19243bd4ad382fe 0x2b9600e8219026a 0x8ec577c2bb14a1) (w 0x1c841cf8a7d10de 0x2b4c38e82c315ca 0x2b4e45186b7003a 0x2b962c4826701ad)) (q (w 0x260207ac0f5023d 0xfc439b844901d2 0x198c35d898187de 0x4d456284470d66) (w 0x146a578c06100c6 0x14cc1d7877b108a 0x16242c386c30996 0x106c56286c704ce))) (q (q (w 0x1dee10c8af1082a 0x112a422c1350e6d 0x170c562c3f10722 0x165c4228419082e) (w 0x2d409a8061023a 0x1acc33186bb0172 0x1dee3bd88458176 0x2bc606d88c30531)) (q (w 0x47a516c23b1459 0x2bc60bf813515e2 0x166451682bb0cc9 0x2bc4581c6c1073e) (w 0x2ec5814af18ef6 0x1df23bdc77b15e2 0x2c0e00e8af1826a 0x2bba583c1350ca9)))) (q (q (q (w 0xe7c2cc8a7d145a 0x2a6436086bd15df 0x74569877b1606 0x211457786c09533) (w 0x743bd80bb0d7a 0x21f23bdcad31532 0xaec338484584ca 0x1c441cf8599145a)) (q (w 0x1dee3bd801d15e2 0x2a6605d8135023d 0x2c1c35b88a10c85 0x104557877b026a) (w 0x1bdc09a894495a7 0x1c1c325866f0e16 0x1043bd8ad30d6a 0x3d23bdcaaf003a))) (q (q (w 0x19cc37c872507e6 0x2ec08182cd026a 0x36c48282e081eb 0xfcc05d8135023e) (w 0x47c1d18446920b 0x18407a89050176 0x3d609a801d00c6 0x11542cb80b507cd)) (q (w 0x14cc2b1833f0b86 0x105420c84170b0e 0x1b1c1d1c4470896 0x740318061110a) (w 0x1acc33186bb026a 0x3d43d786c50d6e 0x9e414b40f58ef6 0xc2c17b81fb0d4a))))) (q (q (q (q (w 0x24160308135060e 0x192609a8649052d 0x1124569c3650821 0x9e43d88aef8832) (w 0xff41fc8649023a 0x19bc3838061026a 0x1c5c40d86f70e16 0x1c2c37b8135120a)) (q (w 0x3d435a87150cde 0x19fa07ac77b003a 0x1bf213cc1350c7a 0x5f4381873d0d16) (w 0x4d400e867f04f2 0x1b1413a817c84f3 0x4d400e867f04f2 0x134435a417d859a))) (q (q (w 0x1bdc385866f0e0e 0x743bd80f502fa 0x106c39b40f5826a 0x9d652982e082fb) (w 0x266213cc2b501e9 0x134601680c1032e 0x116231ec0f91599 0xa9c26880071236)) (q (w 0x9ac57981630562 0x1e92324c0f701f2 0x5f606d87a302fa 0xe7c4ad84950ead) (w 0x1df410780770712 0x4d40be802d0616 0xe24029807082fb 0xb406084490b7a)))) (q (q (q (w 0x1c1c38b863d0836 0x3e4166813502fa 0x1df44fd417d81ee 0x26345598a531492) (w 0x19fe09a82b1054e 0x16f40b88a490651 0x5f433f863d0182 0x5820bec1350c92)) (q (w 0xca617182e1039a 0x1926527863f1461 0xb4015838300ed 0x19fc19486488cff) (w 0xb84134829b053a 0x4d4158830b041e 0xc2a194c85b1216 0xfe41b685bf0d56))) (q (q (w 0x11242bc82f707fa 0x28dc20d857d088e 0x19bc38387150e2e 0x216c19486f70e16) (w 0x2532194c17d026a 0x5f448583290562 0x1407d417d803a 0x259432543298006)) (q (w 0x1cdc37b870b0cde 0xdb64148135145e 0xe1a33fc04714bd 0x1e2c18f836111e6) (w 0x66c55a845708ee 0x3ec05f8909012a 0x20a41b68a430cfe 0xca406d8135003a)))))) (q (q (q (q (q (w 0xe641b88a5c86db 0x25421b819b10be 0x3ec2c480bf1212 0x29043dd8a4b0a9a) (w 0xa9c466832904d6 0x1df43bf419b8562 0x7c403a83890892 0xe840cd898d008a)) (q (w 0xac415388cd01ba 0x5f409a801d06da 0x10455780f504f2 0x19c42ee8a308337) (w 0xdb42d0891886db 0x7441482b1054e 0x3d413c817d026a 0xdb60cd8041155e))) (q (q (w 0x2834172c47505c9 0x66c1b682b1054e 0x2abc020827902fa 0x240c57240f581ea) (w 0x1c0068a8882fb 0x9e614484748337 0x4021b6c39f1459 0x21621d0c00d0016)) (q (w 0x22143634477826a 0xe2433081168b43 0x14c09a880f00ea 0x4d4407806f01aa) (w 0x203c03a45dd80a6 0x11dc2ee83a08cff 0x10400f82c30576 0x1340b445dd81ea)))) (q (q (q (w 0x44c050843506e2 0x1d401681e9021a 0x432026c05300e2 0x136029804d013a) (w 0xc82086c661021d 0xe741cc810d0142 0x14c09a804d0712 0x43607786ae809b)) (q (w 0x215c3488ad51305 0x154088840307b2 0x2c0fc867480ab 0x4d43488983000e) (w 0x152087c01d0586 0x11dc026810f013a 0xaec07a801f0082 0x4d433f404d8bba))) (q (q (w 0xe741cc817880ab 0x4d453b805300aa 0x15416183a080ab 0xc403840558576) (w 0x232c1ce88cb013b 0x2b82087c0530226 0x260c33280bb13ca 0x15408782bb0586)) (q (w 0x13409a801f14ee 0x13615a80f50082 0x1fba02ac43309dd 0xad407a804d026a) (w 0x1b3c2ea86dc809b 0x5e609a810f8dbe 0x4d436381f90d6d 0x1c6c339880083f3))))) (q (q (q (q (w 0x7ec07788730bd6 0x4d408f806300c2 0xdc610982110176 0x740bc81f90616) (w 0x1aba0bcc01f026a 0x4d418541f9960e 0xe8a1b8c3710733 0x47c05c83a180c2)) (q (w 0x1ebc36286b701de 0xdc435d86630d66 0x7c09a801d03f2 0x17441ca417982f2) (w 0x106c51f41f98b5e 0xe56392875d06e3 0x4d41d1c9010e4d 0x22145718756886b))) (q (q (w 0xe641078219086a 0x43c561839507e6 0x18c1d04435826a 0x11de09a89548743) (w 0x13ac4c1827b04e5 0x18041cf82b10a22 0x83c10c82170db2 0xfcc23b80b50732)) (q (w 0x1b2c36986cf0dba 0x85e00e84350cce 0xb6405a82e704e5 0x20240778135023e) (w 0x1d541cf851111ee 0x1c941cc820f0432 0x1944381873d0d16 0x27b409a801d086a)))) (q (q (q (w 0x4d400e8435042e 0x3d40268179003e 0x3d604182d4809b 0x5e60ff883905b5) (w 0xad4026858f0e11 0x1a10bc04d0e66 0xe2415d807703d2 0x120c24b872f0a0a)) (q (w 0xb419882c308fe 0x5fc07b815f0e56 0xb8416f87bb02ea 0x2ec14a824b052e) (w 0x1e1c181864f0bce 0x740208217024e 0x9ce02687330e12 0x220c10c836d0e5d))) (q (q (w 0x7415d82c3060a 0x49c32787870e66 0x13410b82730082 0x13432a86b8842f) (w 0xe660268a9284e7 0x76433c82691479 0xac41b6888283b3 0x1df421ac72f054e)) (q (w 0xe64356801d08ef 0x1ca400e804104e6 0x13438486fb0cee 0x14040f382fe84e7) (w 0x130443e41e78aee 0x1cbc1cf836d070e 0x120423f848303ce 0xb7c07b86790662))))))) (q (q (q (q (q (q (w 0xc0c13e87bb05c2 0x1e1c16686770e52 0x79e12581270c9e 0x1cac0f381fb0609) (w 0x2a740ba817f02ee 0x1ae405d801d052a 0x9cc10b80410e12 0x161439a41e7809a)) (q (w 0x15942bb84cb0a66 0x157c395876313b6 0x3e407b86788733 0x46c4cf83ea89df) (w 0x11740ff83af02ea 0xb8c13581b90e62 0x13440ec84ef05c2 0xac444141d98e32))) (q (q (w 0x2a6c01884a88a0b 0xac4029823b00f2 0x1cbc1cf82a70a0a 0x157c18181d90732) (w 0x9cc093864f0f0e 0x1c2410b801d03ce 0x8641824079809a 0x10403c8435003a)) (q (w 0x9cc093864f0f0e 0x200203cc1e7009a 0xbbc0bb82d905d2 0xa5454e806300c2) (w 0x1ca400e86b90176 0x3bc38486fb0cee 0x13403c86d10e32 0x17c23b860a82ef)))) (q (q (q (w 0x5dc026801d0082 0x79e10c85b083b3 0x1cbc1cf89430631 0xb640e0872d03ce) (w 0x1c64077801d05da 0x1d8c41189dc83cf 0x275210bc7330e56 0x9ce1c4839d129e)) (q (w 0x34433c804f00e1 0x7040bc80c1017e 0x15641aa88da81a3 0x139420a858510e2) (w 0xa9c10b888311fe 0x9cc068872d0562 0x1e1c38c80ef0432 0x34418182d882f3))) (q (q (w 0xa3447040d18382 0x22426e82410b0a 0xe7c068872d1286 0x1cd415a81790e5e) (w 0x5dc0ec878703ce 0x1c64077801d0082 0x10602680790da2 0x10432781270b9d)) (q (w 0x1bec33b8729003a 0x1b4438c80ef0e12 0x63a020c04d00f2 0x113429b404d836a) (w 0x151c45584cb096a 0x4ec0a185f680f3 0x105421f88b081a3 0x15a443a84448277))))) (q (q (q (q (w 0x4ee1f9881b0276 0x17120bbc26505c1 0x5e60058007001a 0x63e12983af0a41) (w 0x7663a8841b0e3d 0x149c29480970f25 0x149c2288528812f 0x3ce07984d683cf)) (q (w 0x85e16f85230b09 0x12e425981b90996 0x3ca120c44d08ba 0x2a7437140f181e2) (w 0x17cc57940f382fe 0x1bac079869684e7 0xbbe1f983e681e7 0x85e26084bb042d))) (q (q (w 0x3ce02080f30d61 0xfac1f882550b91 0xc0e1d784d9052a 0x14a218cc59914f9) (w 0x13342bc853311ce 0x1bd420d83190dde 0x180c18186f101be 0x19ac02f806300c2)) (q (w 0x2ec34b84670dc2 0x1bb437286b10dc6 0x37e02080f30dce 0x1bc424084c30a61) (w 0xf9c26c8323074e 0x37c37983f30f4e 0x1b8c05d80f30dce 0x37e02086e50d62)))) (q (q (q (w 0xe7c3ba89330a19 0x70403c4319892e 0xe664c0844680f3 0x11540be83351195) (w 0x464323840f0586 0x9041ab83990252 0x1bbc03c86c9123e 0x19ac37485470632)) (q (w 0x1bb437286e30dc2 0x180c030806308ba 0xaec4c7407980be 0x5f658685990476) (w 0x6e40fe846305bd 0x20bc26686c9096a 0x1e437a817d0dde 0x1b8c05d805f0c06))) (q (q (w 0x117422686ed0d62 0xcec2b440798dce 0x1842c885c7030a 0x1e9c1f383b100c6) (w 0x1e437983f302fb 0x1b8c37280bb01be 0x1a5c37386e10cd6 0x3cc23380410d62)) (q (w 0x37e0ba899e80f3 0x1ac4370866b0605 0x90637286e308ce 0xc842bc835d1139) (w 0x1fc29985490836 0x15ec22b80210dea 0x90637282410de2 0xc0e37284d90dc5)))))) (q (q (q (q (q (w 0x5f61f980bb02f9 0x1b8433582410de6 0x1b8c05d86e508ce 0x1a5c03080630d62) (w 0x3cc02086e700f2 0x3ce1d585ba80f3 0x9ac36481c109cd 0x17841f442418496)) (q (w 0x12242b4431987ce 0x111c2cb84170b86 0x18418c811b016a 0x2b4a08dc3f300c6) (w 0x106422384450232 0xad437983f30236 0x1a5c370866b0dd2 0x1e437586e30dca))) (q (q (w 0x191a08cc0410dce 0x4a44b1411b8252 0xcd609488868633 0x11ea1ccc2b500f1) (w 0x15a429484830536 0x22a1cec5670a66 0xec6378845d11be 0x10d607683590825)) (q (w 0x2d421a833b0b91 0xe9c1f383e50172 0x120c1d882410a56 0xfcc2b385690a66) (w 0x19ac37686e30dca 0x1e434b86e70dc2 0xe64379811908ce 0x262c4c742418082)))) (q (q (q (w 0x19b21d8c2b1054e 0x218437a445181f2 0x1b8c1f986f10762 0xe6437980790482) (w 0xe721d8c0410dce 0xec422b86e307e6 0x4641cc86f30482 0x10602086e700f2)) (q (w 0x286203cc1e91081 0x35c4c6411982fe 0x2a5454e86c481af 0x4a44a242418c7e) (w 0xaf411c8a308733 0xe7615b8147061e 0x17da1d8c5330c7d 0x362231c1290266))) (q (q (w 0x11d443e4477804a 0x2bca244c23f0472 0x11d44ca44a988ea 0x222433844b394a2) (w 0x21f415e893d0496 0x8e415b88828973 0x102261c30f047e 0x8dc44144d7856e)) (q (w 0x139e410869889cb 0x193a282c14b11a5 0x9e42c24527824a 0xe64390427989ba) (w 0x1a0c39c86ff0cae 0x13ac1db45318d82 0xadc09d8a310a6f 0x5f4391413b8b66))))) (q (q (q (q (w 0x94c188817f03ce 0x1e9c0ff853302b2 0x2ec0e08567052a 0x260c5398a5107e6) (w 0x16cc15b839d141e 0x194a1cec239041e 0x26dc54b841d12ba 0x11745488199151e)) (q (w 0x161c26585090a9e 0x111c20a85cd0b12 0x10c00e859307e6 0x90c11c839d08c6) (w 0x16cc021801d0276 0x52c40c413b8082 0x10400e813b0986 0xfcc4308a968277))) (q (q (w 0x8e451886910966 0x51c18782c10486 0xfcc1ca439d856e 0xb04090810f088e) (w 0x2a9a1cac043061e 0x90c2bbc4631586 0xe743f2858f872a 0x1f24441439d8086)) (q (w 0xb622ccc2b7028e 0x3bc2cc864f05e6 0x1b4438c87350382 0x7409d839d0e5a) (w 0xec4518413b8082 0x4cc51f439d9386 0x18fc36e87250c2a 0x1ea42c284150a66)))) (q (q (q (w 0xb041ce81ef046e 0x10c15b8147061e 0x4844f685928763 0x18222d7c30f0582) (w 0x181430685f90732 0x11241c985f70bfe 0x1ea423184150b63 0xadc186839d046e)) (q (w 0x7429885af0582 0x1041d8839d8082 0x20621d8c13b0086 0x220c18785cd846e) (w 0x182a2e7c2b7028e 0x49418782b709ca 0x193c3c084e58242 0x1ae436887190b9e))) (q (q (w 0x10c020801d0762 0x12ce25986488763 0x185426689db02f9 0x17fc30285f90c12) (w 0x17c30b86110c1e 0xb0410784b3046e 0x5f615b8147061e 0xb0415b82370965)) (q (w 0x5f43f283950aee 0xb042ae417d8086 0x92c129873109ae 0x70456e807d089a) (w 0x1ae4368872f0e6a 0x1ca433b86fb0e5a 0x7409d83b102fa 0xadc470407d8082)))))))) (q (q (q (q (q (q (q (w 0xf641cb80890472 0x4ee26e85890b0a 0xc3c16082390965 0x10c15b81470b32) (w 0x5f6020807d0276 0x743f2858f0085 0x5f4020807d0276 0x1c6407f84e68383)) (q (w 0x193c17986b90e6a 0x3fe36887350fb2 0x4ec0be87e50382 0x1d0a09dc07d0082) (w 0x28a41d3852f0e8a 0x5fc2b4897b0a66 0x18fc460824b02ea 0x2ec14a8a9d07e6))) (q (q (w 0x19944c18a511462 0x15643e0824082fb 0x7a40f785850a66 0x21c20bec30f02fa) (w 0x6ec3d48355082a 0x5f436887191106 0xb040bec30f0086 0x10400e82b7028e)) (q (w 0x10a0e0c13b00fa 0xb040be830d0b5e 0x4ec0e0801d056e 0x4842da804100fa) (w 0xadc021801d02fa 0x10403e81c10582 0x29bc438413b8276 0x1804099810e82fb)))) (q (q (q (w 0x43c0be8a90821f 0x12cc11b81bb06aa 0x43c2e68882821f 0xc3c160810f8086) (w 0x10400e82b7028e 0x43a0bec13b00fa 0x1f941ca82c1056e 0x4ec0be87e501fe)) (q (w 0x1f6020801d00fa 0x3fe0a387c90f65 0x16bc223824308c5 0x164c2c383f3082a) (w 0x1224231887d0512 0x16cc2d782430472 0x36c39b410f81fe 0x118c20a82e11522))) (q (q (w 0x141427180dd04f2 0x1f407f801d021e 0xe64383410f8082 0x4ee33786f70e16) (w 0x43c0bec64b0d6a 0x10403e80ff003a 0x1ae432e84c2821f 0x1f407f810f0e12)) (q (w 0x4cc30a40ff8082 0x43e31f8a910e6e 0x1c443038133140d 0x105406d8533021e) (w 0x8dc3d482e30b0a 0x2bf43d981e903de 0x5f2087c1470582 0x1f400e810f073a))))) (q (q (q (q (w 0x270a07fc0ff0082 0x26a2087c1710a9e 0x35c3d981bb042e 0x35e15b82c115fa) (w 0x35e06b80dd0f65 0x7060f487f90529 0x85e15b8afd1106 0x1f6432784e5023d)) (q (w 0x1ae438480bb042e 0x1f402080d701fe 0x51c3e484b881af 0x3fe03e8041056e) (w 0xc3c50784af10f9 0x35c41582b70f92 0x740be804100fa 0x4cc1a440ff81fe))) (q (q (w 0x222436387af0bfe 0x181c0998b08842f 0x85c38b87070e22 0x8dc16f824b042f) (w 0xb0457e84b903d2 0x35c020807d056e 0x1a455d424181fe 0x24f2144c14b04f3)) (q (w 0x16c21a4c87d095e 0xc3c1a4823708c6 0x9043f2882b0a62 0x10406b801d00fa) (w 0x74120817d01fe 0x14cc1ee8a4e81ff 0x28c4528863f052a 0x1f24338817d8176)))) (q (q (q (w 0x51c1608afd141e 0x1f241724241856e 0x35c00e8279056e 0x9e6020807d0a0a) (w 0x192a1a4c4630fd9 0x111c3d783490276 0x118c06b87e5003a 0x35c12082788277)) (q (w 0x5f450842418082 0x73c3fc417d846e 0x3fc0be8247042e 0xadc03e82c115fa) (w 0x5f602080d70482 0x6ec06d83550821 0x1c1c338841b11de 0xadc57e817d0e2e))) (q (q (w 0x35c07f807d0082 0xc3c11b82e481ff 0xa2416082b70276 0x1f407f801d01ae) (w 0x70418740ff8082 0x2ec03482b71106 0x35c07f86b90e12 0x164a034c04100fa)) (q (w 0xaf4034407d87e6 0x28fc44740698082 0x104156806881af 0x4d409786248083) (w 0x18ac3b3862280d3 0xfd4056895481ff 0x189403486e30277 0x5f60fa80410dca)))))) (q (q (q (q (q (w 0x6ee0068a510951 0x3400580070ce9 0x8dc11e82a50383 0x4ec5488149061e) (w 0x90640d8714842f 0x7d402089f9042e 0x18ac1d08638842f 0x18bc30d86290c4e)) (q (w 0x10415789f9042e 0x8dc30e421783ea 0x8de099812f0bea 0x48418781af054a) (w 0x7d40208217048f 0x193443d86ce842f 0x35a07fc0ff0276 0x2b430c862b083a))) (q (q (w 0x224c38340d781fe 0x35e4fc80d70c96 0x18e207fc8b91299 0x2b412042799036) (w 0xa9415580ff04f2 0x10415789f901ae 0x186206bc21703ea 0x35c07fc12f0252)) (q (w 0x5f40fa8041042e 0x5f60a4891481af 0x294c10bc84105bd 0x18ec200875c8483) (w 0x7040be860884f3 0x8dc187428980be 0x18ec1fa8716846f 0x111c14487e48693)))) (q (q (q (w 0xa260fa804113f2 0x106c31d813b0e2d 0xabc4fc84470512 0xaac0fa8041054a) (w 0x91e0fa8041048e 0xa26099812f0be9 0x1a4312813b0dc9 0x7d402080d7048e)) (q (w 0x35e06b82470dc6 0x1c9a123c1711491 0x35a1cac6df01de 0x11644ca43998602) (w 0xe864fc8ae6873b 0xec63ab88610ea5 0xe2c1c883fb0b85 0xec61d8875487bb))) (q (q (w 0x1226005800714a9 0x1b3a254c6851385 0xadc0cd44af936e 0x1d9c32644b38266) (w 0x73447444b990f6 0x135e0d8847a8987 0xfd438844e5831a 0x27fc38744e78c6a)) (q (w 0x188c1fa86cc8a0b 0x18641fa864a8a5f 0x15661fa862a8a63 0x1bc03a834f0069) (w 0x6de0db835280df 0x1d7a1a7c1f106fd 0x16cc123435383ea 0x15de0b88a0c86ff))))) (q (q (q (q (w 0x712230c4610925 0x564400415782ae 0x182420e85f6838b 0x163e0f688408927) (w 0x7722c9c475042d 0x1334396459983d2 0x15a443087488b5f 0xc3c0f482408b63)) (q (w 0x1ef2120c2a514be 0x9a40b045b5830e 0x1b341f986d08b9b 0x600082568b9f) (w 0x95e2b485b10e89 0x1f722d8c0e110b9 0x254451141838306 0x118c293860a8ba3))) (q (q (w 0x95e12b83b08a4f 0xec639a83f30e2d 0x17563f981ad0305 0x55a2eec1230c9d) (w 0xe4c509403f807e 0x294423a852882af 0xf8423645e19282 0x1c441f9872e87c3)) (q (w 0x173c36e446d8eaa 0x17ce20e87248bcf 0x28622f7c5390bdd 0xaac120460582ea) (w 0x116152830f008a 0x2102120c08d011d 0x13c0a74609838e 0x180a324c07700e6)))) (q (q (q (w 0xe24454413f827e 0xb8c0e682748c9b 0x191c07b8450839b 0x9a40af42758252) (w 0x1892134c2e305c2 0x2b04278413f827e 0x46e09a811a88a3 0x19b2278c1350dd5)) (q (w 0x4d413a4651826a 0x456143811484eb 0x56e0ac815b0a41 0x29a2143c3af0655) (w 0x1a4c134432b845e 0x54e0a98a808cbb 0x17d2049c0931449 0x15f233fc1430282))) (q (q (w 0x4d44c7468585da 0x191c09c86028d27 0xecc07940d181a2 0x4e60cb884c81e7) (w 0x82c10681af0c11 0x7760ee89b28767 0x20c234cc20f1439 0x1c3c388871705f6)) (q (w 0xf6429646ad8c96 0x74c476452d879e 0x36414580a28d9b 0x4c409385f68147) (w 0x1bf607786e48dd3 0x18b239bc0ef081d 0x1bb2144c289150e 0x1d463968749826a))))))) (q (q (q (q (q (q (w 0x18923afc1350dc9 0x18623bdc6470246 0x152c3ba4619825a 0x18b409e860a8f0f) (w 0x1d7c38c413d8cfe 0x1e2e15c88828cff 0x1cba093c1270c31 0xaf452845af8b5e)) (q (w 0x18660a382b70f56 0x1e4e08d8aa90dcd 0x249a3d1c4dd11ad 0x4fc37347a58636) (w 0x2ac4144413d827a 0x1e14377413f8242 0x49e093877a8f0b 0x11d23bdc0e31249))) (q (q (w 0x13e23ddc265038e 0x1eec17044f98a4a 0x13e40c487bb85c6 0x11c07b815e8f7b) (w 0x1b423ecca5f10b6 0x25da3f6c6c9026a 0x9d427747ef800e 0x3dc0af82de84eb)) (q (w 0x13e629284f90f12 0x2a2d7c5af0e69 0x51c16444c38986 0x20060e9815e8ff3) (w 0x1b02404c20f1545 0xc2a40cc74302fe 0x4d4399482195d6 0x20ae09a86b89047)))) (q (q (q (w 0x20be11987fd0f65 0x99441cc22b08e9 0x21360ea82df0412 0xa5a42cc2090081) (w 0x2622439c30b1296 0x2a0a43dc2bf0572 0x241a447c11f0ece 0xae430448938572)) (q (w 0x1322304c2bf1126 0x53a449c1d50b6e 0x140a039c07300a6 0xdbe1c5844906de) (w 0x227600180090185 0xf061e080850b75 0xf2e1e5807b0b75 0x23362118689060d))) (q (q (w 0x1dd2039c07300ed 0x10ac50b48d38aa6 0x1dc40f7886e91af 0x33403d811e91b7) (w 0x1d84038407b814e 0x426085810901b2 0x25e2470c3f30889 0x5f4474c2bd056e)) (q (w 0x4cc09486130cb2 0x18da479c1350de2 0x1c2479c8f3025e 0x1ac08b410b8216) (w 0x45e153897880d7 0x1d6247bc8850e45 0x1cc450083f30576 0xc1c0d08688920b))))) (q (q (q (q (w 0xa341d941a18616 0x242e0c984809213 0xfaa06bc0d70dcd 0x213a06fc29901be) (w 0xebc209484f8946 0x24663c887ee8827 0x249e16182bb1081 0x1b62499c9b3120d)) (q (w 0x94c14c494384a6 0x252e3508296928b 0x1f1444f890f08b9 0x13a4574489f8946) (w 0xe5c46d877114a2 0x1dd4469889f0aaa 0x83c328830a8ee3 0x2c0038883131e))) (q (q (w 0x13ac4278555001a 0x234e289850d0ae2 0x7dc18586511105 0x81c3ea846f096a) (w 0x5743df8979089e 0x11d4539898f1516 0x2944006800b000e 0x13ac26e85090b1e)) (q (w 0x234c25184830996 0x26f20fbc8d314fe 0x21f2103c0050652 0x14b4103819d0416) (w 0x1374284895f08b2 0x128448184fd1196 0xa140b888d30946 0x81e0fb85550552)))) (q (q (q (w 0x29ec0b586490c01 0x3f408f809900be 0x232c1e7801d024e 0x240c10585c1018a) (w 0xaec251819d036e 0x7dc154828b050a 0x128427483210a12 0x2a3204cc20711a6)) (q (w 0x16408f807514f6 0x232c00e814f024e 0x128448182090b82 0x77c15482bb11a6) (w 0xc0fb8171040e 0x13a426e85090132 0x1dc446981f705a6 0x154c0e889d480b3))) (q (q (w 0x1b3a04cc39b072e 0x16207ec4b9111e 0x13744ea40598132 0x6de096830a8133) (w 0x8320e8c6a108dd 0x108441b41f78396 0x7ae0e581ea840f 0x2172145c97f0415)) (q (w 0x12e63b5839b825a 0x24b423988bd0ce1 0x8160ea8adf040a 0x98a296c02d00ed) (w 0x1c222a9c7a10c7a 0x180615b8629025e 0x1804338823d061d 0x1b8a300c121122a)))))) (q (q (q (q (q (w 0x2af2300c601161e 0x181c09886e31602 0x49432541318c02 0x49630086070262) (w 0x181c092812b0c51 0xa3416341258c02 0x169c020412b8ade 0x10456381888263)) (q (w 0x18060b780430c7a 0x144a324c3ed0895 0x198408847718936 0x4940d780770712) (w 0x18040178709028a 0x44405087768223 0x4440d780768223 0x10a088c02f028a))) (q (q (w 0x19c409288b90ff6 0x29408880430b4e 0x14ac51b85668c03 0x4242c3871511ca) (w 0x1fec09582850576 0x1401680d907da 0x19c404f86010aa6 0x51455885250b4e)) (q (w 0x42602080430222 0x132c26688ab0e2d 0x4ae092830a8223 0xa2a2a9c1c713e9) (w 0x1c1a300c6710316 0x6e425a4335866a 0x444226826505be 0x10c49184570e1e)))) (q (q (q (w 0x12d40dc892c8223 0x19862668309041e 0x1c5c3dfc5471385 0x20de092877c8fab) (w 0xbe4436803f0969 0x67c266866105ee 0x1c3c22687d5003a 0x20dc00e8ad7093e)) (q (w 0x13dc16681250e16 0xafc02186e302da 0x1c1c3bd8628807f 0x5f448a864b0296) (w 0x20d438483930c0e 0x17040fd829685ef 0x1a6c35a82f70582 0x18a449286b483f7))) (q (q (w 0xb0408380db0c96 0x12a43ca830f05c6 0x7ec38b854704ce 0x19c427b80430e1e) (w 0x6620fdc111007e 0x7ec22b80210ada 0x20dc37141fb807e 0x20d20fdc69b03f6)) (q (w 0x22ac38787171636 0x89c0f786070f82 0x7ec0e38209041e 0x10c088803f0ce2) (w 0x22142b088ce807f 0x140409287070836 0x4463878709099a 0x7432589d109f1))))) (q (q (q (q (w 0x494371821910d2 0x27e20fdc20f0086 0x10ec00e864b1602 0x1c24092821b15f2) (w 0x27e444d864a8437 0x86c303814b0292 0xfc09281fb061e 0x1c540888709041e)) (q (w 0x1802088c717007e 0x7ee0218553021e 0x52438483350c95 0x1a6c02085c11576) (w 0x7ee27b811103f6 0x19c448a87ab1579 0xc3c25481af051a 0x7ee27b811103f6))) (q (q (w 0x71c0848aff05c9 0x88c4108607021e 0x494020830b041e 0x1b8c27b81110086) (w 0x27e40d1411183f6 0x1b8c38a81250e12 0x446088803f03f6 0x26a454f804d0ce1)) (q (w 0x2541dd404d88ae 0x86e132827283f7 0x1c5c38480410741 0x1a6a026c125009a) (w 0x132139c1250efa 0xfe0218111007e 0x1360c584d71259 0x7543e089d70ce2)))) (q (q (q (w 0x44422b821b007e 0x2084371403f8086 0x10c09281d5109a 0xbde09586e28223) (w 0x233422389470891 0x1c2c2af8709090e 0x145409286f70cde 0xbe637184cd033e)) (q (w 0x21a416e87bd0c95 0x1b8c17c855d1042 0xbe638b8043024a 0x256219ac1ab0515) (w 0x9be13787db0312 0x15721d0c1af0086 0x1c3417c83a1057e 0x5b4088870f035e))) (q (q (w 0xbe601f80430436 0x270a1d0c16d0f7d 0x1c5424285650a66 0x5b408882f90742) (w 0x44601f870d09ee 0x1b8c0e381251041 0x86c08886710aa6 0x2c2438441118086)) (q (w 0x277c38389410e2e 0x49411382df0c0e 0xbe6021845903aa 0xe8602181d51225) (w 0x178a17cc2f90ce1 0x11641d082f90352 0x824021803f0222 0x10c088845903aa))))))))) (q (q (q (q (q (q (q (q (w 0xf74224403f807e 0xbe60a589148223 0x36c3fd43a18f66 0x8f433883dd823e) (w 0x1704092830f122a 0x10c13986e30742 0x524443864a847b 0x10c1d085c1047a)) (q (w 0x2aec13986e3024a 0x24ca0a4c7070d36 0x8f60f481ef1156 0x1c4a139c2b715f5) (w 0xe860a4803f807e 0x1c1a243c171120d 0x9f414944d7883a 0xc2c0f1822105fe))) (q (q (w 0x19bc3858103060e 0x40e2b982cd024a 0x103c1c883ad0b7d 0x1c2420e8aef0892) (w 0x92c17080db0e0e 0xbd411081650526 0x1c2c183830b03c6 0x192c09286f70cde)) (q (w 0x1ad437183a10206 0x65410641038086 0xa5c08485c08743 0x21a4111864b0c0e) (w 0x1b8c08187170616 0x2ac2081c6b5024a 0x49457c86070296 0xe4c4128a06875b)))) (q (q (q (w 0xb7c0e387b28ac3 0xa4c14b824b0b82 0x40c0a486b50086 0x1eac4e387fe8207) (w 0xe941c34601861e 0x181c26b8a068cc3 0xeb438b86010296 0x1704580864b0e12)) (q (w 0x52427b8125023e 0xa521d6c0db0086 0x1ad413984d78b82 0xb8c0e382e10496) (w 0xeb60218149075a 0x192c38b842b0d59 0x52415d80e68857 0x1122073c10302ea))) (q (q (w 0x166c2df84250716 0xfe41fe82f502ca 0x68c1838221043a 0x19bc38587150616) (w 0xeb437181250dee 0x446088888087f3 0xff61c883ff0895 0xbd42cd8111084a)) (q (w 0x27c41838221043a 0x1c2c1fc80e70c52 0x1b8c09286f70cde 0x9f426b40e7875a) (w 0xc1c110821d05fe 0x192c084862913e2 0x494337870b01ce 0x1b8c02182cd0d6a))))) (q (q (q (q (w 0x1582073c573075a 0x39c303821d8446 0x39e1d686e3024a 0x88408883fd1199) (w 0x42431489f10342 0x1c5c215876f0c0e 0x1bdc337870b01ce 0x1b8c08184f7024a)) (q (w 0x39e38484ad075a 0x5d407385e30e1d 0x39e02181490206 0x40e3388adf15fd) (w 0x2032088c8790b09 0xb4c4c6414983aa 0x112c43a85688343 0x20bc092870913ee))) (q (q (w 0x4ac37182218466 0x88e02180e70e22 0x10c07382210e21 0x114c1c185128443) (w 0xbfe28389d485eb 0x13a41c1c361070d 0x11e424c82ff0a22 0x1f6c0a4820b05ea)) (q (w 0x10c07387110abe 0xeda17fc223041e 0x20840dc84b50996 0x1b8c17f870d089e) (w 0x494111820f0442 0x1c440a4870f0e26 0x143a110c04301ce 0x12d426584fd02e6)))) (q (q (q (w 0x10c10481b9038e 0x113c40780e70e22 0x1b8c38781250e1a 0x5ce07387110b66) (w 0xaec1a383d5080d 0x79433885550eea 0x127c24b8a3908f2 0x524110871502e6)) (q (w 0x39c38880430e26 0x1b8c10781b68293 0x5ce0b882b90fe6 0x40e56f87fd0205) (w 0x40c15d81730c51 0x5240218715092e 0x19c2081c0e70e22 0x40c4ec81d51366))) (q (q (w 0x39c3888715093e 0x142410441038086 0x11e20b9c0e70e22 0x10c0ea84c9070a) (w 0x10c0ea84c502e6 0x8cc18586e282e7 0x1c44092820f036f 0x88610481e581ce)) (q (w 0x7940e1c1c30fe5 0x28dc0b98221038e 0x39c38880430206 0x71c2ea41038292) (w 0x5ce119855f03aa 0x10c0b982330411 0x70a0b9c0e70e22 0x1c4402181d5038e)))))) (q (q (q (q (q (w 0x4aa0e1c20901ce 0x1b8c0e18221841e 0x5ce081814902e6 0x4ac227848303a1) (w 0x7540e3870f0fe6 0x1c4c37182210412 0x52407387110086 0x21ea0e1c1030e1a)) (q (w 0x82411981d1838e 0x70c17fc2330447 0x1c4402181730e2a 0xbfc021417381ce) (w 0x1c220e1c0e70e22 0x15d428883890892 0x1c3c22784b50996 0x10c10481b903aa))) (q (q (w 0x1c340738711024a 0x70c371880f0e2e 0x40c0b985350e2a 0x1c4c09281490e2e) (w 0x116c4d982048207 0x11740ea80e70e22 0x241a081c0430206 0x117426e80430222)) (q (w 0x1e8a088c0e70e22 0x20b44ea824d048a 0x16241ec86e3024a 0x39c38884dd0b0a) (w 0x26343b0889e8293 0x1e5c0b784dd0b12 0x52422e845b0936 0x73c07387110206)))) (q (q (q (w 0x44622e80430222 0x137408885b30341 0x446073871108ba 0x2c120b9c2431575) (w 0x70e51b8709100a 0x4440e182b90e29 0x12f443586708387 0x1c440e18907039e)) (q (w 0x10c22e845b01ce 0x27dc0848aba8387 0x28dc081869b0ace 0x1c2446b864b0222) (w 0x28dc0e186e30e2e 0x12f448341118222 0x90e4838042840b 0x73c25e87f713c1))) (q (q (w 0x40c0e1845d0486 0x116c08887150086 0x2782121c0e70e22 0x116c12182d1040a) (w 0x10c073871108ba 0x181a102c1110e2a 0x44438a42438fd6 0x70e0e182f68223)) (q (w 0xa3438486490ee9 0x70c10785130712 0x116c1028111092e 0x4460738711024a) (w 0xe7c0e1c1031579 0x1c52102c0e70e22 0x6d433882b91596 0x278c16442458906))))) (q (q (q (q (w 0x144c3d98933036a 0xbda168c37f0b66 0x1c4428982f7841e 0x70a17fc20501ce) (w 0x39c38882ff0fc2 0xbfe092882c8387 0x232c38483190c95 0x19c42ab87070b0e)) (q (w 0x1bdc337870b09d6 0xbfc565869b0e26 0x120c10281030dc6 0x125c38a84990936) (w 0xc6607387110386 0x125c38a84831595 0xe1607387110386 0x14441c284dd05a1))) (q (q (w 0x40c07387110086 0xc640b9c173040a 0x39c38881030d36 0x40c0b9869a85a3) (w 0x2b2a0b9c0e70e22 0x5cc37182ff09d2 0x125c38a82d10642 0x81407387110932)) (q (w 0x1c3a0b9c1c30906 0x203208cc7130232 0x47a168c0891012 0x18c16a86a70166) (w 0x1384338827b0d56 0x128c095820f0a22 0x1c2c3718acb0e2a 0x1c1c09286f70cde)))) (q (q (q (w 0x70c241811905a2 0x5cc38686b502fe 0x40c34d8111040a 0x912031c0e70e22) (w 0x202426240b389c2 0xb4403180b30a22 0x5cc386817f0232 0x1ad410281c30906)) (q (w 0x40c34d80e70e22 0x13742f840638222 0x2ce16989b30ff6 0xaf438489f91035) (w 0x16cc38a81250ce2 0x1fa2081c0e70e22 0x16cc0218a390082 0x2682088c0e70e22))) (q (q (w 0x4662c3852b018e 0x40c132812b8a9e 0x40e02180630222 0x31c13289a10a55) (w 0x8240e988968223 0x31c088867115be 0x2c5c19041738b0e 0x153c56f854d09d2)) (q (w 0x153c3388adf076e 0x1c44021806302e6 0x934121417381ce 0x144a0e1c125105a) (w 0xc2c303820f049a 0xc8425282058fd6 0x4942a681c309d2 0x1b8c03180e70e22))))))) (q (q (q (q (q (q (w 0x9160b9869b0206 0xc8425281250409 0x1a6c2c2858706f6 0xa4c3b88850840b) (w 0x11241858389041e 0xf3c384852b0496 0x161c20a8125040a 0x39c38880630d36)) (q (w 0x91408186e30d6a 0x21f2102c1730ce2 0x8140b782650292 0x5cc081804300c6) (w 0x15340e1869a8293 0x524275892f1472 0x10c03180e70e22 0x7ea081c1030dc6))) (q (q (w 0x24c438b4149879e 0x52c51c8abc82e7 0x10c073871104e6 0x17041ee82c88297) (w 0x494187814b0387 0x40c0b9414b8086 0x42412141738dc6 0x1b8c09281730c96)) (q (w 0x47c07a82948213 0x1704351830b0d56 0x49437b866f0e16 0x1b8c08187170d6a) (w 0x202c10d40f58212 0x8240ea86710306 0x52c07a801d1472 0x39c388810300c6)))) (q (q (q (w 0x7ca084c1b50086 0x73c27081bf06f2 0x152c2a486710642 0x84226846e8297) (w 0x120c02180630296 0x5fc38884a10946 0x39c08487c70d6a 0x14a412582928297)) (q (w 0x11642b680630d6a 0x125c35a817f0296 0x39c08487c70e22 0x19c422c89228297) (w 0x52c00e8a391022 0x1c4408484a3092e 0x426021806301ce 0x52e16f81d508b1))) (q (q (w 0x1de438684570435 0x99416f887d0372 0x7d407a82390ce2 0x39c38880630d6a) (w 0x4240d8820f0086 0x3d40db801c81eb 0x1c440928109041e 0x211433840f581ce)) (q (w 0x884371823f0472 0x10c03180e70e22 0x115c0cc410983ca 0xb7c0dc87790e1a) (w 0x8fc11c867104ca 0x39c38880630d6a 0x1a6c10780f50086 0x18e17b810903ca))))) (q (q (q (q (w 0x3d40738a9b0e21 0x822084cabb00c6 0x3d4408817389b6 0x18c07387110206) (w 0x10e02181090d36 0x2041df803b0b75 0x5457780e510e2 0x111c19e80e1023e)) (q (w 0xfc42e140638892 0x136435b408187de 0x3960d7807881c3 0xa0440140e7861e) (w 0x3340d2801303c6 0x4e067830b00f6 0xf9203dc5350af1 0x12a410440f588aa))) (q (q (w 0x1d2c227851d0a66 0x1d4c22d80490992 0xb7c52f85c50496 0x19740c987431272) (w 0x113c28d40498322 0x1240e385bc8207 0x1d5441f87108213 0x18d44e1848d0a66)) (q (w 0x4240ea81c71082 0x1972024c1870092 0x3e42e241098322 0x1ba43e940f981ee) (w 0x83c11282270dde 0x3e40e386570406 0x1243ab81910212 0x1d5452b8a1682ff)))) (q (q (q (w 0xa3415486ef018e 0x108432b8757054a 0x5e43dc85c50e42 0x1d5c0c3817f14a6) (w 0x42407c86570092 0x9741d980498322 0xa9c158817881f3 0x12407c82a28213)) (q (w 0x4e00983068093 0x1bfc096811f0072 0x3e637787390d06 0x3e607c83f70e21) (w 0x1d541558049014a 0x5fe08481790c6a 0x1d540bf82a501f1 0x42431a8049014a))) (q (q (w 0xaa4159817881f3 0x71c16f40f981f2 0x126024829d01f2 0x3e604588a307d1) (w 0xb6a0bfc0690dcd 0x8941b4418384a6 0x6961a58058830f 0x13220dbc0bb0e25)) (q (w 0x1d9a0dfc35f03ae 0x30423841e58156 0x42e083810a83e7 0xe1a035c06d00d5) (w 0x1d8405b406d897e 0x17d409d860a816f 0xa2402f8a911576 0x22e4171405f803a)))))) (q (q (q (q (q (w 0x18b4096817e83f7 0x1f5c395420380d2 0x1c4c50088f6840b 0x8fe05281fa8443) (w 0x1c7a121c3030de1 0x1cba122c72312de 0xebc122427389ce 0x25f437342458a3e)) (q (w 0xa761a9830a8503 0xc028c05100dd 0x1443c9829c80df 0x1e4c0a780d7101e) (w 0xacc23a84c3003a 0xc12e8041055e 0x1440e987b480a3 0xcac3c787ee80a3))) (q (q (w 0x17da14ec25d03a6 0x1bc18387e305f6 0x53c18587eb041e 0x97423a84c30f26) (w 0xacc00e80d70082 0x146028829d055e 0x1ccc39888610e69 0x1be02089f90732)) (q (w 0x61c13582af003a 0x12d429c81bc829f 0x2a405382150aca 0x1cb41028763023e) (w 0x1ca4398862d0e5e 0x741cc86fb0e66 0x117406d81211452 0x262c2bb84cb008a)))) (q (q (q (w 0x5b414d82af0342 0x9ac1bf81870082 0xaac23a4045829e 0x1312022c04504ba) (w 0x61c10b40a783aa 0x2882054c2ab054a 0xaac15288830732 0x2a428a806e829f)) (q (w 0x12d2037c2af008a 0x1bc398855d089a 0xe6439681b90b5e 0x53c16f81cf054a) (w 0x1be15780450152 0x534194803506f9 0x153442987a5086e 0x7b42c2898d0b12))) (q (q (w 0xb8407382ad03d2 0x53c16f82ab054a 0x61e15780450152 0x157423988a71095) (w 0x1cc429a8564837b 0x143c3ee8483037a 0xe640c3873500de 0x4840f481ed01b6)) (q (w 0x2a40a782df01ce 0x11415282e1055e 0xe64399406f8556 0x2a400e82af00de) (w 0x64c1454045808a 0xab44fc89b480df 0x273c30e40a98b0a 0x8c415681790336))))) (q (q (q (q (w 0x1f7c15289890466 0x66e1128950830f 0x1c92054c0a9030e 0x48422341878bb2) (w 0x16244fc84150f56 0x28c20cdc2ad0336 0x2a40cd87df054a 0xaac3d58a308153)) (q (w 0x61c38a419b854a 0x66c09081470c72 0x18a0c3c0450dba 0x106c34587030e7a) (w 0x11436e865b0eba 0x1c940c3865b0252 0xab430e41878152 0xaac15287ab025e))) (q (q (w 0x19c20cdc01d0242 0x1a4420d844707e6 0x27dc22341bd8fbe 0x66c0de82b7030e) (w 0x85600e80a9030e 0x3bc08f80ad0e2d 0x85420d82b70c76 0x2a40c3819b037a)) (q (w 0x221436f41bd803a 0x74054819b037a 0x1140de85e7008a 0xa6c0e5839c8337) (w 0x5c414582090326 0x179431941bd844a 0x10043b2841b0c6e 0x6f4511825704f2)))) (q (q (q (w 0x64c0f681cb055a 0x2a40c3828b0412 0x740cd822502e2 0x8560b8806e8337) (w 0x95a10bc5d10515 0x8240de81ed1446 0x85415689f90516 0x5c415780a9030e)) (q (w 0x27dc2b440a9844a 0xab403787330ec6 0xabc05481710e5e 0x8940b8821680df) (w 0x1c62037c2af00de 0xa9444140a98ece 0x7020c3c06f0fbe 0x1bc0fa819b0fbe))) (q (q (w 0x1be15782a5030e 0xa24091817d0c9d 0x1c6438480ad0ece 0x53c020862d0da2) (w 0x114037801d0732 0x1a3420182c4808b 0x1be0b6817104a2 0x53e0d587fb1081)) (q (w 0x61e19b833b09fd 0x12a20cdc1d10411 0xc6c1c141bd8a8e 0x34e069801c83a3) (w 0x85601480271095 0x1b9203bc77700ed 0x1bac37186f1050e 0x8bc57f42178dda)))))))) (q (q (q (q (q (q (w 0x9e6251851284af 0x162145c1c90419 0x48c2d8429b8b66 0x29e4eb80a68247) (w 0x692059c1710165 0x4bc09d41a58b66 0xa7618a83c08277 0x1a079c31501e5)) (q (w 0x1fc2152c2bd056e 0x1be4f0886f00de 0x134a155c20f0311 0x81423742ad85e2) (w 0x1f42157c72b0e62 0x2212122c51f048a 0x106c31542d187ea 0x112c22483f50692))) (q (q (w 0x3fc2ee862c85ab 0x18b4055829485e3 0x51c3d542f78d72 0x18b40f286d085ff) (w 0x201a18cc7190d72 0x104144428b8516 0xcee02282ca8637 0x18a1a9c8230de5)) (q (w 0x39c16f4063883a 0x1a409884a686d3 0xc6a098c12106d2 0xc6e090817d0f56) (w 0x6221b4c4011161 0x6bc2da4379845a 0xe0e57f845886fb 0x27aa1c2c26513d5)))) (q (q (q (w 0xa221ccc265051a 0x2ec35e439d856e 0xf543b0865e875b 0x7c0228042877f) (w 0x1b9c09b860a803f 0x129a068c0d10c9e 0x8bc13c4137857a 0x152c452802084f3)) (q (w 0x58642181608043 0x24aa09bc1370511 0x12c456843c1805a 0xc2c37643dd81de) (w 0x1bac52d86f287f3 0x19121fec30b0dde 0x29ec36780e301de 0x10862a388568803))) (q (q (w 0x1ada212c81512c1 0x20fc315410d821a 0x11fa215c7070e4a 0x1d0a0c6c18d036a) (w 0x1d4c390874b050e 0x10c449044538e22 0x11564df86be8863 0xf2a237c3f30895)) (q (w 0xa9c4c743418682 0x244c15f84748797 0xc82238c5470232 0x23821a8c8d906a2) (w 0xb423b44758836 0x11e609d862488ef 0x82c34f8079054e 0x1b9400e8191041a))))) (q (q (q (q (w 0x123602280d70dce 0x1b8a24cc0450405 0x1236022866d091a 0x1e224dc04501ad) (w 0x1894158849f854e 0x82c3018045116a 0x1143368191041a 0x128402286fc8943)) (q (w 0x72250c0450d92 0x1286250849b8936 0x12843368aa10935 0x126e02286e3091a) (w 0x128e022848d09d9 0x10542ba85830de9 0x12d404184cb111a 0x1bac0ed83590002))) (q (q (w 0x1bc422e85170272 0x1b8c33586e1051e 0x1b9437682cd0022 0x20e13f8533008a) (w 0xf4c1cc831f02a5 0x264c1d983bb079e 0x92c0418153956a 0x8340e381b9008a)) (q (w 0x54a041c5330322 0x8340e3804504d6 0x4e410b41538322 0x14cc041815308ba) (w 0x40c3754083808a 0x1bb4378845d0272 0x24240a94103808a 0x20c08141538322)))) (q (q (q (w 0x1b940a986f1075e 0x126c25180450dc6 0x1b8c336848d0942 0x9741654083808a) (w 0xac151802d0366 0x11b4225402b808a 0xf3406c41038e5e 0x1c4c1cd863682a7)) (q (w 0x1cec523870a8367 0x85e232845f0e36 0x129a12ec3f307c9 0x36c209427f808a) (w 0xe6626482e306aa 0x17a1e6c44b1469 0x77419d405f8082 0x114198818d1076))) (q (q (w 0xf0a0eec0410006 0x14041805f0322 0x294a02fc27f0006 0x297a19dc2a3036a) (w 0x85610a83870982 0x112c1f2c77d0e5d 0x116410a8389073e 0x104579849913f2)) (q (w 0xc002808304d6 0x40a10ac01d00be 0xe241cf84990efa 0x17c00180050106) (w 0xf242f74103803a 0x1d4c37f868303c6 0x1df44ce830b0ace 0x112c223836b0ad2)))))) (q (q (q (q (q (w 0x1c5409d872488bf 0xc002808308be 0x18e40d1863488bf 0x1404183e508be) (w 0xf964fc84990006 0x1d1c3a181a30e55 0x20c24c89f907ca 0x18e21f2c003000a)) (q (w 0x1c543ac872514b2 0x8541f2801c88bf 0xdac20b81f887cb 0x22c2258447064a) (w 0x18dc24c89f90c5a 0x18a431786310c4e 0x13dc02f80670c56 0x12644fc887683f3))) (q (q (w 0x11b600180050106 0x1c54392813b0e65 0x40c1f281f908da 0xd32081c041042a) (w 0xcc405e839f031a 0x7ea0c6c05f0206 0xe1c0ee84c10932 0x4e401580a5031a)) (q (w 0x40c0cb833109a2 0x1264185402b80be 0xc00280830207 0xac0c8820b041e) (w 0x83434f820b093e 0xae02f802b0322 0x73c1cc4139856a 0x114c3a987110e42)))) (q (q (q (w 0x9ac22d824b0efa 0x8c1c3418d803a 0x24d418f836100e6 0x6341cf82510bfa) (w 0x20c022826b08b6 0x4e424c8003000a 0xacc154800700be 0x292c2bf40238056)) (q (w 0xe6c38840738476 0xc2c10c818d8c6a 0x1404182e101b6 0x17c03981390006) (w 0xacc15480070046 0xac09c8499003a 0x1c8409d872e8047 0x125c3be86350e22))) (q (q (w 0x20c24c8023017a 0x4e40158003000a 0x83c0814023803a 0x4e401181910416) (w 0x8e00180050106 0xc01189a5000d 0x64410581af0322 0x17e020802b8552)) (q (w 0x1654039c31710b9 0x1ce434186d90d52 0x1a9205ec6350dfe 0x1a3c31d870500e6) (w 0x1ce48082e70e7e 0x14bc54280610025 0x188c36586670da2 0x2dc2c540618da6))))) (q (q (q (w 0x1cc02c84eb0ade 0x84405e800700c2 0xc2c3be820f0426 0x4415482b3060e) (w 0x7c00180050106 0x114015801d00be 0x142ce402b8046 0x17c24c802a80c3)) (q (w 0x17e3f5860a8057 0x28406c83d500d5 0x24ac02980710eee 0x1ac158800680d7) (w 0x9fc0168793054e 0x1ae06080450242 0x255a038c3d302a5 0x1ac24c40738006))) (q (q (w 0x2bcc04a885a80d7 0x1b32050c26b10be 0xf412d40b78006 0x11ec0da8a28817b) (w 0x159c1e2857881b3 0xc1434485c30a7a 0x182081c501091e 0x29c27a41398182)) (q (w 0x1224528896a82a7 0x45608a8270832f 0x1e3a0eec26115e5 0xadc4c441f983da) (w 0x15cc51c81731412 0x5cc0da80450386 0xc3c11181210ae6 0x2e7))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,2028458857761755522834052193370122),(13,10847144907794660253719),(14,1425454),(15,1523798),(16,1121529913650462901),(17,12550856839),(21,16711606407),(31,819751347100196950),(32,1425561),(33,1491030),(34,1581239),(36,1080966727188471920),(38,1040455770481967273),(40,9298280512273448853643),(42,139101979648157),(44,1139547611097399488),(47,648571127261945888),(48,8929061901823173116039),(49,247617327665806401165731299357),(50,19948973277228446670471174),(52,105563317608481),(53,12282028065),(54,1067482318263337131),(55,41875732788927864769848743848475754641),(56,7859263322892843270280),(57,1053944579668435079),(59,954859888764395656),(60,98967926169768),(61,563016481593196636),(62,74960116133564713265717280),(63,136904701657289),(64,123314123386405015691821122),(65,100615112966208),(67,990879889489027212),(68,1139543212648169648),(69,517963990832963654),(71,842269347921715334),(73,133605830647955),(75,1099011914909302966),(76,1139543212648177864),(77,1139547611231772845),(78,7674750846159474008204),(80,133605830910135),(81,534854175943384603354314457224),(83,1058470169796796589),(84,52780517818390),(89,1139543209426722990),(91,1035930730847658123),(94,282272998751415932072799461382),(98,12215058583),(99,134156727574675),(104,105563586428961),(105,131953073455216),(107,105565397712943),(108,1117024664487215270),(110,1139539910891774108),(111,69823804402924402805981206),(112,6715132805171774930966),(114,12081045675),(115,106114953076896),(120,122407096840672632358789126),(121,2332724718724998253256490438705158),(122,16617195864489124568339110882378334214),(124,819718360006320198),(126,102265050628118),(127,85772108308513),(129,170161290326085189071339066581334427500578),(132,1080964527426838640),(133,8154397715624180719752),(134,102266795638811),(135,1139544312495554741),(136,1099011914573766837),(138,544749839051600474697813344396),(139,8929048384976507314290),(140,1139544862452310194),(141,105563586043937),(145,47832715468825),(146,704545),(147,105563586494497),(149,1139544308938350770),(152,6899893029368444493857),(155,11342577697),(156,8929061901823173140615),(157,53332421566489),(158,105563317993505),(159,106114617376801),(164,14832787611),(165,1035952721415782575),(167,842267699795255450),(169,76171182131347188388061354),(170,9150666051479267565734),(171,9297807593624872656977),(173,7718191139),(174,91819019944070),(175,94018043199622),(176,8670775955195197276294),(177,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(185,72846414577305448078499965),(187,133603213615258),(188,1080962878159519856),(190,106114483200145),(191,105563317338145),(193,517946396431958042),(194,1468229558448218118),(195,62129655324743),(196,96768768680071),(198,1080947480969355290),(199,4243192539750297198647),(203,9187564043223227007144),(204,8560329705972183711912),(205,1121502422638133423),(206,1035927981128999046),(208,139104865894636),(209,4464621025927824416800),(210,1139547611097555148),(214,128104917229737),(217,1089954680358314010),(219,133048557821975),(221,133602743779496),(222,9335174031211019190449),(223,129207784300683),(224,98967590600794),(226,2028404386284037923462673126735878),(230,842273746907775115),(232,1053956675504488586),(236,1135035756072149085),(237,517972787932512298),(238,1094498966547374226),(239,1053944578930204810),(242,409860005374984217),(243,9003105606937009897652),(245,129204361732241),(249,824242854582894678),(251,129204361732262),(252,132507057381549),(257,12886147105),(258,1053968764360220768),(259,73448811145478948190920730),(267,1982565),(269,133605830910133),(270,9334561461385602269201),(271,35736879628305),(272,8928908747545911238688),(283,58337312380965101647962145),(286,9335174000420800831661),(287,102815746940960),(288,842269347720355974),(289,1089976668846030870),(290,73148646198803254827737138),(291,1139547061408899245),(294,132505379938449),(296,1121528812594897041),(299,132506654728361),(300,18943527341843943880276972752645275665),(302,544988887064920134),(305,102816485163155),(307,139104933011676),(308,842273745968119942),(311,8965959891371263647913),(313,131951596798041),(314,7084391983756851855393),(315,1089973376486105234),(316,1121528812326477993),(320,864776898751496253),(323,4243233078744281964594),(324,10201727009),(325,1053944579131547814),(333,139104932995288),(334,2028471242300489109506482273075206),(338,106114416058503),(341,96218609934385),(342,563013732276854829),(343,8929278100439044980774),(359,127008761110697),(360,4612122917624860639257),(361,16980476085),(362,9297843613625127403552),(363,8117346603139205333137),(370,842272097908883612),(375,544988887064920086),(376,10470228001),(378,1117025212095135911),(379,100065759461426),(380,106114483167377),(383,869290946961055897),(385,864754356279836694),(393,3911052058432072990726),(395,14351864159359312551942),(396,837769596450373664),(397,106114483200033),(404,10470252679),(405,132503433502889),(406,127008157278374),(407,114362766925959),(410,106114953109673),(413,8597025012095827361942),(416,136128400686889749762659555718424179056646),(418,100062001291314),(420,1134990677303369817),(421,1139543212648243404),(422,1117024664621293736),(423,130302598029450),(424,1094503917571219660),(425,136352327729185),(429,1486246156249423882),(436,1139531660124758041),(438,1085462628690796689),(439,508960089374588960),(440,4612122917624860860448),(444,96218610016391),(446,1058448729051619497),(447,1139543762806513837),(449,1053967119187042473),(450,1099011912292016284),(458,138550948364315),(459,16174973137),(461,47833118097433),(462,106115019964449),(464,127005338452103),(465,1134956588483174432),(466,131955691233424),(470,1035927976699158551),(472,138546787590233),(473,102816418226342),(475,139104396083376),(479,1085495068377948360),(480,53199119357155449502834823),(481,96218408034336),(485,7084373977605552152640),(486,1089919493704253462),(491,133605831155925),(493,1135043453593067613),(494,4612167954171158822971),(496,3837386691975249059863),(508,1053947873034895392),(510,74962256289195864613060640),(512,12483526683),(514,136903761952921),(521,517963990765748250),(528,1139547611231617193),(529,123315045737123898500644930),(530,76472675175981718268502071),(532,1012665177679282903948303024157),(533,136349643341914),(534,2028478672963555933725056765018140),(535,2515266406971510306941989988876316),(536,139104530112669),(538,58829979664395),(540,7084234324780115484736),(541,508960090112655377),(552,20605488388512722830974286034878472226),(553,8929305124244288307250),(554,8634112154473641828406),(556,15705358563),(557,16242229475),(558,16242262243),(559,1117025758696374360),(560,297137347494716228791800496162),(561,85771571437601),(565,35738087587869),(567,544988887064903712),(568,76473745663654827530748074),(570,4612231007314721300560),(571,65288156192370657376477319),(572,7084234324780249702464),(579,1089973926376087722),(580,98967590600871),(581,1040432130981109792),(585,702640713217318928),(586,563003285842821152),(589,1058446527545032768),(591,824256050064851097),(595,12886081569),(596,1139544862251368625),(599,102265051127866),(601,58337017233056073467568161),(604,842270992692158489),(609,842272097640358027),(615,102816282837014),(620,517963990832963606),(623,132506923581645),(625,139104396075228),(626,1040455771018895529),(631,842259452384034912),(632,1035933474257379361),(636,1094477525533565062),(637,522480784801194034),(642,128653061865561),(658,102816082534539),(659,10470162465),(662,7674638256168789745799),(663,837753100084912186),(664,702645111263797276),(667,139104395591853),(669,1139547609688015048),(672,20771621605574722358532351492748804162),(673,13724936101522781667380),(674,102808028405782),(681,106115422871725),(684,684600475714789463),(685,842220962765340694),(686,9298276039463032750258),(701,1139547611231772903),(702,563013731606028348),(703,132506990280849),(704,16980345013),(710,14351864145614343323654),(711,130304208887976),(712,14499438098204019736582),(713,102816418201768),(714,14315123789751604543522),(715,15089733908562725388294),(716,1053939631262097546),(717,15089887040847405711394),(719,139096341848152),(720,76169041687463665823301664),(721,8117382631936224346265),(722,3187015),(723,102816082665617),(724,102816082608267),(725,515043509127709528072547041414),(727,1135039063197065312),(729,139104932995265),(731,111612980969628),(732,1035908187906162790),(734,842273747176202390),(735,14942313105852063088706),(736,12215058455),(737,15052993570294320398402),(740,252561531298705554139634548742),(741,3187019),(742,842273747645841542),(743,102262702284858),(745,1116972981198831736),(747,1053922586415644778),(748,409875398806208537),(749,5608373201693344792600),(752,9335151513212546351272),(753,129205167055014),(755,136351924822074),(756,134156727894228),(757,5839020054),(761,1116958684795871261),(765,6899604764352240640087),(770,752164366870970471),(772,9187568525932603293871),(780,1022423230030520473),(782,810742502202212376),(783,139104530170037),(798,842259452384034902),(799,66528238903383),(800,139104530301109),(806,13556654151),(808,7084207325725359611937),(810,47833118335008),(816,1080981022114889872),(818,819754099772031030),(820,837749804301860922),(822,864771402066083904),(824,98967590600790),(826,80273610948698),(828,80273610948704),(830,133605831188693),(831,12885639201),(832,133605831123122),(834,4612208489316584267835),(836,123617277192009961460531234),(841,7084360466806669582369),(842,1058448728716075162),(844,11744452647),(846,11812593707),(847,100617059377297),(848,401447),(923,50583642456123),(930,9150675058121249792105),(932,1053947873035296801),(936,128655746220065),(943,105559626563617),(945,1117019159009239136),(947,50031738748950),(948,9150422796067836272662),(949,12550815771),(950,102261024579611),(953,109407313256470),(955,14228791441),(958,62126769430560),(959,1080949679992873053),(960,409875398806396960),(961,3579078225698862096439),(962,8855301932278463569979),(963,9187573055923462799541),(964,1094477525801844870),(965,1121502421631434848),(966,11745435814),(967,132502896615594),(968,132506923163821),(969,12886179873),(970,139104596893867),(972,1044962122311065775),(973,1139547611231568050),(974,1139543212648317130),(975,8929021365024385925136),(976,80273610948694),(977,1139543212648112304),(978,14832705692),(979,48384350666807),(980,1139531664957218976),(981,106114617548960),(982,1040432131183337622),(983,136351656386614),(984,14315123807345938333762),(985,106115422847129),(987,102816619552941),(989,1094477525533655194),(992,1094504467595583658),(993,127005875372207),(994,1139547611231748312),(996,132504104575136),(997,1044962120432017583),(998,127005875364010),(999,1035891143059628115),(1004,1094477526070435974),(1006,9150670557827942449320),(1010,16912711773),(1011,1135039063399211180),(1012,136351657074840),(1013,35737282281489),(1014,105565598990369),(1015,98967791960232),(1018,9298244509314483323049),(1020,74960522079073560222245021),(1021,12550840474),(1022,102816149790893),(1024,842269349062525062),(1027,1053944579131490442),(1031,11878801440),(1032,129205167063215),(1033,837732759052410931),(1035,1139544862318485724),(1036,8855473083357954695207),(1037,1139477232688496672),(1038,130303873360042),(1039,11745444009),(1040,96218676469792),(1043,1085497268072218825),(1044,138548934877277),(1045,100059920646177),(1046,1085497266527543328),(1048,563012083009683516),(1049,132506655146185),(1050,563012083009585200),(1052,7121253958802984001708),(1054,12282355881),(1056,98967590625448),(1059,9150454355355659141272),(1060,8965662612559271223334),(1061,1094477526070509718),(1063,136905372598441),(1066,12027736551604970209352),(1067,136905573990569),(1068,11812552857),(1069,133603213631642),(1070,47830903504921),(1072,68727597850712),(1073,563003285842837578),(1074,5755816546595225657376),(1075,1099011915513651410),(1076,68723839074333),(1080,50583642390587),(1081,6457126073472815202326),(1084,134702725243050),(1085,1121502421899927724),(1086,1053945129088696492),(1087,1099011914909311159),(1088,436899747295928345),(1089,98967590600800),(1090,563003285842886688),(1092,5838921778),(1093,66528037625944),(1094,517964540790104090),(1096,139104395567249),(1097,1058470169796796572),(1098,47832447057946),(1100,53198086249403780589912096),(1102,10201784459),(1104,436899197472735261),(1105,12214550551),(1108,13960298567),(1109,139104933011692),(1110,134697892724818),(1111,76171477315286115515269330),(1113,563013732679901244),(1115,563012083009781840),(1117,85217990074400),(1119,562985691509030944),(1120,63225878470678),(1121,12550619187),(1122,12549775387),(1123,1139543211104600221),(1124,132502896590993),(1125,139103053611165),(1127,563013732679901276),(1128,134702725243034),(1130,129205167055002),(1133,1121528813870252205),(1134,819707914578296858),(1135,127558852821063),(1137,58830449516621),(1138,14564352146),(1139,12012937238),(1140,1089977224239718514),(1141,8671010157221442347178),(1142,1035927981598785670),(1143,129205167038618),(1144,13282196222757367775281),(1145,133048558166049),(1146,8929061901822569136274),(1148,132502896558225),(1149,119303521927200),(1150,1094477525197996179),(1151,139103993299117),(1152,68723839295520),(1153,139104932823221),(1154,1089970623277113431),(1157,1040455772025577647),(1158,136905372827817),(1160,1044962122311000233),(1161,133603213615274),(1163,133603213394067),(1164,1085496714893582504),(1165,1094503914618151085),(1166,274752016553828374),(1167,16980541533),(1171,136900741783705),(1172,1121529911972421813),(1173,6494033124652764766344),(1177,133053457809578),(1179,9335174029561080512725),(1181,7121262966551658831926),(1182,106114416058422),(1183,11745443879),(1185,8855274888140710928435),(1186,517946396431925270),(1187,1393959929388077116453983849704481997908934722),(1188,1121529913046376658),(1189,3691388950),(1193,9150670557827942441133),(1200,4280162589091381600311),(1203,8929305058264664907793),(1204,1035927976296177703),(1206,562982392705753130),(1208,136905372827849),(1209,1139547611231699156),(1210,1139547611231772898),(1212,1089970077414260850),(1213,48384350765111),(1217,837768498281513018),(1218,684599923609698330),(1219,819738701507854362),(1220,810744701695393960),(1222,1139547061408858292),(1223,864790096045736000),(1224,58035339234529919429312576),(1227,136352328212647),(1229,1094503917638443174),(1232,14832787602),(1233,9335169527057608974507),(1234,837765749569536138),(1235,9335169526511208620205),(1236,1139539913509134509),(1237,1139539913509036205),(1238,102816082665626),(1239,11812593833),(1240,1433769),(1241,12550840490),(1243,837755298839748666),(1244,1139543212648366256),(1245,9297978721614351261750),(1248,102816216883354),(1249,1139544862251368620),(1250,76473561182699992212930731),(1251,1139542659670909103),(1252,1058470170803527855),(1253,1058448728514551943),(1254,129205167055017),(1256,127005405601927),(1257,96768768532615),(1260,1085496717980590253),(1261,544997684567400496),(1266,274752016553869334),(1267,139104597450987),(1268,1139540456217780311),(1271,486447590205251631),(1272,53330676416537),(1273,517972787932479526),(1275,10201538649),(1276,16644243545),(1278,132506721837229),(1279,1053925882802675799),(1280,1089954680358510679),(1281,129204428857517),(1282,129204428857483),(1283,508960090381090833),(1284,15637799081),(1285,9298280541963685331113),(1288,7121262966551994310710),(1289,1134986277444886544),(1290,14564303000),(1292,517972787999858726),(1293,436899197137412125),(1295,9298239962829606625341),(1299,4929100957977402469016370397888576),(1300,9150666051479267508390),(1301,134156727894237),(1304,1116991675178483832),(1305,63228361768982),(1306,133047350132758),(1308,132503701938349),(1309,1085482419967197336),(1311,3579082731498989117472),(1314,139104395952301),(1315,522480785270988887),(1318,106114617417881),(1320,124806650757288),(1321,842273747646120104),(1325,66528239034471),(1327,133603213631658),(1328,153824247165813226898073070772647151149090),(1329,1040434330542137483),(1330,76473708779200820958544044),(1331,9298240006267967234218),(1332,100617126535337),(1333,544988887400505376),(1334,47832447107097),(1336,136904432869548),(1338,102816082665619),(1340,1139543212715212976),(1356,436896996973273114),(1358,5838921766),(1359,1139544311555645621),(1362,508942496047685664),(1365,837769592692203552),(1366,432393396943249440),(1368,106114617442449),(1370,1099011913835569335),(1371,100065758937114),(1372,9150666051479267508263),(1375,792729748933271626),(1378,508960090045882400),(1380,127008761045127),(1383,1058472918575931567),(1387,9187573052624927580329),(1388,990878240020267041),(1389,623997044324487282614945054891),(1390,563012083009732650),(1392,6510092348),(1398,1049465722005479594),(1399,436899196801646618),(1401,133605830836370),(1402,11744452651),(1403,132504104591520),(1407,127005405601961),(1417,106114617417873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70e35c8a6d0c59 0x7ee08f805d062d 0x8464dc8a090fb9 0x1c4a0a9c1d502a5) (w 0x1cc402086370276 0x280438942138e46 0x86610e8730842b 0x87639d868708a1)) (q (w 0x5ca111c0ab13c9 0x75443c41738466 0x1bc417682d884b7 0x1b0c0db811e84e3) (w 0x9c61388045036f 0x1bc204cc7a30131 0x83c119827f8616 0x96403243178426))) (q (q (w 0x225405a80b906b2 0x1a1c3898723023e 0x84c0fa873b0e02 0x132c26e874d096e) (w 0x9f418b82e9076e 0x9c43ad82db05b2 0x88c31b42598616 0x114361837f11d2)) (q (w 0x1d6c16c82590de2 0x83c13f425984e2 0xe4c107850284fb 0xc043cf82590ea6) (w 0x84c13e85890996 0x281a16dc2710eb6 0x1d4c39882db082a 0x9f4180879f04b2)))) (q (q (q (w 0x268c10442db8426 0xb6c16088e9056e 0xc06138875b0426 0xc0431b822305b1) (w 0x6ca111c0450d86 0x6da0d9c6f10196 0x87418541b7856a 0x18dc0db87590e8a)) (q (w 0x9c416c82e70366 0x88c37882590ea6 0x111c48287128367 0x64c0d941b78e62) (w 0x84c44a86c30416 0x6ce38986db05b6 0x2ec31b85bd0d85 0x47c0528713015a))) (q (q (w 0x84c0dc81b3038e 0x824022827c8367 0x1c4c08f80bb0d86 0x1c8a0d9c2130366) (w 0x6cc10ec6db01de 0x92c170873111e6 0x82c0ba80db0532 0x1cc447981b30426)) (q (w 0x45e15881168447 0x82c12cc175052d 0x6cc08e822284e3 0x1b0a111c73111e6) (w 0x9fa08bc223022e 0xfcc38942238582 0x112c10782230eb2 0x88e08b873111e6))))) (q (q (q (q (w 0x3b4040805d0b2d 0xe34391871301d2 0x1cec38086870c26 0x9f639888f30366) (w 0x9f4033830b0f3d 0x45c10788f30426 0x259a033c2230e62 0x84c378879f0466)) (q (w 0x5142d1897884fb 0x161a13fc213045a 0x25e436d875b11a2 0x1c8c11780ef0836) (w 0x9fc30983930ea6 0x9f418481050cb2 0x88c0338447082a 0x36c1098117041e))) (q (q (w 0x19e39888f30366 0x23cc13e82150895 0x1cc4479830b0e62 0x1d62082c20f00ce) (w 0x6da08bc90306d2 0x18dc4798117082a 0x1d6a08bc73100ce 0x1cc447981170442)) (q (w 0xcd4109411780ce 0x2ac4a589f0836f 0x6dc3788a690d86 0x19c31b87310426) (w 0x19e08b8979020a 0x84c03387fd0439 0x41639888f30366 0x1b6c45f82190eb5)))) (q (q (q (w 0x1d4c37882e30c26 0x8a411281e9044e 0x36c0338105041e 0x84c39888f30366) (w 0x41614287ac80cf 0x22208bc49715b5 0x64c06440898132 0x2664e880090416)) (q (w 0x6ce08f891d060d 0x1b8c31283f70485 0xaa414686f310ce 0x2fc10581af1082) (w 0x72c0eb866d0122 0x29402281930f9a 0xfdc2b441b78f5a 0x1b8c2418a710de6))) (q (q (w 0x269423f84810c4a 0x6dc00180270182 0x2b3c0c980450f5a 0x97c3c682ca836f) (w 0x32c0db8193008a 0x23d444e849a83af 0x32c567819303ae 0x26944c740cb8abe)) (q (w 0x64c004825f0566 0x32c3798acf036e 0xaa413b41d7808a 0x6dc06586f303ae) (w 0x1f32065c045159e 0x6bc0db825f00f2 0x64c0b080450d2e 0x32c3128139036e)))))) (q (q (q (q (q (w 0x1f0c0228697159e 0x1f02065c0450d2e 0x6c403c898f03de 0x1144cd82610f86) (w 0x1a5c06581b70326 0x129c3b340cb808a 0x28a409cc2350dca 0x2447a80a50552)) (q (w 0xb3c105880700f2 0x32c22e81930d92 0x274a0b0c0450d2e 0x294c19d808f09ca) (w 0x64c0b081c705ba 0x1a5c065845d0f32 0x9040b5408f808a 0x58602281d31322))) (q (q (w 0x29406c81390415 0x9c16781610d92 0x1174485808f0f5a 0x11434b81930196) (w 0xaa403c820a811f 0x32c22e82cf0326 0x1f3404780450d2e 0x20a047c0450d2e)) (q (w 0x212c1d987fb011a 0x6bc1e5408d900e 0x82c0f480c3008a 0x23c04680090006) (w 0x32c34b87cd0326 0x6bc51340d9808a 0x82c3e6808f0f5a 0x36402286970326)))) (q (q (q (w 0x23c065808d0006 0x23602286970326 0x144a047c5351165 0x163c17140cb835a) (w 0x105c20c87b081b3 0x58609a862c8273 0x8da0d6c2bf0c39 0x18720dbc121057e)) (q (w 0x5f615f817d0572 0x164a0ebca651385 0x53c0d582dd0256 0x4ae2a982090416) (w 0x164c489854f1389 0x4ac119822b044a 0x8ac4e38592829f 0x28ec2d542138466))) (q (q (w 0x1e941a7814d0652 0x164c3fd8581020e 0x6843d9830f135e 0x24cc0ea81d703a6) (w 0x53c10980450c12 0x84c0e384868427 0x19a0a7c045029e 0x6640228043048a)) (q (w 0x15b429981cf08ba 0x5c40f6898d0f2a 0x11424382e10496 0x2ada0ccc16d029e) (w 0x4840cc80db008a 0x7b44c682c101ce 0x39e022848702e2 0x1143ca85470fd1))))) (q (q (q (q (w 0xc3c11e88468333 0x1020e7c171008a 0xd444c4213829e 0x105418687a50652) (w 0x41c0a688ab03e2 0x5b40b882c904ce 0x6640e7812105c6 0x237402280e70426)) (q (w 0x73c171812101b6 0x10c07382130332 0x12f42384035808a 0x151c45589c312ea) (w 0x164a073c5b3006a 0x41e01a82b9057e 0x1c74390888b0e49 0x36c20a8067111a))) (q (q (w 0xa143fd85870232 0x10c42380b3051a 0x41c4fc814f008a 0x5364b481c28233) (w 0x666310813b0d6d 0x17040a6824b052a 0x114021814f003a 0x46409085c1099e)) (q (w 0x2c43604119808a 0x664021414d8c6a 0x66602286b9008a 0x11f20e7c8e710f9) (w 0x24cc0d084bd0ee6 0x6ac0da81cf1336 0x22ec3fd41a1808a 0x17040d085930242)))) (q (q (q (w 0x41c08c819913f2 0x114021814f006a 0x18b40588a34806b 0x83c0ff801c8333) (w 0x6bc08c8ab9061e 0x166425e80b30372 0x1fec023830f029e 0x11442382d31366)) (q (w 0x53c0208035020e 0x5b43fc87c8806b 0x11e2d9804502e2 0xf9a059c1bd00cd) (w 0x1e6c0334107874e 0x6860f380668233 0x7120dac22b15fd 0x19a0bdc17b0302))) (q (q (w 0xa1451841bd812e 0x265a0e2c2df103e 0xb7c10681c50aa6 0x73e47e8066838b) (w 0x65e46d8787032d 0x16f20f3c22d131d 0x228437241f18b4e 0x1b9c37186470f26)) (q (w 0x84e0e58a6683ff 0x7bc3fe80410589 0x39e0738a510b0a 0x79e41c81e7094d) (w 0x79c160826f131d 0x6b40bf41e784ca 0x129a0d6c26503ce 0x4d40d685530b4e))))))) (q (q (q (q (q (q (w 0x6dc0bf41ad825e 0x99409a81ad0082 0x6b60b0862482ff 0x4d44c7837909f1) (w 0x5fc253811b0262 0xa2208dc2c10576 0x46c10180ff1626 0x4c602082028237)) (q (w 0x4c407f831b10f9 0x46e0bf811b0082 0x3fc144812f02f9 0x104101804101ff) (w 0x1a607f80688263 0xc6c259417d856a 0x1a42538463026e 0x89c116869282ff))) (q (q (w 0x5fc16082bb036f 0x263a0f3c13100d2 0x25c2a5854904a2 0x1be0378a0b08b2) (w 0x69c234818708c1 0x10fc41a88b70f4e 0x14cc15688cf0882 0x25b456e844d012e)) (q (w 0x1bc37784cd0d3a 0x1ac433586f50d92 0x157c0f381350ea2 0xb040be811b024a) (w 0x1a6098806902fe 0x1be11682270fdd 0x25e00f80a10085 0x46e20f84d50af1)))) (q (q (q (w 0x4c6457855110cd 0x60c12981fd0531 0x5fe3e0806682fb 0x19a010c4570041) (w 0x994033418784c2 0x7f62a5806683cf 0x19a10ac54f00cd 0x115c03342198a56)) (q (w 0x8863c48066843b 0x19a111c51508b9 0x151c03342378a46 0x9062a68066847b) (w 0xef2121c3b900cd 0x9ac03342458a2a 0x97e2a4806684a3 0x116a130c26d00cd))) (q (q (w 0x19f403342658a2a 0x9b6340806684d7 0x19a137c5e900cd 0x245c033427787ae) (w 0x31e063806684fb 0x91a13fc55d00cd 0x21fc03342478a2a 0xa2652f8066850b)) (q (w 0x19a146c8ab00cd 0x24a403342ad956a 0xb2648d8066858b 0x19a165ca9f00cd) (w 0x2bcc033426784ce 0xb4e2bd8066859f 0x19a16dcad700cd 0x219c033410f821e))))) (q (q (q (q (w 0xc062f0806685bb 0x19a049c09300cd 0x1f64033431789f2 0xcd63dd80668653) (w 0x19a04dc09b00cd 0x6ec033433b9092 0xd3e28a89328377 0x19a1b4c97300cd)) (q (w 0x86c033437f8f8a 0xe364cd80668437 0x19a088c11100cd 0x28ac033439990b6) (w 0x81e1038066876f 0x19a157c515055d 0x145422943b99292 0xf2e30f8066877b))) (q (q (w 0x19a1c2c38500cd 0x10c403343d78842 0x5de0bb806687cb 0x19a1fbc91300cd) (w 0xd4403341dd83ba 0x85e28a821686a3 0x18220fc51508bd 0x28403340618a2a)) (q (w 0xf3628a83cc8143 0x19a0ebc51503ad 0x14540cc412b8256 0x108632080668333) (w 0x19a0cbc19700cd 0x1a403340e781ce 0x25e04b806680d3 0x19a098c13100cd)))) (q (q (q (w 0x1e1436c40218042 0x10c63c980fc80cf 0x1fd2220c5f30e65 0x2004171445182da) (w 0x2bdc4e3445384fa 0x8b4113800a88af 0x1c641f9872488b7 0x21c080811288bb)) (q (w 0x44e2428a18810f 0x105e20b839114c1 0x105a0a0c14102c1 0xc1c225844705ce) (w 0x12bc22344178616 0x79435c445f8da2 0xb5e16b893c83cb 0x3b401dc03b0825))) (q (q (w 0x111c19b81390b1a 0x136405a80b90896 0x188409786b888c3 0x11a609486b888c7) (w 0x24aa236c1330d71 0x1ac415b893d1422 0x11b42ff80311056 0x118c23486431196)) (q (w 0x35449540318242 0xadc16b893d1422 0xc4090882b0d62 0xc423486428063) (w 0x11b42ff403188c6 0x1eac49d40318062 0x10441586b1056e 0x92c10c40d58242)))))) (q (q (q (q (q (w 0x11a610e83b685af 0x54a231c0d508c5 0x87c214446d843a 0x1bcc30a80810612) (w 0x1c0c39e868b0cb6 0x346068844707e6 0xc2636e863f0da1 0x129a214c23b0afd)) (q (w 0x11c609087c91122 0x101402184470331 0x1054219829b07da 0x13ac147828d148a) (w 0x10ce123819988e2 0x10543738a6b0085 0xa3c23884eb0b12 0x11ec407853688f7))) (q (q (w 0x1fac30a447b88e2 0x7423d86f30852 0x13ac0cc8471134e 0x231c1cb88268333) (w 0x10cc0cc84eb07ca 0x1e9453c4047808e 0x11c11c84eb0b12 0xc2c06886e68333)) (q (w 0x1b742e7845e81a3 0x11bc220865a8473 0x72410444298892 0x15ac4b883be8393) (w 0x16242c284eb0536 0x10a123c4eb048e 0x8ec20a828f01a2 0xd8c1ba8511041e)))) (q (q (q (w 0x161414683d9086e 0x11c0cc82470b12 0x11e0f084eb08e2 0xa4a068c38b0889) (w 0x129a00dc2950036 0x23e40204199873a 0x19e4099800e8477 0x91e24e837e801f)) (q (w 0x72147c3f31115 0x1b44077813f02fa 0x1cda09fc2030e32 0x18ac311817d875e) (w 0xd42e0813f025e 0x80c0228031024a 0x14cc16b4031882a 0xb5e1d78854827f))) (q (q (w 0x14b403a804f02b9 0x1fba027c23511f2 0x24fc14943639412 0x60e12981830372) (w 0x136439388610e49 0x168435c42938162 0xe760ea822286eb 0x107441484250c85)) (q (w 0xefe4468415136e 0x1b9a046c0d70119 0x1cca02fc13d00be 0xe7456440d787b6) (w 0x194433c413d8742 0x7c4fc83e6873b 0x294061802b0046 0x260a1ecc091074e))))) (q (q (q (q (w 0x5ac33a82850ece 0x3040b3816302d2 0xeec12283d107b2 0x19e20b1c091014a) (w 0x58c09a82030182 0x20e02280910106 0x772060c2a708b5 0x281404c884108b2)) (q (w 0x1a7c06082090392 0xa2a04cc89d0082 0xa7c1d981bb1232 0x2641d2832b054e) (w 0x10404882450776 0xb3a04cc083113a 0xe1a060c2a108b2 0x30410640998132))) (q (q (w 0x2641af804b0f9a 0x914041889d0082 0xe9c1f540838122 0x298c02040998646) (w 0xad41a940c1803e 0xccc04c80c082c7 0x30c05283bb063a 0x2660418091004e)) (q (w 0xc8c1d383eb0f41 0x24404180270132 0xec43ae4083814a 0x66408a80fc8133) (w 0x684080805704da 0x8344e581e90982 0x19841b0804113a6 0x9400180c5014a)))) (q (q (q (w 0x268404180c9004e 0xeec1e8831f048a 0x13040de40578122 0x1bca060c027070e) (w 0x45617780c38ed2 0x1b9c39a88bf0da1 0x3042858571022a 0x8341078233094e)) (q (w 0x272c01280a513a6 0x31402183a70082 0xf4402b881711ca 0x32412289a10776) (w 0x86a060c0830122 0x1e423f81dd88b2 0x834403822f0a16 0xd841c3804113a6))) (q (q (w 0x30401380250006 0x20c06480c500ae 0x2441dd831f048a 0x1e6012823a80af) (w 0x30600181dd100d 0x1bc15d82310229 0x2b6421841158082 0x1b4438c80ef023e)) (q (w 0x3044e58101022a 0x1bc15d84ab08fe 0x1044e983790462 0xc741e9805700f2) (w 0x9c4d083bb048a 0x10c0628003004a 0x2441d380a50192 0x7ec3d840258106)))))))) (q (q (q (q (q (q (q (w 0x1be4339871b0d9e 0x284c1ca841b084e 0x112408f844b078a 0x113c1298520804f) (w 0x15e2eb85b90cd2 0x262203cc31f0775 0x5ec14b408385fe 0x3063d588828123)) (q (w 0x204a062c2b9057e 0x11435c810f08ae 0x276c0aa872a8203 0xc3c399872f041e) (w 0x8340dc84b5089a 0xa5c0ba81010b5e 0xadc31680ab05ee 0x314022872d0d72))) (q (q (w 0xf72060c9b10182 0x113451440c58fca 0xfdc0dc8201096a 0x8944ed88830e56) (w 0x1ccc397820f0456 0x30657b80c08203 0xa5408f80eb0121 0x1bec39587fd0da2)) (q (w 0x2460f086b90e52 0x2ac04881170f1d 0x1ae443d82c10c5a 0x8cc0608121008a) (w 0x2bfc44140918b66 0x18b405580a881d7 0x1b444d88883056e 0x1ae402380c10242)))) (q (q (q (w 0x1cd2023c14f008a 0x10a055c04702e6 0x82c15b81750386 0x11c22880451106) (w 0x31438c41158466 0x1fa417f864f05e6 0x1cd405586d1022a 0x114048872d008e)) (q (w 0x21ec0eb812a808f 0xbdc05e89868123 0x200425b8011054a 0x14d406382090372) (w 0x16bc52d85330a7e 0x21ec39980910e6a 0x11c39781210df6 0x11439582cd0e5a))) (q (q (w 0xc343fe80c1061a 0x102c55b40118182 0xbf4327842d028e 0x16b400d824f02ca) (w 0x1bec33b83670b7e 0x119c09081f50e52 0x124455f80450d72 0x21842b28343078a)) (q (w 0x1cbc29a807b011e 0x6c0cd87328037 0x1cd400880c10e5a 0x3aa00dc0470b5e) (w 0x10c44a80db02ee 0x304090801b0aa6 0x6e02286b90022 0x8ac44182b90201))))) (q (q (q (q (w 0x237c1f5407b844a 0x225401c805d01e6 0x1ec11180430176 0x182c241833f071e) (w 0x83c1188501106a 0x1ae439486770036 0x1cbc0608121008a 0x16bc39a80110e5a)) (q (w 0x10a008c14f008e 0x48402286b9155a 0x4606080110da2 0x92c1f383a70231) (w 0x7200dc0b1052a 0x6c35c87cb13de 0xc84316844d068e 0xf54202870906d2))) (q (q (w 0x1cb411e857107da 0x99c146837b0996 0xbac552801c8037 0xad437381270416) (w 0xd1432786d1008a 0xf3c23981190496 0x232c190870904d6 0x125c24e872f0166)) (q (w 0xa341bd86d10036 0xd04067401b84ce 0x99a023c36b019a 0x2ec1f5405d882a) (w 0xadc041407b8dee 0x972041c233057a 0x1ea047c3150622 0x28a203dc3150622)))) (q (q (q (w 0xb2c4d4804d0912 0x87423681d505a6 0x24613b826e809b 0x189c04782b50e05) (w 0x1bec37b85eb015a 0x57203dc07b0d66 0x3ea047c26d04c2 0x12436c40ab8126)) (q (w 0x178c4e6819c817b 0x111c05486d08183 0x3164fc88808153 0x8410481cb1311) (w 0x90c190402185b6 0x112c1f88026818f 0x8f448f8446804f 0x33e14e83e6819b))) (q (q (w 0x1b943be83c30039 0x112a075c2bf0356 0x1c6402081018ab2 0x1c84383884f0712) (w 0xfd4225411581d6 0x1c641618100822f 0x1c8408a82790712 0x1d7a075c70701d6)) (q (w 0x18aa080c719057a 0xafc08086e5025a 0xafc10140eb81d6 0xbc03b41018586) (w 0x1040908137045a 0x1cd418b8280805f 0x111c0ab875680ef 0x14ea08ac44b110a)))))) (q (q (q (q (q (w 0x2854196840707aa 0x46616181ab07ae 0x1162093c27706d1 0x4661eb81270232) (w 0x2064360814d052d 0x1b9a095c0430efa 0x4ae021812b08f2 0x7440f84bd0b09)) (q (w 0xd2c1a882b30256 0x8f450a81270232 0xb0c08080eb07ae 0xfb41ba4119857e) (w 0x4041f68884824f 0x92c25c412b81d6 0x18b405882950632 0xafc093812b0dce))) (q (q (w 0x3ac08082c30232 0x4ec31d41278086 0x3ac02181270e6a 0x3aa093c1190586) (w 0xb0c31d87350276 0x49a095c1190e2e 0x1a3c20b41278566 0x4b603d86f50e7e)) (q (w 0x4de42783771219 0x1b7c3ab83490259 0x2404368412d8e6a 0x4b444281478dce) (w 0xfd43428624829b 0x5340a380430a5e 0x12540a3412d825a 0x1cd41a4844a828f)))) (q (q (q (w 0x4b44278389028e 0x10a096c8570a66 0x46c040414785a2 0x18d4223857d0d12) (w 0x51c317861b0c4a 0x10c42b8533033e 0xb5208dc07b0836 0x10c08d884f0712)) (q (w 0xafc08c81270566 0x3ac09581010586 0x273402f801c8237 0x4dc486824d09e6) (w 0x1da02fc16d109e 0x1cb4459830b0556 0x1cbc3be801d139a 0x4ac08d86e700be))) (q (q (w 0x14cc12f82b3025a 0xafc08c812710ae 0x7607581010586 0x1cd404c81a30de9) (w 0x10c1f988850eae 0xcec34c830a80bf 0x1b9c397872b0ec6 0x17e00e805f0d72)) (q (w 0x2214266833d128d 0x35c3a78755092a 0x17c39e875d0e66 0x17e03d801d139a) (w 0x10ec1fc88350131 0x34203bc1430726 0x17e4266810307e6 0x185c30a8a130c1a))))) (q (q (q (q (w 0x1de03d80770c1e 0x1bd4301839308e9 0xfc03b86f30dca 0x29c4e681ba807f) (w 0x642e440778436 0xfac1f8803901d2 0x1ec1d784d9023e 0x4c410a82dc814f)) (q (w 0x83c3fe86ce81a3 0x1c9c034830b1202 0x72c0f7817e8203 0x1e5457640218042) (w 0xdfc133823d076e 0xda2010c0210202 0x40422c8059126e 0x203c50140598dca))) (q (q (w 0x3ac0e0802100b2 0x10415d86e50ebe 0x11942a0402187da 0x9cc266838b119e) (w 0xe2419e801d032e 0xfb428289f713f2 0x2340a084470892 0x16603d841b008a)) (q (w 0x14bc1fa89010c49 0x11422c80a1012e 0x2404164852e812f 0x27e4154801d0376) (w 0x3ac21c86e281d7 0xfaa04bc045012e 0x5e2080c9f30522 0x114a081c2bd056e)))) (q (q (q (w 0x1b6208cc00501ee 0x1bbc00282ed0652 0x2b84377411b808a 0x287a093c72f008a) (w 0x11437787570236 0x4ae20a8a3e8237 0x34c0a28053010e 0x1bbc09a87210012)) (q (w 0xca436c872f008a 0x272002c109000a 0x2760a280530eee 0x144f4858f1039) (w 0x46c3aa872f0e22 0xa9c15882b5024e 0x12402040058212 0x114093800500ce))) (q (q (w 0x1602286ef031a 0x225409982f90c21 0x14360872f0206 0x2a6437740498e22) (w 0x4bc44a40678d82 0x1c4403380490c6a 0x1600286c10e5e 0x10ba024c07b0b2d)) (q (w 0x1ec2df40d380f6 0x42603d87b08207 0x163208dc07b0b85 0x1ec2c8412780f6) (w 0x4c603d8422825b 0x4a078c07b01e1 0x1ec040401380f6 0x18e03d80628103))))))) (q (q (q (q (q (q (w 0x2032c07b00c9 0x1ec09c400180f6 0x4de03d84608267 0x1bba023c07b008d) (w 0x4fc14a407b826a 0xa41c341398ace 0x4fe166801e8053 0x2320a0c63d003d)) (q (w 0x4a4031408d808a 0x5405a804880c7 0xa5428c83e68253 0x51605881438ace) (w 0x6419b836b0539 0x225408b84470072 0x45e05883e7025e 0x18415181870fdd))) (q (q (w 0xc0c889a5107a 0x4be111848080c3 0x1bd20a3c1270b29 0x250c3604135826a) (w 0x46c1ac8048829b 0x2bbc2088015076a 0x38e071811f081e 0x1b2208dc9ab0425)) (q (w 0x129a0a7c6e501de 0x1a0aac227044a 0x19440db83790782 0x1040908793094e) (w 0x8c40aa84b282af 0x57609082bd061e 0x3e003800b001d 0x8320b9c4f10e55)))) (q (q (q (w 0x1cd2072c20b01ca 0x8c0394135826a 0x6a40d8847e8047 0xfa419b844a82ef) (w 0x4c621381310102 0x1e9a0bcc0190091 0x3a408f4117822e 0x5c00c89f282f7)) (q (w 0x2234462852e802f 0x10f43158a3f09f6 0x5fe31686290886 0xc40c3c4490c59) (w 0x27e411e817f082a 0x1ea40d640318a66 0x23c427f418d8242 0x132c28d844f0a06))) (q (q (w 0x23fc2ef89ff0b12 0xebc0c384190206 0xfbc31789f70c56 0x5fc314862d07e2) (w 0x63429989f9047a 0xc631683490062 0x9cc1f6829b13f1 0xc631683490062)) (q (w 0x13ec2fd82530c45 0xacc310862b0c52 0xe40bc410393f2 0x17040bd811f07d6) (w 0x40c20c843f0102 0x186c317862b075e 0x27e415986290c5a 0x8f42aa80310c3a))))) (q (q (q (q (w 0x18b41a489f90a66 0x40e0be86288063 0x14bc3fd80d90b09 0xd2444680db0206) (w 0x27e401888570c5a 0x1054314862b07da 0x18b41a480310b0e 0xc4095858681b3)) (q (w 0x18a4311862d0692 0xc3c18080b28207 0x4840d682b90b66 0x163c14440b390ae) (w 0x52416241798552 0x16140bc80e70ff6 0x40c31540e7876e 0x161c06c80e70166))) (q (q (w 0xd2401883ed10ae 0xd6a018c9f90c5a 0x12408e80a7002e 0x18b4314861b01d2) (w 0x4242e5803d0c56 0x6b424a83650102 0xfc41f7862f008a 0x106c44683af10c6)) (q (w 0x18a4018862b0c5a 0xa54461852e807b 0xf431085c101de 0x18b420d888d01b6) (w 0xf631586290062 0x6b2028c0510b99 0x16404b40b381fe 0x166022862501d6)))) (q (q (q (w 0x16431085c10ab5 0x18ac31483710a5e 0xc601e80310c5a 0x6b44fc80ff0c59) (w 0x2cc31640318062 0x1664348530807b 0x37204bc2a90085 0x2ce00f88ef0282)) (q (w 0x10c0a084c304d1 0x107407140d9803e 0x2cc28280d90a62 0x10c1fd83ff0056) (w 0x19c4383870b0cde 0x27e401883f5012e 0x50402c40978692 0x1b8c00f805105c2))) (q (q (w 0xac2b98043008a 0xfd44fc8043012e 0xfd402182b30062 0xc2028c03113f2) (w 0x14438487190bb2 0x36c0e6826880b3 0xc44fc802b0736 0x1b4438480450dce)) (q (w 0x261204bc05100b2 0x1b4412580b38ed6 0x1ae40588059052a 0x1443848031012e) (w 0xacc05986b8812f 0x16427d86d10496 0x14cc02887090e32 0xfb44fc809710ae)))))) (q (q (q (q (q (w 0xc6c15f878a80a3 0x25e101805985e2 0x49401883f513f2 0x8f4073405180a2) (w 0x7c15980b384ce 0xbec10340dd8086 0x1b8c01583290a62 0x94417080db008a)) (q (w 0x3741a4801f0086 0xc41fa870713f2 0x6c22c40dd80a2 0x99c11e83b70136) (w 0x14400e82a91106 0x1cd200dc0dd13f2 0x1b9c00d80e39202 0x79406e86d1008a))) (q (q (w 0x37438c80310da2 0x94425c86e68037 0x3743848031008a 0x2612028c01b00a2) (w 0x1ae438480b10a8a 0xc400d805101d3 0x27e406e809701ba 0x48c1b580d28037)) (q (w 0xeac19b80c50a6a 0x28cc21587250d9e 0xf9c1f48303079a 0x7c10b801b09b2) (w 0xc600f8045015a 0x107c2e0814501c1 0x7c00d803100a3 0x25e26c87248063)))) (q (q (q (w 0x11423180b1028a 0x6c00f80310406 0x111c2cf87168063 0x1c543848707110a) (w 0x217401c8012818b 0x6c26c83030ce6 0x6c02280c5015a 0x14402140d3842e)) (q (w 0x118a028c01b01a6 0x80c02280350526 0x6c0188051024a 0x14600d80c48063) (w 0x19cc38d80130dc9 0x2b408f813b0072 0x4e02880450036 0x3c2028c2510971))) (q (q (w 0xf241f3840f015e 0xa0c17685430752 0x2bc02886d0815f 0xa0c2cd81650bda) (w 0xc2c18381a703c6 0x6c38c85690ace 0x1c2439486770062 0x11400986e70e66)) (q (w 0x842009c0450406 0x87403b405189ba 0x4c09d8042815f 0x1c6c08b86b6818b) (w 0x10c00d80c50ce6 0x41c09c40c58026 0x1ccc35c80b101a7 0x10c018801b018a))))) (q (q (q (q (w 0x221431d40138026 0x6c2e084d88063 0x22a058c62b0c52 0x58431580c5826e) (w 0x186c317801b0c5a 0x206a06ec6250c52 0x58431686390036 0x176a070c0130c4a)) (q (w 0x4c070863b0036 0x4c0d680130c5a 0x11400980b081c3 0x6c06940b181c2) (w 0x4c31086290c72 0x38402285c10162 0x192c15980d88027 0xac20a841d1206))) (q (q (w 0x4c00d8707088e 0x1c22015c7090086 0x1c1c38b801b110a 0xdac067402b8056) (w 0x111c19b80190072 0xf3438c83e9023e 0x2c626c86730e36 0x33e00d802b015a)) (q (w 0x99c15684150151 0x12409840d9847a 0x1024339871b0e32 0x21401c80a9072a) (w 0xfa400c811f07ce 0xe9c06c8399010b 0x6c08f80db07ce 0x33c01580ad0026)))) (q (q (q (w 0x38620a83ca81b3 0x216054805d0109 0x112c339871b008d 0x64074813b088e) (w 0x36408f803907d2 0x33c01580ad010a 0x1b3a015c01b0026 0x9641e1404789b2)) (q (w 0x2b64e687ee8153 0x71c2d4822105bd 0xb5c2d28132819f 0x111c225808b066e) (w 0x366101802a8117 0x1704021801b0161 0x33418c40e9808a 0x3a4022801b006a))) (q (q (w 0x3fc02c40cd8026 0xae01580d90026 0x4cc02cc435024d 0x37601580dc81b3) (w 0x10540738a3f0c45 0x18b4314823d04ce 0x74015862b035a 0x6c018801301ba)) (q (w 0xac31581ad0c5a 0x2214066863a8063 0x18ac018862d0036 0xac009803d0056) (w 0x10c24586e28027 0x64c1e1808c8037 0x392015c0130082 0x56406f4031820a))))))))) (q (q (q (q (q (q (q (q (w 0x23542e38223025a 0x179c19c8019030a 0xfac0bd803901b6 0x1ebc05d88950f02) (w 0x119c00980410056 0x10400d845d075e 0x195437340198026 0x64c018402b8d72)) (q (w 0xaa018c0130082 0x85c05d86b70116 0x6c05880a50062 0x6423380130082) (w 0x6e15a80128033 0x26b43f740318032 0xaec009403d8ff6 0x1fbc0e58872811b))) (q (q (w 0x23540a7810d011a 0x47c06d80130586 0x94c05386ce819b 0xa2c0ba829902b2) (w 0x47c086808d0fde 0x1db438c40dd8086 0x37c06680dc81bf 0x10408f80db007a)) (q (w 0x64161803108ce 0xc4c20940198026 0x12b408e80cd95de 0x2ec33180b9016a) (w 0x3a61ab840c81cf 0x12409380810266 0xfc407386bf086a 0x2e445186630d72)))) (q (q (q (w 0x641ef80bb016a 0x660188043042e 0x2ec451808b0d71 0x10c00c82170162) (w 0x82a00cc4670062 0x64c3e6869f093e 0x178c09740318026 0xfac2f381750646)) (q (w 0x2ec4bd8a9d1182 0x4c020803101aa 0x49433f83af094e 0x4f413a40318032) (w 0x94c16187ed007a 0x6c06a80bb052a 0x4c02087930062 0x20200cc019024a))) (q (q (w 0x82a018c43f01d2 0x7cc2de40d580de 0x11a074c013003e 0x10c2f386af0176) (w 0x2ec0a18096808f 0x3dc1314097827e 0x232417a806c81d7 0x8d41cf823b0afe)) (q (w 0x10a036c0130082 0xac448c40e981d2 0x2622078c013054e 0x3de00982a70656) (w 0x260a07fc0bb1289 0x40e00982c30576 0x3c600980f10081 0xc24438882d0dc9))))) (q (q (q (q (w 0x138c20a89e70a66 0x1e741aa8381034a 0x276407484df09ba 0x10400c8265037e) (w 0x1e043d741058026 0x25c4dd840e820f 0x45e1d7810701de 0x45c22e80970d6d)) (q (w 0x6fc4ec80e9008e 0x4c020801904ca 0x222204bc10501e2 0x1cda08bc6c704a6) (w 0x3a41d781170836 0x6413281bf13b2 0x70208bc0130082 0x40c16181170576))) (q (q (w 0x9944ec8105012e 0x3c400980410032 0x6fc4ec80e91556 0x4c020801904ca) (w 0x26cc056409781e2 0x276404b80f183aa 0x6413280130082 0x40e1588012812f)) (q (w 0x41600982a70fde 0x2d405c86630199 0x41c07784d90176 0x1c940d18720819b) (w 0x11c06686e508ba 0x4140df80e9095a 0x6413280970236 0x281a066c0130082)))) (q (q (q (w 0x3b409380650266 0x47c0bd8339064e 0x1abc05d83eb0162 0x1b6436a86d30cce) (w 0xebc009804103ea 0x4c161866480cb 0x3a408282bb0f02 0x9940df80970236)) (q (w 0x19400980410032 0x46c08281bf01d2 0x10400c8265012e 0x6ca066c0cd0026) (w 0x1b9436786b71146 0x46c08280cd01db 0x10400c8265012e 0x6fc0748aab0026))) (q (q (w 0x99404b811b020a 0x33600980410032 0x161c449802d0215 0xb8c43c82490182) (w 0x54c104838102de 0x3340ea89c9015a 0x10404b811b020a 0xb600c82650026)) (q (w 0x4c02081f912a5 0x2d405c8126812f 0x2bbc0948080819b 0x4a040c08b014e) (w 0x1fbc020410b854e 0x28640ec41178026 0x42c08b411d8906 0x10d404041038206)))))) (q (q (q (q (q (w 0x1f3c3a086d501de 0x25a08bc67b0e3a 0x4c08182b50032 0x16f40e9823e812f) (w 0x712074c01301d2 0xfcc15a85d303a6 0x2c400985bd017e 0x8e01185bd014a)) (q (w 0x2fe00983c30081 0x1bca065c22f0195 0x11c3d7845d0f06 0x249c023c04307e6) (w 0x4c020801911da 0x3e2081c0970006 0x12c081844b0c9a 0x4c020800311da))) (q (q (w 0xe00c80970086 0x6400988ed0081 0x1a025c02d03be 0x11c161804b0576) (w 0x11e00180970026 0x77c00c809711d9 0x4c020802d0006 0x162408e850c8097)) (q (w 0x5d4014836106e6 0x10541c4804b100e 0x2c4223844b075a 0x4c0208003008e) (w 0x25c021802d0032 0xa2c30283ac8007 0x16242bf81d9004e 0x120c1c48449082a)))) (q (q (q (w 0x21640f6850f0a22 0x4c02080030452 0x25c021802d0032 0x8140c787188007) (w 0xc013c6d10d72 0x25c021802d0032 0x47c06d803c8007 0x1c741d680a68053)) (q (w 0xd5c08440478cf6 0x5c0bd812703b6 0x2ec1d784350372 0x11740e2874f0d16) (w 0x5e10b80430f5e 0xa1c21a827b0001 0x2e433186bf0cca 0xf7c45180bb016a))) (q (q (w 0x10400b82c30052 0xfc416680430026 0x602183f307de 0x2d433180d90d7d) (w 0xf8c021897b1146 0x111c07c8325064e 0x11c000804b8162 0x10451c8043042e)) (q (w 0x6400180970026 0x25c021802b005a 0x2d405c80588003 0x1a2c1d78a3f0266) (w 0x179c22e80c30e9e 0xad400f83f107e6 0xe01682170026 0x161c1d7844f1159))))) (q (q (q (q (w 0x10541ed87250e9e 0x1a0c062872080b3 0x16204bc217051e 0xc2238097056a) (w 0x85c009801f022e 0xe00c802d0002 0x1b8c07481c71041 0x4c011804080b3)) (q (w 0x30e15a81c48047 0x3160e3801307e6 0x30a045c08b0e39 0x71c062808b012e) (w 0x85c00180590046 0x6400080130082 0xad43b14003805a 0x1cbc05f8175055e))) (q (q (w 0x400980030dce 0x3ca001c02d0032 0x1484350803906de 0x94c44a80ff0302) (w 0xe60a683bc8047 0x1afc37687830dad 0x198c06640598e3e 0x28fc3b38133086a)) (q (w 0x85c1d78065031e 0x1960218047089e 0x19cc36780230d6d 0x85c02c844f00ca) (w 0xc01c8043008e 0x2b1400c802d0002 0xb400c80010072 0x6401380030086)))) (q (q (q (w 0x60018043005a 0x4c05d82c30051 0x120c1f080288047 0x9e1f6857110ae) (w 0x9c35b8533148d 0x10400b802308aa 0xfbc1f880430026 0x10c023800107e6)) (q (w 0x12c00c8003005a 0xb400c8217008e 0x10c01580030086 0x276408d40018006) (w 0x9940098041020a 0x240ef40038032 0x23241cf836d009e 0xfcc0b140098026))) (q (q (w 0x1ea00bc1250026 0xd4c14781f10012 0x5c26c80a5056a 0x19fc2788793094e) (w 0x6400980410006 0x5e00081250242 0x3941a981750225 0x10439782a7056a)) (q (w 0x6439580010026 0xe00b80030e5a 0xc11a836d01ed 0x4c0208793094e) (w 0x25ea001c0010242 0x5e231835307e6 0x4c15d88570fdd 0x1ddc1ae88a8804f))))))) (q (q (q (q (q (q (w 0xfb4201840501f2 0x258429980268053 0x9c07887ec804f 0x7ac1d780170052) (w 0x4c02084a70cfe 0x40018463024a 0x10d40248030802f 0x954080832712f6)) (q (w 0x85c1d7828702b2 0x118c09284f10cfe 0x400b87490006 0x37c0c140178032) (w 0x5c00184630fda 0x9e00080130082 0x304056809f08ed 0xa600981eb0bc6))) (q (q (w 0x4241ab88e30819 0x146c12a8127078e 0x1cb41028287086a 0xc9419380270052) (w 0x28cc1d783ed07d6 0x1e4c25380bb0cfe 0x49409080130082 0x19dc000800308c6)) (q (w 0x6400b872b0e52 0x224414840e8003 0x11402183af0d72 0x11402188950002) (w 0x47a001c4010002 0x204420080031146 0x11400980830466 0xec04040038002)))) (q (q (q (w 0xebc0ad86b9021a 0x225405380de802f 0x85c0ad80170176 0x286a00bc043075e) (w 0x11435c8043075e 0xbfc49d40198002 0x1abc00c8643056e 0x6600080450026)) (q (w 0xadc17f82bd1305 0x6405d878101fa 0x402280430026 0xe1c3f384c68033) (w 0x154c30c85b711d6 0x4c01a815303aa 0x228c07e40278002 0x702014c001008a))) (q (q (w 0xa415b82ff057a 0x400980270032 0x3400740038006 0xaf40cc852705fe) (w 0x3e0908ab10026 0x4a001c0010006 0xb0c06e4019856e 0x5c45180b108ba)) (q (w 0x119c02280430026 0x5e00080030022 0x402281c7069d 0xadc420834e804f) (w 0xa600080450026 0x400b8027036a 0x4009801102ba 0xe00980410006))))) (q (q (q (q (w 0x2ec45183bf0d71 0x40228043023e 0x39c02b40178802 0x1c33283af0ece) (w 0x220c0058983001a 0xadc17f82bd0382 0x40228043002e 0xe00980410006)) (q (w 0x1e009800f0081 0xc01382bd0051 0x4c0208001000e 0x1abc03186428003) (w 0x228c35d86630d72 0x100400f811f0176 0x392005c10b0007 0x4c020800d8326))) (q (q (w 0x125c4fe400b8016 0x2e0058002801f 0x72413f826102d1 0x269c114845900e6) (w 0x419581bb0f22 0x195c147865a802f 0x9e00f846b0ca6 0x5c013846b0c9d)) (q (w 0xad400980410472 0x2c00180130216 0x7dc145400b83fe 0x36085800c804f) (w 0x6ea014c0130082 0x64c0858001004e 0x2f2013c0130082 0x1b5436e85e71116)))) (q (q (q (w 0x452016c0130082 0x89c0f785890132 0x9fa018c0130082 0x163c13084590b12) (w 0x724104815f0396 0x6ec51f84150062 0x400980410562 0x16c10f81468073)) (q (w 0xf94190809d0c16 0x19dc394873500aa 0x18415881bb0072 0x2d417682e705d2) (w 0x1d9c1838015014a 0x5c016801f0002 0x1c8200ac0130082 0x1c74392845d1116))) (q (q (w 0x42c00b801f002a 0x4c020800b0052 0x1bcc14786ee802b 0x5c00a86e70dd6) (w 0x7c00980410216 0x34a00ac01b0052 0x1abc36e85e70176 0x1b1a00bc01f0002)) (q (w 0x2ec1b88a3f01c2 0x400b87670056 0x3d200dc0ed003e 0x1b0419180370722) (w 0x95c23f838d100e 0x433283630316 0xa633186bb003e 0x1624018858f0411)))))) (q (q (q (q (q (w 0x112c014816d148a 0x28fc3d786c7082a 0x2bbc05d80b906e2 0x5c07787670056) (w 0x6c00f80130082 0x31c0b5401781da 0x6fc26f8ac91066 0x6e000821d01a2)) (q (w 0xa644288950d8d 0xf2c10a8469021d 0x1e04358402d8002 0xa43c187ae8063) (w 0x7c01880ef003e 0x24440d8820a8053 0x87408d81bb0316 0x5400b40318002))) (q (q (w 0x1b2405d80a8802f 0x7c00980410d5e 0x409583ca806f 0x68412083968073) (w 0x8bc02883830196 0xee00089a70376 0x1e0435e888b0d89 0xe401d810700ce)) (q (w 0x7c00980410052 0x5401b80ef002e 0x5e00a801f0056 0x1b9435b88a30151) (w 0x540098041002e 0x23400781ba802f 0x1b1a007c001003a 0xa61b88a3f00ba)))) (q (q (q (w 0x1544658405048d 0xe6000801304ce 0xa600087810051 0x1b9201dc0e30dcd) (w 0xe401d80290746 0x7400f808d0376 0x2c00a8017006e 0x11640de400b8002)) (q (w 0x11e000823d0136 0xa445180210109 0x2340dd80470076 0x5c00e80370016) (w 0x400f8013002a 0x116404787768017 0x724105801580ea 0x6ec037805303d6))) (q (q (w 0x1ac34f80270216 0x43c981210082 0x2200bc013094e 0xfcc069401b8036) (w 0xb62010c0bb0002 0x1b9c176830515ea 0x6c01681350042 0x129c3c981210082)) (q (w 0x1fb433f80ef0026 0x2c00b846306a6 0x62c163401b803e 0x10400d806f0416) (w 0x2c00b8013094e 0x10403680088037 0x12f447640098026 0xedc3bb84bb065e))))) (q (q (q (q (w 0x8541f284211196 0x1ea010c0010796 0x1a8419d4027851e 0x1cbc1768763060a) (w 0xd4c00080270dce 0x43a013c17308c6 0x9c2010c0010042 0x9c09a802100de)) (q (w 0x118c05d801b0012 0x48400f8041002e 0x1fb400984a70f26 0xbb441840098016) (w 0x21c00286e7082a 0x7241ce813500d2 0x1d444e8803900a6 0x234018806f0376))) (q (q (w 0x1e4c0908041001e 0x19fc0778013094e 0x2400e800b0fda 0x540ce40058002) (w 0xf0402981eb0392 0x23403781bb0416 0x129c004801d000a 0x10400581210f26)) (q (w 0x64002c0010026 0x1402280028013 0xbfc15e81ba8007 0x10400080090006) (w 0x1400380050026 0x85408885868007 0x28e417240058002 0x111a004c257000a)))) (q (q (q (w 0x1f94005c04300fa 0x243c9800d001f 0x2600980410006 0xc0068005001d) (w 0xb1a007c0130082 0x560098041001a 0x5e00980d50081 0x1dfc21e843b0925)) (q (w 0x3402184290016 0x1e4c00480130082 0x4c020818b002e 0x3c00a8793001e) (w 0x104422e40098f26 0x158a00ac4470086 0x14cc00a80d707e6 0xd541b080790432))) (q (q (w 0x142c24184a7070e 0x27440ca847f046a 0x149418b80db0662 0x3ac002821d066a) (w 0x34021821b03ce 0x412b80090006 0x6ea002c0130082 0x412b80051472)) (q (w 0x1600980410006 0x11fc1a681d10955 0x149418b8331032a 0x56000804d02de) (w 0x5e0e383a1062d 0x5600a80010376 0xc5c19881770311 0x2400280150033)))))))) (q (q (q (q (q (w 0xc00980410002 0x40b78334800b 0x4c15d80048013 0x400e80b28037) (w 0x15c411b82de803f 0x11cc47d81c70002 0x71c1d08793019e 0x1f94000801d0376)) (q (w 0x4c020801b003e 0xee200fc003000a 0x4c06480a300e2 0x24c0e740218002) (w 0x15bc04840278002 0x9c0a880330042 0x400e81bb038e 0x169c00180130082))) (q (q (w 0x71c1d0801f00fe 0x10415a801b0376 0x1400e80130006 0x5c020401b8002) (w 0x6c04681bb0026 0x4002801d0006 0x3ec2de80b6800b 0x1a5410c8095004a)) (q (w 0x86c0f3845904b6 0x5e000801302e2 0x8244e08a7501f5 0x6ec0e387b7016e) (w 0x116200bc0170002 0x6e00080a106fa 0x5c00fc9cd08b1 0x59c0d781888043)))) (q (q (q (w 0x2ac13e80130082 0x5c00d80b70042 0xc00980410002 0x5c0204021800a) (w 0x52a00bc0030026 0x96000821b03ce 0x940dd87b7058d 0x4c0208003000a)) (q (w 0x8c35840278002 0x130c0ab80430616 0x1edc1048a75041e 0x8401281bb038e) (w 0xc0098041000a 0xff2011c0270002 0x9e10784a90a66 0x9c02f803f0e41))) (q (q (w 0x6241bc820f045e 0x67c012815702ce 0x2dc00f8077003a 0xc00280230036) (w 0x46400980410002 0x10400180210002 0x219435c40058026 0x1043c98719001a)) (q (w 0x8600287090026 0x274411a84a7023d 0x23418b80db002a 0x3435c80bb0012) (w 0x4c02080030002 0x2601080050e12 0x220c27781c70741 0x4c0208009007a))))) (q (q (q (w 0x6401080050006 0xc00980410042 0x55444a40098002 0x71c3db82090d72) (w 0x1c2401e888301b6 0x4c0208003004a 0x92c136802e801b 0x7c05d82950056)) (q (w 0x24006801b0d72 0xc00980410002 0x3a002c0050e12 0xc000838503fa) (w 0x2a004c005000e 0x11400481bb003a 0x400980410aa6 0x1401a87e5000e))) (q (w 0x405740078006 0x2652680128003 0x2400080070021 0x4c0208003000a) (w 0x415e80168003 0x4c02080050012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h15 h31 h55 h59 h61 h64 h79 h92 h94 h95 h97 h103 h111 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1156,Z2242,Z3902⟩,⟨(R u1 Z421 1),(R u18 Z1305 18),(R (R Z2646 u119 119) u123 123),Z4008⟩,⟨(R (R Z670 u79 79) u109 109),Z1606,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4097⟩,⟨Z937,(R u111 (R u103 Z1986 103) 111),Z3220,Z937⟩⟩,⟨⟨(R u65 Z117 65),Z1200,Z2339,Z3923⟩,⟨Z498,Z1381,Z2690,Z4026⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4129 u109 109)⟩,⟨(R u18 Z971 18),Z2053,Z3445,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1227,Z2450,Z3943⟩,⟨Z546,(R u92 Z1439 92),Z2745,Z4046⟩,⟨Z796,(R u34 Z1812 34),Z2989,Z4153⟩,⟨Z1038,(R u34 Z2122 34),Z3639,Z1038⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1265,(R u34 (R u18 Z2557 18) 34),Z3982⟩,⟨(R u15 Z621 15),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2783,Z4065⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1903 u97 97) u109 109),Z3085,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1076,Z2179,Z3800,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2283,(R Z3908 u109 109)⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2655,Z4012⟩,⟨Z704,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2898,(R (R Z4115 u107 107) u112 112)⟩,⟨Z949,Z2011,(R (R (R Z3227 u94 94) u125 125) u128 128),Z949⟩⟩,⟨⟨(R u65 Z130 65),Z1212,Z2344,(R Z3929 u107 107)⟩,⟨(R u15 Z517 15),(R u92 Z1424 92),(R Z2697 u114 114),Z4031⟩,⟨(R u15 Z781 15),(R Z1768 u39 39),(R (R Z2960 u123 123) u125 125),(R Z4133 u112 112)⟩,⟨(R u82 Z997 82),Z2065,Z3496,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1234,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3947⟩,⟨(R (R Z564 u79 79) u107 107),(R u92 Z1444 92),(R (R Z2752 u119 119) u125 125),Z4050⟩,⟨Z817,(R u98 Z1828 98),Z2994,Z4157⟩,⟨Z1052,(R u34 Z2134 34),Z3651,Z1052⟩⟩,⟨⟨(R u7 Z363 7),Z1273,Z2597,Z3986⟩,⟨(R u15 Z631 15),Z1502,Z2793,Z4071⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),(R u82 Z902 82)⟩,⟨(R u82 Z1103 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3823,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z88,Z1184,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3914⟩,⟨(R u65 Z447 65),Z1355,Z2665,Z4016⟩,⟨(R Z720 u94 94),(R u34 (R u1 Z1663 1) 34),(R (R Z2909 u119 119) u128 128),(R Z4120 u107 107)⟩,⟨Z960,Z2028,Z3319,Z960⟩⟩,⟨⟨Z185,Z1216,Z2374,Z3934⟩,⟨Z522,(R u92 Z1428 92),Z2710,Z4035⟩,⟨(R u15 Z785 15),(R u103 Z1791 103),(R (R Z2964 u123 123) u125 125),(R Z4138 u112 112)⟩,⟨(R u82 Z1009 82),Z2077,Z3553,(R u82 Z1009 82)⟩⟩,⟨⟨Z276,Z1247,Z2511,Z3953⟩,⟨(R u92 Z599 92),Z1453,Z2761,(R Z4056 u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1839 98),Z3001,Z4161⟩,⟨Z1059,(R u98 Z2151 98),Z3691,Z1059⟩⟩,⟨⟨(R Z401 u71 71),Z1282,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3996 u107 107)⟩,⟨Z637,Z1509,(R Z2802 u114 114),Z4076⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),Z2228,Z3866,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1191,Z2331,Z3918⟩,⟨Z455,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2679,Z4020⟩,⟨(R u15 (R u7 Z726 7) 15),(R u34 (R Z1729 u2 2) 34),Z2922,(R (R Z4124 u109 109) u112 112)⟩,⟨Z964,(R u103 Z2041 103),Z3327,Z964⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1223,(R (R Z2378 u109 109) u112 112),Z3938⟩,⟨(R u15 Z530 15),(R u92 Z1433 92),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4041 u112 112)⟩,⟨Z792,(R u34 Z1801 34),Z2969,Z4145⟩,⟨Z1023,Z2100,Z3613,Z1023⟩⟩,⟨⟨(R Z298 u66 66),Z1259,(R (R Z2537 u97 97) u114 114),Z3958⟩,⟨Z613,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2778,Z4061⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,(R Z3013 u114 114),Z4165⟩,⟨Z1069,(R u98 Z2160 98),Z3765,Z1069⟩⟩,⟨⟨Z405,Z1287,(R (R Z2641 u119 119) u123 123),(R Z4000 u112 112)⟩,⟨Z652,Z1515,Z2871,(R Z4083 u109 109)⟩,⟨Z924,(R u98 Z1944 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z924⟩,⟨(R u7 Z1132 7),Z2235,Z3898,(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1176 u71 71) u95 95),Z2265,Z3903⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),Z2647,Z4009⟩,⟨Z671,Z1620,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4099⟩,⟨Z938,(R u111 (R u103 Z1989 103) 111),(R (R Z3224 u125 125) u128 128),Z938⟩⟩,⟨⟨(R u65 Z118 65),Z1202,Z2341,Z3924⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),Z2691,Z4028⟩,⟨(R u15 Z778 15),Z1746,Z2947,(R Z4130 u109 109)⟩,⟨(R u18 Z974 18),Z2056,Z3488,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1228,Z2453,Z3944⟩,⟨(R (R Z560 u79 79) u107 107),(R u92 Z1440 92),(R (R Z2747 u119 119) u125 125),Z4047⟩,⟨Z797,(R u34 Z1813 34),Z2990,Z4154⟩,⟨Z1039,(R u34 Z2125 34),Z3641,Z1039⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z1267,(R u34 (R u18 Z2560 18) 34),Z3983⟩,⟨(R u15 Z622 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2787,(R Z4068 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R (R (R Z3092 u59 59) u64 64) u188 188),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1087 18),Z2185,Z3813,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2285,(R Z3909 u112 112)⟩,⟨(R u65 Z441 65),(R u92 (R u82 Z1328 82) 92),Z2656,Z4013⟩,⟨Z706,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2904,(R Z4116 u107 107)⟩,⟨Z950,Z2025,(R (R Z3229 u94 94) u128 128),Z950⟩⟩,⟨⟨(R Z139 u71 71),Z1213,Z2345,(R Z3930 u109 109)⟩,⟨(R u15 Z518 15),(R u92 Z1425 92),(R Z2699 u114 114),Z4032⟩,⟨(R u15 Z782 15),(R Z1769 u39 39),(R (R Z2961 u123 123) u125 125),(R Z4135 u112 112)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2067,Z3498,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z3950 u107 107)⟩,⟨Z565,(R u92 Z1446 92),Z2753,Z4051⟩,⟨Z820,(R u98 Z1836 98),Z2995,Z4158⟩,⟨Z1053,(R u34 Z2135 34),Z3661,Z1053⟩⟩,⟨⟨Z395,Z1274,Z2598,Z3987⟩,⟨(R u15 Z632 15),Z1503,Z2794,Z4073⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),Z3111,(R u82 Z903 82)⟩,⟨(R u82 Z1108 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3848,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1187,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3915⟩,⟨(R u65 Z449 65),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2671,Z4017⟩,⟨(R Z721 u94 94),(R u34 (R u1 Z1666 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4121 u107 107)⟩,⟨Z961,Z2031,Z3321,Z961⟩⟩,⟨⟨(R Z190 u66 66),Z1217,Z2375,Z3935⟩,⟨(R u15 Z524 15),(R u92 Z1429 92),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4036⟩,⟨(R u15 Z786 15),(R (R Z1796 u97 97) u107 107),Z2965,(R Z4139 u112 112)⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2080,Z3559,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z287,Z1248,Z2512,Z3955⟩,⟨(R u92 Z603 92),Z1464,Z2762,Z4057⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1841 98),Z3003,Z4162⟩,⟨Z1063,(R u98 Z2152 98),Z3704,Z1063⟩⟩,⟨⟨(R Z402 u71 71),Z1283,Z2624,(R Z3997 u109 109)⟩,⟨Z638,Z1510,(R Z2804 u114 114),Z4077⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1937 98),Z3177,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R Z1126 u94 94),Z2229,Z3868,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,Z2332,Z3920⟩,⟨(R Z484 u2 2),(R u92 Z1369 92),Z2680,(R Z4023 u107 107)⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1735 98),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4125 u109 109)⟩,⟨Z966,(R u103 Z2043 103),Z3328,Z966⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1224,(R (R Z2379 u109 109) u112 112),Z3939⟩,⟨(R u15 Z531 15),(R u92 Z1436 92),Z2732,Z4042⟩,⟨Z793,(R u34 Z1802 34),Z2972,Z4147⟩,⟨Z1025,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3632,Z1025⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1260,(R (R Z2538 u97 97) u114 114),Z3959⟩,⟨Z618,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2779,Z4062⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1875 u39 39),(R Z3015 u114 114),Z4166⟩,⟨Z1070,(R u98 Z2163 98),Z3773,Z1070⟩⟩,⟨⟨(R u1 Z411 1),Z1288,(R (R Z2642 u119 119) u123 123),Z4005⟩,⟨(R (R Z666 u79 79) u109 109),Z1516,Z2875,(R Z4085 u112 112)⟩,⟨Z926,(R u98 Z1948 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z926⟩,⟨(R u7 Z1135 7),Z2236,Z3899,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1177 u95 95) u119 119),Z2269,Z3904⟩,⟨(R u1 Z424 1),(R u92 (R u82 Z1316 82) 92),Z2652,Z4010⟩,⟨Z681,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4101⟩,⟨Z940,(R u111 (R u103 Z1995 103) 111),(R (R (R Z3225 u94 94) u125 125) u128 128),Z940⟩⟩,⟨⟨(R u65 Z128 65),Z1210,Z2342,Z3925⟩,⟨Z512,(R u92 Z1421 92),Z2692,Z4029⟩,⟨(R u15 Z779 15),Z1754,Z2948,(R Z4131 u109 109)⟩,⟨(R u18 Z982 18),(R Z2063 u112 112),Z3493,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1229,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3945⟩,⟨(R (R Z561 u79 79) u107 107),(R u92 Z1441 92),(R (R Z2748 u119 119) u125 125),Z4048⟩,⟨Z814,(R u98 Z1826 98),Z2991,Z4155⟩,⟨Z1044,(R u34 Z2128 34),Z3642,Z1044⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1268,(R u34 (R u18 Z2561 18) 34),Z3984⟩,⟨Z628,(R (R Z1499 u95 95) u125 125),Z2788,(R Z4069 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1089 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3816,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3910⟩,⟨(R u65 Z443 65),(R u92 (R u82 Z1329 82) 92),Z2657,Z4014⟩,⟨(R Z718 u94 94),(R u92 Z1649 92),(R (R Z2906 u119 119) u128 128),(R Z4118 u107 107)⟩,⟨Z952,Z2026,Z3317,Z952⟩⟩,⟨⟨Z172,Z1214,Z2351,(R Z3931 u112 112)⟩,⟨(R u15 Z519 15),(R u92 Z1426 92),Z2700,Z4033⟩,⟨(R u15 Z783 15),(R u103 Z1778 103),(R Z2962 u123 123),(R Z4136 u112 112)⟩,⟨(R u82 Z1000 82),Z2070,Z3505,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z244 u71 71),Z1236,Z2488,(R Z3951 u109 109)⟩,⟨(R (R Z588 u28 28) u140 140),Z1447,Z2755,(R Z4054 u107 107)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1837 98),Z2997,Z4159⟩,⟨Z1057,(R u98 Z2145 98),Z3670,Z1057⟩⟩,⟨⟨Z399,Z1277,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3988⟩,⟨(R u15 Z633 15),Z1504,Z2795,Z4074⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),(R u92 Z3112 92),(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),Z2223,Z3849,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1189,Z2329,Z3916⟩,⟨(R u65 Z450 65),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2673,Z4018⟩,⟨(R Z722 u94 94),(R u34 (R u1 Z1668 1) 34),Z2912,(R Z4122 u107 107)⟩,⟨Z962,(R Z2034 u39 39),Z3323,Z962⟩⟩,⟨⟨(R Z191 u66 66),Z1218,(R (R Z2376 u109 109) u112 112),Z3936⟩,⟨(R u15 Z525 15),(R u92 Z1430 92),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4039 u107 107)⟩,⟨(R u15 Z787 15),Z1799,Z2966,(R Z4140 u112 112)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2083,Z3560,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z288,Z1251,Z2513,Z3956⟩,⟨(R u92 Z605 92),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2767,Z4059⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z3004,Z4163⟩,⟨Z1064,(R u98 Z2154 98),Z3745,Z1064⟩⟩,⟨⟨(R Z403 u71 71),Z1285,Z2630,(R Z3998 u109 109)⟩,⟨Z643,Z1512,(R Z2805 u114 114),Z4078⟩,⟨Z917,(R u98 Z1942 98),Z3194,Z917⟩,⟨Z1129,Z2230,Z3895,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1197,Z2333,Z3921⟩,⟨Z486,(R u92 Z1370 92),Z2681,(R Z4024 u109 109)⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1736 98),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4127 u109 109)⟩,⟨Z967,(R u103 Z2044 103),Z3385,Z967⟩⟩,⟨⟨(R u1 Z212 1),Z1225,Z2446,Z3941⟩,⟨Z532,(R u92 Z1437 92),Z2733,Z4044⟩,⟨Z794,(R u34 Z1810 34),Z2977,Z4149⟩,⟨Z1027,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3633,Z1027⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1262,(R (R Z2539 u97 97) u114 114),Z3960⟩,⟨(R u15 Z619 15),Z1490,Z2781,Z4063⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1881 103),(R Z3017 u114 114),Z4167⟩,⟨Z1072,Z2172,Z3774,Z1072⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1293 18),(R Z2643 u119 119),Z4006⟩,⟨(R (R Z667 u79 79) u109 109),Z1520,Z2878,Z4093⟩,⟨Z934,(R u98 Z1949 98),(R (R (R Z3200 u61 61) u64 64) u190 190),Z934⟩,⟨(R u7 Z1141 7),Z2240,Z3900,(R u7 Z1141 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1178 u71 71) u119 119),(R (R Z2271 u107 107) u112 112),(R Z3907 u107 107)⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),Z2653,Z4011⟩,⟨Z701,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2897,(R (R Z4114 u107 107) u109 109)⟩,⟨Z948,(R (R u103 (R Z2007 u71 71) 103) u119 119),(R (R (R Z3226 u94 94) u125 125) u128 128),Z948⟩⟩,⟨⟨(R u65 Z129 65),Z1211,Z2343,Z3926⟩,⟨(R u15 Z513 15),(R u92 Z1423 92),(R Z2696 u114 114),Z4030⟩,⟨(R u15 Z780 15),Z1766,(R (R Z2959 u123 123) u125 125),(R Z4132 u109 109)⟩,⟨(R u18 Z983 18),Z2064,Z3495,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1231,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3946⟩,⟨(R (R Z563 u79 79) u107 107),(R u92 Z1442 92),(R (R Z2750 u119 119) u125 125),Z4049⟩,⟨Z815,(R u98 Z1827 98),Z2992,Z4156⟩,⟨Z1051,(R u34 Z2131 34),Z3644,Z1051⟩⟩,⟨⟨Z353,Z1271,Z2594,Z3985⟩,⟨(R u15 Z630 15),Z1501,Z2789,(R Z4070 u112 112)⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),(R u82 Z901 82)⟩,⟨(R u18 Z1094 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3817,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1182,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3913⟩,⟨(R u65 Z446 65),Z1341,Z2664,Z4015⟩,⟨Z719,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2907 u119 119) u128 128),(R Z4119 u107 107)⟩,⟨Z953,Z2027,Z3318,Z953⟩⟩,⟨⟨Z184,Z1215,Z2354,Z3932⟩,⟨Z521,(R u92 Z1427 92),Z2706,Z4034⟩,⟨(R u15 Z784 15),(R u103 Z1779 103),(R Z2963 u125 125),(R Z4137 u112 112)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2076,Z3517,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z275,Z1239,Z2499,(R Z3952 u112 112)⟩,⟨(R (R Z590 u28 28) u140 140),Z1452,Z2757,(R Z4055 u109 109)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1838 98),Z2998,Z4160⟩,⟨Z1058,(R u98 Z2148 98),Z3690,Z1058⟩⟩,⟨⟨(R Z400 u71 71),Z1280,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3995 u107 107)⟩,⟨(R u15 Z634 15),Z1507,Z2799,Z4075⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R u92 Z3113 92),(R u82 Z907 82)⟩,⟨(R u82 Z1115 82),Z2224,Z3854,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1190,Z2330,Z3917⟩,⟨(R u65 Z452 65),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2678,Z4019⟩,⟨(R Z723 u94 94),(R u34 (R u1 Z1669 1) 34),Z2921,(R Z4123 u107 107)⟩,⟨Z963,(R u103 Z2040 103),Z3325,Z963⟩⟩,⟨⟨Z194,Z1222,(R (R Z2377 u109 109) u112 112),Z3937⟩,⟨(R u15 Z529 15),(R u92 Z1432 92),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4040 u109 109)⟩,⟨Z791,(R u34 Z1800 34),Z2968,Z4143⟩,⟨(R u82 Z1012 82),Z2086,Z3602,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1256,Z2525,Z3957⟩,⟨(R u92 Z608 92),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2776,Z4060⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,Z3010,Z4164⟩,⟨Z1065,(R u98 Z2157 98),Z3756,Z1065⟩⟩,⟨⟨(R Z404 u71 71),Z1286,Z2636,(R Z3999 u112 112)⟩,⟨Z650,Z1513,Z2859,(R Z4081 u107 107)⟩,⟨Z922,(R u98 Z1943 98),Z3195,Z922⟩,⟨Z1130,Z2233,Z3896,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1199,Z2337,Z3922⟩,⟨Z497,(R u92 Z1375 92),Z2682,(R Z4025 u112 112)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z1739 98),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4128 u109 109)⟩,⟨Z970,(R u103 Z2047 103),Z3412,Z970⟩⟩,⟨⟨(R u1 Z213 1),Z1226,Z2448,Z3942⟩,⟨Z541,(R u92 Z1438 92),Z2736,Z4045⟩,⟨Z795,(R u34 Z1811 34),Z2978,Z4151⟩,⟨Z1037,(R u34 Z2119 34),Z3635,Z1037⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1264,(R u34 (R u18 Z2551 18) 34),Z3981⟩,⟨(R u15 Z620 15),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2782,Z4064⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1894 103),Z3071,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1074,Z2174,Z3799,Z1074⟩⟩,⟨⟨(R u1 Z420 1),(R u18 Z1297 18),(R (R Z2645 u119 119) u123 123),Z4007⟩,⟨(R (R Z668 u79 79) u109 109),Z1525,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4095⟩,⟨Z935,(R u98 Z1950 98),(R (R (R Z3201 u61 61) u64 64) u190 190),Z935⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2241,Z3901,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
